#include "polycube.hpp"

#include <algorithm>
#include <limits>
#include <stdexcept>
#include <utility>

#include <z3++.h>
#include <z3_algebraic.h>

namespace {

using z3::expr;
using Vector = Vec<expr>;
using Matrix = Mat<expr>;

constexpr Integer shift_bound_per_voxel = 200000;

// Use the same geometry on symbolic QF_NRA terms and exact model values.
struct Arithmetic {
    z3::context& ctx;
    bool exact = false;

    expr integer(Integer n) const { return ctx.real_val(std::to_string(n).c_str()); }
    expr add(const expr& a, const expr& b) const {
        return exact ? expr(ctx, Z3_algebraic_add(ctx, a, b)) : a + b;
    }
    expr subtract(const expr& a, const expr& b) const {
        return exact ? expr(ctx, Z3_algebraic_sub(ctx, a, b)) : a - b;
    }
    expr multiply(const expr& a, const expr& b) const {
        return exact ? expr(ctx, Z3_algebraic_mul(ctx, a, b)) : a * b;
    }
    expr abs(const expr& a) const {
        const auto zero = integer(0);
        if (exact) return Z3_algebraic_is_neg(ctx, a) ? subtract(zero, a) : a;
        return z3::ite(a >= zero, a, -a);
    }
    expr dot(const Vector& a, const Vector& b) const {
        return add(add(multiply(a[0], b[0]), multiply(a[1], b[1])), multiply(a[2], b[2]));
    }
    Vector apply(const Matrix& a, const Vector& b) const {
        return {dot(a[0], b), dot(a[1], b), dot(a[2], b)};
    }
    Vector add(const Vector& a, const Vector& b) const {
        return {add(a[0], b[0]), add(a[1], b[1]), add(a[2], b[2])};
    }
    Vector subtract(const Vector& a, const Vector& b) const {
        return {subtract(a[0], b[0]), subtract(a[1], b[1]), subtract(a[2], b[2])};
    }
    Vector cross(const Vector& a, const Vector& b) const {
        return {subtract(multiply(a[1], b[2]), multiply(a[2], b[1])),
                subtract(multiply(a[2], b[0]), multiply(a[0], b[2])),
                subtract(multiply(a[0], b[1]), multiply(a[1], b[0]))};
    }
};

template <class F> auto vector_from(F generate) {
    return std::array{generate(0), generate(1), generate(2)};
}

template <class T, class F> auto map_vector(const Vec<T>& values, F map) {
    return vector_from([&](int i) { return map(values[i]); });
}

Vector constants(const Arithmetic& ar, const Cell& values) {
    return map_vector(values, [&](Integer n) { return ar.integer(n); });
}

Matrix constants(const Arithmetic& ar, const IntMatrix& values) {
    return map_vector(values, [&](const Cell& row) { return constants(ar, row); });
}

template <class T> Mat<T> transpose(const Mat<T>& m) {
    return vector_from([&](int j) { return vector_from([&](int i) { return m[i][j]; }); });
}

Matrix product(const Arithmetic& ar, const Matrix& a, const Matrix& b) {
    const auto columns = transpose(b);
    return map_vector(a, [&](const Vector& row) { return ar.apply(columns, row); });
}

Vector real_vector(z3::context& ctx, const std::string& name) {
    return vector_from([&](int i) { return ctx.real_const((name + "_" + std::to_string(i)).c_str()); });
}

Matrix real_matrix(z3::context& ctx, const std::string& name) {
    return vector_from([&](int i) { return real_vector(ctx, name + "_" + std::to_string(i)); });
}

expr equal(const Vector& a, const Vector& b) {
    return a[0] == b[0] && a[1] == b[1] && a[2] == b[2];
}

expr equal(const Matrix& a, const Matrix& b) {
    return equal(a[0], b[0]) && equal(a[1], b[1]) && equal(a[2], b[2]);
}

expr frobenius_squared(const Arithmetic& ar, const Matrix& a) {
    return ar.dot(a[0], a[0]) + ar.dot(a[1], a[1]) + ar.dot(a[2], a[2]);
}

Vector bounded_vector(z3::solver& solver, const Arithmetic& ar, Integer bound,
                      const std::string& name) {
    auto result = real_vector(ar.ctx, name);
    for (const auto& coordinate : result) {
        solver.add(coordinate >= ar.integer(-bound) && coordinate <= ar.integer(bound));
    }
    return result;
}

std::vector<IntMatrix> stabilizer(const Polycube& tile) {
    const auto n = static_cast<Integer>(tile.cells.size());
    Cell sum{};
    for (const auto& cell : tile.cells) {
        for (int i = 0; i < 3; ++i) sum[i] += cell[i];
    }
    std::vector<IntMatrix> result;
    for (const auto& h : signed_permutations()) {
        const bool preserves = std::all_of(tile.cells.begin(), tile.cells.end(), [&](const Cell& cell) {
            Cell image{};
            for (int i = 0; i < 3; ++i) {
                Integer numerator = sum[i];
                for (int j = 0; j < 3; ++j) numerator += h[i][j] * (n * cell[j] - sum[j]);
                if (numerator % n != 0) return false;
                image[i] = numerator / n;
            }
            return tile.cells.count(image) != 0;
        });
        if (preserves) result.push_back(h);
    }
    return result;
}

struct Action {
    Vector shift;
    std::vector<expr> targets;
};

struct Representative {
    Matrix orientation;
    Vector offset;
    Matrix lattice_action;
    std::vector<Action> actions;
};

struct Frame {
    Matrix basis;
    Matrix inverse;
    std::vector<Representative> reps;
};

Frame build_branch(z3::solver& solver, const Arithmetic& ar, Integer n, int q,
                   const std::vector<IntMatrix>& symmetries, Clock::time_point deadline) {
    auto& ctx = ar.ctx;
    const auto id = constants(ar, identity);
    const auto zero = constants(ar, Cell{});
    const auto bound = shift_bound_per_voxel * n;
    auto basis = real_matrix(ctx, "basis");
    auto inverse = real_matrix(ctx, "inverse");
    solver.add(equal(product(ar, inverse, basis), id));
    solver.add(ar.dot(basis[0], ar.cross(basis[1], basis[2])) == ar.integer(n * q));
    const auto basis_bound = ar.integer(1000 * n);
    const auto move_bound = ar.integer(2000 * n);
    solver.add(frobenius_squared(ar, basis) <= basis_bound * basis_bound);
    solver.add(frobenius_squared(ar, inverse) <= 100);

    Frame frame{basis, inverse, {{id, zero, id, {}}}};
    for (int i = 1; i < q; ++i) {
        check_time(deadline);
        const auto label = std::to_string(i);
        auto orientation = real_matrix(ctx, "orientation_" + label);
        auto offset = real_vector(ctx, "offset_" + label);
        auto action = vector_from([&](int row) {
            return bounded_vector(solver, ar, bound, "lattice_" + label + "_" + std::to_string(row));
        });
        solver.add(equal(product(ar, transpose(orientation), orientation), id));
        solver.add(ar.dot(offset, offset) <= move_bound * move_bound);
        solver.add(equal(product(ar, orientation, basis), product(ar, basis, action)));
        for (const auto& coordinate : ar.apply(inverse, offset)) {
            solver.add(coordinate >= 0 && coordinate < 1);
        }
        frame.reps.push_back({orientation, offset, action, {}});
    }

    std::vector<std::vector<Matrix>> orientations;
    for (const auto& rep : frame.reps) {
        std::vector<Matrix> images;
        for (const auto& h : symmetries) images.push_back(product(ar, rep.orientation, constants(ar, h)));
        orientations.push_back(std::move(images));
    }
    for (int i = 1; i < q; ++i) {
        auto& first = frame.reps[i];
        for (int j = 1; j < q; ++j) {
            check_time(deadline);
            const auto& second = frame.reps[j];
            const auto label = std::to_string(i) + "_" + std::to_string(j);
            auto shift = bounded_vector(solver, ar, bound, "shift_" + label);
            const auto rotation = product(ar, first.orientation, second.orientation);
            const auto offset = ar.add(ar.apply(first.orientation, second.offset), first.offset);
            const auto unshifted = ar.subtract(offset, ar.apply(basis, shift));
            std::vector<expr> targets;
            z3::expr_vector choices(ctx);
            for (int k = 0; k < q; ++k) {
                auto target = ctx.bool_const(("target_" + label + "_" + std::to_string(k)).c_str());
                z3::expr_vector rotations(ctx);
                for (const auto& image : orientations[k]) rotations.push_back(equal(rotation, image));
                solver.add(z3::implies(target, z3::mk_or(rotations) &&
                                       equal(unshifted, frame.reps[k].offset)));
                targets.push_back(target);
                choices.push_back(target);
            }
            solver.add(z3::mk_or(choices));
            first.actions.push_back({std::move(shift), std::move(targets)});
        }
    }
    return frame;
}

expr projection_width(const Arithmetic& ar, const Vector& axis, const Matrix& edges) {
    const auto p = ar.apply(edges, axis);
    return ar.add(ar.add(ar.abs(p[0]), ar.abs(p[1])), ar.abs(p[2]));
}

struct Projection {
    Vector axis;
    expr width;
};

std::vector<Projection> separating_axes(const Arithmetic& ar, const Matrix& first,
                                        const Matrix& second) {
    std::vector<Projection> axes;
    const auto add_axis = [&](const Vector& axis) {
        if (ar.exact && std::all_of(axis.begin(), axis.end(), [&](const expr& component) {
            return Z3_algebraic_is_zero(ar.ctx, component);
        })) return;
        axes.push_back({axis, ar.add(projection_width(ar, axis, first),
                                    projection_width(ar, axis, second))});
    };
    for (const auto& axis : first) add_axis(axis);
    for (const auto& axis : second) add_axis(axis);
    for (const auto& a : first) {
        for (const auto& b : second) add_axis(ar.cross(a, b));
    }
    return axes;
}

expr separation(const Arithmetic& ar, const std::vector<Projection>& axes,
                const Vector& displacement) {
    z3::expr_vector tests(ar.ctx);
    for (const auto& axis : axes) {
        const auto distance = 2 * ar.dot(axis.axis, displacement);
        // Zero cross products are invalid axes. Every nonzero axis has positive width.
        tests.push_back(axis.width > 0 && (distance >= axis.width || distance <= -axis.width));
    }
    return z3::mk_or(tests);
}

bool overlaps(const Arithmetic& exact, const std::vector<Projection>& axes,
              const Vector& displacement) {
    for (const auto& axis : axes) {
        const auto distance = exact.abs(exact.dot(axis.axis, displacement));
        if (Z3_algebraic_le(exact.ctx, axis.width, exact.add(distance, distance))) return false;
    }
    return true;
}

struct Range {
    Integer first;
    Integer last;
};

template <class Predicate>
Integer first_integer(const Arithmetic& ar, Integer bound, Predicate predicate) {
    Integer lo = -bound;
    Integer hi = bound + 1;
    while (lo < hi) {
        const Integer mid = lo + (hi - lo) / 2;
        if (predicate(ar.integer(mid))) hi = mid;
        else lo = mid + 1;
    }
    return lo;
}

// Return the integers strictly inside the projected collision interval.
Range integer_shifts(const Arithmetic& exact, const expr& lower, const expr& upper, Integer bound) {
    const auto first = first_integer(exact, bound, [&](const expr& z) {
        return Z3_algebraic_lt(exact.ctx, lower, z);
    });
    const auto past_last = first_integer(exact, bound, [&](const expr& z) {
        return Z3_algebraic_le(exact.ctx, upper, z);
    });
    return {first, past_last - 1};
}

Vector eval(const z3::model& model, const Vector& v) {
    return map_vector(v, [&](const expr& item) { return model.eval(item, true); });
}

Matrix eval(const z3::model& model, const Matrix& m) {
    return map_vector(m, [&](const Vector& row) { return eval(model, row); });
}

bool refine_integrality(z3::solver& solver, const Arithmetic& ar, const Frame& frame,
                        const z3::model& model, Integer bound, Clock::time_point deadline) {
    bool added = false;
    const auto check = [&](const Vector& coordinates) {
        for (const auto& coordinate : coordinates) {
            const auto value = model.eval(coordinate, true);
            Integer integer_value;
            if (value.is_numeral() && value.is_numeral_i64(integer_value)) continue;
            const auto ceiling = first_integer(ar, bound, [&](const expr& integer) {
                return Z3_algebraic_le(ar.ctx, value, integer);
            });
            const auto upper = ar.integer(ceiling);
            if (Z3_algebraic_eq(ar.ctx, value, upper)) continue;
            solver.add(coordinate <= ar.integer(ceiling - 1) || coordinate >= upper);
            added = true;
        }
    };
    for (std::size_t i = 1; i < frame.reps.size(); ++i) {
        check_time(deadline);
        const auto& rep = frame.reps[i];
        for (const auto& row : rep.lattice_action) check(row);
        for (const auto& action : rep.actions) check(action.shift);
    }
    return added;
}

std::vector<Vector> centres(const Arithmetic& ar, const Polycube& tile) {
    std::vector<Vector> result;
    for (const auto& cell : tile.cells) {
        result.push_back(vector_from([&](int i) {
            mpq_class coordinate = static_cast<long>(cell[i]) - tile.local_centroid[i];
            return ar.ctx.real_val(coordinate.get_str().c_str());
        }));
    }
    return result;
}

struct PlacedCubes {
    Matrix edges;
    std::vector<Vector> centres;
};

std::vector<PlacedCubes> place_cubes(const Arithmetic& ar, const Frame& frame,
                                    const std::vector<Vector>& points, const z3::model* model) {
    std::vector<PlacedCubes> copies;
    for (const auto& rep : frame.reps) {
        const auto orientation = model ? eval(*model, rep.orientation) : rep.orientation;
        const auto offset = model ? eval(*model, rep.offset) : rep.offset;
        auto& copy = copies.emplace_back(PlacedCubes{transpose(orientation), {}});
        for (const auto& point : points) {
            copy.centres.push_back(ar.add(ar.apply(orientation, point), offset));
        }
    }
    return copies;
}

bool refine_packing(z3::solver& solver, const Arithmetic& ar, const Frame& frame,
                    const std::vector<PlacedCubes>& symbolic, const std::vector<Vector>& points,
                    const z3::model& model, Clock::time_point deadline) {
    const Arithmetic exact{ar.ctx, true};
    const auto copies = place_cubes(exact, frame, points, &model);
    const auto basis = eval(model, frame.basis);
    const auto inverse = eval(model, frame.inverse);
    const auto bound = shift_bound_per_voxel * static_cast<Integer>(points.size());
    const auto half = ar.ctx.real_val("1/2");
    int added = 0;
    for (std::size_t i = 0; i < copies.size(); ++i) {
        for (std::size_t j = i; j < copies.size(); ++j) {
            check_time(deadline);
            const auto axes = separating_axes(exact, copies[i].edges, copies[j].edges);
            const auto symbolic_axes = separating_axes(ar, symbolic[i].edges, symbolic[j].edges);
            const auto radii = map_vector(inverse, [&](const Vector& row) {
                return exact.multiply(half, exact.add(projection_width(exact, row, copies[i].edges),
                                                      projection_width(exact, row, copies[j].edges)));
            });
            for (std::size_t a = 0; a < points.size(); ++a) {
                for (std::size_t b = i == j ? a : 0; b < points.size(); ++b) {
                    check_time(deadline);
                    const auto displacement = exact.subtract(copies[i].centres[a], copies[j].centres[b]);
                    const auto middle = exact.apply(inverse, displacement);
                    const auto ranges = vector_from([&](int k) {
                        return integer_shifts(exact, exact.subtract(middle[k], radii[k]),
                                             exact.add(middle[k], radii[k]), bound);
                    });
                    for (Integer x = ranges[0].first; x <= ranges[0].last; ++x) {
                        for (Integer y = ranges[1].first; y <= ranges[1].last; ++y) {
                            for (Integer z = ranges[2].first; z <= ranges[2].last; ++z) {
                                check_time(deadline);
                                const Cell shift{x, y, z};
                                if (i == j && shift == Cell{}) continue;
                                const auto translation = exact.apply(basis, constants(exact, shift));
                                if (!overlaps(exact, axes, exact.subtract(displacement, translation))) continue;
                                const auto symbol_delta = ar.subtract(symbolic[i].centres[a],
                                                                      symbolic[j].centres[b]);
                                const auto symbol_translation = ar.apply(frame.basis, constants(ar, shift));
                                solver.add(separation(ar, symbolic_axes,
                                                      ar.subtract(symbol_delta, symbol_translation)).simplify());
                                if (++added == 16) return true;
                            }
                        }
                    }
                }
            }
        }
    }
    return added != 0;
}

std::string exact_string(const expr& value) {
    std::string rational;
    if (value.is_numeral(rational)) return rational;
    if (value.is_algebraic()) return value.to_string();
    throw std::runtime_error("expected an exact real model value");
}

Vec<std::string> strings(const Vector& vector) {
    return map_vector(vector, exact_string);
}

Mat<std::string> strings(const Matrix& matrix) {
    return map_vector(matrix, [](const Vector& row) { return strings(row); });
}

Witness extract_witness(const Frame& frame, const z3::model& model) {
    Witness witness{strings(eval(model, frame.basis)), {}};
    const Vec<std::string> zero{"0", "0", "0"};
    const auto q = static_cast<int>(frame.reps.size());
    for (int i = 0; i < q; ++i) {
        const auto& rep = frame.reps[i];
        Placement placement{strings(eval(model, rep.orientation)), strings(eval(model, rep.offset)),
                            strings(eval(model, rep.lattice_action)), {{i, zero}}};
        for (int j = 1; j < q; ++j) {
            if (i == 0) {
                placement.tile_action.push_back({j, zero});
            } else {
                const auto& action = rep.actions[j - 1];
                const auto target = std::find_if(action.targets.begin(), action.targets.end(), [&](const expr& term) {
                    return model.eval(term, true).is_true();
                });
                if (target == action.targets.end()) throw std::runtime_error("missing tile action in model");
                placement.tile_action.push_back({static_cast<int>(target - action.targets.begin()),
                                                 strings(eval(model, action.shift))});
            }
        }
        witness.placements.push_back(std::move(placement));
    }
    return witness;
}

void set_timeout(z3::solver& solver, Clock::time_point deadline) {
    if (deadline == Clock::time_point::max()) return;
    check_time(deadline);
    const auto remaining = std::chrono::duration_cast<std::chrono::milliseconds>(deadline - Clock::now()).count();
    solver.set("timeout", static_cast<unsigned>(std::clamp<std::int64_t>(
                              remaining, 1, std::numeric_limits<unsigned>::max())));
}

} // namespace

Result real_search(const Polycube& tile, Clock::time_point deadline) {
    std::string unknown_reason;
    const auto n = static_cast<Integer>(tile.cells.size());
    const auto symmetries = stabilizer(tile);
    for (int q = 1; q <= max_representatives; ++q) {
        check_time(deadline);
        z3::context ctx;
        ctx.set("pp.decimal", false);
        const Arithmetic ar{ctx};
        auto solver = z3::tactic(ctx, "qfnra-nlsat").mk_solver();
        const auto frame = build_branch(solver, ar, n, q, symmetries, deadline);
        const auto points = centres(ar, tile);
        const auto symbolic = place_cubes(ar, frame, points, nullptr);
        while (true) {
            set_timeout(solver, deadline);
            const auto outcome = solver.check();
            check_time(deadline);
            if (outcome == z3::unsat) break;
            if (outcome == z3::unknown) {
                unknown_reason = solver.reason_unknown();
                if (unknown_reason.empty()) unknown_reason = "nonlinear solver returned unknown";
                break;
            }
            const auto model = solver.get_model();
            if (refine_integrality(solver, ar, frame, model, shift_bound_per_voxel * n, deadline)) continue;
            if (!refine_packing(solver, ar, frame, symbolic, points, model, deadline)) {
                return {"yes", "", extract_witness(frame, model)};
            }
        }
    }
    if (!unknown_reason.empty()) return {"unknown", unknown_reason};
    return {"no", "all periodic searches are infeasible"};
}
