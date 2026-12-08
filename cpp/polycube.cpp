#include "polycube.hpp"

#include <algorithm>
#include <charconv>
#include <cstdio>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <optional>
#include <stdexcept>
#include <string_view>
#include <utility>

namespace {

constexpr Cell directions[] = {{1, 0, 0}, {-1, 0, 0}, {0, 1, 0},
                               {0, -1, 0}, {0, 0, 1}, {0, 0, -1}};

Cell add(Cell first, const Cell& second) {
    for (int axis = 0; axis < 3; ++axis) first[axis] += second[axis];
    return first;
}

void expect(std::istream& in, char token) {
    if ((in >> std::ws).get() != token) {
        throw std::runtime_error(std::string("expected '") + token + "'");
    }
}

mpz_class read_integer(std::istream& in) {
    in >> std::ws;
    std::string token;
    if (in.peek() == '-') token += static_cast<char>(in.get());
    const auto sign_length = token.size();
    while (in.peek() >= '0' && in.peek() <= '9') token += static_cast<char>(in.get());
    if (token.size() == sign_length ||
        (token[sign_length] == '0' && token.size() > sign_length + 1)) {
        throw std::runtime_error("expected a JSON integer coordinate");
    }
    return mpz_class(token, 10);
}

Polycube read_polycube(std::istream& in) {
    std::vector<Vec<mpz_class>> input;
    expect(in, '[');
    do {
        expect(in, '[');
        auto x = read_integer(in);
        expect(in, ',');
        auto y = read_integer(in);
        expect(in, ',');
        auto z = read_integer(in);
        expect(in, ']');
        input.push_back({x, y, z});
        if ((in >> std::ws).peek() != ',') break;
        in.get();
    } while (true);
    expect(in, ']');
    if ((in >> std::ws).peek() != EOF) throw std::runtime_error("unexpected trailing input");
    if (input.size() > static_cast<std::size_t>(std::numeric_limits<int>::max())) {
        throw std::runtime_error("voxel list exceeds the supported size");
    }

    // Normalize by an integer translation before using machine integers.
    const auto n = static_cast<unsigned long>(input.size());
    auto origin = input.front();
    for (const auto& point : input) {
        for (int axis = 0; axis < 3; ++axis) origin[axis] = std::min(origin[axis], point[axis]);
    }
    Polycube result;
    for (const auto& point : input) {
        Cell cell{};
        for (int axis = 0; axis < 3; ++axis) {
            mpz_class difference = point[axis] - origin[axis];
            if (difference >= n) throw std::runtime_error("voxels must be face-connected");
            cell[axis] = static_cast<Integer>(difference.get_ui());
            result.local_centroid[axis] += difference;
        }
        if (!result.cells.insert(cell).second) throw std::runtime_error("duplicate voxel");
    }
    for (int axis = 0; axis < 3; ++axis) {
        result.local_centroid[axis] /= n;
        result.centroid[axis] = origin[axis] + result.local_centroid[axis];
    }

    std::vector<Cell> pending{*result.cells.begin()};
    std::set<Cell> visited{pending.front()};
    while (!pending.empty()) {
        const Cell cell = pending.back();
        pending.pop_back();
        for (const auto& direction : directions) {
            const auto next = add(cell, direction);
            if (result.cells.count(next) && visited.insert(next).second) pending.push_back(next);
        }
    }
    if (visited.size() != input.size()) throw std::runtime_error("voxels must be face-connected");
    return result;
}

Mat<std::string> strings(const IntMatrix& matrix) {
    Mat<std::string> result{};
    for (int i = 0; i < 3; ++i) {
        for (int j = 0; j < 3; ++j) result[i][j] = std::to_string(matrix[i][j]);
    }
    return result;
}

Placement base_placement() {
    return {strings(identity), {"0", "0", "0"}, strings(identity), {}};
}

bool has_unit_cavity(const Polycube& tile, Clock::time_point deadline) {
    for (const auto& cell : tile.cells) {
        check_time(deadline);
        for (const auto& direction : directions) {
            const auto hole = add(cell, direction);
            if (!tile.cells.count(hole) &&
                std::all_of(std::begin(directions), std::end(directions), [&](const Cell& side) {
                    return tile.cells.count(add(hole, side)) != 0;
                })) return true;
        }
    }
    return false;
}

Cell box_extents(const Polycube& tile) {
    Cell extents{1, 1, 1};
    for (const auto& cell : tile.cells) {
        for (int i = 0; i < 3; ++i) extents[i] = std::max(extents[i], cell[i] + 1);
    }
    return extents;
}

std::optional<Integer> box_volume(const Cell& extents, Integer limit) {
    Integer volume = 1;
    for (Integer extent : extents) {
        if (volume > limit / extent) return std::nullopt;
        volume *= extent;
    }
    return volume;
}

std::optional<Integer> incompatible_cavity(const Polycube& tile, const Cell& extents,
                                           Clock::time_point deadline) {
    if (*std::min_element(extents.begin(), extents.end()) < 3) return std::nullopt;
    const auto n = static_cast<Integer>(tile.cells.size());
    const auto volume = box_volume(extents, std::min<Integer>(8 * n, 1000000));
    if (!volume) {
        if (has_unit_cavity(tile, deadline)) return 1;
        return std::nullopt;
    }
    if (*volume == n) return std::nullopt;

    const auto index = [&](const Cell& c) { return (c[0] * extents[1] + c[1]) * extents[2] + c[2]; };
    std::vector<unsigned char> visited(*volume, 0);
    for (const auto& c : tile.cells) visited[index(c)] = 1;
    std::vector<Cell> pending;
    for (Integer x = 1; x < extents[0] - 1; ++x) {
        for (Integer y = 1; y < extents[1] - 1; ++y) {
            for (Integer z = 1; z < extents[2] - 1; ++z) {
                check_time(deadline);
                const Cell seed{x, y, z};
                if (visited[index(seed)]) continue;
                visited[index(seed)] = 1;
                pending.push_back(seed);
                Integer size = 0;
                bool exterior = false;
                while (!pending.empty()) {
                    check_time(deadline);
                    const auto cell = pending.back();
                    pending.pop_back();
                    ++size;
                    for (const auto& direction : directions) {
                        const auto next = add(cell, direction);
                        bool in_box = true;
                        for (int i = 0; i < 3; ++i) in_box &= 0 <= next[i] && next[i] < extents[i];
                        if (!in_box) {
                            exterior = true;
                            continue;
                        }
                        const auto k = index(next);
                        if (visited[k]) continue;
                        visited[k] = 1;
                        pending.push_back(next);
                    }
                }
                // A bounded component must be filled by whole copies of volume n.
                if (!exterior && size % n != 0) return size;
            }
        }
    }
    return std::nullopt;
}

bool has_tunnel_obstruction(const Polycube& tile, const Cell& extents, Clock::time_point deadline) {
    if (*std::min_element(extents.begin(), extents.end()) < 3 ||
        *std::max_element(extents.begin(), extents.end()) < 4) return false;
    for (const auto& cell : tile.cells) {
        check_time(deadline);
        int axes = 0;
        for (int axis = 0; axis < 3; ++axis) {
            axes += tile.cells.count(add(cell, directions[2 * axis])) ||
                    tile.cells.count(add(cell, directions[2 * axis + 1]));
        }
        if (axes < 2) return false;
    }

    // Four unit sections force any cube covering the tunnel midpoint to lie
    // in its unit square cross-section. A transverse neighbor then hits a wall.
    for (const auto& wall : tile.cells) {
        check_time(deadline);
        for (int side = 0; side < 6; ++side) {
            const auto start = add(wall, directions[side]);
            if (tile.cells.count(start)) continue;
            for (int axis = 0; axis < 3; ++axis) {
                if (side / 2 == axis || start[axis] + 3 >= extents[axis]) continue;
                auto section = start;
                int length = 0;
                for (; length < 4; ++length, ++section[axis]) {
                    if (tile.cells.count(section)) break;
                    bool walls = true;
                    for (int i = 0; i < 6; ++i) {
                        if (i / 2 != axis) walls &= tile.cells.count(add(section, directions[i])) != 0;
                    }
                    if (!walls) break;
                }
                if (length == 4) return true;
            }
        }
    }
    return false;
}

std::optional<Witness> box_tiling(const Polycube& tile, const Cell& extents, Clock::time_point deadline) {
    const auto n = static_cast<Integer>(tile.cells.size());
    // The order of a signed permutation of three axes is at most six.
    const auto volume = box_volume(extents, 6 * n);
    if (!volume || *volume % n != 0) return std::nullopt;
    const auto copies = static_cast<int>(*volume / n);
    IntMatrix basis{};
    for (int i = 0; i < 3; ++i) basis[i][i] = extents[i];
    const Vec<std::string> zero{"0", "0", "0"};
    auto base = base_placement();
    base.tile_action.push_back({0, zero});
    if (copies == 1) return Witness{strings(basis), {base}};

    auto symmetries = signed_permutations();
    const IntMatrix half_turn{{{-1, 0, 0}, {0, -1, 0}, {0, 0, 1}}};
    std::iter_swap(symmetries.begin(), std::find(symmetries.begin(), symmetries.end(), half_turn));
    for (const auto& symmetry : symmetries) {
        check_time(deadline);
        Vec<int> axes{};
        Cell signs{};
        Cell translation{};
        bool preserves_box = true;
        for (int i = 0; i < 3; ++i) {
            int j = 0;
            while (symmetry[i][j] == 0) ++j;
            axes[i] = j;
            signs[i] = symmetry[i][j];
            translation[i] = signs[i] < 0 ? extents[i] - 1 : 0;
            preserves_box = preserves_box && extents[i] == extents[j];
        }
        if (!preserves_box) continue;

        std::set<Cell> occupied = tile.cells;
        std::vector<Cell> image(tile.cells.begin(), tile.cells.end());
        IntMatrix power = identity;
        Cell displacement{};
        Witness witness{strings(basis), {}};
        for (int copy = 0; copy < copies; ++copy) {
            check_time(deadline);
            if (copy != 0) {
                const auto pack = std::all_of(image.begin(), image.end(), [&](const Cell& cell) {
                    return occupied.insert(cell).second;
                });
                if (!pack) break;
            }

            Vec<std::string> offset{};
            for (int i = 0; i < 3; ++i) {
                mpq_class component = static_cast<long>(displacement[i]) - tile.local_centroid[i];
                for (int j = 0; j < 3; ++j) {
                    component += static_cast<long>(power[i][j]) * tile.local_centroid[j];
                }
                offset[i] = component.get_str();
            }
            Placement placement{strings(power), offset, strings(power), {}};
            for (int j = 0; j < copies; ++j) placement.tile_action.push_back({(copy + j) % copies, zero});
            witness.placements.push_back(std::move(placement));
            // A disjoint orbit filling the box is permuted by its generating symmetry.
            if (copy + 1 == copies) return witness;

            IntMatrix next_power{};
            Cell next_displacement{};
            for (int i = 0; i < 3; ++i) {
                next_displacement[i] = signs[i] * displacement[axes[i]] + translation[i];
                for (int j = 0; j < 3; ++j) next_power[i][j] = signs[i] * power[axes[i]][j];
            }
            power = next_power;
            displacement = next_displacement;
            for (auto& cell : image) {
                Cell next{};
                for (int i = 0; i < 3; ++i) next[i] = signs[i] * cell[axes[i]] + translation[i];
                cell = next;
            }
        }
    }
    return std::nullopt;
}

// A column Hermite form gives unique residues by reducing from the last row up.
std::optional<Witness> lattice_tiling(const Polycube& tile, Clock::time_point deadline) {
    const auto n = static_cast<Integer>(tile.cells.size());
    if (n > 10000) return std::nullopt;
    Integer work_remaining = 1000000;
    for (Integer a = 1; a <= n; ++a) {
        if (n % a != 0) continue;
        for (Integer d = 1; d <= n / a; ++d) {
            if ((n / a) % d != 0) continue;
            const Integer f = n / a / d;
            for (Integer b = 0; b < a; ++b) {
                for (Integer c = 0; c < a; ++c) {
                    for (Integer e = 0; e < d; ++e) {
                        check_time(deadline);
                        work_remaining -= n;
                        if (work_remaining < 0) return std::nullopt;
                        std::set<Cell> residues;
                        for (const auto& cell : tile.cells) {
                            const Integer z = cell[2] / f;
                            const Integer y = cell[1] - z * e;
                            const Integer yr = (y % d + d) % d;
                            const Integer x = cell[0] - z * c - ((y - yr) / d) * b;
                            const Cell residue{(x % a + a) % a, yr, cell[2] % f};
                            if (!residues.insert(residue).second) break;
                        }
                        if (residues.size() == tile.cells.size()) {
                            const IntMatrix basis{{{a, b, c}, {0, d, e}, {0, 0, f}}};
                            auto base = base_placement();
                            base.tile_action.push_back({0, {"0", "0", "0"}});
                            return Witness{strings(basis), {base}};
                        }
                    }
                }
            }
        }
    }
    return std::nullopt;
}

Result recognize(const Polycube& tile, Clock::time_point deadline, bool real_only) {
    try {
        if (!real_only) {
            const auto extents = box_extents(tile);
            if (auto witness = box_tiling(tile, extents, deadline)) return {"yes", "", std::move(*witness)};
            if (const auto size = incompatible_cavity(tile, extents, deadline)) {
                if (*size == 1) return {"no", "enclosed unit cavity"};
                const auto n = static_cast<Integer>(tile.cells.size());
                return {"no", "enclosed cavity volume " + std::to_string(*size) + " leaves remainder " +
                        std::to_string(*size % n) + " modulo tile volume " + std::to_string(n)};
            }
            if (has_tunnel_obstruction(tile, extents, deadline)) {
                return {"no", "unit-width tunnel forces a voxel neighbor into its wall"};
            }
            if (auto witness = lattice_tiling(tile, deadline)) return {"yes", "", std::move(*witness)};
        }
        return real_search(tile, deadline);
    } catch (const TimeLimit&) {
        return {"unknown", "time limit"};
    }
}

void write_string(std::string_view value) {
    // Algebraic expressions can be printed over multiple lines by Z3.
    std::cout << '"';
    for (char ch : value) {
        switch (ch) {
            case '"': std::cout << "\\\""; break;
            case '\\': std::cout << "\\\\"; break;
            case '\n': std::cout << "\\n"; break;
            case '\r': std::cout << "\\r"; break;
            case '\t': std::cout << "\\t"; break;
            default:
                if (static_cast<unsigned char>(ch) < 32) {
                    std::cout << "\\u" << std::hex << std::setw(4) << std::setfill('0')
                              << static_cast<unsigned>(ch) << std::dec;
                } else {
                    std::cout << ch;
                }
        }
    }
    std::cout << '"';
}

void write_vector(const Vec<std::string>& vec) {
    std::cout << '[';
    for (int i = 0; i < 3; ++i) {
        if (i != 0) std::cout << ", ";
        write_string(vec[i]);
    }
    std::cout << ']';
}

void write_matrix(const Mat<std::string>& matrix) {
    std::cout << '[';
    for (int row = 0; row < 3; ++row) {
        if (row != 0) std::cout << ", ";
        write_vector(matrix[row]);
    }
    std::cout << ']';
}

void write_result(const Result& result, const Polycube& tile) {
    std::cout << "{\n  \"status\": ";
    write_string(result.status);
    if (result.status != "yes") {
        std::cout << ",\n  \"reason\": ";
        write_string(result.reason);
        std::cout << "\n}\n";
        return;
    }
    std::cout << ",\n  \"centroid\": ";
    write_vector({tile.centroid[0].get_str(), tile.centroid[1].get_str(), tile.centroid[2].get_str()});
    std::cout << ",\n  \"basis\": ";
    write_matrix(result.witness.basis);
    std::cout << ",\n  \"representatives\": [\n";
    const auto& reps = result.witness.placements;
    for (std::size_t i = 0; i < reps.size(); ++i) {
        const auto& placement = reps[i];
        if (i != 0) std::cout << ",\n";
        std::cout << "    {\"orientation\": ";
        write_matrix(placement.orientation);
        std::cout << ",\n     \"offset\": ";
        write_vector(placement.offset);
        std::cout << ",\n     \"lattice_action\": ";
        write_matrix(placement.lattice_action);
        std::cout << ",\n     \"tile_action\": [";
        for (std::size_t j = 0; j < placement.tile_action.size(); ++j) {
            if (j != 0) std::cout << ", ";
            const auto& image = placement.tile_action[j];
            std::cout << "{\"representative\": " << image.representative << ", \"shift\": ";
            write_vector(image.shift);
            std::cout << '}';
        }
        std::cout << "]}";
    }
    std::cout << "\n  ]\n}\n";
}

constexpr const char* usage =
    "Usage: isohedral-polycube [--timeout-ms N] [--real-only] FILE\n"
    "FILE is a JSON list of integer voxel centres. Use - for standard input.\n"
    "The default search budget is 10000 ms. Use 0 for an unlimited search.\n";

} // namespace

std::vector<IntMatrix> signed_permutations() {
    std::vector<IntMatrix> result;
    Vec<int> axes{0, 1, 2};
    do {
        for (unsigned signs = 0; signs < 8; ++signs) {
            IntMatrix matrix{};
            for (int i = 0; i < 3; ++i) matrix[i][axes[i]] = (signs & (1u << i)) ? -1 : 1;
            result.push_back(matrix);
        }
    } while (std::next_permutation(axes.begin(), axes.end()));
    return result;
}

int main(int argc, char** argv) {
    try {
        unsigned budget = 10000;
        bool real_only = false;
        std::string path;
        for (int i = 1; i < argc; ++i) {
            const std::string_view argument(argv[i]);
            if (argument == "--help") {
                std::cout << usage;
                return 0;
            }
            if (argument == "--timeout-ms" && i + 1 < argc) {
                const std::string_view value(argv[++i]);
                const auto parsed = std::from_chars(value.data(), value.data() + value.size(), budget);
                if (parsed.ec != std::errc{} || parsed.ptr != value.data() + value.size()) {
                    throw std::runtime_error("invalid time limit");
                }
            } else if (argument == "--real-only") {
                real_only = true;
            } else if (path.empty() && !argument.empty() && (argument == "-" || argument.front() != '-')) {
                path = argument;
            } else {
                throw std::runtime_error("unexpected argument: " + std::string(argument));
            }
        }
        if (path.empty()) throw std::runtime_error("missing input file");
        std::ifstream file;
        if (path != "-") {
            file.open(path);
            if (!file) throw std::runtime_error("cannot open " + path);
        }
        const auto tile = read_polycube(path == "-" ? std::cin : file);
        const auto deadline = budget == 0 ? Clock::time_point::max()
                                          : Clock::now() + std::chrono::milliseconds(budget);
        const auto result = recognize(tile, deadline, real_only);
        write_result(result, tile);
        return result.status == "unknown" ? 2 : 0;
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
