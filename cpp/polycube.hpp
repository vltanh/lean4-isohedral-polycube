#pragma once

#include <array>
#include <chrono>
#include <cstdint>
#include <set>
#include <string>
#include <vector>

#include <gmpxx.h>

template <class T> using Vec = std::array<T, 3>;
template <class T> using Mat = std::array<Vec<T>, 3>;
using Integer = std::int64_t;
using Cell = Vec<Integer>;
using IntMatrix = Mat<Integer>;

inline constexpr IntMatrix identity{{{1, 0, 0}, {0, 1, 0}, {0, 0, 1}}};
inline constexpr int max_representatives = 48;

struct Polycube {
    std::set<Cell> cells;
    Vec<mpq_class> centroid;
    Vec<mpq_class> local_centroid;
};

struct Image {
    int representative;
    Vec<std::string> shift;
};

struct Placement {
    Mat<std::string> orientation;
    Vec<std::string> offset;
    Mat<std::string> lattice_action;
    std::vector<Image> tile_action;
};

struct Witness {
    Mat<std::string> basis;
    std::vector<Placement> placements;
};

struct Result {
    std::string status;
    std::string reason;
    Witness witness = {};
};

using Clock = std::chrono::steady_clock;
struct TimeLimit {};

inline void check_time(Clock::time_point deadline) {
    if (Clock::now() >= deadline) throw TimeLimit{};
}

std::vector<IntMatrix> signed_permutations();
Result real_search(const Polycube& tile, Clock::time_point deadline);
