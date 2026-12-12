#include <array>
#include <cstdint>
#include <iostream>
#include <limits>

struct Result {
    uint64_t count = 0;
    unsigned longest = 0;
    uint64_t first_seed = 0;
};

int main() {
    constexpr uint64_t limit = 10000000;
    std::array<Result, 7> classes{};
    for (uint64_t n = 1; n <= limit; ++n) {
        uint64_t x = n + 1;
        unsigned steps = 0;
        while (x % 3 != 1) {
            if (steps == 1000 || x > (std::numeric_limits<uint64_t>::max() - 7) / 4) {
                std::cerr << "Audit bound reached at seed " << n << '\n';
                return 1;
            }
            const uint64_t correction = x % 3 == 2 ? 7 : 0;
            x = (4 * x + correction) / 3;
            ++steps;
        }
        auto &result = classes[(n + 1) % 7];
        if (result.count == 0 || steps > result.longest) {
            result.longest = steps;
            result.first_seed = n;
        }
        ++result.count;
    }
    std::cout << "class count longest first_seed\n";
    for (unsigned c = 0; c < classes.size(); ++c) {
        const auto &result = classes[c];
        std::cout << c << ' ' << result.count << ' ' << result.longest << ' '
                  << result.first_seed << '\n';
    }
}
