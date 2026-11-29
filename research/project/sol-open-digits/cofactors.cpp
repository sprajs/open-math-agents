#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>

bool avoids_nine(uint64_t numerator, uint64_t denominator, int length) {
    for (int step = 0; step < length; ++step) {
        numerator *= 10;
        if (numerator >= 9 * denominator) {
            return false;
        }
        numerator %= denominator;
    }
    return true;
}

int main(int argc, char** argv) {
    const uint64_t bound = argc > 1 ? std::strtoull(argv[1], nullptr, 10) : 1000000;
    uint64_t decade = 100;
    uint64_t record = 0;
    int exponent = 1;
    for (uint64_t denominator = 11; denominator <= bound; denominator += 2) {
        if (denominator % 5 == 0) {
            continue;
        }
        if (denominator > decade) {
            decade *= 10;
            ++exponent;
        }

        uint64_t numerator = 1;
        while (numerator < denominator &&
               !avoids_nine(numerator, denominator, 9 * exponent)) {
            ++numerator;
        }
        if (numerator == denominator) {
            std::cout << "counterexample denominator " << denominator << '\n';
            return 1;
        }
        if (numerator > record) {
            record = numerator;
            std::cout << "denominator " << denominator << " first numerator "
                      << record << " required digits " << 9 * exponent << std::endl;
        }
    }
    std::cout << "verified through denominator " << bound << std::endl;
}
