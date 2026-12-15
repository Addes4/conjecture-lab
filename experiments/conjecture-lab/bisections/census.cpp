// Compile with -O3 -std=c++20. Input: one simple graph6 graph per line.
// A counterexample from this search must be rechecked against all colourings.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Word = std::uint64_t;
using Mask = unsigned;
using Bits = std::vector<Word>;

int order;
Mask subsetCount;
int quotaWords;
std::vector<Mask> regions;
std::vector<Bits> majority;
std::vector<std::vector<Bits>> localRules;
std::vector<Bits> levels;
Bits legal;
std::vector<Bits> reachable;

void setBit(Bits &values, int index) {
    values[index / 64] |= Word{1} << (index % 64);
}

void prepareRegions(bool includeSmallQuotas) {
    // The final test uses only odd regions at their minimum eligible quota.
    // The optional control includes every quota to reproduce known failures.
    std::vector<int> quotas;
    for (Mask region = 1; region < subsetCount; ++region) {
        int size = std::popcount(region);
        if (includeSmallQuotas) {
            for (int budget = 0; budget < size; budget++) {
                regions.push_back(region);
                quotas.push_back(budget);
            }
        } else if (size % 2 == 1) {
            regions.push_back(region);
            quotas.push_back(size / 2);
        }
    }
    quotaWords = (regions.size() + 63) / 64;
    majority.assign(subsetCount, Bits(quotaWords));
    for (Mask plus = 0; plus < subsetCount; ++plus) {
        for (int i = 0; i < int(regions.size()); ++i) {
            if (std::popcount(plus & regions[i]) > quotas[i]) {
                setBit(majority[plus], i);
            }
        }
    }
}

void prepareRules() {
    int words = (subsetCount + 63) / 64;
    levels.assign(order + 1, Bits(words));
    for (Mask plus = 0; plus < subsetCount; ++plus) {
        setBit(levels[std::popcount(plus)], plus);
    }
    legal.resize(words);
    reachable.assign(order + 1, Bits(quotaWords));
    localRules.resize(order);
    for (int vertex = 0; vertex < order; ++vertex) {
        localRules[vertex].resize(subsetCount);
        for (Mask neighbors = 0; neighbors < subsetCount; ++neighbors) {
            if ((neighbors >> vertex & 1) || std::popcount(neighbors) > 5) {
                continue;
            }
            auto &passes = localRules[vertex][neighbors];
            passes.resize(words);
            int cap = (std::popcount(neighbors) + 1) / 2;
            for (Mask plus = 0; plus < subsetCount; ++plus) {
                Mask own = plus;
                if (!(plus >> vertex & 1)) {
                    own = ~plus;
                }
                if (std::popcount(own & neighbors) <= cap) {
                    setBit(passes, plus);
                }
            }
        }
    }
}

bool loadGraph(const std::string &graph) {
    int length = 1 + (order * (order - 1) / 2 + 5) / 6;
    if (int(graph.size()) != length || graph[0] - 63 != order) {
        throw std::runtime_error("Unexpected graph6 order or line length");
    }
    std::array<Mask, 13> neighbors{};
    int index = 0;
    for (int i = 0; i < order; ++i) {
        for (int j = 0; j < i; ++j) {
            int digit = graph[1 + index / 6] - 63;
            if (digit < 0 || digit > 63) {
                throw std::runtime_error("Invalid graph6 digit");
            }
            if (digit >> (5 - index % 6) & 1) {
                neighbors[i] |= 1u << j;
                neighbors[j] |= 1u << i;
            }
            index++;
        }
    }
    std::fill(legal.begin(), legal.end(), ~Word{0});
    for (int vertex = 0; vertex < order; ++vertex) {
        const auto &passes = localRules[vertex][neighbors[vertex]];
        if (passes.empty()) {
            return false;
        }
        for (int i = 0; i < int(legal.size()); i++) {
            legal[i] &= passes[i];
        }
    }
    return true;
}

bool markLevel(int size, bool control) {
    auto &low = reachable[size];
    auto &high = reachable[order - size];
    std::fill(low.begin(), low.end(), 0);
    std::fill(high.begin(), high.end(), 0);
    bool present = false;
    for (int block = 0; block < int(legal.size()); ++block) {
        Word choices = legal[block] & levels[size][block];
        while (choices) {
            present = true;
            int plus = 64 * block + std::countr_zero(choices);
            choices &= choices - 1;
            const auto &over = majority[plus];
            // Reversing all signs preserves legality. On odd regions it also
            // interchanges strict majority and strict minority.
            if (control) {
                const auto &reverse = majority[subsetCount - 1 - plus];
                for (int i = 0; i < quotaWords; ++i) {
                    low[i] |= ~over[i];
                    high[i] |= ~reverse[i];
                }
            } else {
                for (int i = 0; i < quotaWords; ++i) {
                    low[i] |= ~over[i];
                    high[i] |= over[i];
                }
            }
        }
    }
    return present;
}

int findGap(bool control) {
    for (int size = 0; size <= order / 2; ++size) {
        bool present = markLevel(size, control);
        if (!present && size == order / 2) {
            // Region empty: reversal forces a gap if neither central size occurs.
            return 0;
        }
    }
    for (int block = 0; block < quotaWords; ++block) {
        Word seen = 0;
        Word skipped = 0;
        for (const auto &level : reachable) {
            Word failure = level[block] & skipped;
            if (failure) {
                int index = 64 * block + std::countr_zero(failure);
                if (index < int(regions.size())) {
                    return regions[index];
                }
            }
            skipped |= seen & ~level[block];
            seen |= level[block];
        }
    }
    return -1;
}

int main(int argc, char **argv) {
    if (argc < 2 || argc > 3 || (argc == 3 && std::string(argv[2]) != "--control")) {
        std::cerr << "usage: census ORDER [--control] < graphs.g6\n";
        return 1;
    }
    order = std::stoi(argv[1]);
    if (order < 1 || order > 13) {
        std::cerr << "Expected a graph order between 1 and 13\n";
        return 1;
    }
    bool control = argc == 3;
    subsetCount = 1u << order;
    prepareRegions(control);
    prepareRules();
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    std::string graph;
    long long total = 0;
    long long screened = 0;
    long long failures = 0;
    while (std::getline(std::cin, graph)) {
        ++total;
        if (!loadGraph(graph)) {
            continue;
        }
        ++screened;
        int region = findGap(control);
        if (region >= 0) {
            ++failures;
            if (failures <= 20) {
                std::cout << graph << " region=" << region << '\n';
            }
        }
    }
    if (std::cin.bad() || !total) {
        std::cerr << "Empty or incomplete input\n";
        return 1;
    }
    std::cout << "total=" << total << " screened=" << screened << " failures=" << failures << '\n';
}
