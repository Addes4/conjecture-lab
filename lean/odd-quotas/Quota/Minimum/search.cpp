// Untrusted hint search for generate.py. Nothing here enters the trusted base.
// The Lean checker rebuilds the row domains and checks both coverage and moves.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

using namespace std;

// There are at most 1 + 11 + 55 + 165 possible internal rows: at most
// three same-side neighbours in a legal split. In a central split the
// unrestricted side has at most five vertices.
using Row = bitset<256>;
using Domains = array<Row, 12>;
using Regions = bitset<4096>;

int majorSize, minorSize, order, allMajor, allMinor;
bool central;
int graph[12];
Row uses[12][12];
Row initial[12][6];
Row accepted[12][6][6][4096];
Regions questions;

struct Move {
    int target;
    Regions serves;
    Domains good;
};

struct Instruction {
    int target;
    int next;
    vector<pair<int, int>> branches;
};

vector<Move> moves;
vector<int> candidates;
vector<Instruction> program;

int countBits(int value) {
    return __builtin_popcount(value);
}

void prepareRows() {
    for (int i = 0; i < order; ++i) {
        int side = allMajor;
        int offset = 0;
        if (i >= majorSize) {
            side = allMinor;
            offset = majorSize;
        }
        int index = 0;
        for (int row = side; ; row = (row - 1) & side) {
            int count = countBits(row);
            if (!(row & (1 << i)) && (count <= 3 || (central && i >= majorSize))) {
                for (int j = 0; j < order; ++j) {
                    if (row & (1 << j)) {
                        uses[i][j].set(index);
                    }
                }
                for (int cross = 0; cross <= 5; ++cross) {
                    int need = (count + cross) / 2;
                    if (count + cross > 5 || (!central && cross < need)
                        || (central && i < majorSize && cross < count + 2)) {
                        continue;
                    }
                    initial[i][cross].set(index);
                    for (int fixed = 0; fixed <= cross; ++fixed) {
                        for (int selected = side; ; selected = (selected - 1) & side) {
                            int opposite = selected;
                            if (selected & (1 << i)) {
                                opposite = ~selected;
                            }
                            if (fixed + countBits(row & opposite) >= need) {
                                accepted[i][cross][fixed][selected >> offset].set(index);
                            }
                            if (!selected) {
                                break;
                            }
                        }
                    }
                }
                ++index;
            }
            if (!row) {
                break;
            }
        }
    }
}

void prepareMoves() {
    int limit = 1 << order;
    if (central) {
        questions.set(0);
    } else {
        for (int region = 0; region < limit; ++region) {
            if (countBits(region) % 2) {
                questions.set(region);
            }
        }
    }
    for (int flips = 1; flips < limit; ++flips) {
        int target = allMinor ^ flips;
        if (countBits(target) != minorSize + 1) {
            continue;
        }
        if (central && 2 * countBits(flips & allMinor) > minorSize) {
            continue;
        }
        Move move = {};
        move.target = target;
        if (central) {
            move.serves.set(0);
        } else {
            for (int region = 0; region < limit; ++region) {
                int half = countBits(region) / 2;
                if ((countBits(region & target) <= half) == (countBits(region & allMinor) <= half)) {
                    move.serves.set(region);
                }
            }
        }
        moves.push_back(move);
    }
}

// One round of reciprocal edge constraints, starting from the specified row.
bool propagate(Domains& state, int origin) {
    for (int j = 0; j < order; ++j) {
        if ((state[origin] & uses[origin][j]).none()) {
            state[j] &= ~uses[j][origin];
        } else if ((state[origin] & ~uses[origin][j]).none()) {
            state[j] &= uses[j][origin];
        }
        if (state[j].none()) {
            return false;
        }
    }
    return true;
}

struct Option {
    int index;
    int cost;
    int uncertain;
};

// Try moves with the fewest uncertain rows first. For a tie, prefer the
// move that proves the most still-open regions at once.
vector<Option> possibleMoves(const Domains& state) {
    vector<Option> choices;
    for (int index : candidates) {
        const auto& move = moves[index];
        int uncertain = 0;
        int cost = 0;
        for (int i = 0; i < order; ++i) {
            Row yes = state[i] & move.good[i];
            if (yes.none()) {
                cost = -1;
                break;
            }
            if (yes != state[i]) {
                uncertain |= 1 << i;
                cost += 256 + (state[i] ^ yes).count() * 64 / state[i].count();
            }
        }
        if (cost >= 0) {
            choices.push_back({index, cost, uncertain});
        }
    }
    return choices;
}

int solve(const Domains& state, Regions left) {
    int start = program.size() + 1;
    auto choices = possibleMoves(state);
    while (left.any()) {
        Option best = {-1, 1000000, 0};
        size_t coverage = 0;
        for (auto choice : choices) {
            if (choice.cost > best.cost) {
                continue;
            }
            auto size = (left & moves[choice.index].serves).count();
            if (size && (choice.cost < best.cost || size > coverage)) {
                best = choice;
                coverage = size;
            }
        }
        if (best.index < 0) {
            throw runtime_error("uncovered region");
        }
        const auto& move = moves[best.index];
        int pc = program.size();
        program.push_back({move.target, 0, {}});
        Regions portion = left & move.serves;
        left ^= portion;
        for (int i = 0; i < order; ++i) {
            if (!(best.uncertain & (1 << i))) {
                continue;
            }
            Domains child = state;
            child[i] &= ~move.good[i];
            if (propagate(child, i)) {
                int sub = solve(child, portion);
                program[pc].branches.emplace_back(i, sub);
            }
        }
        if (left.any()) {
            program[pc].next = program.size() + 1;
        }
    }
    return start;
}

void board() {
    Domains root;
    for (int i = 0; i < order; ++i) {
        root[i] = initial[i][countBits(graph[i])];
    }
    for (int i = 0; i < order; ++i) {
        if (!propagate(root, i)) {
            throw runtime_error("empty initial domain");
        }
    }
    candidates.clear();
    for (int index = 0; index < int(moves.size()); ++index) {
        auto& move = moves[index];
        bool possible = true;
        for (int i = 0; i < order; ++i) {
            int local = move.target & allMajor;
            if (i >= majorSize) {
                local = move.target >> majorSize;
            }
            int opposite = move.target;
            if (move.target & (1 << i)) {
                opposite = ~move.target;
            }
            int fixed = countBits(graph[i] & opposite);
            move.good[i] = accepted[i][countBits(graph[i])][fixed][local];
            if ((move.good[i] & root[i]).none()) {
                possible = false;
                break;
            }
        }
        if (possible) {
            candidates.push_back(index);
        }
    }
    program.clear();
    solve(root, questions);
    if (program.size() > 4095) {
        throw runtime_error("program address overflow");
    }
    cout << "leaf " << program.size() << '\n';
    for (const auto& step : program) {
        if (step.branches.size() > 3) {
            throw runtime_error("too many children");
        }
        cout << step.target << ' ' << step.next;
        for (auto [vertex, child] : step.branches) {
            cout << ' ' << vertex << ' ' << child;
        }
        cout << '\n';
    }
}

// Look for a better prefix by permuting equal-degree rows and then sorting
// columns. Output the actual permutations; the verifier does not sort.
uint64_t improvement(int depth) {
    int rows[5];
    iota(rows, rows + depth, 0);
    while (next_permutation(rows, rows + depth)) {
        bool tied = true;
        for (int j = 0; j < depth; ++j) {
            if (countBits(graph[majorSize + j]) != countBits(graph[majorSize + rows[j]])) {
                tied = false;
                break;
            }
        }
        if (!tied) {
            continue;
        }
        int pattern[12] = {};
        int cols[12];
        iota(cols, cols + majorSize, 0);
        for (int i = 0; i < majorSize; ++i) {
            for (int j = 0; j < depth; ++j) {
                int row = graph[majorSize + rows[j]];
                pattern[i] = 2 * pattern[i] + ((row >> i) & 1);
            }
        }
        stable_sort(cols, cols + majorSize, [&](int i, int j) {
            return pattern[i] < pattern[j];
        });
        for (int j = 0; j < depth; ++j) {
            int changed = 0;
            for (int i = 0; i < majorSize; ++i) {
                if (graph[majorSize + rows[j]] & (1 << cols[i])) {
                    changed |= 1 << i;
                }
            }
            if (changed < graph[majorSize + j]) {
                break;
            }
            if (changed > graph[majorSize + j]) {
                if (majorSize > 11) {
                    throw runtime_error("permutation overflow");
                }
                uint64_t witness = j;
                for (int k = 0; k < depth; ++k) {
                    witness |= uint64_t(rows[k]) << (4 + 3*k);
                }
                for (int k = 0; k < majorSize; ++k) {
                    witness |= uint64_t(cols[k]) << (20 + 4*k);
                }
                return witness;
            }
        }
    }
    return 0;
}

void byRows(int depth, int bound) {
    if (depth == minorSize) {
        board();
        return;
    }
    int index = majorSize + depth;
    int required = 0;
    int pairs = 0;
    for (int i = 0; i < majorSize; ++i) {
        if (central && countBits(graph[i]) + minorSize - depth <= 2) {
            required |= 1 << i;
        }
        if (i > 0 && graph[i-1] == graph[i]) {
            pairs |= 1 << i;
        }
    }
    cout << "start\n";
    for (int mask = required; mask <= allMajor; ++mask) {
        if (countBits(mask) > bound || (required & ~mask) || ((mask << 1) & pairs & ~mask)) {
            continue;
        }
        graph[index] = mask;
        uint64_t skip = improvement(depth + 1);
        cout << mask << ' ' << skip << '\n';
        if (!skip) {
            for (int i = 0; i < majorSize; ++i) {
                if (mask & (1 << i)) {
                    graph[i] |= 1 << index;
                }
            }
            byRows(depth + 1, countBits(mask));
            for (int i = 0; i < majorSize; ++i) {
                graph[i] &= ~(1 << index);
            }
        }
    }
    cout << "end\n";
}

int main(int argc, char** argv) {
    if (argc != 3) {
        return 1;
    }
    majorSize = stoi(argv[1]);
    minorSize = stoi(argv[2]);
    order = majorSize + minorSize;
    if (minorSize < 0 || minorSize > 5 || majorSize < minorSize + 2 || order > 12) {
        return 1;
    }
    allMajor = (1 << majorSize) - 1;
    allMinor = ((1 << order) - 1) ^ allMajor;
    central = majorSize == minorSize + 2;
    prepareRows();
    prepareMoves();
    byRows(0, 5);
}
