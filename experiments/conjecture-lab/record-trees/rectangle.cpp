#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>
using std::cerr;
using std::cout;
using std::endl;
using std::string;
using std::unordered_map;
using std::vector;
using Value = uint64_t;

const Value modulus = 2305843009213693951ULL;
const Value s = 74770773731997407ULL;
const Value t = 5647216017383491ULL;
const Value y = modulus + 1 - t;
const Value w = s + t - 1;

Value multiply(Value left, Value right) {
    __uint128_t product = __uint128_t(left) * right;
    Value result = Value(product & modulus) + Value(product >> 61);
    if (result >= modulus) {
        result -= modulus;
    }
    return result;
}

Value add(Value left, Value right) {
    Value result = left + right;
    if (result >= modulus) {
        result -= modulus;
    }
    return result;
}

Value subtract(Value left, Value right) {
    return add(left, modulus-right);
}

struct Forest {
    int order;
    Value product, marked;
    string shape;
};

Forest graft(const Forest& input) {
    Value product = add(t, multiply(s,input.product));
    return {input.order+1,product,add(subtract(product,1),multiply(y,input.marked)),"("+input.shape+")"};
}

Forest combine(const Forest& first, const Forest& second) {
    return {first.order+second.order,multiply(first.product,second.product),
        add(first.marked,second.marked),first.shape+second.shape};
}

void finish(vector<Forest>& forests, const vector<Forest>& trees,
        const Forest& current, int least, int left) {
    if (!left) {
        forests.push_back(current);
        return;
    }
    for (int i = least; i < int(trees.size()); i++) {
        if (trees[i].order > left) {
            break;
        }
        finish(forests,trees,combine(current,trees[i]),i,left-trees[i].order);
    }
}

vector<Forest> enumerate(int maximum) {
    Forest empty = {0,1,0,""};
    vector<Forest> forests{empty};
    vector<Forest> trees;
    int from = 0;
    for (int order = 1; order <= maximum; order++) {
        for (int i = from; i < int(forests.size()); i++) {
            trees.push_back(graft(forests[i]));
        }
        from = int(forests.size());
        finish(forests,trees,empty,0,order);
    }
    return forests;
}

struct Monomial {
    Value value;
    int a,b,c;
};

struct Transfer {
    int more,less;
    int factor;
};

int main(int argc, char** argv) {
    int maximum = atoi(argv[1]);
    vector<Forest> forests = enumerate(maximum);
    unordered_map<Value,int> dictionary;
    for (int i = 0; i < int(forests.size()); i++) {
        dictionary[forests[i].product] = i;
    }
    assert(dictionary.size() == forests.size());
    vector<Monomial> terms;
    unordered_map<Value,int> reverse;
    Value sPower = 1;
    for (int i = 0; i <= maximum; i++) {
        Value tPower = sPower;
        for (int j = 0; i+j < maximum; j++) {
            Value wPower = tPower;
            for (int k = 1; i+j+k <= maximum; k++) {
                wPower = multiply(wPower,w);
                reverse[wPower] = int(terms.size());
                terms.push_back({wPower,i,j,k});
            }
            tPower = multiply(tPower,t);
        }
        sPower = multiply(sPower,s);
    }
    unordered_map<Value,vector<Transfer>> groups;
    int counts = 0;
    for (int i = 0; i < int(forests.size()); i++) {
        for (int j = 0; j < int(terms.size()); j++) {
            auto match = dictionary.find(add(forests[i].product,terms[j].value));
            if (match == dictionary.end()) {
                continue;
            }
            int other = match->second;
            Value change = subtract(forests[other].marked,forests[i].marked);
            auto& list = groups[change];
            for (auto& old : list) {
                Value cross = subtract(multiply(terms[j].value,forests[old.less].product),
                    multiply(terms[old.factor].value,forests[i].product));
                if (cross != 0 && (reverse.count(cross) || reverse.count(modulus-cross))) {
                    cout << "rectangle " << forests[other].shape << " " << forests[i].shape << " "
                         << forests[old.more].shape << " " << forests[old.less].shape << endl;
                }
            }
            list.push_back({other,i,j});
            counts++;
        }
    }
    cerr << "monomial pairs " << counts << " across " << groups.size() << " groups\n";
    return 0;
}
