#define main otherMain
#include "rectangle.cpp"
#undef main
#include <utility>

const Value point = 16493981117451ULL;

Value power(Value base, Value exponent) {
    Value result = 1;
    while (exponent > 0) {
        if (exponent % 2 == 1) {
            result = multiply(result,base);
        }
        base = multiply(base,base);
        exponent /= 2;
    }
    return result;
}

vector<Value> quadrature(int degree) {
    vector<Value> values;
    for (int i = 1; i <= degree+1; i++) {
        vector<Value> coefficients{1};
        Value denominator = 1;
        for (int j = 1; j <= degree+1; j++) {
            if (j == i) {
                continue;
            }
            vector<Value> next(coefficients.size()+1);
            for (int k = 0; k < int(coefficients.size()); k++) {
                next[k+1] = coefficients[k];
                next[k] = subtract(next[k],multiply(coefficients[k],j));
            }
            coefficients.swap(next);
            denominator = multiply(denominator,subtract(i,j));
        }
        Value integral = 0;
        for (int k = 0; k <= degree; k++) {
            integral = add(integral,multiply(coefficients[k],power(k+1,modulus-2)));
        }
        values.push_back(multiply(integral,power(denominator,modulus-2)));
    }
    for (int k = 0; k <= degree; k++) {
        Value sum = 0;
        for (int j = 1; j <= degree+1; j++) {
            sum = add(sum,multiply(values[j-1],power(j,k)));
        }
        assert(sum == power(k+1,modulus-2));
    }
    return values;
}

struct Node {
    int inner, tail;
};

struct Catalog {
    vector<Node> nodes;
    vector<int> start;

    string shape(int index) const {
        if (!index) {
            return "";
        }
        return "("+shape(nodes[index].inner)+")"+shape(nodes[index].tail);
    }

    explicit Catalog(int maximum) {
        nodes.push_back({-1,-1});
        start = {0,1};
        for (int order = 1; order <= maximum; order++) {
            for (int size = 0; size < order; size++) {
                int remainder = order - size - 1;
                for (int i = start[size]; i < start[size+1]; i++) {
                    for (int j = start[remainder]; j < start[remainder+1] && nodes[j].inner <= i; j++) {
                        nodes.push_back({i,j});
                    }
                }
            }
            start.push_back(int(nodes.size()));
        }
        nodes.shrink_to_fit();
    }
};

struct Pair {
    Value product,marked;
};

Pair action(const string& word, Value localY, Value weight) {
    Value localT = subtract(1,localY);
    Value localS = multiply(localY,point);
    Value leaf = add(localS,localT);
    Value product = 1;
    Value fromProduct = 0;
    Value fromMarked = 1;
    for (char letter : word) {
        if (letter == 'V') {
            product = multiply(product,leaf);
        } else if (letter == 'U') {
            product = multiply(product,localS);
            fromProduct = add(product,multiply(fromProduct,localY));
            fromMarked = multiply(fromMarked,localY);
        } else {
            Value other = 1;
            if (letter == 'E') {
                other = leaf;
            } else if (letter == 'D') {
                other = add(localT,multiply(localS,leaf));
            } else if (letter == 'F') {
                other = multiply(leaf,leaf);
            } else {
                assert(letter == 'M');
            }
            fromProduct = subtract(multiply(localT,fromProduct),multiply(localS,multiply(product,other)));
            fromMarked = multiply(fromMarked,localT);
            product = multiply(localT,product);
        }
    }
    Value scale = multiply(weight,power(localY,modulus-2));
    return {multiply(scale,fromProduct),multiply(scale,fromMarked)};
}

int extraDegree(const string& word) {
    int result = 0;
    for (char letter : word) {
        result++;
        if (letter == 'E') {
            result++;
        } else if (letter == 'D' || letter == 'F') {
            result += 2;
        }
    }
    return result-1;
}

void checkNearPair(const Catalog& catalog, const string& word, const vector<Value>& signature) {
    Value denominator = 2;
    for (int i = 0; i < int(word.size()); i += 2) {
        if (word.substr(i,2) != "MU") {
            return;
        }
        int step = i/2 + 1;
        denominator = multiply(denominator,multiply(2*step,2*step+1));
        denominator = multiply(denominator,power(step*step,modulus-2));
    }
    int path = -1;
    int separate = -1;
    for (int i = catalog.start[2]; i < catalog.start[3]; i++) {
        if (catalog.shape(i) == "(())") {
            path = i;
        } else if (catalog.shape(i) == "()()") {
            separate = i;
        }
    }
    assert(path >= 0 && separate >= 0);
    Value difference = subtract(signature[path],signature[separate]);
    assert(multiply(difference,denominator) == multiply(point-1,point-1));
}

int main(int argc, char** argv) {
    int maximum = atoi(argv[1]);
    assert(maximum >= 2);
    vector<string> words;
    int degree = maximum;
    for (int i = 2; i < argc; i++) {
        words.push_back(argv[i]);
        assert(words.back().back() == 'U');
        degree = std::max(degree,maximum+extraDegree(words.back()));
    }
    Catalog data(maximum);
    int count = int(data.nodes.size());
    cerr << "forests through " << maximum << ": " << count << ", degree " << degree << "\n";
    auto weights = quadrature(degree);
    vector<vector<Value>> signatures(words.size(),vector<Value>(count));
    vector<Pair> values(count);
    values[0] = {1,0};
    for (int j = 1; j <= degree+1; j++) {
        Value localT = subtract(1,j);
        Value localS = multiply(j,point);
        for (int index = 1; index < count; index++) {
            auto [inner,tail] = data.nodes[index];
            Value product = add(localT,multiply(localS,values[inner].product));
            Value marked = add(subtract(product,1),multiply(j,values[inner].marked));
            values[index] = {multiply(product,values[tail].product),add(marked,values[tail].marked)};
        }
        for (int trial = 0; trial < int(words.size()); trial++) {
            auto [alpha,beta] = action(words[trial],j,weights[j-1]);
            auto& signature = signatures[trial];
            for (int i = 0; i < count; i++) {
                signature[i] = add(signature[i],add(multiply(alpha,values[i].product),
                                                    multiply(beta,values[i].marked)));
            }
        }
    }
    values.clear();
    values.shrink_to_fit();
    vector<std::pair<Value,int>> index(count);
    for (int trial = 0; trial < int(words.size()); trial++) {
        checkNearPair(data,words[trial],signatures[trial]);
        for (int i = 0; i < count; i++) {
            index[i] = {signatures[trial][i],i};
        }
        sort(index.begin(),index.end());
        int found = 0;
        for (int i = 1; i < count; i++) {
            if (index[i-1].first == index[i].first) {
                found++;
                if (found <= 10) {
                    cout << words[trial] << " match " << data.shape(index[i-1].second)
                         << " " << data.shape(index[i].second) << "\n";
                }
            }
        }
        cerr << words[trial] << " candidates: " << found << "\n";
    }
    return 0;
}
