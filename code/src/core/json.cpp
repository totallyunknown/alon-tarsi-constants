// Copyright (c) 2026 Nils Juenemann
// SPDX-License-Identifier: CC-BY-4.0
// Minimal exact JSON reader (see json.h).
#include "core/json.h"
#include <zlib.h>

namespace {
struct Parser {
    const char *p, *end;
    [[noreturn]] void fail(const std::string &what) {
        throw std::runtime_error("JSON: " + what + " at byte " + std::to_string(p - begin));
    }
    const char *begin;
    void ws() {
        while (p < end && (*p == ' ' || *p == '\n' || *p == '\r' || *p == '\t'))
            p++;
    }
    void expect(char c) {
        ws();
        if (p >= end || *p != c)
            fail(std::string("expected '") + c + "'");
        p++;
    }
    std::string string() {
        expect('"');
        std::string out;
        while (true) {
            if (p >= end)
                fail("unterminated string");
            char c = *p++;
            if (c == '"')
                break;
            if (c != '\\') {
                out += c;
                continue;
            }
            if (p >= end)
                fail("bad escape");
            char e = *p++;
            switch (e) {
            case 'n':
                out += '\n';
                break;
            case 't':
                out += '\t';
                break;
            case 'r':
                out += '\r';
                break;
            case 'b':
                out += '\b';
                break;
            case 'f':
                out += '\f';
                break;
            case 'u': {
                if (end - p < 4)
                    fail("bad unicode escape");
                unsigned code = (unsigned)std::stoul(std::string(p, 4), nullptr, 16);
                p += 4;
                if (code < 0x80)
                    out += (char)code;
                else if (code < 0x800) {
                    out += (char)(0xC0 | (code >> 6));
                    out += (char)(0x80 | (code & 0x3F));
                } else {
                    out += (char)(0xE0 | (code >> 12));
                    out += (char)(0x80 | ((code >> 6) & 0x3F));
                    out += (char)(0x80 | (code & 0x3F));
                }
                break;
            }
            default:
                out += e;
            }
        }
        return out;
    }
    Json value() {
        ws();
        if (p >= end)
            fail("unexpected end");
        Json v;
        char c = *p;
        if (c == '{') {
            p++;
            v.type = Json::Object;
            ws();
            if (p < end && *p == '}') {
                p++;
                return v;
            }
            std::set<std::string> seen;
            while (true) {
                std::string key = string();
                if (!seen.insert(key).second)
                    fail("duplicate key " + key);
                expect(':');
                v.obj.emplace_back(key, value());
                ws();
                if (p < end && *p == ',') {
                    p++;
                    continue;
                }
                expect('}');
                return v;
            }
        }
        if (c == '[') {
            p++;
            v.type = Json::Array;
            ws();
            if (p < end && *p == ']') {
                p++;
                return v;
            }
            bool allInts = true;
            while (true) {
                v.arr.push_back(value());
                allInts = allInts && v.arr.back().type == Json::Int;
                ws();
                if (p < end && *p == ',') {
                    p++;
                    continue;
                }
                expect(']');
                break;
            }
            if (allInts) {
                v.type = Json::IntArray;
                v.ints.reserve(v.arr.size());
                for (auto &x : v.arr)
                    v.ints.push_back(x.i);
                std::vector<Json>().swap(v.arr);
            }
            return v;
        }
        if (c == '"') {
            v.type = Json::String;
            v.s = string();
            return v;
        }
        if (end - p >= 4 && !strncmp(p, "true", 4)) {
            p += 4;
            v.type = Json::Bool;
            v.i = 1;
            return v;
        }
        if (end - p >= 5 && !strncmp(p, "false", 5)) {
            p += 5;
            v.type = Json::Bool;
            return v;
        }
        if (end - p >= 4 && !strncmp(p, "null", 4)) {
            p += 4;
            return v;
        }
        const char *q = p;
        if (q < end && *q == '-')
            q++;
        bool real = false;
        while (q < end && (isdigit((unsigned char)*q) || *q == '.' || *q == 'e' || *q == 'E' || *q == '+' ||
                           (*q == '-' && (q[-1] == 'e' || q[-1] == 'E')))) {
            if (!isdigit((unsigned char)*q))
                real = true;
            q++;
        }
        if (q == p || (q == p + 1 && *p == '-'))
            fail("bad value");
        v.s.assign(p, q);
        p = q;
        if (real) {
            v.type = Json::Real;
            v.r = std::stod(v.s);
        } else if (v.s.size() <= 18) {
            v.type = Json::Int;
            v.i = std::stoll(v.s);
            v.s.clear();
        } else
            v.type = Json::BigInt;
        return v;
    }
};
}  // namespace

bool Json::has(const std::string &key) const {
    return find(key) != nullptr;
}
const Json *Json::find(const std::string &key) const {
    if (type != Object)
        return nullptr;
    for (auto &kv : obj)
        if (kv.first == key)
            return &kv.second;
    return nullptr;
}
const Json &Json::operator[](const std::string &key) const {
    const Json *v = find(key);
    if (!v)
        throw std::runtime_error("JSON: missing key " + key);
    return *v;
}
int64_t Json::integer() const {
    if (type != Int)
        throw std::runtime_error("JSON: integer expected");
    return i;
}
mpz_class Json::bigint() const {
    if (type == Int)
        return mpz_class(std::to_string(i));
    if (type == BigInt)
        return mpz_class(s);
    throw std::runtime_error("JSON: integer expected");
}
const std::string &Json::str() const {
    if (type != String)
        throw std::runtime_error("JSON: string expected");
    return s;
}
size_t Json::size() const {
    if (type == IntArray)
        return ints.size();
    if (type == Array)
        return arr.size();
    throw std::runtime_error("JSON: array expected");
}
int64_t Json::intAt(size_t k) const {
    if (type == IntArray)
        return ints.at(k);
    return at(k).integer();
}
const Json &Json::at(size_t k) const {
    if (type != Array)
        throw std::runtime_error("JSON: array of values expected");
    return arr.at(k);
}

Json parseJson(const std::string &text) {
    Parser ps{text.data(), text.data() + text.size(), text.data()};
    Json v = ps.value();
    ps.ws();
    if (ps.p != ps.end)
        ps.fail("trailing data");
    return v;
}

std::string readFileText(const std::string &path) {
    bool gz = path.size() > 3 && path.compare(path.size() - 3, 3, ".gz") == 0;
    if (!gz) {
        std::ifstream f(path, std::ios::binary);
        if (!f)
            throw std::runtime_error("cannot read " + path);
        std::ostringstream s;
        s << f.rdbuf();
        return s.str();
    }
    gzFile g = gzopen(path.c_str(), "rb");
    if (!g)
        throw std::runtime_error("cannot read " + path);
    std::string out;
    std::vector<char> buf(1 << 20);
    int got;
    while ((got = gzread(g, buf.data(), (unsigned)buf.size())) > 0)
        out.append(buf.data(), (size_t)got);
    int err = 0;
    const char *msg = gzerror(g, &err);
    gzclose(g);
    if (got < 0 || err < 0)
        throw std::runtime_error("gzip error in " + path + ": " + msg);
    return out;
}

Json readJson(const std::string &path) {
    return parseJson(readFileText(path));
}

Json Json::number(int64_t v) {
    Json j;
    j.type = Int;
    j.i = v;
    return j;
}
Json Json::number(const mpz_class &v) {
    if (mpz_sizeinbase(v.get_mpz_t(), 10) <= 17)
        return number((int64_t)v.get_si());
    Json j;
    j.type = BigInt;
    j.s = v.get_str();
    return j;
}
Json Json::real(double v) {
    Json j;
    j.type = Real;
    j.r = v;
    char b[64];
    snprintf(b, sizeof b, "%.12g", v);
    j.s = b;
    if (j.s.find_first_of(".eEn") == std::string::npos)
        j.s += ".0";
    return j;
}
Json Json::text(const std::string &v) {
    Json j;
    j.type = String;
    j.s = v;
    return j;
}
Json Json::boolean(bool v) {
    Json j;
    j.type = Bool;
    j.i = v;
    return j;
}
Json Json::object() {
    Json j;
    j.type = Object;
    return j;
}
Json Json::array() {
    Json j;
    j.type = Array;
    return j;
}
Json Json::integers(const std::vector<int64_t> &v) {
    Json j;
    j.type = IntArray;
    j.ints = v;
    return j;
}
Json &Json::set(const std::string &key, Json v) {
    if (type != Object)
        throw std::runtime_error("JSON: set on a non-object");
    for (auto &kv : obj)
        if (kv.first == key) {
            kv.second = std::move(v);
            return *this;
        }
    obj.emplace_back(key, std::move(v));
    return *this;
}
Json &Json::push(Json v) {
    if (type == IntArray && v.type == Int) {
        ints.push_back(v.i);
        return *this;
    }
    if (type == IntArray) {  // mixed contents: expand to general values
        for (int64_t x : ints)
            arr.push_back(number(x));
        ints.clear();
        type = Array;
    }
    if (type != Array)
        throw std::runtime_error("JSON: push on a non-array");
    arr.push_back(std::move(v));
    return *this;
}

bool Json::operator==(const Json &o) const {
    auto isArr = [](const Json &x) { return x.type == Array || x.type == IntArray; };
    if (isArr(*this) && isArr(o)) {
        if (size() != o.size())
            return false;
        for (size_t k = 0; k < size(); k++) {
            Json a = type == IntArray ? number(ints[k]) : arr[k];
            Json b = o.type == IntArray ? number(o.ints[k]) : o.arr[k];
            if (a != b)
                return false;
        }
        return true;
    }
    if ((type == Int || type == BigInt) && (o.type == Int || o.type == BigInt))
        return bigint() == o.bigint();
    if (type != o.type)
        return false;
    switch (type) {
    case Null:
        return true;
    case Bool:
        return i == o.i;
    case Real:
        return r == o.r;
    case String:
        return s == o.s;
    case Object: {
        if (obj.size() != o.obj.size())
            return false;
        for (auto &kv : obj) {
            const Json *b = o.find(kv.first);
            if (!b || kv.second != *b)
                return false;
        }
        return true;
    }
    default:
        return false;
    }
}

namespace {
void quote(std::string &out, const std::string &s) {
    out += '"';
    for (unsigned char c : s) {
        if (c == '"' || c == '\\') {
            out += '\\';
            out += (char)c;
        } else if (c == '\n')
            out += "\\n";
        else if (c == '\t')
            out += "\\t";
        else if (c == '\r')
            out += "\\r";
        else if (c < 0x20) {
            char b[8];
            snprintf(b, sizeof b, "\\u%04x", c);
            out += b;
        } else
            out += (char)c;
    }
    out += '"';
}
void write(std::string &out, const Json &v, bool sortKeys, int indent, int depth) {
    auto newline = [&](int d) {
        if (indent < 0)
            return;
        out += '\n';
        out.append((size_t)(indent * d), ' ');
    };
    const char *colon = indent < 0 ? ":" : ": ";
    switch (v.type) {
    case Json::Null:
        out += "null";
        break;
    case Json::Bool:
        out += v.i ? "true" : "false";
        break;
    case Json::Int:
        out += std::to_string(v.i);
        break;
    case Json::BigInt:
    case Json::Real:
        out += v.s;
        break;
    case Json::String:
        quote(out, v.s);
        break;
    case Json::IntArray:  // always on one line (pivot lists)
        out += '[';
        for (size_t k = 0; k < v.ints.size(); k++) {
            if (k)
                out += ',';
            out += std::to_string(v.ints[k]);
        }
        out += ']';
        break;
    case Json::Array:
        out += '[';
        for (size_t k = 0; k < v.arr.size(); k++) {
            if (k)
                out += ',';
            newline(depth + 1);
            write(out, v.arr[k], sortKeys, indent, depth + 1);
        }
        if (!v.arr.empty())
            newline(depth);
        out += ']';
        break;
    case Json::Object: {
        std::vector<const std::pair<std::string, Json> *> items;
        for (auto &kv : v.obj)
            items.push_back(&kv);
        if (sortKeys)
            std::sort(items.begin(), items.end(), [](auto *a, auto *b) { return a->first < b->first; });
        out += '{';
        for (size_t k = 0; k < items.size(); k++) {
            if (k)
                out += ',';
            newline(depth + 1);
            quote(out, items[k]->first);
            out += colon;
            write(out, items[k]->second, sortKeys, indent, depth + 1);
        }
        if (!items.empty())
            newline(depth);
        out += '}';
        break;
    }
    }
}
}  // namespace

std::string jsonText(const Json &v, bool sortKeys, int indent) {
    std::string out;
    write(out, v, sortKeys, indent, 0);
    return out;
}

void saveJson(const std::string &path, const Json &v) {
    std::string tmp = path + ".tmp";
    {
        std::ofstream f(tmp, std::ios::binary);
        f << jsonText(v, false, 2) << "\n";
        if (!f)
            throw std::runtime_error("cannot write " + tmp);
    }
    if (rename(tmp.c_str(), path.c_str()) != 0)
        throw std::runtime_error("cannot rename " + tmp + " to " + path);
}
