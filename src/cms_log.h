/*
 Arjun

 Copyright (c) 2020, Mate Soos and Kuldeep S. Meel. All rights reserved.

 Permission is hereby granted, free of charge, to any person obtaining a copy
 of this software and associated documentation files (the "Software"), to deal
 in the Software without restriction, including without limitation the rights
 to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
 copies of the Software, and to permit persons to whom the Software is
 furnished to do so, subject to the following conditions:

 The above copyright notice and this permission notice shall be included in
 all copies or substantial portions of the Software.

 THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
 IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
 FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
 AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
 LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
 OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN
 THE SOFTWARE.
 */


#pragma once

#include <cstdint>
#include <cstdio>
#include <string>
#include <utility>
#include <vector>

namespace ArjunInt {

// A file that can be too large for the memory, to read
class MappedFile {
public:
    explicit MappedFile(const std::string& fname);
    ~MappedFile();
    MappedFile(const MappedFile&) = delete;
    MappedFile& operator=(const MappedFile&) = delete;

    [[nodiscard]] uint64_t number(size_t& at) const; // 7 bits in each byte, the lowest first

    const unsigned char* data = nullptr; // none if it is empty or cannot be read
    size_t size = 0;
#ifdef _WIN32
private:
    std::vector<unsigned char> content;
#endif
};

// The logs that CMS writes, one for each run of Puura or minimization. They are read by write_certificate(), which deletes them
struct CertifyLogs {
    struct Log {
        std::string fname;
        std::vector<int> orig; // literal in the input of each variable
    };
    std::string prefix;
    std::vector<Log> logs = {};
    std::vector<Log> minimize = {}; // until it doubles the CNF
};

// A log of CMS with the reasons of deletions (set_xlrup_del_reasons(), binary). It can be huge: it is mapped, with a few
// bytes in memory for each clause. Literals are those of the input
class CmsLog {
public:
    explicit CmsLog(const CertifyLogs::Log& log);

    struct Deletion { char kind; uint32_t id; std::vector<uint32_t> implied_by; };
    [[nodiscard]] bool ok() const { return good; }
    [[nodiscard]] uint32_t num_ids() const { return clause_at.size(); }
    [[nodiscard]] size_t num_deletions() const { return deletion_at.size(); }
    void get_deletion(size_t i, Deletion& del) const;
    void get_clause(uint32_t id, std::vector<int>& cl) const;
    enum Kind : uint8_t { derived, lemma, input };
    [[nodiscard]] bool has(const uint32_t id) const { return id < clause_at.size() && clause_at[id]; }
    [[nodiscard]] Kind kind(const uint32_t id) const { return Kind(clause_at.at(id) & 3); }
    // Something that Oracle or CadiBack learnt. It is only there because others need it
    [[nodiscard]] bool is_lemma(const uint32_t id) const { return kind(id) == lemma; }
    void get_reason(uint32_t id, std::vector<uint32_t>& implied_by) const; // none for an input

private:
    [[nodiscard]] uint64_t number(size_t& at) const { return file.number(at); }
    void skip_list(size_t& at) const { while (number(at)) {} }
    void index();

    const std::vector<int>& orig;
    MappedFile file;
    bool good = false;
    std::vector<uint64_t> clause_at; // 4 times the place of the literals, plus the kind
    std::vector<uint64_t> deletion_at;
};

}
