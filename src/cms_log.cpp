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


#include "cms_log.h"

#include <cstdlib>
#ifdef _WIN32
#include <fstream>
#include <iterator>
#else
#include <fcntl.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>
#endif

using namespace ArjunInt;
using std::vector;

MappedFile::MappedFile(const std::string& fname) {
#ifdef _WIN32
    std::ifstream f(fname, std::ios::binary);
    content.assign(std::istreambuf_iterator<char>(f), {});
    data = content.data();
    size = content.size();
#else
    const int fd = open(fname.c_str(), O_RDONLY);
    if (fd < 0) return;
    struct stat st{};
    if (fstat(fd, &st) == 0 && st.st_size > 0) {
        void* m = mmap(nullptr, st.st_size, PROT_READ, MAP_PRIVATE, fd, 0);
        if (m != MAP_FAILED) {
            data = static_cast<const unsigned char*>(m);
            size = st.st_size;
        }
    }
    close(fd);
#endif
}

MappedFile::~MappedFile() {
#ifndef _WIN32
    if (data) munmap(const_cast<unsigned char*>(data), size);
#endif
}

uint64_t MappedFile::number(size_t& at) const {
    uint64_t n = 0;
    for (int shift = 0; at < size; shift += 7) {
        const unsigned char c = data[at++];
        n |= (uint64_t)(c & 0x7f) << (shift & 63);
        if (!(c & 0x80)) break;
    }
    return n;
}

CmsLog::CmsLog(const CertifyLogs::Log& log) : orig(log.orig), file(log.fname) {
    if (file.data) index();
}

void CmsLog::index() {
    const auto* data = file.data;
    const size_t size = file.size;
    for (size_t at = 0; at < size;) {
        const size_t start = at;
        char kind = data[at++];
        const bool is_xor = kind == 'x';
        if (is_xor) {
            if (at == size) return;
            kind = data[at++];
        }
        if (!is_xor && (kind == 'd' || kind == 'w' || kind == 'r' || kind == 'e')) {
            deletion_at.push_back(start);
            skip_list(at);
            skip_list(at);
            continue;
        }
        if (is_xor && kind == 'd') { skip_list(at); continue; }
        const bool is_clause = is_xor ? kind == 'c' : kind == 'a' || kind == 'o' || kind == 'l';
        if (!is_clause && !(is_xor && (kind == 'a' || kind == 'i' || kind == 'o'))) return;
        const uint64_t id = number(at) / 2;
        if (is_clause) {
            if (id > INT32_MAX) return;
            if (id >= clause_at.size()) clause_at.resize(id + 1, 0);
            clause_at[id] = 4 * at + (kind == 'l' ? lemma : kind == 'o' ? input : derived);
        }
        skip_list(at);
        if (kind == 'o') continue;
        skip_list(at);
        if (is_xor && kind == 'a') skip_list(at);
    }
    good = true;
}

void CmsLog::get_deletion(const size_t i, Deletion& del) const {
    size_t at = deletion_at[i];
    del.kind = file.data[at++];
    del.id = number(at) / 2;
    skip_list(at);
    del.implied_by.clear();
    while (const uint64_t n = number(at)) del.implied_by.push_back(n / 2);
}

void CmsLog::get_clause(const uint32_t id, vector<int>& cl) const {
    cl.clear();
    size_t at = clause_at.at(id) / 4;
    while (const uint64_t n = number(at)) {
        const int l = orig.at(n / 2 - 1);
        cl.push_back(n % 2 ? -l : l);
    }
}

void CmsLog::get_reason(const uint32_t id, vector<uint32_t>& implied_by) const {
    implied_by.clear();
    if (kind(id) == input) return;
    size_t at = clause_at.at(id) / 4;
    skip_list(at);
    while (const uint64_t n = number(at)) implied_by.push_back(n / 2);
}
