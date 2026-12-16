// Search for the maximum number of chords avoiding odd cycles 2k+1,...,n-2.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using U = std::uint64_t;
struct Edge { int i, j; };
constexpr U bit(int i) { return U{1} << i; }

struct Search {
    int k, n;
    std::array<U, 64> graph{};
    std::vector<Edge> chords, active, best;
    std::uint64_t nodes = 0;

    Search(int k, int n): k(k), n(n) {
        assert(k >= 2 && 2*k+3 <= n && n % 2 && n <= 64);
        for (int i = 0; i < n; ++i)
            graph[i] = bit((i+1)%n) | bit((i+n-1)%n);
        for (int r = 2; r < 2*k; r += 2)
            for (int i = 0; i < n; ++i)
                chords.push_back({i, (i+r)%n});
    }

    // Try paths from v to target, forbidding visits to any vertex in seen.
    bool hit(int v, int target, int len, U seen) const {
        if (v == target) return len >= 2*k && len % 2 == 0;
        if (len == n-3) return false;
        seen |= bit(v);
        for (U nb = graph[v] & ~seen; nb; nb &= nb-1)
            if (hit(std::countr_zero(nb), target, len+1, seen))
                return true;
        return false;
    }

    void visit(const std::vector<Edge>& candidates) {
        ++nodes;
        if (active.size() > best.size()) best = active;
        for (size_t pos = 0; pos < candidates.size(); ++pos) {
            if (active.size() + candidates.size() - pos <= best.size()) break;
            auto [a,b] = candidates[pos];
            if (active.empty() && a != 0) continue;
            active.push_back({a,b});
            graph[a] |= bit(b);
            graph[b] |= bit(a);
            std::vector<Edge> next;
            for (size_t q = pos+1; q < candidates.size(); ++q) {
                if (active.size() + next.size() + candidates.size() - q <= best.size()) break;
                auto [i,j] = candidates[q];
                if (!hit(i,j,0,0)) next.push_back({i,j});
            }
            visit(next);
            graph[a] ^= bit(b);
            graph[b] ^= bit(a);
            active.pop_back();
        }
    }
};


// A threshold test when exact maximization is expensive.
// If > bound chords are possible, at least 'quota' have the same
// even length r >= 4, since at most two chords have even length 2.
struct Threshold : Search {
    int bound, quota;
    std::uint64_t anchors = 0, prefixes = 0;

    Threshold(int k, int n, int h): Search(k,n), bound(h), quota((h-2)/(k-2)+1) {
        assert(k >= 3 && bound >= 2 && quota >= 1);
        assert(2 + (quota-1)*(k-2) <= bound);
    }

    // F[t][a][j] has bit i if two candidates a and j*n+i together
    // with the single anchor chord starting at t create a forbidden
    // cycle. Compute at t=0 and translate both chord starts by t.
    std::vector<std::vector<std::vector<U>>> F;
    int idx(int a,int b) const {
        return ((b+n-a)%n/2-1)*n+a;
    }
    void prep(int len) {
        assert(k <= 16);
        int count = chords.size();
        F.assign(n,std::vector<std::vector<U>>(count,std::vector<U>(k)));
        graph[0] |= bit(len);graph[len]|=bit(0);
        for (int a=0;a<count;++a) {
            auto [i,j]=chords[a];
            if (graph[i] & bit(j)) continue;
            graph[i] |= bit(j);graph[j] |= bit(i);
            for (int b=0;b<a;++b) {
                auto [x,y]=chords[b];
                if (!(graph[x]&bit(y)) && hit(x,y,0,0)) {
                    for(int t=0;t<n;++t) {
                        int u=a/n*n+(i+t)%n,v=b/n*n+(x+t)%n;
                        F[t][u][v/n]|=bit(v%n);
                        F[t][v][u/n]|=bit(u%n);
                    }
                }
            }
            graph[i] ^= bit(j);graph[j] ^= bit(i);
        }
        graph[0] ^= bit(len);graph[len]^=bit(0);
    }
    U endpoints(int v, int len, U seen) const {
        if (len == n-3) return bit(v);
        U out = (len >= 2*k && len%2 == 0) ? bit(v):0;
        seen |= bit(v);
        for (U nb = graph[v] & ~seen; nb; nb &= nb-1)
            out |= endpoints(std::countr_zero(nb),len+1,seen);
        return out;
    }
    bool quick(const std::vector<Edge>& candidates) {
        std::vector<std::vector<int>> colors;
        for(auto [a,b]:candidates) {
            U bad[16]={};
            int e=idx(a,b);
            for(auto c:active)for(int r=0;r<k-1;++r) bad[r]|=F[c.i][e][r];
            auto it=std::find_if(colors.begin(),colors.end(),[&](const auto& col){
                for(auto z:col)if(!(bad[z/n]&bit(z%n)))return false;
                return true;
            });
            if(it==colors.end())colors.push_back({e});else it->push_back(e);
            if(int(colors.size())+quota>bound)return false;
        }
        return true;
    }
    void exclude(const std::vector<Edge>& candidates, int size) {
        ++nodes;
        if (size > bound) {
            std::cerr << "A legal extension exceeds the threshold" << std::endl;
            std::exit(1);
        }
        if (size + int(candidates.size()) <= bound) return;
        // Each color is pairwise incompatible even before further chords
        // are added, hence any extension chooses at most one from it.
        std::vector<std::vector<Edge>> colors;
        for (auto [a,b] : candidates) {
            graph[a] |= bit(b);
            graph[b] |= bit(a);
            auto it = std::find_if(colors.begin(), colors.end(),
                [&](const auto& color) {
                    for (auto [i,j] : color)
                        if (!hit(i,j,0,0)) return false;
                    return true;
                });
            graph[a] ^= bit(b);
            graph[b] ^= bit(a);
            if (it == colors.end()) colors.push_back({{a,b}});
            else it->push_back({a,b});
        }

        // Include the last candidate in a recursive call, then exclude
        // it and continue, stopping once no extension can beat bound.
        while (size + int(colors.size()) > bound) {
            auto [a,b] = colors.back().back();
            colors.back().pop_back();
            if (colors.back().empty()) colors.pop_back();
            graph[a] |= bit(b);
            graph[b] |= bit(a);
            std::vector<Edge> next;
            for (const auto& color : colors)
                for (auto [i,j] : color)
                    if (!hit(i,j,0,0)) next.push_back({i,j});
            exclude(next, size+1);
            graph[a] ^= bit(b);
            graph[b] ^= bit(a);
        }
    }

    bool canonical() const {
        // Reflections interchange the endpoints, so on starting positions
        // for a fixed length the full dihedral group still acts.
        for (auto e : active) for (int sign : {-1,1}) {
            std::vector<int> t;
            for (auto f : active) t.push_back((n+sign*(f.i-e.i))%n);
            std::sort(t.begin(), t.end());
            for (int i = 0; i < quota; ++i) {
                if (t[i] < active[i].i) return false;
                if (t[i] > active[i].i) break;
            }
        }
        return true;
    }

    void select(int start, int end) {
        ++prefixes;
        if (int(active.size()) == quota) {
            if (!canonical()) return;
            ++anchors;
            if (F.empty()) {
                std::vector<Edge> candidates;
                for (auto [a,b] : chords)
                    if (!(graph[a] & bit(b)) && !hit(a,b,0,0))
                        candidates.push_back({a,b});
                exclude(candidates, quota);
                return;
            }
            // Compute every individually illegal candidate by source.
            std::array<U,64> bad{};
            for(int i=0;i<n;++i) bad[i]=endpoints(i,0,0);
            std::vector<Edge> candidates;
            for (auto [a,b] : chords)
                if (!((graph[a]|bad[a]) & bit(b)))
                    candidates.push_back({a,b});
            if (quick(candidates)) ++nodes;
            else exclude(candidates, quota);
            return;
        }
        for (int i = start; i < end; ++i) {
            auto [a,b] = chords[i];
            if (active.empty() && a) break;
            if (hit(a,b,0,0)) continue;
            graph[a] |= bit(b);
            graph[b] |= bit(a);
            active.push_back({a,b});
            select(i+1, end);
            active.pop_back();
            graph[a] ^= bit(b);
            graph[b] ^= bit(a);
        }
    }
};

int main(int argc, char **argv) {
    assert(argc == 4 || argc == 5);
    int k = std::atoi(argv[1]);
    if (argc == 5) {
        int n = std::atoi(argv[2]), h = std::atoi(argv[3]);
        assert(std::atoi(argv[4]) == 1);
        Threshold s(k,n,h);
        // In this row length 4 contributes at most floor(n/2), by
        // spacing. Thus even when omitting it an anchor must exist.
        int first = (k == 13 && n == 29 && h == 97) ? 2 : 1;
        if (first == 2) assert(2+n/2+(k-3)*(s.quota-1) <= h);
        for (int r = first; r < k-1; ++r) {
            if (k >= 12) s.prep(2*r+2);
            s.select(r*n,(r+1)*n);
        }
        std::cout << n << ' ' << h << ' ' << s.quota << ' ' << s.prefixes
                  << ' ' << s.anchors << ' ' << s.nodes << std::endl;
        return 0;
    }
    for (int n = std::atoi(argv[2]); n <= std::atoi(argv[3]); n += 2) {
        Search search(k, n);
        search.visit(search.chords);
        std::cout << n << ' ' << search.best.size() << ' ' << search.nodes;
        for (auto [a,b]:search.best) std::cout << ' ' << a << ' ' << b;
        std::cout << std::endl;
    }
    return 0;
}
