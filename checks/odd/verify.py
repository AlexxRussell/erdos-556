"""Recompute sparse bounds for any listed k, or all nine by default."""
from pathlib import Path
from tempfile import TemporaryDirectory
from time import perf_counter
import os
import subprocess


import cycles
import dense
import sparse

if not __debug__:
    raise RuntimeError("Run without -O or PYTHONOPTIMIZE")

# (ell, p, b, depth-1..3 pairs of node counts and weighted exits).
# Whenever u >= 15 and delta >= k+1 we certify X <= p*u+b.
PARAMETERS = {
    8: [(19,5,9,125,0,231,44,13,0), (21,6,6,7,0,1,0,0,0)],
    9: [(21,6,2,203,0,8,3,0,0), (23,6,5,31,0,3,1,0,0),
        (25,7,2,1,0,0,0,0,0)],
    10: [(23,6,12,701,0,180,8,0,0), (25,7,6,32,0,0,0,0,0)],
    11: [(25,6,14,2165,0,16546,17,17,7), (27,7,7,130,0,0,0,0,0),
         (29,8,4,1,0,0,0,0,0)],
    12: [(27,7,4,4206,0,17263,139,0,0), (29,7,10,456,0,3,0,0,0),
         (31,8,6,10,0,0,0,0,0)],
    13: [(29,7,10,12836,0,51528,6359,2,2), (31,8,8,517,0,71,0,0,0),
         (33,8,9,46,0,0,0,0,0)],
}
EXPECTED = {6:379,7:529,8:690,9:875,10:1078,11:1286,12:1549,13:1810}


def verify_attachment(k, exe):
    bounds = {}
    for ell,p,b,*nodes in PARAMETERS[k]:
        args = [k,ell,p,b,15,4]
        run = subprocess.run([exe,*map(str,args)], text=True, stdout=-1, check=True)
        expected = [*args,1,0,*nodes,0,0,'PASS']
        assert run.stdout.split() == list(map(str,expected)), run.stdout
        assert ell not in bounds
        bounds[ell] = (p,b)
    def cross(size,ell,u,f):
        assert size == k
        if u >= 15 and ell in bounds:
            p,b = bounds[ell]
            return min(f*u,p*u+b)
        return f*u
    return cross


def joint12(exe,table,cross):
    root = Path(__file__).resolve().parent
    tmp = str(Path(exe).resolve().parent)
    env = dict(os.environ, TMPDIR=tmp, CLANG_MODULE_CACHE_PATH=tmp+'/cache')
    helper = tmp+'/conditional'
    subprocess.run(['c++','-std=c++20','-O3',str(root/'conditional.cpp'),'-o',helper],
                   env=env,check=True)
    r = subprocess.run([helper,'12','7','74'],check=True,text=True,stdout=-1)
    assert r.stdout.split() == '12 27 7 74 27132 3876 3876'.split()
    return combine12(table,cross)


def combine12(table,cross):
    assert table[27] == (85,13)
    table[27] = (74,13)
    def combined(k,ell,u,f):
        x = cross(k,ell,u,f)
        if ell == 27:
            # In the small-mask case charge twice the extra chord cost.
            assert u >= 22 and x >= 6*u+2*(85-74)
        return x
    return combined



def main():
    import sys
    ks = list(map(int,sys.argv[1:])) or list(range(5,14))
    assert all(5 <= k <= 13 for k in ks)
    root = Path(__file__).resolve().parent
    with TemporaryDirectory(dir=root, prefix="attachments-") as tmp:
        exe = tmp+'/attach'
        env = dict(os.environ, TMPDIR=tmp, CLANG_MODULE_CACHE_PATH=tmp+'/cache')
        subprocess.run(['c++','-std=c++20','-O3',str(root/'attach.cpp'),'-o',exe],
                       env=env,check=True)
        for k in ks:
            start = perf_counter()
            if k <= 7:
                M, counts = sparse.check_small(k)
            else:
                table = cycles.verify_cycles(k)
                cross = verify_attachment(k,exe)
                if k == 12:
                    cross = joint12(exe,table,cross)
                M, counts = sparse.induction(k,table,cross)
            assert M[-1] == (273 if k == 5 else EXPECTED[k])
            assert max(M[-1], dense.check(k)) <= sparse.target(k)
            print(k,counts,M[-1],sparse.target(k),round(perf_counter()-start,3),flush=True)


if __name__ == '__main__':
    main()
