# 按 lean/Interface.lean 里的定义逐字实现（在 F_p 里），核对每条陈述和两条假设在小情形下为真。
# 目的：防止形式化的假设写错（假的假设会让定理空洞地成立）。用法：python -I -X utf8 check_lean_interface.py
from itertools import permutations, combinations
import random, sys

def inv(a, p): return pow(a % p, p - 2, p)
def perm_sign(s):
    s = list(s); sign = 1
    for i in range(len(s)):
        while s[i] != i:
            j = s[i]; s[i], s[j] = s[j], s[i]; sign = -sign
    return sign
def permanent(M, p):   # mathlib: sum over sigma of prod_i M (sigma i) i
    n = len(M); tot = 0
    for s in permutations(range(n)):
        t = 1
        for i in range(n):
            t = t * M[s[i]][i] % p
            if not t: break
        tot += t
    return tot % p
def det(M, p):
    n = len(M); tot = 0
    for s in permutations(range(n)):
        t = perm_sign(s)
        for i in range(n): t = t * M[s[i]][i] % p
        tot += t
    return tot % p
def psub(M, T): return [[M[i][j] for j in T] for i in T]
def pairSum(x, p):
    n = len(x); tot = 0
    for s in permutations(range(n)):
        if all(s[s[i]] == i and s[i] != i for i in range(n)):
            t = 1
            for i in range(n): t = t * inv(x[i] - x[s[i]], p) % p
            tot += t
    return pow(-1, n // 2, p) * tot % p
def cayleyOne(x, p): return [[1 if i == j else (x[i] + x[j]) * inv(x[i] - x[j], p) % p for j in range(len(x))] for i in range(len(x))]
def cauchyHollow(x, p): return [[0 if i == j else inv(x[i] - x[j], p) for j in range(len(x))] for i in range(len(x))]

ok = True
def rep(name, cond):
    global ok; ok = ok and cond; print(("通过  " if cond else "不通过 ") + name, flush=True)

random.seed(1)
# 两条假设：对任意域里的单射 x、偶数个变量（这里取 F_p，p=5,7,11,13；x 允许含 0）
for p in (5, 7, 11, 13):
    good1 = good2 = True; cnt = 0
    for n in (0, 2, 4, 6):
        if n > p: continue
        for _ in range(6 if n < 6 else 2):
            x = random.sample(range(p), n); cnt += 1
            lhs = permanent(cayleyOne(x, p), p)
            prod = 1
            for v in x: prod = prod * v % p
            good1 &= lhs == pow(-4, n // 2, p) * prod * pairSum(x, p) % p
            good2 &= det(cauchyHollow(x, p), p) == pairSum(x, p)
    rep(f"假设 SSX_Theorem_1_1 在 F_{p} 上的 {cnt} 个样本", good1)
    rep(f"假设 HollowCauchyDet 在 F_{p} 上的 {cnt} 个样本", good2)
# 阴性对照：奇数个变量时 SSX 型等式不该成立（陈述里要求 Even）
x = [1, 2, 4]; p = 7
rep("阴性对照：3 个变量时 cayleyOne 的积和式不等于右边（所以 Even 条件不能省）",
    permanent(cayleyOne(x, p), p) != pow(-4, 1, p) * 8 * pairSum(x, p) % p)

for p in (3, 5, 7):
    U = list(range(1, p)); n = p - 1; h = (p - 1) // 2
    R = [[0 if x == y else (x + y) * inv(x - y, p) % p for y in U] for x in U]
    A = [[0 if x == y else x * inv(x - y, p) % p for y in U] for x in U]
    # SSXHaf
    good = True
    for k in range(0, n + 1, 2):
        for T in combinations(range(n), k):
            M = psub(R, T)
            for i in range(k): M[i][i] = (M[i][i] + 1) % p
            good &= permanent(M, p) == pow(-4, k // 2, p) * det(psub(A, T), p) % p
    rep(f"p={p}: SSXHaf 对所有偶数阶子集成立", good)
    # sum_det_psub_Amat
    good = True
    for k in range(0, n + 2):
        s = sum(det(psub(A, T), p) for T in combinations(range(n), k)) % p
        good &= s == (1 if k == 0 else (-1) % p if k == p - 1 else 0)
    rep(f"p={p}: sum_det_psub_Amat（k=0..p）", good)
    # permanent_diagonal_add / det_diagonal_add 用随机 d 和 M 检一次
    d = [random.randrange(p) for _ in range(n)]; M = [[random.randrange(p) for _ in range(n)] for _ in range(n)]
    DM = [[(M[i][j] + (d[i] if i == j else 0)) % p for j in range(n)] for i in range(n)]
    rp = rd = 0
    for k in range(n + 1):
        for T in combinations(range(n), k):
            c = 1
            for i in range(n):
                if i not in T: c = c * d[i] % p
            rp += c * permanent(psub(M, T), p); rd += c * det(psub(M, T), p)
    rep(f"p={p}: permanent_diagonal_add 随机样本", permanent(DM, p) == rp % p)
    rep(f"p={p}: det_diagonal_add 随机样本", det(DM, p) == rd % p)
    # permanent_shift_sum，全部 z
    good = True
    for z in range(p):
        a = permanent([[(R[i][j] + ((z + 1) if i == j else 0)) % p for j in range(n)] for i in range(n)], p)
        b = permanent([[(R[i][j] + ((z - 1) if i == j else 0)) % p for j in range(n)] for i in range(n)], p)
        good &= (a + b) % p == 2 * (pow(z, p - 1, p) - pow(-4, h, p)) % p
    rep(f"p={p}: permanent_shift_sum（全部 z）", good)
    rep(f"p={p}: sun_conj_4_8_i_zmod", permanent(R, p) == (1 - 2 * (-1) ** h) % p)
print("全部通过" if ok else "有不通过的项"); sys.exit(0 if ok else 1)
