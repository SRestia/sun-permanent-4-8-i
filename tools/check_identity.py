# 核对 Sun 2207.13039 Conj. 4.8(i) 证明里的每一步。用法：python -I -X utf8 check_identity.py
# 只用标准库（fractions、itertools），所有计算都是精确的。
from fractions import Fraction as Fr
from itertools import permutations, combinations
import random, sys

def euler_numbers(N):
    # sech t = sum E_n t^n/n!；E_0=1, E_2=-1, E_4=5, E_6=-61, ...
    from math import comb
    E = [0] * (N + 1); E[0] = 1
    for n in range(2, N + 1, 2):
        E[n] = -sum(comb(n, k) * E[k] for k in range(0, n, 2))
    return E

def det(M):
    n = len(M); M = [row[:] for row in M]; d = Fr(1)
    for c in range(n):
        piv = next((r for r in range(c, n) if M[r][c] != 0), None)
        if piv is None: return Fr(0)
        if piv != c: M[c], M[piv] = M[piv], M[c]; d = -d
        d *= M[c][c]
        for r in range(c + 1, n):
            f = M[r][c] / M[c][c]
            if f:
                for k in range(c, n): M[r][k] -= f * M[c][k]
    return d

def per_bruteforce(M):
    n = len(M); tot = Fr(0)
    for s in permutations(range(n)):
        t = Fr(1)
        for i in range(n):
            t *= M[i][s[i]]
            if t == 0: break
        tot += t
    return tot

def R_mat(X, diag=0):
    return [[Fr(diag) if x == y else Fr(x + y, 1) / Fr(x - y, 1) for y in X] for x in X]
def E_mat(X):
    return [[Fr(0) if x == y else Fr(x) / Fr(x - y) for y in X] for x in X]
def C_mat(X):
    return [[Fr(0) if x == y else Fr(1) / Fr(x - y) for y in X] for x in X]
def sub(M, idx):
    return [[M[i][j] for j in idx] for i in idx]
def e_k(M, k):
    return sum(det(sub(M, idx)) for idx in combinations(range(len(M)), k)) if k else Fr(1)
def matchings(V):
    if not V: yield []; return
    a = V[0]
    for i in range(1, len(V)):
        for m in matchings(V[1:i] + V[i + 1:]):
            yield [(a, V[i])] + m

random.seed(20261205)
EU = euler_numbers(400)
ok = True
def report(name, cond, extra=""):
    global ok
    ok = ok and cond
    print(("通过  " if cond else "不通过 ") + name + ("  " + extra if extra else ""))

# (A) 空心 Cauchy 行列式 = 完美匹配上 prod (x-y)^(-2) 之和；奇数阶为 0
for size in (2, 3, 4, 5, 6):
    for trial in range(3):
        X = random.sample([Fr(a, b) for a in range(-9, 10) if a for b in (1, 2, 3)], size)
        if len(set(X)) < size: continue
        lhs = det(C_mat(X))
        rhs = Fr(0)
        if size % 2 == 0:
            for m in matchings(list(X)):
                t = Fr(1)
                for a, b in m: t /= (a - b) ** 2
                rhs += t
        report(f"(A) 空心 Cauchy 行列式，阶 {size}", lhs == rhs)

# (B) She–Sun–Xia：|T|=2h 时 per(I+R_T) = (-4)^h prod x * sum_匹配 prod (x-y)^(-2) = (-4)^h det(E_T)
for size in (2, 4, 6):
    for trial in range(3):
        X = random.sample([Fr(a, b) for a in range(1, 12) for b in (1, 2, 3, 5)], size)
        if len(set(X)) < size: continue
        lhs = per_bruteforce(R_mat(X, 1))
        rhs = (-4) ** (size // 2) * det(E_mat(X))
        report(f"(B) per(I+R_T) = (-4)^h det(E_T)，阶 {size}", lhs == rhs)
# 阴性对照：奇数阶时这个等式不成立（右边是 0，左边不是）
X = [Fr(1), Fr(2), Fr(5)]
report("(B') 阴性对照：阶 3 时 per(I+R_T) 不等于 (-4)^h det(E_T)=0", per_bruteforce(R_mat(X, 1)) != 0)

# (C) 主恒等式：|X|=2h 时 hper(R_X) = sum_j E_{2h-2j} (-4)^j e_{2j}(E_X)；奇数阶 hper = 0
for size in (2, 3, 4, 5, 6, 8):
    for trial in range(3 if size < 8 else 1):
        X = random.sample([Fr(a, b) for a in range(1, 14) for b in (1, 2, 3, 5)], size)
        if len(set(X)) < size: continue
        lhs = per_bruteforce(R_mat(X, 0))
        if size % 2:
            report(f"(C) 奇数阶 hper(R_X)=0，阶 {size}", lhs == 0)
            continue
        h = size // 2; EM = E_mat(X)
        rhs = sum(EU[2 * h - 2 * j] * (-4) ** j * e_k(EM, 2 * j) for j in range(h + 1))
        report(f"(C) 主恒等式，阶 {size}", lhs == rhs, f"值 {lhs}")
# 阴性对照：把 Euler 数换成全 1，等式应当不成立
X = [Fr(1), Fr(2), Fr(3), Fr(4)]
EM = E_mat(X)
report("(C') 阴性对照：Euler 数换成 1 后等式不成立",
       per_bruteforce(R_mat(X, 0)) != sum((-4) ** j * e_k(EM, 2 * j) for j in range(3)))

# (D) 模 p：E 的特征多项式是 T^(p-1)-1，即 det(I+uE) = 1-u^(p-1)；特征向量 y^m 的特征值是 m（m=0 时是 -1）
def is_prime(n): return n > 1 and all(n % d for d in range(2, int(n ** .5) + 1))
for p in [q for q in range(3, 60) if is_prime(q)]:
    inv = [0] + [pow(a, p - 2, p) for a in range(1, p)]
    X = list(range(1, p))
    good = True
    for m in range(p - 1):
        lam = (m if m else p - 1)
        for x in X:
            s = sum(x * inv[(x - y) % p] * pow(y, m, p) for y in X if y != x) % p
            if s != lam * pow(x, m, p) % p: good = False
    report(f"(D) p={p}: y^m 是 E 的特征向量，特征值取遍 F_p^*", good)

# (E) Euler 数同余 E_{p-1} ≡ 1-(-1)^((p-1)/2) (mod p)
bad = [p for p in range(3, 400) if is_prime(p) and (EU[p - 1] - (1 - (-1) ** ((p - 1) // 2))) % p]
report("(E) E_{p-1} ≡ 1-(-1/p) (mod p)，3 ≤ p < 400", not bad, f"反例 {bad}" if bad else "")

# (F) 猜想本身：hper(R_p) ≡ 1-2(-1/p) (mod p)，p ≤ 11 用全排列精确算（有理数），再约到模 p
for p in (3, 5, 7, 11):
    X = list(range(1, p))
    if p <= 7:
        v = per_bruteforce(R_mat(X, 0))
        val = v.numerator * pow(v.denominator, p - 2, p) % p
    else:
        # 模 p 的 Ryser 公式
        inv = [0] + [pow(a, p - 2, p) for a in range(1, p)]
        M = [[0 if x == y else (x + y) * inv[(x - y) % p] % p for y in X] for x in X]
        n = p - 1; tot = 0
        for mask in range(1, 1 << n):
            prod = 1
            for i in range(n):
                s = 0
                for j in range(n):
                    if mask >> j & 1: s += M[i][j]
                prod = prod * (s % p) % p
                if not prod: break
            tot += (-1) ** (n - bin(mask).count("1")) * prod
        val = tot % p
    eps = 1 if p % 4 == 1 else -1
    report(f"(F) p={p}: hper(R_p) ≡ 1-2(-1/p)", val == (1 - 2 * eps) % p, f"值 {val}")
    # 主恒等式在模 p 下给出的值：E_{p-1} - (-1/p) 2^{p-1}
    report(f"(F) p={p}: E_(p-1) - (-4)^h ≡ 1-2(-1/p)", (EU[p - 1] - (-4) ** ((p - 1) // 2)) % p == (1 - 2 * eps) % p)

print("全部通过" if ok else "有不通过的项")
sys.exit(0 if ok else 1)
