# 模 p 核对定理 1、2、3（Ryser 公式，在 F_p 里算）。用法：python -I -X utf8 check_theorems_modp.py [最大素数，默认 17]
# 定理 2、3 两边都是次数不超过 p-1 的多项式，在 F_p 的全部 p 个点上相等就是多项式相等。
import sys
from math import comb

def euler_numbers(N):
    E = [0] * (N + 1); E[0] = 1
    for n in range(2, N + 1, 2):
        E[n] = -sum(comb(n, k) * E[k] for k in range(0, n, 2))
    return E

def per_mod(M, p):
    # Ryser + Gray code，矩阵元素已约到 [0,p)
    n = len(M); rows = [0] * n; tot = 0; prev = 0
    for g in range(1, 1 << n):
        gray = g ^ (g >> 1); diff = gray ^ prev; j = diff.bit_length() - 1
        sgn = 1 if gray >> j & 1 else -1
        for i in range(n): rows[i] += sgn * M[i][j]
        prod = 1
        for i in range(n):
            prod = prod * (rows[i] % p) % p
            if not prod: break
        if prod:
            tot += prod if (n - bin(gray).count("1")) % 2 == 0 else -prod
        prev = gray
    return tot % p

def is_prime(n): return n > 1 and all(n % d for d in range(2, int(n ** .5) + 1))
PMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 17
EU = euler_numbers(PMAX + 2)
ok = True
for p in [q for q in range(3, PMAX + 1) if is_prime(q)]:
    h = (p - 1) // 2; eps = 1 if p % 4 == 1 else -1
    inv = [0] + [pow(a, p - 2, p) for a in range(1, p)]
    X = list(range(1, p))
    R = [[0 if x == y else (x + y) * inv[(x - y) % p] % p for y in X] for x in X]
    E = [[0 if x == y else x * inv[(x - y) % p] % p for y in X] for x in X]
    t1 = per_mod(R, p) == (1 - 2 * eps) % p
    t2 = True; t3 = True
    for z in range(p):
        lhs = per_mod([[(R[i][j] + (z if i == j else 0)) % p for j in range(p - 1)] for i in range(p - 1)], p)
        rhs = (sum(EU[2 * i] * pow(z, p - 1 - 2 * i, p) for i in range(h + 1)) - eps) % p
        t2 = t2 and lhs == rhs
        lhs3 = per_mod([[(z * E[i][j] + (1 if i == j else 0)) % p for j in range(p - 1)] for i in range(p - 1)], p)
        t3 = t3 and lhs3 == (1 - eps * pow(z, p - 1, p)) % p
    ok = ok and t1 and t2 and t3
    print(f"p={p}: 定理1 {'通过' if t1 else '不通过'}；定理2（全部 z∈F_p）{'通过' if t2 else '不通过'}；定理3 的 per 部分（全部 u∈F_p）{'通过' if t3 else '不通过'}", flush=True)
print("全部通过" if ok else "有不通过的项")
sys.exit(0 if ok else 1)
