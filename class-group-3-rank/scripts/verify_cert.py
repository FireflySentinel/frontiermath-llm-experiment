#!/usr/bin/env python3
"""Independent verifier (pure Python, no PARI) for Epoch class-group-rank certificate lines
    l|r|D|a,b,c|a,b,c|...
Checks, unconditionally:
  1. l prime, r == number of forms.
  2. each form: a>0, b^2-4ac == -D, gcd(a,b,c)==1  (primitive positive definite)
  3. each form has order exactly l in the form class group (f^l ~ principal, f !~ principal)
  4. independence: the subgroup generated has exactly l^r elements (enumerated as reduced forms),
     hence is (Z/l)^r.
  5. -D fundamental discriminant: checked with a supplied factorization of D (FACT=p1^e1*...),
     product checked here; primality of the large factors is checked here with BPSW and
     separately proven by PARI isprime (APR-CL) in a different script.
"""
import sys
from math import gcd

def is_sprp(n, a):
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2; s += 1
    x = pow(a, d, n)
    if x in (1, n - 1): return True
    for _ in range(s - 1):
        x = x * x % n
        if x == n - 1: return True
    return False

def jacobi(a, n):
    a %= n; t = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5): t = -t
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3: t = -t
        a %= n
    return t if n == 1 else 0

def is_strong_lucas(n):
    D = 5
    while True:
        j = jacobi(D, n)
        if j == -1: break
        if j == 0 and abs(D) != n: return False
        D = -D - 2 if D > 0 else -D + 2
    P, Q = 1, (1 - D) // 4
    d, s = n + 1, 0
    while d % 2 == 0:
        d //= 2; s += 1
    # compute U_d, V_d via binary method
    U, V, Qk = 0, 2, 1
    inv2 = pow(2, -1, n)
    for bit in bin(d)[2:]:
        U, V = U * V % n, (V * V - 2 * Qk) % n
        Qk = Qk * Qk % n
        if bit == '1':
            U, V = (P * U + V) * inv2 % n, (D * U + P * V) * inv2 % n
            Qk = Qk * Q % n
    if U == 0 or V == 0: return True
    for _ in range(s - 1):
        V = (V * V - 2 * Qk) % n
        Qk = Qk * Qk % n
        if V == 0: return True
    return False

def bpsw(n):
    if n < 2: return False
    for p in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n % p == 0: return n == p
    return is_sprp(n, 2) and is_strong_lucas(n)

def reduce_form(f):
    a, b, c = f
    while True:
        # normalize b into (-a, a]
        if not (-a < b <= a):
            k = (a - b) // (2 * a)
            b2 = b + 2 * a * k
            c = c + k * (b + a * k)   # c' = (b'^2 - Delta)/(4a)
            b = b2
        if a > c:
            a, b, c = c, -b, a
            continue
        if a == c and b < 0:
            b = -b
        return (a, b, c)

def xgcd(a, b):
    x0, x1, y0, y1 = 1, 0, 0, 1
    while b:
        q, a, b = a // b, b, a % b
        x0, x1 = x1, x0 - q * x1
        y0, y1 = y1, y0 - q * y1
    return a, x0, y0

def compose(f1, f2, Delta):
    # Cohen, A Course in Computational ANT, Algorithm 5.4.7 (composition of positive definite forms)
    a1, b1, c1 = f1; a2, b2, c2 = f2
    if a1 > a2:
        a1, b1, c1, a2, b2, c2 = a2, b2, c2, a1, b1, c1
    s = (b1 + b2) // 2
    n = b2 - s
    if a2 % a1 == 0:
        y1 = 0; d = a1
    else:
        d, u, v = xgcd(a2, a1)  # u*a2 + v*a1 = d
        y1 = u
    if s % d == 0:
        y2 = -1; x2 = 0; d1 = d
    else:
        d1, x2, y2 = xgcd(s, d)  # x2*s + y2*d = d1
        y2 = -y2
    v1 = a1 // d1; v2 = a2 // d1
    r = (y1 * y2 * n - x2 * c2) % v1
    b3 = b2 + 2 * v2 * r
    a3 = v1 * v2
    num = b3 * b3 - Delta
    assert num % (4 * a3) == 0
    c3 = num // (4 * a3)
    return reduce_form((a3, b3, c3))

def identity(Delta):
    if Delta % 4 == 0:
        return (1, 0, -Delta // 4)
    return (1, 1, (1 - Delta) // 4)

def power(f, e, Delta):
    res = identity(Delta); base = reduce_form(f)
    while e:
        if e & 1: res = compose(res, base, Delta)
        base = compose(base, base, Delta)
        e >>= 1
    return res

def is_fundamental_neg(Dpos, fact):
    # fact: dict prime->exp with product == Dpos
    prod = 1
    for p, e in fact.items(): prod *= p ** e
    if prod != Dpos: return False, "factorization product mismatch"
    for p in fact:
        if not bpsw(p): return False, f"factor {p} fails BPSW"
    d = -Dpos
    if d % 4 == 1 or d % 4 == -3:
        pass
    if (-Dpos) % 4 == 1:
        if any(e > 1 for e in fact.values()): return False, "not squarefree"
        return True, "-D = 1 mod 4, squarefree"
    if Dpos % 4 == 0:
        m = -Dpos // 4
        f2 = dict(fact); f2[2] -= 2
        if f2[2] == 0: del f2[2]
        if any(e > 1 for e in f2.values()): return False, "D/4 not squarefree"
        if m % 4 in (2, 3): return True, f"-D = 4m, m = {m % 4} mod 4, m squarefree"
        return False, "m = 0/1 mod 4"
    return False, "-D = 2,3 mod 4"

def check_line(line, fact=None):
    parts = line.strip().split('|')
    l, r, Dpos = int(parts[0]), int(parts[1]), int(parts[2])
    forms = [tuple(int(x) for x in p.split(',')) for p in parts[3:]]
    Delta = -Dpos
    log = []
    assert bpsw(l) and l < 1000, "l not prime"
    assert len(forms) == r, "r != number of forms"
    if fact is not None:
        ok, why = is_fundamental_neg(Dpos, fact)
        log.append(f"fundamental: {ok} ({why})")
        assert ok
    I = identity(Delta)
    red = []
    for f in forms:
        a, b, c = f
        assert a > 0 and b * b - 4 * a * c == Delta and gcd(gcd(a, b), c) == 1, f"bad form {f}"
        fr = reduce_form(f)
        assert fr != I, f"form {f} is principal"
        assert power(fr, l, Delta) == I, f"form {f} does not have order dividing {l}"
        red.append(fr)
    log.append(f"all {r} forms primitive, disc -D, order exactly {l}")
    S = {I}
    for idx, g in enumerate(red):
        g2 = [g]
        for _ in range(l - 2): g2.append(compose(g2[-1], g, Delta))
        newS = set(S)
        for s in S:
            for gp_ in g2:
                newS.add(compose(s, gp_, Delta))
        assert len(newS) == l * len(S), f"generator {idx+1} not independent of previous (|S| {len(S)} -> {len(newS)})"
        S = newS
    assert len(S) == l ** r
    log.append(f"subgroup generated has exactly {l}^{r} = {len(S)} distinct classes -> (Z/{l})^{r}")
    return log

if __name__ == '__main__':
    certfile = sys.argv[1]
    facts = {}
    if len(sys.argv) > 2:
        for ln in open(sys.argv[2]):
            if not ln.strip(): continue
            Dp, fs = ln.strip().split('|')
            fd = {}
            for t in fs.split('*'):
                p, _, e = t.partition('^')
                fd[int(p)] = int(e) if e else 1
            facts[int(Dp)] = fd
    for ln in open(certfile):
        if not ln.strip() or ln.startswith('#'): continue
        Dp = int(ln.split('|')[2])
        print("LINE", ln.strip()[:80], "...")
        for m in check_line(ln, facts.get(Dp)):
            print("   ", m)
        print("   PASS")
