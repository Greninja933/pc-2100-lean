"""Check the new period estimate exactly, without loading Mathlib.

For a 4 x 4 torus there are only 256 possible words after each matching.
Use integer bit masks and fractions. At the last cut accept nonconstant words.
The four backward sums count exactly the mass reaching that cut.
"""
from fractions import Fraction

SIDE = 4
ONES = (1 << (SIDE * SIDE)) - 1

def gates(t):
    for a in range(t % 2, SIDE, 2):
        for b in range(SIDE):
            def bit(v):
                x, y = (v, b) if t < 2 else (b, v)
                return 1 << (x + SIDE * y)
            yield bit(a) | bit((a + 1) % SIDE)

def extensions(fixed, free):
    out = [fixed]
    for pair in free:
        out += [x | pair for x in out]
    return out

GATES = [list(gates(t)) for t in range(4)]
WORDS = [extensions(0, gs) for gs in GATES]
assert all(sum(gs) == ONES and len(gs) == 8 for gs in GATES)
assert all(len(set(ws)) == 256 for ws in WORDS)

def transition(x, t):
    fixed, free = 0, []
    for g in GATES[t]:
        if x & g == g:
            fixed |= g
        elif x & g:
            free.append(g)
    assert len(free) % 2 == 0
    return len(free), extensions(fixed, free)

def mass(q):
    test = {x: Fraction(x not in (0, ONES)) for x in WORDS[3]}
    f = Fraction(q, q*q + 1)
    for t in reversed(range(4)):
        nxt = {}
        for x in WORDS[t-1]:
            j, ys = transition(x, t)
            nxt[x] = f**j * sum(test[y] for y in ys)
        test = nxt
    assert test[0] == test[ONES] == 0
    return max(test.values())

if __name__ == "__main__":
    print("4x4 torus, 256 words at each matching cut, exact rational arithmetic")
    for q in [2,3,4,5,11,127]:
        c = Fraction(2*q, q*q + 1)**2
        value = mass(q)
        assert value <= c
        print("q=%d  largest surviving row mass=%s  bound=%s" % (q,value,c))
