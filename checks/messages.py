"""Exact finite-alphabet side information for linear register programs.

Representatives t index translates of the optimal agreement subspace.
For label t execute the original program in shifted coordinates. The
initial shift is T t and the terminal shift is A t. Each difference of
successive shifts belongs to the current write space.

Inputs use the matrix conventions of linear_instructions. This small
reference implementation explicitly enumerates the chosen messages.
"""

from exact_linear import Field, transpose
from linear_instructions import closest, _inputs, _difference, _pullback_equations


def _mv(field, a, x):
    return tuple(field(sum(b*c for b, c in zip(row, x, strict=True))) for row in a)


def _plus(field, x, y, sign=1):
    return tuple(field(a+sign*b) for a, b in zip(x, y, strict=True))


def _split(field, slots, displacement):
    """Split one displacement into one increment per slot."""
    rows = tuple(u for block in slots for u in block)
    rref, pivots = field.rref(tuple(col+(z,) for col, z in
                                   zip(transpose(rows) if rows else ((),)*len(displacement),
                                       displacement, strict=True)), len(rows))
    if any(row[-1] for row in rref[len(pivots):]):
        raise ArithmeticError("Displacement was not writable")
    coeff = [0]*len(rows)
    for i, p in enumerate(pivots):
        coeff[p] = rref[i][-1]
    zero = (0,)*len(displacement)
    k = 0
    steps = []
    for slot in slots:
        step = zero
        for u in slot:
            step = _plus(field, step, tuple(coeff[k]*z for z in u))
            k += 1
        steps.append(step)
    return tuple(steps)


def messages(start, goal, schedule, prime, size):
    """Return (encode, programs, count). No access to x except through T x.

    Use label i = encode(current_state) once, before any writes.
    programs[i] is a time-ordered list of affine updates (M,b)
    implementing w ← M w + b. count is the optimal number of successes.
    """
    if prime is None or type(size) is not int or size < 1:
        raise ValueError("Use a prime field and a positive number of symbols")
    f = Field(prime)
    t, a, slots = _inputs(f, start, goal, schedule)
    loss, base = closest(t, a, slots, prime)
    out = t
    for step in base:
        out = f.matmul(step, out)
    n = len(t[0])
    agree = f.kernel(_difference(f, a, out))
    whole = tuple(u for slot in slots for u in slot)
    valid = f.kernel(_pullback_equations(f, _difference(f, a, t), whole), n)
    # Select independent initial shifts modulo the image of agreement.
    span = tuple(_mv(f, t, x) for x in agree)
    rows = span
    extra = []
    for x in valid:
        y = _mv(f, t, x)
        if f.rank(rows+(y,)) > f.rank(rows):
            extra.append(x)
            rows += (y,)
    shifts, programs = [], []
    # Generate only the requested prefix of the lexicographic product.
    for label in range(min(size, prime**len(extra))):
        coeff = [0]*len(extra)
        for j in reversed(range(len(extra))):
            label, coeff[j] = divmod(label, prime)
        x = _mv(f, transpose(extra), coeff) if extra else (0,)*n
        b, last = _mv(f, t, x), _mv(f, a, x)
        shifts.append(b)
        increments = _split(f, slots, _plus(f, last, b, -1))
        program = []
        for m, u in zip(base, increments, strict=True):
            nxt = _plus(f, b, u)
            program.append((m, _plus(f, nxt, _mv(f, m, b), -1)))
            b = nxt
        if b != last:
            raise ArithmeticError("Invalid terminal shift")
        programs.append(tuple(program))
    rank = f.rank(span)

    def encode(y):
        for i, b in enumerate(shifts):
            if f.rank(span+(_plus(f, y, b, -1),)) == rank:
                return i
        return 0

    return encode, tuple(programs), len(programs)*prime**(n-loss)
