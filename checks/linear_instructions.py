"""Synthesize a memoryless program on prescribed write subspaces over Q or F_p.

State matrices T,A act on input columns. Each schedule entry is a list
of spanning vectors in the state space. An instruction is returned as its
full matrix M, with im(M-I) in the prescribed subspace. See the cut proof
in paper/paper.md. No field-size or generic-choice step.
"""

from exact_linear import Field, identity, transpose


def _basis(field, rows):
    rows, pivots = field.rref(rows)
    return rows[:len(pivots)]


def _difference(field, a, b):
    return tuple(tuple(field(x-y) for x, y in zip(u, v, strict=True))
                 for u, v in zip(a, b, strict=True))


def _inputs(field, start, goal, schedule):
    start, goal = field.matrix(start), field.matrix(goal)
    n = len(start)
    if (not n or not start[0] or len(goal) != n or len(goal[0]) != len(start[0])):
        raise ValueError("Expected equal nonempty matrix shapes")
    slots = []
    for slot in schedule:
        rows = field.matrix(slot)
        if rows and len(rows[0]) != n:
            raise ValueError("Write vectors must be in the state space")
        slots.append(_basis(field, rows))
    return start, goal, tuple(slots)


def _flags(field, slots):
    """Yield prefix and suffix bases at all boundaries, including both ends."""
    tails = [()]
    for slot in reversed(slots):
        tails.append(_basis(field, tails[-1]+slot))
    prefix = ()
    yield prefix, tails.pop()
    for slot in slots:
        prefix = _basis(field, prefix+slot)
        yield prefix, tails.pop()


def _pullback_equations(field, matrix, space):
    normal = field.kernel(space, len(matrix))
    return field.matmul(normal, matrix) if normal else ()


def _demand(field, start, goal, past, future):
    equations = (_pullback_equations(field, start, past)
                 + _pullback_equations(field, goal, future))
    inputs = field.kernel(equations, len(start[0]))
    return _basis(field, field.matmul(inputs, transpose(goal))) if inputs else ()


def _profile(field, start, goal, slots):
    total = _basis(field, tuple(v for slot in slots for v in slot))
    missing = field.rank(total+transpose(_difference(field, goal, start)))-len(total)
    cuts = []
    for past, future in _flags(field, slots):
        capacity = len(past)+len(future)-len(total)
        cuts.append((len(_demand(field, start, goal, past, future)), capacity))
    return missing, tuple(cuts)


def profile(start, goal, schedule, prime=None):
    """Return missing displacement dimension and (demand, capacity) per cut."""
    field = Field(prime)
    return _profile(field, *_inputs(field, start, goal, schedule))


def _form(field, vectors, values):
    """One row with the specified values on a possibly dependent list."""
    augmented = tuple(v+(y,) for v, y in zip(vectors, values, strict=True))
    n = len(augmented[0])-1
    rows, pivots = field.rref(augmented, n)
    if any(r[n] for r in rows[len(pivots):]):
        raise ArithmeticError("Inconsistent linear prescriptions")
    result = [0]*n
    for row, k in zip(rows, pivots):
        result[k] = row[n]
    return tuple(result)


def _contains(field, basis, u):
    return field.rank(basis+(u,)) == len(basis)


def _next(field, start, goal, u, tail):
    n = len(start)
    flags = tuple(_flags(field, tuple((v,) for v in tail)))
    future = flags[0][1]
    if not _contains(field, future, u):
        c = _form(field, future+(u,), (0,)*len(future)+(1,))
        f, = field.matmul((c,), _difference(field, goal, start))
    else:
        witnesses = ()
        last = ()
        for partial, suffix in flags:
            # Later cuts with u in the residual prefix lose no capacity.
            if _contains(field, partial, u):
                break
            last = partial
            if witnesses and _contains(field, suffix, witnesses[-1]):
                continue
            demand = _demand(field, start, goal, partial+(u,), suffix)
            if demand:
                witnesses += (demand[0],)
        g = _form(field, witnesses, (1,)*len(witnesses)) if witnesses else (0,)*n
        c = _form(field, last+(u,), (0,)*len(last)+(1,))
        f, = _difference(field, field.matmul((g,), goal), field.matmul((c,), start))
    phi = _form(field, transpose(start), f)
    return tuple(tuple(field(int(i == j)+v*a) for j, a in enumerate(phi))
                 for i, v in enumerate(u))


def synthesize(start, goal, schedule, prime=None):
    """Return a tuple of instruction matrices in time order, or None."""
    field = Field(prime)
    state, goal, slots = _inputs(field, start, goal, schedule)
    missing, cuts = _profile(field, state, goal, slots)
    if missing or any(demand > capacity for demand, capacity in cuts):
        return None
    blocks = tuple(slot+slot[-2::-1] for slot in slots)
    lines = tuple(u for block in blocks for u in block)
    out = []
    cursor = 0
    for block in blocks:
        product = identity(len(state))
        for u in block:
            cursor += 1
            update = _next(field, state, goal, u, lines[cursor:])
            state = field.matmul(update, state)
            product = field.matmul(update, product)
        out.append(product)
    if state != goal:
        raise ArithmeticError("Synthesis failed to reach the prescribed target")
    return tuple(out)


def closest(start, goal, schedule, prime=None):
    """Return (optimal rank of error, best time-ordered program).

    Over a finite field the optimal fraction correct on uniform inputs is
    prime**(-rank) even allowing arbitrary nonlinear update functions.
    Uses a basis of the chosen agreement subspace internally.
    """
    field = Field(prime)
    start, goal, slots = _inputs(field, start, goal, schedule)
    flags = tuple(_flags(field, slots))
    whole = flags[-1][0]
    inputs = field.kernel(
        _pullback_equations(field, _difference(field, goal, start), whole),
        len(start[0]))
    left, right = start, goal
    while inputs:
        left = field.matmul(start, transpose(inputs))
        right = field.matmul(goal, transpose(inputs))
        witnesses = ()
        for past, future in flags:
            if witnesses and _contains(field, future, witnesses[-1]):
                continue
            demand = _demand(field, left, right, past, future)
            if len(demand) > len(past)+len(future)-len(whole):
                witnesses += (demand[0],)
        if not witnesses:
            break
        g = _form(field, witnesses, (1,)*len(witnesses))
        step = field.kernel(field.matmul((g,), right))
        inputs = field.matmul(step, inputs) if step else ()
    program = (synthesize(left, right, slots, prime) if inputs else
               (identity(len(start)),)*len(slots))
    if program is None:
        raise ArithmeticError("Cut reduction failed")
    return len(start[0])-len(inputs), program
