"""Small exact matrices over Q or a prime field, row-major, without dependencies."""

from fractions import Fraction
from math import isqrt


def transpose(matrix):
    return tuple(zip(*matrix, strict=True))


def identity(n):
    return tuple(tuple(int(i == j) for j in range(n)) for i in range(n))


class Field:
    def __init__(self, prime=None):
        if prime is not None and (type(prime) is not int or prime < 2
                                  or any(prime % i == 0 for i in range(2, isqrt(prime)+1))):
            raise ValueError("Use None for Q or a prime modulus")
        self.p = prime

    def __call__(self, x):
        if not isinstance(x, (int, Fraction)):
            raise TypeError("Use integers or exact fractions")
        if self.p is None:
            return Fraction(x)
        return x.numerator * pow(x.denominator, -1, self.p) % self.p

    def inverse(self, x):
        x = self(x)
        if not x:
            raise ZeroDivisionError("Zero in the chosen field")
        return 1/x if self.p is None else pow(x, -1, self.p)

    def matrix(self, rows):
        a = tuple(tuple(map(self, row)) for row in rows)
        if a and any(len(row) != len(a[0]) for row in a):
            raise ValueError("Ragged matrix")
        return a

    def matmul(self, a, b):
        columns = transpose(b)
        if not a or not columns or any(len(row) != len(columns[0]) for row in a):
            raise ValueError("Use compatible nonempty matrices")
        return tuple(tuple(self(sum(x*y for x,y in zip(row, col))) for col in columns)
                     for row in a)

    def rref(self, rows, width=None):
        """Return reduced rows and pivot columns. Ignore trailing columns for pivots."""
        a = list(self.matrix(rows))
        if not a:
            return (), ()
        if width is None:
            width = len(a[0])
        if not 0 <= width <= len(a[0]):
            raise ValueError("Invalid pivot width")
        pivots = []
        for j in range(width):
            i = len(pivots)
            k = next((k for k in range(i, len(a)) if a[k][j]), None)
            if k is None:
                continue
            a[i], a[k] = a[k], a[i]
            scale = self.inverse(a[i][j])
            a[i] = tuple(self(x*scale) for x in a[i])
            for r, row in enumerate(a):
                if r != i and row[j]:
                    a[r] = tuple(self(x-row[j]*y) for x,y in zip(row, a[i]))
            pivots.append(j)
            if len(pivots) == len(a):
                break
        return tuple(a), tuple(pivots)

    def rank(self, rows):
        return len(self.rref(rows)[1])

    def kernel(self, rows, width=None):
        """Basis of column solutions, returned as a list of vectors."""
        a, pivots = self.rref(rows)
        if a:
            if width is not None and width != len(a[0]):
                raise ValueError("Incorrect width")
            width = len(a[0])
        if width is None:
            raise ValueError("Empty system needs a width")
        vectors = []
        for free in range(width):
            if free not in pivots:
                x = [0]*width
                x[free] = 1
                for row, j in zip(a, pivots):
                    x[j] = self(-row[free])
                vectors.append(tuple(x))
        return tuple(vectors)

    def inv_matrix(self, rows):
        a = self.matrix(rows)
        n = len(a)
        if not n or len(a[0]) != n:
            raise ValueError("Expected a nonempty square matrix")
        augmented, pivots = self.rref([r+s for r,s in zip(a, identity(n))], n)
        if len(pivots) < n:
            raise ValueError("Singular matrix")
        return tuple(r[n:] for r in augmented)
