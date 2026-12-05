"""Compare the interval rule and determinant formula with direct Smith reduction."""

from fractions import Fraction
from functools import cache
from math import prod

from flint import fmpz, fmpz_mat


@cache
def weighted_moebius(limit):
    return sum(Fraction(int(fmpz(i).moebius_mu()), i) for i in range(1, limit + 1))


def modified_diagonal(a, n):
    kept = list(range(a, n + 1))
    for p in range(2, n + 1):
        if not fmpz(p).is_prime():
            continue
        h = 1
        while h <= a and n // (h * p) > a // (h * p):
            h *= p
        if h > 1:
            first = (a // h + 1) * h
            kept[first - a] //= h
    return kept


def predicted_factors(n, a=2):
    labels = range(a, n + 1)
    kept = modified_diagonal(a, n)
    factors = [1] * len(labels)
    for p in range(2, n + 1):
        if not fmpz(p).is_prime():
            continue
        powers = []
        for label in kept:
            power = 1
            while label % (power * p) == 0:
                power *= p
            powers.append(power)
        for i, power in enumerate(sorted(powers)):
            factors[i] *= power

    bracket = sum(weighted_moebius(n // d) / d for d in range(1, a))
    bracket -= Fraction(a - 1, a) * weighted_moebius(n // a)
    last = prod(labels) * abs(bracket) / prod(factors[:-1])
    assert last.denominator == 1
    factors[-1] = int(last)
    return factors


if __name__ == "__main__":
    checked = 0
    for n in range(3, 71):
        for a in range(2, n):
            labels = range(a, n + 1)
            matrix = fmpz_mat([[i % j for j in labels] for i in labels])
            smith = matrix.snf()
            actual = [abs(int(smith[i, i])) for i in range(len(labels))]
            predicted = predicted_factors(n, a)
            assert actual == predicted, (a, n, actual, predicted)
            checked += 1
    print(f"Exact integer Smith forms matched on all {checked:,} intervals with 2 ≤ a < N ≤ 70.")
