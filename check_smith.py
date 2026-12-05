"""Run with uv run --with python-flint check_smith.py."""

from fractions import Fraction
from math import factorial, prod
from flint import fmpz, fmpz_mat


def predicted_factors(n):
    labels = range(2, n + 1)
    kept = [1 if j == 4 or (j > 2 and fmpz(j).is_prime()) else j for j in labels]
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

    def weighted_moebius(limit):
        return sum(Fraction(int(fmpz(i).moebius_mu()), i) for i in range(1, limit + 1))

    bracket = weighted_moebius(n) - weighted_moebius(n // 2) / 2
    last = factorial(n) * abs(bracket) / prod(factors[:-1])
    assert last.denominator == 1
    factors[-1] = int(last)
    return factors


if __name__ == "__main__":
    for n in range(4, 71):
        labels = range(2, n + 1)
        matrix = fmpz_mat([[i % j for j in labels] for i in labels])
        smith = matrix.snf()
        actual = [abs(int(smith[i, i])) for i in range(n - 1)]
        assert actual == predicted_factors(n), (n, actual, predicted_factors(n))
    print("Exact integer Smith forms matched for all 67 endpoint values from 4 through 70.")
