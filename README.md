# The Smith normal form of consecutive remainder tables

**[Read the paper (PDF)](paper/remainder-tables.pdf)** · [LaTeX source](paper/remainder-tables.tex)

For $N\ge4$, form the integer matrix with rows and columns labelled $2,\ldots,N$ and entry $i\bmod j$. Its Smith normal form follows a rule on the labels. Start with the diagonal $2,\ldots,N$, replace each odd prime and the entry $4$ by $1$, and take the Smith factors of that diagonal. The first $N-2$ factors carry over exactly to the remainder table. The absolute determinant fixes the last one. [Smith form theorem and proof](Smith.md)

For example, at $N=12$ the nontrivial factors are $2,2,6,12,111600$. This gives exactly $2\cdot2\cdot6\cdot12\cdot12=3456$ solutions of $R_{12}x=0$ modulo $12$.

## Proofs and verification

| Result | Verification |
| --- | --- |
| Exact determinant for every interval, rational invertibility, prime nondivisibility | [Lean theorems](RemainderTables.lean) |
| Prime-modulus column relations and kernel size when a multiple lies in $(a,N]$ | [Lean theorems](RemainderTables/Modular.lean) |
| Full integer Smith normal form for labels $2,\ldots,N$ | [Written proof](Smith.md) and [direct integer Smith reductions](check_smith.py) for every $4\le N\le70$ |

The same proof sources build with Lean **4.19.0** and **4.36.0**. Each uses its matching mathlib release and a separate Lake build directory. The default toolchain is 4.19.0. With [Elan](https://github.com/leanprover/elan) installed, run:

```sh
scripts/check-lean            # both versions
scripts/check-lean 4.36.0     # just the newer version
```

The 4.36.0 check also exports the seven public determinant and modular results, with their dependencies, to **Nanoda**, an independent Lean kernel checker. The checker admits only propositional extensionality, classical choice, and quotient soundness. The [version matrix](.github/workflows/lean.yml) runs on pushes and pull requests.

For the separate integer Smith form check, run `uv run --with python-flint==0.9.0 check_smith.py` with [uv](https://docs.astral.sh/uv/) installed.

To rebuild the paper, run `pdflatex remainder-tables.tex` twice in the `paper/` directory.

## Interval determinant

For integers $2\le a<N$, the square matrix $R_{a,N}=(i\bmod j)_{a\le i,j\le N}$ has nonzero determinant. More precisely, if $p$ is prime, $a<p\le N$, and $N<2p$, then $p$ does not divide the determinant. Both statements concern the integer determinant. In particular the matrix is invertible over the rationals.

Let $H(x)=\sum_{1\le k\le x}\mu(k)/k$. For $2\le a\le N$ the exact value is

$$
\det R_{a,N}=\left(\prod_{j=a}^N(-j)\right)
\left(\sum_{d=1}^{a-1}\frac{H(N/d)}{d}
-\frac{a-1}{a}H(N/a)\right).
$$

## Determinant proof

Let $F_{ij}=\lfloor i/j\rfloor$. This integer matrix is lower triangular with diagonal entries one, so there are unique integer coefficients $c_j$ with $\sum_j F_{ij}c_j=i$. Consecutive rows differ exactly at the divisors of the larger row label. Thus $c_a=a$, and for $i>a$ the sum of $c_j$ over divisors $j\ge a$ of $i$ is one. Column $j$ of $R$ equals the vector of row labels minus $j$ times column $j$ of $F$. The rank-one determinant identity gives

$$
\det R_{a,N}=\left(\prod_{j=a}^N(-j)\right)
\left(1-\sum_{j=a}^N c_j/j\right).
$$

If $N<2a$, no label divides a larger label, so the bracket is $-\sum_{j=a+1}^N1/j<0$ when $a<N$. Otherwise Bertrand's postulate supplies a prime $N/2<p\le N$. Its coefficient $c_p$ is one. After multiplication by the product of labels, the $p$ term is the only one that survives modulo $p$. Möbius inversion of the divisor equations gives the closed formula above.

## The case starting at 2

For $D_N=\det R_{2,N}$ the formula reduces to

$$
D_N=(-1)^{N-1}N!\left(H(N)-\tfrac12H(\lfloor N/2\rfloor)\right).
$$

For $N=2,3,4,5,6,7$, this gives $0,-2,2,-34,-36,-468$. The factor $17$ at $N=5$ comes from $H(5)-H(2)/2=-17/60$.

## Prior work

Benoit Cloître tabulated the characteristic polynomials of the tables indexed from $1$ in 2002. Their first column is zero, so the linear coefficient of $\det(R_{1,N}-xI)$ equals $-\det R_{2,N}$. This records the original numerical sequence. [OEIS A078924](https://oeis.org/A078924)

Bordellès and Cloître computed the inverse of a triangular matrix of remainder differences in 2009. Their Corollary 2.5 also yields the closed formula here. To see the link, restrict their $U_{N+1}$ to rows and columns $a,\ldots,N$. Write $T_{ij}=\mathbf 1_{i\le j}$ and $r_i=i$. Telescoping gives $R_{a,N}^{T}=\mathbf 1r^T-TU$. The inverse of a triangular matrix restricts to the inverse of a contiguous principal block. With $Q_i=H(N/i)/i$, their inverse identity gives $(U^{-1})_{i,N}=Q_i-Q_{i+1}$. Since $T^{-1}\mathbf 1=e_N$, the determinant bracket becomes $1-aQ_a-\sum_{i=a+1}^N Q_i$. The identity $\sum_{i=1}^N Q_i=1$ follows by grouping terms by the product of their indices and summing the Möbius function over divisors. This gives the displayed formula. [Bordellès and Cloître, Corollary 2.5](https://citeseerx.ist.psu.edu/document?doi=e1832cafcd057a1aeee0a1baf6e10dc25b86b753&repid=rep1&type=pdf#page=6)

Searches of papers, OEIS, MathOverflow and Math Stack Exchange through December 5, 2026 found no earlier explicit statement of the all-interval nonvanishing or prime nondivisibility theorem. Priority remains unconfirmed.
