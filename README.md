# The Smith normal form of consecutive remainder tables

**[Read the paper (PDF)](paper/remainder-tables.pdf)** · [LaTeX source](paper/remainder-tables.tex)

Start with any consecutive labels $a,\ldots,N$, with $2\le a<N$, and fill the square table with remainders. We prove that dividing a few diagonal labels by selected prime powers gives every Smith factor except the last. The determinant gives the last one. [The interval rule](Smith.md#the-rule-for-every-interval)

![A luminous spiral of gold, turquoise and violet ribbons. Bright dots along their edges mark exact divisions in the remainder table.](figures/remainder-spirals.png)

Each row of the table sits on a ring. The row number sets the radius, and each column gets an angle. Follow the bright dots on the turquoise track through $(6,3)$, $(8,4)$ and $(10,5)$. In each cell the row is twice the column, so the remainder is zero. Each step turns through the same angle and moves the same distance out. That draws a spiral.

The portrait uses labels 2 through 257. Each ribbon follows one quotient. Its bright edge has remainder zero, and the finer strands run through cells with remainders 1 through 24. Winding the column labels around the circle a different number of times changes the picture while preserving every entry. [Compare one, five and thirteen turns, from left to right](figures/spiral-windings.webp) · [Render the artwork](figures/spiral.py)

## Reading the table

Pick a row and a column. Divide the row label by the column label and write down the remainder. At row 5, column 3, the entry is 2 because $5=1\cdot3+2$. That one operation builds the whole table.

## What two matching columns tell you

Can you subtract two columns and get a multiple of 3 in **every** row? Take the table with labels 2 through 6. To spot a pair, replace each entry by its remainder after division by 3. This is what “modulo 3” means.

<picture>
  <source media="(max-width: 600px)" srcset="figures/columns-mobile.png">
  <img src="figures/columns.png" alt="Two five-by-five tables labelled 2 through 6. In the original table, row 5 reads 1, 2, 1, 0, 5. After reduction modulo 3, columns 3 and 6 both read 2, 0, 1, 2, 0 from top to bottom.">
</picture>

Read columns 3 and 6 in the original table. They differ at row 5, where the entries are 2 and 5. Modulo 3, each becomes 2. The same agreement holds in every row because subtracting a multiple of 6 also subtracts a multiple of 3.

Column 3 minus column 6 now gives a column of zeros. Our theorem says **every** combination of columns that gives zero modulo 3 in this example is a multiple of that one. The multiplier can be 0, 1, or 2, so there are exactly three solutions. [General modular theorem](RemainderTables/Modular.lean)

## A shortcut to the Smith normal form

Reversible integer row and column operations can turn the remainder table into a diagonal matrix. When each positive diagonal entry divides the next, those entries are the **Smith factors**. They let you solve one equation per coordinate. For tables with labels $2,\ldots,N$ and $N\ge4$, we call the following shortcut **Serg’s remainder-table rule**. [Theorem and proof](Smith.md)

<picture>
  <source media="(max-width: 600px)" srcset="figures/smith-factors-mobile.png">
  <img src="figures/smith-factors.png" alt="For labels 2, 3, 4, 5, 6, the modified diagonal is 2, 1, 1, 1, 6. Its Smith factors are 1, 1, 1, 2, 6. The remainder table has factors 1, 1, 1, 2, 18.">
</picture>

Start with the labels on a diagonal. Replace 4 and every odd prime by 1. For this small example, sorting gives the Smith factors of that diagonal because $1\mid 1\mid 1\mid 2\mid 6$. For larger tables, sorting alone can fail. The theorem says to keep all but the last **Smith factor**. Their product here is 2. The remainder table has determinant $-36$, so its last factor must be $36/2=18$.

You can now recover the three solutions counted above without looking at the columns. Modulo 3, each of the diagonal equations with coefficient 1 or 2 forces its coordinate to zero. The last equation, $18x=0\pmod 3$, allows all three values. The change of coordinates preserves the number of solutions.

At $N=12$ the nontrivial factors are $2,2,6,12,111600$. A factor $s$ allows $\gcd(s,q)$ choices modulo $q$, so this larger table has $2\cdot2\cdot6\cdot12\cdot12=3456$ solutions modulo 12.

## Where the jumps happen

The top line marks the labels Serg’s rule replaces by 1. The staircase counts ways to give each column a weight of 0, 1, or 2 so that their weighted sum is zero in every row modulo 3.

<picture>
  <source media="(max-width: 600px)" srcset="figures/number-lines-mobile.png">
  <img src="figures/number-lines.png" alt="On the upper number line the Smith rule replaces 3, 4, 5, 7, 11, 13 and 17 by 1. Below, the number of column combinations giving zero modulo 3 is 1 at N=3, then jumps to 3, 9, 27, 81 and 243 at N=6, 9, 12, 15 and 18.">
</picture>

Look at **17** on both plots. Serg’s rule replaces it by 1 because it is an odd prime. The lower plot stays flat because column 17 adds no new way for the columns to cancel modulo 3.

At **18** the reverse happens. The Smith rule keeps 18. Column 18 agrees with columns 3, 6, 9, 12 and 15 modulo 3. Choose a weight of 0, 1 or 2 at each of those five earlier multiples. Exactly one weight at column 18 makes the six weights add to zero modulo 3. All other weights must be zero by the modular theorem. That gives $3^5=243$ combinations, up from 81 at $N=17$.

## Proofs and verification

| Result | Verification |
| --- | --- |
| Exact determinant for every interval, rational invertibility, prime nondivisibility | [Lean theorems](RemainderTables.lean) |
| Prime-modulus column relations and kernel size when a multiple lies in $(a,N]$ | [Lean theorems](RemainderTables/Modular.lean) |
| Full integer Smith normal form for every interval $2\le a<N$ | [Written proof](paper/remainder-tables.pdf) and [direct integer Smith reductions](check_smith.py) on all 2,346 intervals with $2\le a<N\le70$ |

The same proof sources build with Lean **4.19.0** and **4.36.0**. Each uses its matching mathlib release and a separate Lake build directory. The default toolchain is 4.19.0. With [Elan](https://github.com/leanprover/elan) installed, run:

```sh
scripts/check-lean            # both versions
scripts/check-lean 4.36.0     # just the newer version
```

The 4.36.0 check also exports the seven public determinant and modular results, with their dependencies, to **Nanoda**, an independent Lean kernel checker. The checker admits only propositional extensionality, classical choice, and quotient soundness. The [version matrix](.github/workflows/lean.yml) runs on pushes and pull requests.

For the separate integer Smith form check, run `uv run --with python-flint==0.9.0 check_smith.py` with [uv](https://docs.astral.sh/uv/) installed.

To rebuild the paper, run `pdflatex remainder-tables.tex` twice in the `paper/` directory. From the repository root, `uv run figures/draw.py` renders the diagrams and `uv run figures/spiral.py` renders the spiral portrait and its three windings.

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

<details>
<summary>How this started</summary>

This started as a challenge to clown on a Claude Sonnet screenshot about “novel math.” The first request was “make a math discovery better than this.”

</details>
