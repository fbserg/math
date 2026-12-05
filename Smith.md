# Smith form of the remainder table

Let $N\ge4$ and $R_N=(i\bmod j)_{2\le i,j\le N}$. Its Smith factors are the positive integers $s_1\mid\cdots\mid s_{N-1}$ on its diagonal after invertible integer row and column operations. They determine which integer systems $R_N x=b$ have solutions up to a change of coordinates, and the number of solutions of $R_N x=0$ modulo every positive integer.

[Worked example for labels 2 through 6](README.md#a-shortcut-to-the-smith-normal-form)

## Serg’s remainder-table rule

Begin with the diagonal matrix with entries $2,3,\ldots,N$. Replace each odd prime entry and the entry $4$ by $1$. Let the resulting diagonal matrix have Smith factors $b_1\mid\cdots\mid b_{N-1}$. Then the Smith factors of $R_N$ are

$$
b_1,\ldots,b_{N-2},\qquad
\frac{|\det R_N|}{b_1\cdots b_{N-2}}.
$$

The modified diagonal requires no matrix elimination. For each prime, sort its exponents in the modified labels in ascending order. The exponents in position $k$ specify $b_k$. The exact determinant in the [interval formula](README.md) supplies the last factor.

For $N=12$ the modified diagonal has Smith factors $1,1,1,1,1,1,2,2,6,12,360$. The last factor becomes $111600$ in the remainder table. For any modulus $q$, the number of solutions of $R_N x=0\pmod q$ is $\prod_k\gcd(q,s_k)$, since the diagonal equations have independent coordinates.

## Proof

Write $F_{ij}=\lfloor i/j\rfloor$, $D=\operatorname{diag}(2,\ldots,N)$ and $F c=(2,\ldots,N)^T$. Since $F$ is unit lower triangular, multiplying by $F^{-1}$ preserves the Smith form over the integers, as does an overall sign. Thus it suffices to study $M=D-c\mathbf1^T$.

The first row gives $c_2=2$. Taking successive differences gives $\sum_{j\mid i,\ j\ge2}c_j=1$ for $i>2$. If $\mu$ is the Möbius function, these equations have the unique solution

$$
c_j=-\mu(j)+\mathbf1_{2\mid j}\mu(j/2),
$$

where the second term is zero at odd $j$. Indeed, summing the right side over divisors $j\ge2$ of $i$ gives $1+\mathbf1_{i=2}$ by the divisor sum of $\mu$.

**Proper minors.** Set $m=N-1$. For each $k<m$, the $k$-rowed minors of $M$ generate the same integer ideal as the $k$-rowed minors of the rectangular matrix $[D\mid c]$. To see this, write $d_S=\prod_{j\in S}j$. The nonzero minors of the rectangular matrix have the forms $\pm d_T$ for $|T|=k$ and $\pm c_r d_S$ for $|S|=k-1$, $r\notin S$.

For $M$, two column labels absent from the row set give equal columns and determinant zero. If exactly one column label is absent, subtract that column from the other columns. Expansion gives $\pm c_r d_S$, where $S$ is the common set of labels and $r$ is the extra row. Every such term occurs: since $k<m$ we can take the extra column outside $S\cup\{r\}$. Finally the principal minor on $T$ equals $d_T-\sum_{r\in T}c_r d_{T\setminus\{r\}}$, by multilinearity. These identities give both inclusions of ideals. The gcd of the $k$-rowed minors is the product of the first $k$ Smith factors, so $M$ and $[D\mid c]$ agree in their first $m-1$ Smith factors.

**The rectangular matrix.** Its cokernel is $G/\langle c\rangle$, where $G=\bigoplus_{j=2}^N\mathbb Z/j$. Compute this quotient one prime at a time.

- For an odd prime $p\le N$, the coefficient at label $p$ is one, and $c_j=0$ whenever $p^2\mid j$. Thus the projection of $c$ to the $p$-primary part has order $p$ and generates the entire summand at label $p$ under projection onto that summand.
- For $p=2$, the coefficient at label $4$ is $-1$, and $c_j=0$ whenever $8\mid j$. The same projection has order $4$ and projects to a generator at label $4$.

In each case write the primary group as $C\oplus B$, with $C$ the indicated cyclic summand, and the projected vector as $(u,v)$. Since $u$ generates $C$ and the order of $v$ divides $|C|$, there is a homomorphism $f:C\to B$ with $f(u)=v$. The automorphism $(x,y)\mapsto(x,y-f(x))$ carries $(u,v)$ to $(u,0)$. Taking the quotient therefore deletes exactly $C$. Doing this at every prime gives precisely the group presented by the modified diagonal. Its first $m-1$ Smith factors are those of $R_N$, and the product of all $m$ factors is $|\det R_N|$. This proves the theorem.

## The rule for every interval

Take any $2\le a<N$. For each prime $p$ dividing a label strictly above $a$, choose the largest power $h=p^t$ such that $p^{t-1}\le a$ and some multiple of $h$ lies in $(a,N]$. Divide the entry at the first such multiple by $h$. Always use the original labels to select entries. Keep all but the last Smith factor of the modified diagonal and recover the last from the absolute determinant as before. [Theorem 3 and proof, pp. 5–6](paper/remainder-tables.pdf)

For labels 6 through 16, the first power of 2 above 6 is 8. Divide label 8 by 8 and keep label 16. The first power of 5 above 6 is 25, outside the interval, so use 5 and divide label 10 by 5. The modified diagonal is $(6,1,1,1,2,1,12,1,14,15,16)$. The remainder table has six unit factors followed by $2,2,6,12,179684400$.

When $N\ge a^2$, the rule takes a simpler form. For each prime $p\le N$, replace the smallest power $p^t>a$ by 1. Indeed, for $p\le a$ that power is at most $pa\le N$. For larger primes the power is $p$ itself. For labels 6 through 36, replace 8, 9, 25 and the primes from 7 through 31. For $a=2$, this gives the original odd-primes-and-4 rule.

## Verification and prior work

The Smith theorem above has a written proof. The [Lean modular theorem](RemainderTables/Modular.lean) proves that, whenever a multiple of $p$ occurs strictly above $a$ in $[a,N]$, all column relations modulo $p$ are supported on the multiples of $p$ and their coefficients sum to zero. In particular for $a=2$, $N\ge4$, and $p\le N$, the nullity is $\lfloor N/p\rfloor-1$. The accompanying [exact check](check_smith.py) compares the Smith rule and the Möbius formula with direct integer Smith reduction.

Targeted searches for Smith forms, modular rank, and kernels of remainder matrices found no earlier statement of the label rule. The existing characteristic-polynomial table and inverse formula are described in the [literature notes](README.md). Thompson characterized which changes to invariant factors are possible under a general rank-one perturbation. Here the Möbius coefficients determine exactly which factors occur. [Thompson, *Invariant Factors Under Rank One Perturbations*](https://doi.org/10.4153/CJM-1980-018-9)
