# Distinct obstruction primes among the first X odd coordinates

Fix $0<\beta<1/2$. There is a constant $c_\beta>0$ such that, for every positive integer $X$, every integer $n$, and every finite set $P$ of primes congruent to 3 modulo 4,

$$
 \left(\forall i=0,\ldots,X-1,\quad
   n\equiv125(1+2i)^2\pmod p\text{ for some }p\in P\right)
 \quad\Longrightarrow\quad |P|\ge c_\beta X^\beta .
$$

The prefix may belong to a number represented at a later coordinate. If all $X$ residuals $n-125(1+2i)^2$ are nonnegative and fail to be sums of two squares, take $P$ to consist of the distinct primes congruent to 3 modulo 4 occurring to odd exponent in these residuals. The two-squares theorem gives the hypothesis. For a completely unrepresented $n\equiv7\pmod8$, the number of eligible odd coordinates is

$$
 X=\left\lfloor\frac{\lfloor\sqrt{n/125}\rfloor+1}{2}\right\rfloor
   \sim \frac{\sqrt n}{2\sqrt{125}}.
$$

Consequently every $0<\gamma<1/4$ gives $|P(n)|\gg_\gamma n^\gamma$ for sufficiently large unrepresented $n$. The finite-prefix result also applies when $n$ has a representation beyond the prefix.

## The small-prime survivors

For $p\in P$, the congruence forbids at most two classes of $i$ modulo $p$. Both 2 and 125 are invertible modulo $p$, and a quadratic over a field has at most two roots. For each prime $p\equiv3\pmod4$, enlarge these classes to exactly two, choosing two arbitrary classes when $p\notin P$. Sieve only at primes congruent to 3 modulo 4.

Write $V(y)=\prod_{p<y,\,p\equiv3\ (4)}(1-2/p)$. Mertens’ theorem in the fixed progression $3\pmod4$ gives $V(y)=C(\log y)^{-1}(1+O(1/\log y))$ for some $C>0$. Indeed, the quotient of $1-2/p$ by $(1-1/p)^2$ is $1-1/(p-1)^2$, whose product converges to a positive limit with tail $1+O(1/y)$. Thus $V(w)/V(y)\le(1+O(1/\log w))\log y/\log w$ for $2\le w<y$. This is the dimension-one hypothesis, with constants independent of the chosen classes. [Williams, *Mertens’ Theorem for Arithmetic Progressions*, Theorem 1](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf)

Fix $2\beta<\theta<1$ and choose $2<s<\min(4,\theta/\beta)$. Set $D=X^\theta$ and $y=D^{1/s}$. For squarefree $d$ supported on the sieving primes below $y$, the Chinese remainder theorem gives $2^{\omega(d)}$ classes in the intersection of their forbidden sets. Counting representatives in $[0,X)$ gives $X2^{\omega(d)}/d+r_d$, with $|r_d|\le2^{\omega(d)}$. This holds for every choice of the classes. To put it in the usual divisibility notation, associate to each $i$ the product of the sieving primes for which it is in a forbidden class, retaining multiplicities across the resulting sequence.

Even with remainder weights $4^{\omega(d)}$, the total error up to $D$ is $O(D(1+\log D)^7)$. For squarefree $d$, $8^{\omega(d)}$ equals its eight-fold divisor function. Its sum up to $D$ is bounded by summing $D/(a_1\cdots a_7)$ over $a_j\le D$. Since $\theta<1$, this error is $o(X/\log X)$.

Iwaniec’s lower bound for a finite sequence (Theorem 1, inequality (1.5)) applies with sequence mass $X$ and sieve level $D$. It leaves at least $(f(s)-o(1))XV(y)$ rows, up to the preceding remainder. Here $f(s)=2e^{\gamma_E}\log(s-1)/s>0$ for $2<s<4$, with $\gamma_E$ denoting Euler's constant. Hence $\gg_\beta X/\log X$ rows survive the small primes for large $X$. [Iwaniec, *Rosser’s sieve*, §1](https://doi.org/10.4064/aa-36-2-171-202) · [*Weighted sieves with switching*, equation (2.5) for the explicit lower function](https://doi.org/10.1017/S0305004125000258)

## Charging the surviving rows to large primes

Each survivor avoids every original forbidden class at $p<y$. The covering hypothesis assigns it to a prime $p\in P$ with $p\ge y$. Each such prime covers at most $2(X/y+1)$ rows. Therefore

$$
 |P|\gg_\beta \frac{y}{\log X}
       =\frac{X^{\theta/s}}{\log X}
       \gg_\beta X^\beta .
$$

The final step uses $\theta/s>\beta$. Decreasing $c_\beta$ handles the bounded initial range, since a nonempty covered prefix requires at least one prime.

The Lean module proves the transfer from a small-prime survivor count to the number of large primes and derives a cover from missing representations. Its integer cutoff can be taken as $\lceil y\rceil-1$. The lower estimate for the survivors uses the published linear sieve. This argument gives no numerical representation cutoff. [Lean transfer](PrefixSieve.lean)
