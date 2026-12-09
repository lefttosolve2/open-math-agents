# How frequently does a small third coordinate suffice?

For the form $x^2+y^2+125z^2$, a search through a fixed set of third coordinates succeeds on a fraction tending to zero of the integers congruent to 7 modulo 8. The search bound can even grow with the input. If $K$ is the Landau–Ramanujan constant, at least half of this residue class, in the limit inferior through $X$, requires a third coordinate larger than $\sqrt{\log X}/(2K)$. Only finitely many integers in this class have no representation at all, by Moroz. [Moroz, Theorem 2 and Remark 2](https://www.numdam.org/item/AST_1992__209__275_0.pdf#page=3)

Let $S(Y)$ count integers in $[0,Y]$ represented by two squares, and let $S_o(Y)$ count only the odd ones. A number is a sum of two squares exactly when its double is, so

$$
 S_o(Y)=S(Y)-S(\lfloor Y/2\rfloor).
$$

Let $A(X,H)$ count $n\le X$ in the residue class $7\pmod 8$ represented with $z\le H$. Reducing the equation modulo 4 shows that all three coordinates are odd. The half-residual $(n-125z^2)/2$ is an odd sum of two squares through $X/2$. For fixed $z$ each half-residual gives at most one $n$. Thus

$$
 A(X,H)\le \left\lfloor\frac{H+1}2\right\rfloor S_o(\lfloor X/2\rfloor).
$$

Lean checks both this inequality and the exact identity for $S_o$. [Finite counting lemmas](SmallCoordinateCount.lean)

Landau’s theorem gives $S(Y)\sim KY/\sqrt{\log Y}$, so $S_o(\lfloor X/2\rfloor)\sim KX/(4\sqrt{\log X})$. There are $X/8+O(1)$ integers in the residue class through $X$. Consequently, for each fixed real $c>0$,

$$
 \limsup_{X\to\infty}
 \frac{A(X,\lfloor c\sqrt{\log X}\rfloor)}
      {\#\{n\le X:n\equiv7\pmod8\}} \le \min(1,Kc).
$$

Taking $c=1/(2K)$ gives the stated half. Every search bound $H(X)=o(\sqrt{\log X})$ succeeds on a fraction tending to zero. The growing-bound statements here use the published Landau asymptotic and the Lean finite counts. [Landau’s asymptotic and the constant, Brink–Moree–Osburn, §1](https://arxiv.org/pdf/1003.1094)
