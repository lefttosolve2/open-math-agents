# Certified upper bound on the critical nuclear charge

Credit: @bigdegenenergy.

The enclosure is `[1/2, 455514112039/500000000000]`, with upper endpoint `0.911028224078`. It beats the stated upper record `0.9111 = 9111/10000` by exactly `0.000071775922`. The lower endpoint is Lieb's bound: binding two electrons requires `2 < 2Z+1`. No numerical estimate or extrapolation is used as a bound. The computation is standalone, uses one BLAS thread, and takes about 35 seconds on the sandbox CPU.

## Variational argument after dilation

Set $Z_0=9111/10000$ and put $q_i=(Z/Z_0)r_i$, where $r_i$ and $q_i$ here denote the position vectors. In the $q_i$ variables, dividing the Hamiltonian by $(Z/Z_0)^2$ gives $T-Z_0 V+(Z_0/Z)R$, with threshold $-Z_0^2/2$. For a real trial function, write $S,T,V,R$ for its squared norm, kinetic form, the form of the sum of the two inverse nuclear distances, and the electron repulsion form. Define

$$ A=T-Z_0 V+(Z_0^2/2)S,\qquad B=Z_0 R. $$

A nonzero trial function with $ZA+B<0$ proves strict binding by the variational principle, hence $Z_c\le Z$. Common positive factors in $A$ and $B$ do not affect the sign. The code proves that $A<0<B$ (in particular the witness is nonzero), computes the exact quotient $B/(-A)$, and takes the next strictly larger multiple of $10^{-12}$. It then checks $ZA+B<0$ at that rational charge and checks strict improvement over the record.

## Trial space and analytic integration

Let $a=|q_1|$, $b=|q_2|$, $u=|q_1-q_2|$, and use perimetric coordinates $(x,y,z)=((b+u-a)/2,(a+u-b)/2,(a+b-u)/2)$. Their domain is the positive octant up to measure-zero boundaries; $a=y+z$, $b=x+z$, $u=x+y$. The basis comprises $f+Jf$, where $J$ exchanges $x,y$, and $f$ is a monomial $x^i y^j z^k$ of total degree at most 7 times $\exp[-(e_xx+e_yy+e_zz)/20]$. The seven exponent triples $e$ are listed in the script. This polynomial space also equals the one in $a,b,u$ of the same degree, since the coordinate change is linear. All basis functions are locally Lipschitz in the Cartesian positions, and their values and weak gradients are square integrable by the strictly positive decay rates and the polynomial measure. Thus they are admissible in the Coulomb quadratic form domain.

Integrating out the orientation angles gives $8\pi^2 abu\,da\,db\,du$: the relative angle has $|d\cos\theta|=u\,du/(ab)$. The perimetric Jacobian gives a further factor 2. Drop the common factor $16\pi^2$. The resulting weights for $S,V,R$ are $abu,(a+b)u,ab$, respectively.

For the kinetic bilinear form in $a,b,u$, the derivative matrix including measure and the factor $1/2$ in the kinetic energy is

$$ G=\begin{pmatrix}
abu/2&0&b(a^2+u^2-b^2)/4\\
0&abu/2&a(b^2+u^2-a^2)/4\\
b(a^2+u^2-b^2)/4&a(b^2+u^2-a^2)/4&abu
\end{pmatrix}. $$

Indeed $|\nabla_1a|=|\nabla_2b|=|\nabla_1u|=|\nabla_2u|=1$ almost everywhere. The cross products $\nabla_1a\cdot\nabla_1u$ and $\nabla_2b\cdot\nabla_2u$ are $(a^2+u^2-b^2)/(2au)$ and $(b^2+u^2-a^2)/(2bu)$. The chain rule sends the column of $x,y,z$ derivatives to the column of $a,b,u$ derivatives by $M/2$, where $M$ has diagonal $-1$ and off-diagonal $1$. Consequently the reduced perimetric kinetic form uses $M^tGM/4=W/2$. Setting $F=xy(x+y+2z)$, $X=xz(x+z)$, and $Y=yz(y+z)$ gives

$$ W=\begin{pmatrix}F+2X&0&-X\\0&F+2Y&-Y\\-X&-Y&X+Y\end{pmatrix}, $$

which is the polynomial matrix in `run.py`. The program scales the reduced forms by $6400\cdot2Q^2$, where $Q=10000$; the kinetic part of the 6400 factor is implemented as $8W$ applied to the scaled derivatives $20\partial_i$. Exchange leaves each form invariant, so the matrix element for $f+Jf,g+Jg$ is twice the sum of the direct and exchanged elements for $f,g$ and $f,Jg$. The common factor two is also dropped.

Each unsymmetrized term is a product of elementary moments $\int_0^\infty t^n e^{-s t/20}\,dt=n!20^{n+1}/s^{n+1}$, evaluated exactly. For $n\le L=17$, a common denominator per axis is $s^{L+1}$. `block` expands the derivatives and contracts their polynomial weights against products of these exact moments. The combined block denominators and all quadratic form contractions for the certificate use only integers and `Fraction`. NumPy's floating eigensolver is used only to propose two vectors by minimizing $A/B$ in projected trial subspaces. Each proposal is scaled and rounded to integer coefficients before it is used, and the program chooses between them by the exact quotients. The floating eigenvalues are not part of the test for binding.
