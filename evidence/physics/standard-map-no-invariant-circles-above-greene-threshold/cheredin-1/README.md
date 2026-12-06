# A uniform upper bound for the standard map

The verifier excludes rotational invariant circles for every parameter from the upper endpoint in [claim.json](claim.json) through \(63/64\). The interval is closed at both ends. MacKay and Percival's upper bound covers all larger parameters. The lower endpoint \(0.9716\) comes from the golden-circle proof of Figueras, Haro and Luque. The computation uses the symmetry section of the standard map and a finite tangent recurrence in the spirit of converse KAM. [MacKay and Percival](https://doi.org/10.1007/BF01209326) · [Figueras, Haro and Luque](https://arxiv.org/abs/1601.00084) · [Yamaguchi and Tanikawa](https://doi.org/10.1143/PTP.101.1)

Run `python3 -I run.py` with no arguments. The program uses only the Python standard library. It exits with an error if it cannot complete the cover.

## Why the test excludes a circle

Write \(x=\theta-\pi\). For the lifts of the angular coordinates along an orbit,

\[
x_{n+1}=2x_n-x_{n-1}-K\sin x_n.
\]

By Birkhoff's graph theorem, a rotational invariant circle is the graph of a periodic function \(p=f(x)\). Its angular map has increasing lift \(g(x)=x+f(x)-K\sin x\) and inverse lift \(h(x)=x-f(x)\). Their sum is \(2x-K\sin x\). Every secant slope of \(g+h\) is at most 3 for \(0\le K\le1\). Positivity then bounds each lift's secant slopes above by 3. Because the lifts are inverses, each secant slope is at least \(1/3\). Applying the bound on their sum again improves the upper bound for each to \(8/3\), and hence the lower bound to \(3/8\).

The graph intersects \(x_0=0\). There \(x_1=p_0\) and \(x_{-1}=-p_0\), so \(x_{-n}=-x_n\) by the oddness of the recurrence. The standard map commutes with momentum translation by \(2\pi\) on the cylinder and with \((x,p)\mapsto(-x,-p)\). Thus it suffices to exclude \(0\le p_0\le\pi\).

To cover even a nondifferentiable graph, consider the difference quotients of \(g^n\) between \(0\) and \(\varepsilon>0\), for positive and negative \(n\). Along a subsequence as \(\varepsilon\to0\), the quotient at \(n=1\) converges since it is bounded. The orbit recurrence then gives the limits \(v_n\) at all fixed positive and negative indices, with \(v_0=1\). The limits satisfy
\[
v_{n+1}=(2-K\cos x_n)v_n-v_{n-1}.
\]
In particular \(v_1+v_{-1}=2-K\). The lower secant bound gives \(v_{n+1}\ge(3/8)v_n\) and \(v_{-n-1}\ge(3/8)v_{-n}\) for \(n\ge0\). The average \(u_n=(v_n+v_{-n})/2\) obeys the same recurrence since \(\cos x_{-n}=\cos x_n\). Thus \(u_0=1\), \(u_1=1-K/2\), and \(q_n=u_n/u_{n-1}\ge3/8\) for \(n\ge1\). The code starts with an upper bound for \(q_1\) and uses
\[
q_{n+1}=2-K\cos x_n-1/q_n.
\]
The right-hand side increases with positive \(q_n\). If its upper bound drops below \(3/8\), a circle cannot pass through any initial condition in the box.

## Coverage and rounding

The initial box uses \(K\) and \(r=p_0-(K-63/64)/8\). The small shear improves the subdivision. The box is rounded outward and contains all allowed \((K,p_0)\), including the boundaries. Each bisection replaces a box by two closed boxes meeting at their common midpoint. The program prints a claim after every leaf has a strict exclusion witness.

All geometric and numerical comparisons use integers with scale \(S=2^{80}\). One unit below means \(1/S\) in real coordinates. The program checks \(\mathtt{PI}/S<\pi<(\mathtt{PI}+1)/S\) using Machin's identity and consecutive rational partial sums of the alternating arctangent series. Trigonometric grid values use sine and cosine polynomials of degrees 21 and 22 after quadrant reduction. The reduced argument has modulus below \(4/5\). The program checks that the first omitted terms bound both remainders by one unit. Horner evaluation uses rounded coefficients and a rounded square. In this range each exact intermediate coefficient sum has magnitude at most 1, so a Horner stage adds at most 3 units to at most \(16/25\) of the previous error. Restoring the leading factor and allowing for the quadrant reduction gives less than 32 units of error. The grid spacing is \(1/1024\). At the residual argument of modulus at most \(1/2048\), the degree 5 and 6 polynomials give less than 12 units of error each by the same estimate, with the smaller bound on the squared argument. The addition formulas and their final floor give less than 64 units of error per returned value.

For each box, the code encloses two successive angles by a center, signed linear terms in the two normalized box coordinates, and a residual parallelogram. For a center \(c\) and angle radius \(R\), it bounds the cosine variation by \(|\sin c|R+R^2/2\) and includes the trigonometric errors and integer floors. Multiplying the resulting lower bound by the appropriate endpoint of the positive parameter interval gives a lower bound for \(K\cos x_n\). The floor of the reciprocal preserves the upper bound for \(q_{n+1}\).

For the Taylor expansions below, \(k\) is the parameter center, \(D\) is its radius and \(|\delta|\le R\). The program propagates only while \(R\le1/25\), and all parameter boxes have \(D<1/2\).

The verifier also propagates an affine upper bound for \(q_n\), keeping the signed dependence on the two initial box coordinates. At a positive pivot \(Q\), concavity gives
\[
  -1/q \le -1/Q + (q-Q)/Q^2 \qquad(q>0).
\]
The tangent's positive slope allows substitution of the affine upper bound for \(q_n\). The expansion of \(2-K\cos(c+\delta)\) at \((k,c)\) contributes signed linear terms \(k\sin c\,\delta-\cos c\,(K-k)\). The quadratic remainder is bounded by \(DR+R^2/2\). The angular error outside the signed linear terms is charged separately by multiplying the radius of that error by \(\lvert k\sin c\rvert\).

The two affine coefficients each incur at most two floors in their update. The propagated error incurs at most two more. The trigonometric errors in the center and derivatives cost at most \(\mathtt{EPS}+1+(\mathtt{EPS}+1)R+\mathtt{EPS}D\) units together. The allowance of \(2\mathtt{EPS}+20\) units covers these costs. Increasing a pivot below \(3/8\) decreases the carried error by the same increment, with a floor at zero, so the upper envelope cannot decrease. If the pivot or error grows too large, the program restarts the affine bound at the already certified scalar upper bound. The upper secant bound \(8/3\) for both lifts also bounds the ratio of the averaged differences.

For the orbit step, the first-order expansion of \(K\sin(c+\delta)\) about \((k,c)\) has remainder at most \(DR+R^2/2\) for \(K\le1\). The `residual` allowance adds \(2\mathtt{EPS}+10\) units for function evaluation, coefficient and center rounding, plus two units per subtracted turn. In particular the center evaluation uses at most \(\mathtt{EPS}+1\) units, replacing the derivatives introduces at most \((\mathtt{EPS}+1)R+\mathtt{EPS}D\) units, and rounding the two signed coefficients uses at most two units in total. The initial residual includes the rounding of the momentum shear and of the initial angle reduction. Each angle reduction in the orbit step corresponds to translation by an integer multiple of the true \(2\pi\), with the resulting error included in the radius.

The orbit linearization takes \((e_x,e_y)\) to \((ae_x-e_y,e_x)\) with the fixed-point coefficient \(a\). The code applies this linear map to the residual parallelogram and picks the largest coordinate of its first image axis as the pivot. The second new axis is the unused coordinate direction. With both old radii at most 1 and the new slope in \([-1,1]\), rounding the first image axis adds at most one unit per coordinate, and rounding the new slope leaves at most five units in the unused coordinate. The extra three and twelve units in the new radii cover these errors and the final floors. Splitting a box resets the enclosure from its own initial data. The test applies independently to each box of parameters and momenta.
