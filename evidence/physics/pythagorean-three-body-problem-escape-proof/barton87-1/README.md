# Escape of the lightest mass in Burrau's Pythagorean orbit

The claim concerns exactly the initial state in the catalogue, with masses
3, 4 and 5 and the given positions at rest. The certified quantity is the
binary indicator in the verification contract.

The checker starts at the exact initial state and integrates the
collision-free Newtonian orbit in regularized Jacobi coordinates. A
Levi-Civita chart regularizes the selected pair. The chart switches
only when another pair's estimated squared separation is less than
324/625 of the current pair's and smaller than the third pair's.
Any nonsingular choice works because every tube checks all three
separations. In a chart, write
r=q_j-q_i=(x^2-y^2,2xy), rho=x^2+y^2, let R be the remaining body's
position relative to the pair barycenter, and use the associated canonical
momenta. The regularized Hamiltonian is
Gamma=|w|^2/(8mu)-m_i*m_j+rho*(|P|^2/(2nu)-E+V), where mu and nu
are the reduced masses, E=-769/60, and V is the interaction of the third
body with the pair. Physical time satisfies dt/ds=rho. Adding the inverse
distances to the two external interactions gives a polynomial vector
field. Positive distance lower bounds on an entire integration tube
certify no collision. At every chart transition the same physical
endpoint is rigorously enclosed before the next tube begins.

All arithmetic is outward rounded on a dyadic grid. For a step h the
code first verifies strict inclusion X+[0,h]f(B) in the interior of B,
which establishes existence within the tube B by the first-exit
argument. Taylor coefficients are computed by polynomial substitution
at the start interval; the last coefficient is instead enclosed over
the entire tube to bound the remainder. Changing the Taylor order
or step size cannot waive these tests.

At a late state the code verifies a permanent-escape guard with exact
intervals. For the near guard let b be the heavier pair separation, d
the lighter body's distance to the pair barycenter, e=|r'|^2/2-9/b,
and L=r cross r'. Require d>=6, d'>=14/5, e<=-7 and |L|>=1/4.
The far guard requires d>=20, d'>=2, e<=-6 and |L|>=1/20.

Until a first exit assume e<0, b<=B and d'>=c. Set (B,c,A) equal to
(3/2,3/2,9/2) for the near guard and (2,1,18) for the far guard.
Each guard implies the initial strict bounds, using e>=-9/b to
bound b. After elapsed physical time u, d-B>=A+cu. The relative
acceleration of the light mass and the pair barycenter has norm at most
12/(d-B)^2, so d''>=-12/(d-B)^2. In the near case multiply by 2d'
and integrate to get d'^2 >= (14/5)^2-24/(9/2) > (3/2)^2.
In the far case direct integration gives d'>=2-12/18>1.

Along the binary segment the derivative of the inverse-square field
has norm at most 2/(A+cu)^3. Thus the tidal acceleration on r is at
most 6b/(A+cu)^3. Since e<0 gives b|r'| < sqrt(18B), integrating
the work and torque bounds gives |change in e| <= 3 sqrt(18B)/(c A^2)
and |change in L| <= 3B^2/(c A^2). The energy gain is below 1 or at most
1/18, respectively. Hence e<-6 or e<=-107/18, forcing b<B.
The angular momentum loss is at most 2/9 or 1/27, leaving |L|>=1/36
or |L|>=7/540. Since b>L^2/18, the binary stays uniformly separated.
Both exterior distances grow at least as A+cu. These strict bounds
prevent a first exit, and bounded accelerations allow continuation
through every finite time.

The transport uses a 420-bit dyadic grid and the derivatives for the
Taylor remainder use a separate 85-bit dyadic grid. The step tube is
enclosed outward when converted to the latter grid, and the remainder
enclosure is converted back exactly. In a complete local Python 3.12
replay from the exact initial state this version accepted 10,642 steps
over 26 chart changes, passed the escape guard near t=61.013, and printed
the exact claim [1,1]. The qualitative outcome was previously found
numerically by Szebehely and Peters (1967, Astronomical Journal 72, 876);
the claim here is a rigorous enclosure for the catalogue's particular
initial state, not a new qualitative prediction or a general solution
of the three-body problem.
