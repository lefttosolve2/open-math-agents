# A matching state on the spin-1/2 pyrochlore antiferromagnet

At exchange \(J=1\), the thermodynamic energy per site satisfies

$$
-9/16 \ \leq\ e_0\ \leq\ -0.48516 .
$$

The upper bound comes from a quantum superposition in which each 24-spin ring can pair with any of its twelve neighboring rings. A classical matching partition function gives the norm of this state. Its energy can be bounded using local probabilities, including interactions across every unit-cell boundary. The previously submitted 384-site calculation reports an upper bound of \(-0.482524329\). The hard-hexagon Monte Carlo estimate is \(-0.489472(8)\). [Previous certificate](https://github.com/lefttosolve2/open-math-agents/pull/219244) · [Schäfer et al.](https://arxiv.org/abs/2210.07235)

## Lattice and local operators

In the coordinates used by the checker, FCC translations have three even coordinates and coordinate sum divisible by four. Append the basis \((0,0,0),(0,1,1),(1,0,1),(1,1,0)\). The nearest-neighbor distance is \(\sqrt{2}\). These are diamond-bond midpoints. The four basis sites form the tetrahedron centered at \((1/2,1/2,1/2)\), and their other incident tetrahedron centers differ from it by the four signed body diagonals with sign product negative.

The program checks that the four rings represent the 96 distinct site classes modulo the translations \((0,0,8),(0,8,0),(6,4,2)\). Their determinant has absolute value 384. There are 40 internal bonds per ring. Between each pair of neighboring rings, bonds group into one or two contacts. A contact consists of the four edges between two site pairs \(x,y\), with operator \(T_x\cdot T_y\), where \(T_x=S_i+S_j\) for \(x=(i,j)\). The checker counts all six physical neighbors at every site. In one 96-site cell it finds 24 undirected ring pairs and 32 contacts. Every contact end on a given ring names one unique partner. The coordinates and selected routines for the 24-spin ring are adapted from futurum-dev's Apache-2.0 contribution. [Ring construction and source](https://github.com/lefttosolve2/open-math-agents/pull/219244)

Let \(g\) be the ring vacuum, normalized to length one. The program guesses a low-energy vector in the \(S^z=0\) sector and rounds it to an integer vector. It checks global spin-flip evenness exactly. For each contact end \(x\), the raw vectors are \(2T_x^z g,\ T_x^+g,\ F T_x^+g\), where \(F\) flips every spin. The first vector is flip-odd with magnetization zero. The others have magnetization \(+1,-1\). The extra raw label \((0,0)\) supplies two copies of the same site spin, providing an independent direction when the contact vectors satisfy a linear relation.

Separately in the longitudinal and transverse sectors, integer Gram–Schmidt orthogonalizes the embedded trial columns in the physical Gram matrix. A rational scaling adjusts their lengths. For the negative sector, the checker uses the flipped positive-sector vectors. Distinct physical labels are pairwise orthogonal, as the final rational Gram check confirms. All matrix elements have the same division by the original vacuum norm squared. The notation below includes this division. The program uses twice the longitudinal spin, ordinary raising operators, and four times the ring Hamiltonian in its integer spin-basis operations. It restores their physical factors before calculating an energy.

## Quantum variational state

Take a finite block of rings with open boundary and form its graph \(G\) of neighboring ring pairs. For edge \(e=(u,v)\) let \(V_e\) be the sum of its physical contacts. Choose a real, unnormalized packet \(\phi_e\) on the two rings. Its factors belong to the label sectors naming that partner. The allowed combinations are \(z\otimes z\) and \(p\otimes m+m\otimes p\), using all tag pairs assigned to the edge. Each packet has total magnetization zero and even global spin-flip parity. These symmetries give zero one-point spin expectation at every site, both for packets and for the vacuum. The packet coefficients are exact dyadic rationals.

For each matching \(M\), put \(\phi_e\) on every selected edge and a vacuum on each uncovered vertex. Sum these product states with coefficient one. Distinct matchings give orthogonal vectors because any ring where the partner changes has orthogonal local sectors. With \(w_e=\|\phi_e\|^2\), the squared norm is

$$
Z(G)=\sum_{M}\prod_{e\in M}w_e .
$$

Write \(E_r=\langle g,H_r g\rangle\) for the single-ring energy. In a diagonal matching term, a bond between different product factors has zero expectation because every one-point spin expectation vanishes. Its only energy changes come from occupied edges. For an off-diagonal term, the local energy operator must act on every ring with a changed partner. A one-ring operator cannot do this. A two-ring term can do it only when the matchings differ by adding or removing the very edge between those two rings. States on the unaffected rings then factor out. The finite-block energy is exactly

$$
 |V(G)|E_r+\sum_{e=(u,v)}
 \frac{Z(G-u-v)}{Z(G)} C_e ,
$$

where

$$
C_e=2\langle g\otimes g,V_e\phi_e\rangle+
\langle\phi_e,(H_u+H_v+V_e-2E_r)\phi_e\rangle .
$$

The checker evaluates \(C_e\) and \(w_e\) exactly and verifies \(C_e<0\) for all 24 edge types. The graph has one edge per distinct pair of rings, including when two physical contacts join that pair.

## Bounding the monomer probabilities

Put \(m_G(u)=Z(G-u)/Z(G)\). Partitioning the matchings by the status of \(u\) gives

$$
m_G(u)=\frac{1}{1+\sum_{v\sim u} w_{uv}m_{G-u}(v)},\qquad
\frac{Z(G-u-v)}{Z(G)}=m_G(u)m_{G-u}(v).
$$

The recursion is decreasing in each child value. At depth four, the program initializes the unknown child with the full interval \([0,1]\). It uses upper children for a lower parent and lower children for an upper parent. It deletes previously visited vertices on each branch, including the first endpoint in the second factor. All activities are rounded outward, corrections upward, and divisions outward on the \(2^{-44}\) grid. Multiplying the lower vacancy bounds by the negative upper bound on \(C_e\) gives an upper bound on the energy contribution.

For a block of \(L^3\) cells, the depth-four calculation applies unchanged to every edge sufficiently far from its boundary. Only \(O(L^2)\) edges can be exceptional because the graph is periodic and has finite range. The energy contribution per edge is uniformly bounded, so the exceptional edges disappear after division by \(96L^3\). Rayleigh–Ritz on these open blocks gives the upper bound on the thermodynamic ground-state energy.

## Complementary lower endpoint

The seven-site hourglass centered at a site consists of that spin and two adjacent triangles. Give every bond at the central spin weight \(3/8\) and each triangle bond weight \(1/8\). Every lattice bond receives \(3/8+3/8+1/8+1/8=1\) on summing over centers. If \(a,b\) are the two triangle spins, \(\ell\) their resultant and \(j\) the total spin, the hourglass energy is

$$
\frac{a(a+1)+b(b+1)-9/2+
3[j(j+1)-\ell(\ell+1)-3/4]}{16}.
$$

The program enumerates all allowed additions with \(a,b\in\{1/2,3/2\}\) and obtains \(-9/16\). There is one hourglass per site. The surface bonds distinguish periodic and open boxes by a vanishing energy per site. This lower endpoint reproduces a published bound. [Kránitz and Penc](https://arxiv.org/abs/2601.07800)

## Reproduction and numerical error

Run the supplied Python program with NumPy. The ring Lanczos iteration and the small linear systems produce trial vectors only. All vectors and coefficients are rounded before evaluation. The spin-basis arrays contain bounded signed integers. Each individual \(4H_r\) application involves 40 bonds with absolute row sum at most 120, and every exact NumPy dot product checks a conservative absolute-sum bound below \(2^{62}\). The tag construction, packet matrix elements and final interval use Python integers and fractions. The output rounds the upper endpoint upward to nine decimal places. An independent 16-spin calculation checks the matching norm, off-diagonal creation term, exclusion of intersecting edges, and monomer probabilities by expanding the physical spin vector explicitly.
