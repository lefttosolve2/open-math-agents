# Certified variational bound for the spin-1/2 pyrochlore antiferromagnet

The interval is `[-3/4, -46716181/100000000]`. Its upper endpoint strictly beats the proved bare-hexagon bound `-(2+sqrt(13))/12` as well as the checker's decimal cutoff `-0.46713`. This does not beat the dressed-hexagon numerical estimate or improve the lower bound. Credit to @bigdegenenergy.

## Geometry and periodic partition

Index the diamond vertices by A(n) and B(n), with n in Z^3. The four bonds from A(n) end at B(n-d_t), where d_0=0 and d_1,d_2,d_3 are the coordinate vectors. For the usual diamond embedding, take u_0=(1,1,1), u_1=(1,-1,-1), u_2=(-1,1,-1), and u_3=(-1,-1,1); use the primitive vectors u_0-u_i for A and shift B by u_0. The A-to-B bond vectors are then precisely the four u_t. A pyrochlore site (n,t) represents that diamond bond. Its six nearest neighbours are exactly the other bonds incident on either endpoint: (n,u) and (n-d_t+d_u,u) with u distinct from t.

In the 6 x 6 x 3 periodic cell the script enumerates candidate six-cycles by following three distinct bond types twice in order, alternating A-to-B and B-to-A steps in the infinite lattice. It keeps a lifted representative for each set of six site residues. Bitset exact-cover search finds 72 rings; the random seed only orders the branches. The script explicitly checks that all 432 site residues occur once and that each lifted ring has only the six cycle edges. It then groups the bonds between distinct rings by the translation of the second ring and finds a pair with four bonds to a *single* translate. It combines those lifted rings and checks the 16 induced bonds in the infinite lattice, not just modulo the periods. The final residue check implies that all periodic translates of the 70 individual rings and one pair partition the infinite lattice, even for clusters crossing a cell face.

## Exact spin certificate and thermodynamic limit

Let G=4H for the induced bonds on a cluster. For spin 1/2, a bond contributes 2P_ij-I to G, where P_ij swaps two spin bits. Starting from an unnormalized product of three consecutive dimer singlets, the ring vector v is obtained by applying 16I-G sixty times. On the pair the trial vector w is obtained by applying 32I-G to v tensor v, now with the full 16-bond G. These operations commute with joint spin rotations, so both nonzero vectors are total singlets. Their normalizations are not needed: the program computes E_6 and E_12 as v^T G v/(4 v^T v) and w^T G w/(4 w^T w), respectively, using Python integers and exact fractions.

Normalize each cluster state and take the product over clusters. Each single-spin expectation is zero by rotation invariance, so intercluster bonds have zero expectation by factorization. The energy density is precisely (70 E_6 + E_12)/432. For finite blocks one can use the reduced state of this periodic product, which is a legitimate mixed-state variational trial. Clusters have bounded diameter, and the bonds missing at the boundary affect only O(boundary) terms, each of norm 3/4. Consequently the trial energy per site tends to the computed density along growing blocks of periods, and bounds e_0 from above. The script rounds the quotient *up* on the 10^-8 grid and checks the exact radical comparison by sign and squaring.

For the lower bound, the energy operator of a complete tetrahedron is (S_tot^2-3)/2 and is at least -3/2. There are at most |Lambda|/2 complete tetrahedra; bonds in incomplete tetrahedra contribute only a boundary correction along a van Hove sequence. This proves e_0 >= -3/4 in the limit.

## Reproduction and cost

Run `python3 run.py` with Python 3.12; no third-party libraries are used. Diagnostics go to stderr and the rational JSON interval goes to stdout. The cover takes 94 recursive calls, and the largest spin vector has only 4096 entries. The computation is designed for a subsecond single-CPU run with only a few megabytes of working data.
