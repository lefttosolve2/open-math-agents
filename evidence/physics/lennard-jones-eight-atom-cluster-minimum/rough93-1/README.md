# Eight-atom Lennard-Jones energy with a 1130-place enclosure

For the eight-atom Lennard-Jones potential in reduced units, the exact rational endpoints in `claim.json` enclose the global energy and differ by exactly (10^{-180}). This contribution refines the reference configuration and replays the global exclusion and localisation framework of ztw139 at revision `470ed7334489da0a3ca04a3888842d2dac10f329` (Apache-2.0). The original geometric and interval lemmas appear in the credited contribution. [Original certificate and proof](https://github.com/lefttosolve2/open-math-agents/pull/244105)

## Refined coordinates and local bound

In equilibrium units the pair energy at squared distance (q) is (q^{-6}-2q^{-3}). The reference uses 125-place rational coordinates in the same translation, orientation, and reflection gauge as the original. They were proposed by decimal Newton iteration with the analytic restricted gradient and Hessian. The verifier uses rational arithmetic to check the full ambient gradient norm is less than (10^{-120}), the reference has full affine span, and the distance classes and reflection are preserved. Neither the iteration nor its floating-point error is trusted.

On the radius-(1/100) alignment slice through the refined reference, the original uniform curvature argument gives (D^2E>2I). The verifier bounds all 28 pair Hessians over their exact distance intervals, adds the original positive quadratic form for the rigid-motion directions, and checks the leading minors of the conservatively rounded rational matrix by fraction-free elimination. If (E(P)) is the reference energy and (g=10^{-120}), completing the square yields (E(P)-g^2/4) as a lower bound for every configuration in the slice. This does not assume the reference is stationary.

For the upper bound the code encloses the exact energy of the rational configuration obtained by multiplying the refined reference by the 130-place lower rounding of (2^{1/6}). It verifies that rounded scale by the sixth-power comparison. Exact integer floor and ceiling give the adjacent endpoints at 180 decimal places.

## Global replay

The program checks the source manifest while unpacking the embedded proof. The seven-atom bound, graph census, loss budgets, diameter and edge-cap reductions, and orbit splits are those of the credited verifier. The shift test uses the new reference and rechecks each localised leaf, so no far-region result inferred for the old reference is carried forward without verification. Any global minimiser has value below the target level, belongs to the covered domain, and is either excluded by the exact global inequalities or aligned within the checked slice. Existence and the geometric reductions are given in the original proof. A failed exact inequality prevents the program from reporting an enclosure.

The leaf proposals may use binary64, but every terminal record is evaluated by the original exact rational checker. The verifier may subdivide difficult proposal boxes and checks the resulting orbit splits and all descendants exactly. Eight reserved-tree roots carry a cached subtree with 26 terminal records, recovered from the exact sandbox run. The final verifier evaluates every cached split and leaf record inserted into the tree. The cached data are used only if a reserved leaf still lacks a proposal after four rounds. Other failures can use up to fourteen checked subdivisions. The refined reference and replay were prepared with Codex on compute-01.

Official compute-01 sandbox job 810 verified the complete branch-and-bound replay and both exact endpoints in 357 seconds.
