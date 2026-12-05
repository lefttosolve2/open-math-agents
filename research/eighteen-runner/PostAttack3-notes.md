# Eighteen-runner research: post-Attack-3 verification package

Original eighteen-runner research and manuscript by Mohit Dutta. This post-Attack-3 extension includes AI-assisted mathematical deductions, computational certificates and candidate Lean formalizations developed with ChatGPT (GPT-6.2).
The modular-lifting framework is related to J. Allikvere, arXiv:2609.02604, and the public `munimtechnologies/lonely-runner-16` research repository. No claim of independent novelty in the wider literature is made.

## Run

Use the already installed Lean 4 / Mathlib environment in `.oma/formal-conjectures`:

```
python3 verify_post3.py
lake env lean LonelyRunner18_Post3_All.lean
```

The Python script checks the exact window data in the Lean source, its exhaustive box coverage, the 15 arithmetic budgets, and the obstruction example. The Lean file is a standalone candidate source importing Mathlib. It has NOT been compiled here. `LonelyRunner18_Post3_Certificates.lean` is the smaller fallback containing just the finite certificates and the coverage checker. Do not concatenate these two files or overwrite earlier verified files. The final theorem to audit is `LonelyRunner18Post3.uniform_consecutive_orbit`. Require exit code 0, and no `sorryAx` or nonstandard axiom in its `#print axioms` output. Closed finite checks use `decide +kernel`, not `native_decide`.

## Mathematical content

Let `v_i` be integer speeds indexed by i=1,...,17, and let q>=430. Suppose, after relabeling and sign changes, the speeds are congruent to c*i modulo q, with c a unit modulo q and q a unit modulo 18. Assume the speeds are not all even and are not all divisible by 3 (in particular, primitive speeds satisfy these two conditions). The proposed theorem gives a real t with all distances to the integers >=1/18.

The two exact finite checks work as follows. For f=2 or 3, every 17-tuple of digits d_i in {0,...,f-1} either has the scalar form d_i=c*i mod f or belongs to a certified window box. A window box gives beta modulo f and a closed interval [a/D, a/D+1/430] on which every i*x+beta*d_i/f lies at distance >=1/18 from the integers. All box endpoint inequalities are exact integer comparisons. The embedded data have 192 binary windows and 564 ternary windows. The exhaustive checker also includes 2 and 3 scalar rows respectively. The Python bit-mask enumeration visits 3,679 and 277,780 nodes respectively. The Lean checker uses the same boxes but checks the covering property by recursively restricting lists of possible rows; its soundness is proved separately in `cover_sound`.

### Lift bridge

Normalize to `v_i=i+q*k_i`. Suppose at level L the integer k_i is `a*i+L*u_i`. Write `u_i=d_i+f*e_i`, where d_i is a digit modulo f. If the digits are scalar, the lifted k_i are scalar modulo L*f. Otherwise a certified window exists. Put s=beta/(L*f), and choose an integer m so that x=(m+s)/q+a*s is in that window; the translated grid has spacing 1/q<=1/430. Set t=(m+s)/q. Expanding gives

`v_i*t = i*x + beta*d_i/f + (a*i+L*d_i+L*f*e_i)*m + beta*e_i`.

The last two terms are integers. Thus the window produces a true rational witness. Applying the same two checks successively for (L,f)=(1,2),(2,3),(6,3) either yields a witness or makes k_i scalar modulo 18. In the last case v_i=m0*i modulo 18, where m0 is coprime to 18 because the speeds are not all divisible by 2 or by 3. The inverse of m0 modulo 18 supplies a witness.

For the initial multiplier c, choose A,B,r,s with A*c+B*q=1 and r*q+s*18=1. Multiplication of all speeds by g=A*s*18+r*q normalizes the residues modulo q and preserves residues modulo 18. A safe time for the multiplied speeds is a safe time for the original speeds after multiplication of time by g. Permutations and independent sign changes preserve absolute distances to the integers.

### Arithmetic and obstruction

`all_minimal_dimension_budgets` checks, for moving-runner dimension n=3,...,17, positivity of the flag increments, their ratio condition, and the exact numerical product inequality leading to the common 10^299 threshold IF the relevant geometric flag hypotheses hold. Choosing a minimal counterexample makes smaller-dimensional cases available in an induction argument for the joint problem. The geometric lattice theorem and its applicability have NOT been formalized by this package.

The 342-grid obstruction is not a conjecture counterexample: the included integer tuple lacks a multiple of 19, fails every time a/342, but t=7/24 gives separation exactly 1/8. The source includes exact checks of these claims. This corrects an earlier preliminary reference to t=4/25, which is not a witness for this tuple.

The previous uniform mixed-lifting Python script and log are included for provenance. The separately reported finite prime scans (88/103 and 99/103) are not certified in the new Lean file; their original per-prime certificates were not available in the current workspace. They are not used in the new uniform theorem.

## Scope and limitations

This package completes the candidate formalization of a single residue orbit and the new numerical certificates. It does not certify all residue orbits for any prime, does not close a new complete prime-divisibility gate, and does not prove the unrestricted eighteen-runner conjecture. The geometric and prime-product gaps remain. The previous Attack-2 and Attack-3 verified Lean files remain unchanged.
