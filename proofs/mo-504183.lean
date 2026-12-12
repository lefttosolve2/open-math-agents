import OMAStatements.S_mo_504183
import Mathlib

-- Credit: @treybeathard-jpg

/-!
## From the kernel criterion to elliptic equations

Interpret the question distributionally. Even the second derivatives of the
Newton kernel have contributions on the diagonal. A semilinear solution
operator need not have a fixed Green kernel. Use the Green inverse of the
linear part (move the nonlinearity to the right) or of a specified
linearization. Boundary data supply a separate term. The first two claims
work for any given kernel, without an inverse hypothesis.

For the application let V = real smooth compactly supported tests on the
open domain. Pair kernels with v(x)u(y) in that order. Such products detect
distributions, for instance by convolution with product mollifiers on
relatively compact boxes. Order zero identifies the auxiliary kernel with
the original singular part. First order is precisely
(∂xᵢ + ∂yᵢ)P = 0. Iteration yields every order with the SAME kernel.
The identity extends to the closure of tests in W^{s,p}: integration against
P maps L^p into L^∞ with norm at most the given mixed norm by Hölder.
Thus both sides converge in distributions using the original functions
on the left and their weak derivatives on the right. For p = ∞ this
uses the closure definition of W₀, or one may approximate in every
finite p when all traces through order s-1 vanish and P has those bounds.

For a scalar smooth-coefficient second-order elliptic expression L with
two-sided Dirichlet inverse G, use its formal transpose A, and
I(v,u) = ∫vu. On compactly supported tests G L = L G = 1. The two
locality rules follow from support preservation. The stability rule is
just differentiation and smooth multiplication on the two kernel variables.
A smooth kernel annihilating all pairs of tests with disjoint supports
vanishes off the diagonal by localization, hence everywhere by continuity.
This verifies the Green hypotheses. The checked argument then implies that
L commutes with each partial on tests. Thus all effective coefficients are
constant on a connected domain: the commutator differentiates the coefficients
in nondivergence form, and at any point cutoff polynomials prescribe each
jet separately. In particular variable drift or potential in general fails.

Conversely take constant coefficients, changing the overall sign if necessary
so L = tr(B Hess) + b·∂ + c with B positive definite symmetric. For z=x-y,
let H_t be the heat density with covariance 2tB evaluated at z+tb and
multiplied by exp(ct). Direct differentiation gives ∂t H_t = L H_t,
and H_t tends to δ as t decreases to zero. Set P = -∫₀¹ H_t dt.
Then both L_x P and A_y P are δ minus H₁. Thus G-P is smooth in the
open product by interior elliptic regularity for L_x + A_y. P depends on
x-y so passes the first-order test. Near zero the Gaussian integral is
comparable to ∫₀¹ t^(-n/2) exp(-|B^(-1/2)z|²/(4t)) dt, since the drift
and potential give a factor bounded above and below on bounded sets.
Substitution r=|B^(-1/2)z|²/(4t) gives order |z|^(2-n) for n>2,
1+|log |z|| for n=2, and boundedness for n=1. Thus for 1 ≤ p ≤ ∞ the
mixed bound on bounded domains holds precisely for p>n/2 if n≥2, and
all p if n=1. A smooth change of kernel cannot remove a locally
nonintegrable power or an unbounded logarithm at an interior diagonal point.

The applications above explain the test formulation and its consequences.
Lean checks the criterion and rigidity argument below, not the analytic
background on elliptic regularity or Sobolev spaces.
-/
open OMA.S_mo_504183
theorem OMA.solution : type_of% @OMA.S_mo_504183.main := by
  intro V n D S B G
  have core (P T : Kernel V) :
      Transfer D P T ↔ P = T ∧ ∀ i, dx (D i) P = right (D i) P := by
    constructor
    · intro h
      have e : P = T := h []
      subst T
      exact ⟨rfl, fun i => h [i]⟩
    · rintro ⟨rfl, h⟩ a
      induction a with
      | nil => rfl
      | cons i a ih =>
        rw [iter, ih]
        funext v u
        exact congrFun (congrFun (h i) v) (onTest D a u)
  have crit : Splits D S B G ↔
      ∃ P, S (G - P) ∧ B P ∧ ∀ i, dx (D i) P = right (D i) P := by
    constructor
    · rintro ⟨P, T, hr, hb, ht⟩
      obtain ⟨rfl, h⟩ := (core P T).mp ht
      exact ⟨P, hr, hb, h⟩
    · rintro ⟨P, hr, hb, h⟩
      exact ⟨P, P, hr, hb, (core P P).mpr ⟨rfl, h⟩⟩
  refine ⟨core, crit, ?_⟩
  intro L A Apart I hg hs i
  obtain ⟨P, hr, _, h⟩ := crit.mp hs
  let K : Kernel V := fun v u => I v (L (D i u)) - I v (D i (L u))
  have reg : S K := by
    have eq : (fun v u => -(G - P) (D i (A v)) (L u) - (G - P) (A v) (D i (L u))) = K := by
      funext v u
      have e : -P (D i (A v)) (L u) = P (A v) (D i (L u)) :=
        congrFun (congrFun (h i) (A v)) (L u)
      simp only [K, Pi.sub_apply, hg.rightInv, hg.leftInv]
      rw [← hg.adj, ← hg.parts i (A v) u, ← e]
      ring
    rw [← eq]
    exact hg.stable _ hr i
  have loc : ∀ v u, Apart v u → K v u = 0 := by
    intro v u hu
    exact sub_eq_zero.mpr ((hg.local₁ i v u hu).trans (hg.local₂ i v u hu).symm)
  intro u
  apply hg.detects
  intro v
  exact sub_eq_zero.mp (hg.diagonal K reg loc v u)
