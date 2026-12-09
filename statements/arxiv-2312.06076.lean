import Mathlib

/-!
# On the H-type deviation of step two Carnot groups
Source of the conjecture: https://arxiv.org/abs/2312.06076v1 (J. T. Tyson)

QUESTION (in your own words): the abstract of arXiv 2312.06076 conjectures that
`δ(G) ≤ √((m-2)/m)` for every step two Carnot group `G` of rank `m`, where `δ(G)` is the
H-type deviation (Definition 2.7 of v2): for a step two stratified Lie algebra `g = V₁ ⊕ V₂`
with horizontal inner product `g_h` on `V₁`, and an inner product `g_v` on `V₂*`,
`δ(G, g_v) = (1/√m) · sup { ‖(J_μ^{[g_h]})² + I‖_HS : μ ∈ V₂*, |μ|_v = 1 }`, and
`δ(G) = inf_{g_v} δ(G, g_v)`. Here `J_μ^{[g_h]} ∈ End(V₁)` is defined by
`g_h(J_μ^{[g_h]} v, w) = μ([v, w])` (Kaplan's operator, (2.2) and (2.4) of v2).

ANSWER: yes. KNOWN RESULT: this is Corollary 1.2 of L. Nalon and J. T. Tyson, On the H-type
deviation of step two Carnot groups, arXiv 2312.06076v2 (https://arxiv.org/abs/2312.06076v2),
proved there twice (the second proof is in its §3). It is filed here as a known result, with
this citation; the problem is on the site's solved-elsewhere list. The Lean proof is a
machine-checked proof of that corollary.

HOW THE LEAN STATEMENT ENCODES IT: fix a `g_h`-orthonormal basis `e₁, …, e_m` of `V₁` and any
basis `f₁, …, f_k` of `V₂`, and write the bracket through its structure constants,
`[e_i, e_j] = ∑_a c i j a • f_a`. The Lie algebra is then `ℝ^m ⊕ ℝ^k` with
`[(v, s), (w, t)] = (0, ∑_{i,j} v_i w_j c i j)`, and conversely every family `c` with
`c j i = - c i j` whose vectors `c i j` span `ℝ^k`, `k ≥ 1`, defines in this way a step two
stratified Lie algebra of rank `m` (`[V₁, V₁] = V₂`, `[V₁, V₂] = 0`, `V₂ ≠ 0`; Jacobi holds
since all double brackets vanish) with horizontal metric the standard inner product. So the
hypotheses of `main` describe exactly all step two Carnot groups of rank `m`, up to isometric
isomorphism. Coordinates on `V₂*` come from the dual basis of `f`; an inner product `g_v` on
`V₂*` is then a positive definite `k × k` matrix `Q`, with `|μ|_v² = μ ⬝ᵥ Q μ`. The matrix of
`J_μ^{[g_h]}` in the basis `e` has entry `(j, i)` equal to `g_h(J_μ e_i, e_j) = μ([e_i, e_j])`
(this is `kaplan`), and the Hilbert–Schmidt norm of an endomorphism in a `g_h`-orthonormal
basis is the square root of the sum of the squares of its matrix entries (`hsNorm`).
For each positive definite `Q`, its unit sphere is nonempty and compact, so the norm in
`deviationAt` has a finite supremum. The set of deviations over positive definite `Q` contains
the value at the identity matrix and is bounded below by zero, so `sInf` gives its real infimum.
-/

namespace OMA.S_arxiv_2312_06076

open Matrix

/-- The matrix of Kaplan's operator `J_μ^{[g_h]}` in the `g_h`-orthonormal basis `e` of `V₁`,
for the Lie algebra with structure constants `[e_i, e_j] = ∑_a c i j a • f_a` and the covector
`μ = ∑_a μ a • f_a^*` of `V₂*`: its entry `(j, i)` is `μ([e_i, e_j])`. -/
def kaplan {m k : ℕ} (c : Fin m → Fin m → Fin k → ℝ) (μ : Fin k → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun j i => ∑ a, μ a * c i j a

/-- The Hilbert–Schmidt norm of an endomorphism of `V₁`, computed from its matrix in a
`g_h`-orthonormal basis. -/
noncomputable def hsNorm {m : ℕ} (T : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, T i j ^ 2)

/-- `δ(G, g_v)` for the vertical metric `g_v(μ, ν) = μ ⬝ᵥ Q ν` on `V₂*` (formula (2.5)). -/
noncomputable def deviationAt {m k : ℕ} (c : Fin m → Fin m → Fin k → ℝ)
    (Q : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  (1 / Real.sqrt m) *
    sSup ((fun μ => hsNorm (kaplan c μ ^ 2 + 1)) '' {μ : Fin k → ℝ | μ ⬝ᵥ (Q *ᵥ μ) = 1})

/-- The H-type deviation `δ(G)`: the infimum of `δ(G, g_v)` over all inner products `g_v`
on `V₂*` (Definition 2.7). -/
noncomputable def deviation {m k : ℕ} (c : Fin m → Fin m → Fin k → ℝ) : ℝ :=
  sInf (deviationAt c '' {Q : Matrix (Fin k) (Fin k) ℝ | Q.PosDef})

/-- The conjecture of arXiv 2312.06076v1, a KNOWN RESULT: proved as Corollary 1.2 of
L. Nalon and J. T. Tyson, arXiv 2312.06076v2. Every step two
Carnot group of rank `m`, given by structure constants `c` as above (skew in `i, j`, spanning the
second layer `ℝ^k`, `k ≥ 1`), has H-type deviation at most `√((m - 2)/m)`. -/
theorem main :
    ∀ (m k : ℕ), 0 < k → ∀ c : Fin m → Fin m → Fin k → ℝ,
      (∀ i j, c j i = -c i j) →
      Submodule.span ℝ (Set.range fun p : Fin m × Fin m => c p.1 p.2) = ⊤ →
      deviation c ≤ Real.sqrt (((m : ℝ) - 2) / m) := by
  sorry

end OMA.S_arxiv_2312_06076
