import OMAStatements.S_mo_114530
import Mathlib

/-!
Proof for mo-114530: the admitted set is convex (a projection of a polyhedron), while
`{x | ∑ |xᵢ| = 1}` contains `e₀` and `-e₀` but not their midpoint `0`. Concretely, from
witnesses `y₁`, `y₂` for `e₀` and `-e₀`, the point `(0, (y₁ + y₂)/2)` satisfies every
constraint, so `0` would be admitted.
-/

open OMA.S_mo_114530 in
theorem OMA.solution : type_of% @OMA.S_mo_114530.main := by
  intro n hn m S h
  set e : Fin n → ℝ := Pi.single ⟨0, hn⟩ 1 with he
  have hmem : ∀ s : ℝ, |s| = 1 → s • e ∈ S.feasibleX := by
    intro s hs
    rw [h]
    show ∑ i, |(s • e) i| = 1
    rw [Finset.sum_eq_single ⟨0, hn⟩]
    · simp [he, hs]
    · intro b _ hb; simp [he, Pi.single_apply, hb]
    · intro hc; exact absurd (Finset.mem_univ _) hc
  obtain ⟨y1, h1i, h1e⟩ := hmem 1 (by norm_num)
  obtain ⟨y2, h2i, h2e⟩ := hmem (-1) (by norm_num)
  have h0 : (0 : Fin n → ℝ) ∈ S.feasibleX := by
    refine ⟨(1 / 2 : ℝ) • (y1 + y2), fun i => ?_, fun j => ?_⟩
    · have a1 := h1i i
      have a2 := h2i i
      simp only [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_zero, Pi.smul_apply,
        Pi.add_apply, Pi.zero_apply, smul_eq_mul, one_smul, neg_smul, Matrix.mulVec_neg,
        Pi.neg_apply] at a1 a2 ⊢
      linarith
    · have a1 := h1e j
      have a2 := h2e j
      simp only [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_zero, Pi.smul_apply,
        Pi.add_apply, Pi.zero_apply, smul_eq_mul, one_smul, neg_smul, Matrix.mulVec_neg,
        Pi.neg_apply] at a1 a2 ⊢
      linarith
  rw [h] at h0
  have : ∑ i, |(0 : Fin n → ℝ) i| = 1 := h0
  simp at this
