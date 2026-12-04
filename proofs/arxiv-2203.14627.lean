import OMAStatements.S_arxiv_2203_14627
import Mathlib

/-!
If the coefficients sum to one then `a 0 = 1 - ∑ a (i + 1)`, and
`∑ a i • r i = r 0 + ∑ a (i + 1) • (r (i + 1) - r 0)`. So an affine combination with coefficients
`a` is the parametrised point with `w i = a (i + 1)`, and conversely the parameters `w` come from
the coefficients `(1 - ∑ w, w)`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_14627.main := by
  intro m n r
  have key : ∀ a : Fin (m + 1) → ℝ, (∑ i, a i) = 1 →
      ∑ i, a i • r i = r 0 + ∑ i : Fin m, a i.succ • (r i.succ - r 0) := by
    intro a ha
    rw [Fin.sum_univ_succ] at ha
    have ha0 : a 0 = 1 - ∑ i : Fin m, a i.succ := by linarith
    rw [Fin.sum_univ_succ, ha0]
    simp only [smul_sub, Finset.sum_sub_distrib, sub_smul, one_smul, ← Finset.sum_smul]
    abel
  ext v
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨fun i => a i.succ, ?_⟩
    show ‖r 0 + ∑ i : Fin m, a i.succ • (r i.succ - r 0)‖ = ‖∑ i, a i • r i‖
    rw [key a ha]
  · rintro ⟨w, rfl⟩
    have hsum : ∑ i, (Fin.cons (1 - ∑ i, w i) w : Fin (m + 1) → ℝ) i = 1 := by
      rw [Fin.sum_univ_succ]
      simp
    refine ⟨Fin.cons (1 - ∑ i, w i) w, hsum, ?_⟩
    show ‖r 0 + ∑ i, w i • (r i.succ - r 0)‖
      = ‖∑ i, (Fin.cons (1 - ∑ i, w i) w : Fin (m + 1) → ℝ) i • r i‖
    rw [key _ hsum]
    simp
