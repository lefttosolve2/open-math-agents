import OMAStatements.S_mo_319946
import Mathlib

/-!
Disproof for mo-319946: in `ℝ¹` with `q = 2`, `β = 1`, `ε = 1`, take `f₁ x = ‖x‖²/2` and
`f₂ x = ‖x‖²/2 − ⟪e, x⟫`. Both are uniformly convex (equality for `‖·‖²/2`), `|f₁ − f₂| ≤ ‖x‖`,
`f₁* y = ‖y‖²/2` and `f₂* y = ‖y + e‖²/2`, so at `y = 0` the gradients are `0` and `e`, while the
right-hand side `c ε ‖0‖` is `0`.
-/

namespace OMA.P_mo_319946

open OMA.S_mo_319946

abbrev E := EuclideanSpace ℝ (Fin 1)

theorem conj_eq (z : E) :
    sSup (Set.range fun x : E => inner ℝ x z - ‖x‖ ^ 2 / 2) = ‖z‖ ^ 2 / 2 := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨z, ?_⟩, ?_⟩
  · simp only
    rw [real_inner_self_eq_norm_sq]
    ring
  · rintro _ ⟨x, rfl⟩
    have := norm_sub_sq_real x z
    nlinarith [sq_nonneg ‖x - z‖]

theorem unif (g : E → ℝ) (hg : ∀ x, g x = ‖x‖ ^ 2 / 2 - inner ℝ (EuclideanSpace.single 0 1 : E) x
      ∨ g x = ‖x‖ ^ 2 / 2) (hlin : (∀ x, g x = ‖x‖ ^ 2 / 2) ∨
      (∀ x, g x = ‖x‖ ^ 2 / 2 - inner ℝ (EuclideanSpace.single 0 1 : E) x)) :
    IsUniformlyConvex 2 1 g := by
  intro x x' α _
  rw [Real.rpow_two]
  have key : ‖α • x + (1 - α) • x'‖ ^ 2 =
      α * ‖x‖ ^ 2 + (1 - α) * ‖x'‖ ^ 2 - α * (1 - α) * ‖x - x'‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      inner_sub_left, inner_sub_right, real_inner_comm x x', RCLike.conj_to_real]
    ring
  rcases hlin with h | h
  · rw [h, h, h, key]
    linarith
  · rw [h, h, h, key, inner_add_right, inner_smul_right, inner_smul_right]
    linarith

end OMA.P_mo_319946

open OMA.S_mo_319946 OMA.P_mo_319946 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_319946.main) := by
  intro h
  obtain ⟨c, hc, hmain⟩ := h 1 2 1 le_rfl one_pos
  set e : E := EuclideanSpace.single 0 1 with he
  have hen : ‖e‖ = 1 := by simp [he]
  let f₁ : E → ℝ := fun x => ‖x‖ ^ 2 / 2
  let f₂ : E → ℝ := fun x => ‖x‖ ^ 2 / 2 - inner ℝ e x
  have hu1 : IsUniformlyConvex 2 1 f₁ := unif f₁ (fun x => Or.inr rfl) (Or.inl fun x => rfl)
  have hu2 : IsUniformlyConvex 2 1 f₂ := unif f₂ (fun x => Or.inl rfl) (Or.inr fun x => rfl)
  have hdiff : ∀ x : E, |f₁ x - f₂ x| ≤ 1 * ‖x‖ := by
    intro x
    simp only [f₁, f₂, sub_sub_cancel, one_mul]
    have := abs_real_inner_le_norm e x
    rw [hen, one_mul] at this
    exact this
  have hg1 : fenchelConjugate f₁ = fun y => ‖y‖ ^ 2 / 2 := by
    funext y
    exact conj_eq y
  have hg2 : fenchelConjugate f₂ = fun y => ‖y + e‖ ^ 2 / 2 := by
    funext y
    unfold fenchelConjugate
    rw [← conj_eq (y + e)]
    congr 1
    ext t
    simp only [Set.mem_range, f₂, inner_add_right, real_inner_comm e]
    constructor <;> rintro ⟨x, hx⟩ <;> exact ⟨x, by rw [← hx]; ring⟩
  have d1 : HasGradientAt (fenchelConjugate f₁) 0 0 := by
    rw [hg1, hasGradientAt_iff_hasFDerivAt]
    have h0 : HasFDerivAt (fun x : E => ‖id x‖ ^ 2) _ (0 : E) := (hasFDerivAt_id (0 : E)).norm_sq
    have := h0.mul_const (1 / 2 : ℝ)
    have ef : (fun y : E => ‖y‖ ^ 2 / 2) = fun y => ‖id y‖ ^ 2 * (1 / 2) := by
      funext y; simp only [id]; ring
    rw [ef]
    refine this.congr_fderiv ?_
    ext v
    simp
  have d2 : HasGradientAt (fenchelConjugate f₂) e 0 := by
    rw [hg2, hasGradientAt_iff_hasFDerivAt]
    have h0 : HasFDerivAt (fun x : E => ‖id x + e‖ ^ 2) _ (0 : E) :=
      ((hasFDerivAt_id (0 : E)).add_const e).norm_sq
    have := h0.mul_const (1 / 2 : ℝ)
    have ef : (fun y : E => ‖y + e‖ ^ 2 / 2) = fun y => ‖id y + e‖ ^ 2 * (1 / 2) := by
      funext y; simp only [id]; ring
    rw [ef]
    refine this.congr_fderiv ?_
    ext v
    simp [InnerProductSpace.toDual_apply_apply]
  have := hmain f₁ f₂ 1 hu1 hu2 one_pos hdiff 0
  rw [d1.gradient, d2.gradient, norm_zero, mul_zero, zero_sub, norm_neg, hen] at this
  linarith
