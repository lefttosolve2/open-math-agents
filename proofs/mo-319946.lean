import OMAStatements.S_mo_319946
import Mathlib

open OMA.S_mo_319946

noncomputable def OMA.gfun {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖x‖ ^ 2 / 2 - inner ℝ x a

theorem OMA.gfun_uc {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) :
    IsUniformlyConvex (2 : ℝ) 1 (OMA.gfun a) := by
  intro x x' α _
  unfold OMA.gfun
  rw [Real.rpow_two]
  have h1 : ‖α • x + (1 - α) • x'‖ ^ 2 = α ^ 2 * ‖x‖ ^ 2 + 2 * (α * (1 - α)) * inner ℝ x x'
      + (1 - α) ^ 2 * ‖x'‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
    ring
  have h2 := norm_sub_sq_real x x'
  have h3 : inner ℝ (α • x + (1 - α) • x') a = α * inner ℝ x a + (1 - α) * inner ℝ x' a := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  rw [h1, h2, h3]
  nlinarith

theorem OMA.gfun_conj {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) :
    fenchelConjugate (OMA.gfun a) = fun y => ‖y + a‖ ^ 2 / 2 := by
  funext y
  unfold fenchelConjugate
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨y + a, ?_⟩
    simp only [OMA.gfun]
    have h1 := real_inner_self_eq_norm_sq (y + a)
    have h2 : inner ℝ (y + a) (y + a) = inner ℝ (y + a) y + inner ℝ (y + a) a :=
      inner_add_right _ _ _
    linarith
  · rintro _ ⟨x, rfl⟩
    simp only [OMA.gfun]
    have h := norm_sub_sq_real x (y + a)
    have h' : inner ℝ x (y + a) = inner ℝ x y + inner ℝ x a := inner_add_right _ _ _
    nlinarith [sq_nonneg ‖x - (y + a)‖]

theorem OMA.grad_shift {d : ℕ} (a z : EuclideanSpace ℝ (Fin d)) :
    gradient (fun y => ‖y + a‖ ^ 2 / 2) z = z + a := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  have h : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => y + a)
      (ContinuousLinearMap.id ℝ _) z := (hasFDerivAt_id z).add_const a
  have h2 := HasFDerivAt.mul_const (HasFDerivAt.norm_sq h) (1 / 2 : ℝ)
  have hf : (fun y : EuclideanSpace ℝ (Fin d) => ‖y + a‖ ^ 2 / 2) =
      fun y => ‖y + a‖ ^ 2 * (1 / 2) := by
    funext y
    ring
  rw [hf]
  refine h2.congr_fderiv ?_
  ext w
  simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_319946.main) := by
  intro hmain
  obtain ⟨c, _, hc⟩ := hmain 1 2 1 le_rfl one_pos
  set e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1 with he_def
  have he : ‖e‖ = 1 := by simp [he_def]
  have hbound : ∀ x : EuclideanSpace ℝ (Fin 1), |OMA.gfun 0 x - OMA.gfun e x| ≤ 1 * ‖x‖ := by
    intro x
    simp only [OMA.gfun, inner_zero_right]
    have := abs_real_inner_le_norm x e
    rw [he] at this
    have h' : ‖x‖ ^ 2 / 2 - 0 - (‖x‖ ^ 2 / 2 - inner ℝ x e) = inner ℝ x e := by ring
    rw [h']
    linarith
  have key := hc (OMA.gfun 0) (OMA.gfun e) 1 (OMA.gfun_uc 0) (OMA.gfun_uc e) one_pos hbound 0
  rw [OMA.gfun_conj, OMA.gfun_conj, OMA.grad_shift, OMA.grad_shift] at key
  simp [he] at key
  linarith
