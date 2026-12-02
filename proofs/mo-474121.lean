import OMAStatements.S_mo_474121
import Mathlib

open OMA.S_mo_474121 Set

/-- The rectangular path: right, up, left, down. -/
def OMA.P474121 : Fin 4 → Fin 2 → ℝ := ![![1, 0], ![0, 1], ![-1, 0], ![0, -1]]

theorem OMA.f1474121 (a : Fin 2 → ℝ) :
    (∑ i, ∑ j, |levelTwo OMA.P474121 a i j|) = 2 * |a 0 * a 1| := by
  simp [levelTwo, OMA.P474121, Fin.sum_univ_four, Fin.sum_univ_two, Finset.sum_filter]
  rw [show ((2 : ℝ)⁻¹ + -1 + 2⁻¹) = 0 by norm_num, abs_zero]
  ring

theorem OMA.f2474121 (a : Fin 2 → ℝ) :
    twoNormSq (levelTwo OMA.P474121 a) = 2 * (a 0 * a 1) ^ 2 := by
  simp [twoNormSq, levelTwo, OMA.P474121, Fin.sum_univ_four, Fin.sum_univ_two, Finset.sum_filter]
  rw [show ((2 : ℝ)⁻¹ + -1 + 2⁻¹) = 0 by norm_num]
  ring

theorem OMA.sqrt474121 {d : ℕ} (w : Fin d → ℝ) :
    Real.sqrt (∑ i, (w i) ^ 2) = ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin d))‖ := by
  rw [EuclideanSpace.norm_eq]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_474121.main := by
  refine ⟨fun d p => ⟨⟨convex_univ, fun x _ y _ s t hs ht hst => ?_⟩,
    ⟨convex_univ, fun x _ y _ s t hs ht hst => ?_⟩⟩, OMA.P474121, ?_, ?_⟩
  · show (∑ i, |levelOne p (s • x + t • y) i|)
      ≤ s • (∑ i, |levelOne p x i|) + t • (∑ i, |levelOne p y i|)
    rw [smul_eq_mul, smul_eq_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have e : levelOne p (s • x + t • y) i = s * levelOne p x i + t * levelOne p y i := by
      simp only [levelOne, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
  · show Real.sqrt (oneNormSq (levelOne p (s • x + t • y)))
      ≤ s • Real.sqrt (oneNormSq (levelOne p x)) + t • Real.sqrt (oneNormSq (levelOne p y))
    unfold oneNormSq
    rw [OMA.sqrt474121, OMA.sqrt474121, OMA.sqrt474121]
    have e : levelOne p (s • x + t • y) = s • levelOne p x + t • levelOne p y := by
      funext i
      simp only [levelOne, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e, WithLp.toLp_add, WithLp.toLp_smul, WithLp.toLp_smul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]
    simp only [smul_eq_mul]
    exact le_refl _
  · intro h
    have h1 := h.2 (mem_univ (![1, 0] : Fin 2 → ℝ)) (mem_univ (![0, 1] : Fin 2 → ℝ))
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    simp only [OMA.f1474121] at h1
    norm_num at h1
  · intro h
    have h1 := h.2 (mem_univ (![1, 0] : Fin 2 → ℝ)) (mem_univ (![0, 1] : Fin 2 → ℝ))
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    simp only [OMA.f2474121] at h1
    norm_num at h1
    exact absurd h1 (not_le.2 (Real.sqrt_pos.2 (by norm_num)))
