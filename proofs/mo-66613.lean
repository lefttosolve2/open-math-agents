import OMAStatements.S_mo_66613
import Mathlib

namespace OMA66613

theorem P_bounds (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ 4 * x * (1 - x) ∧ 4 * x * (1 - x) ≤ 1 := by
  obtain ⟨h0, h1⟩ := hx
  constructor
  · have : 0 ≤ 1 - x := by linarith
    positivity
  · nlinarith [sq_nonneg (2 * x - 1)]

theorem solution_aux : ∀ (ε : ℝ) (hε : 0 < ε) (m : ℕ),
    ∃ H : ℝ → ℝ, ContDiff ℝ ⊤ H ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ H x ∧ H x ≤ ε) ∧
      (∃ F : ℝ → ℝ, ContDiff ℝ ⊤ F ∧ ∀ x, H x = (4*x*(1-x))^m * F x) ∧
      deriv H (1/2) > Real.sqrt 2 / 2 := by
  intro ε hε m
  set F : ℝ → ℝ := fun x => ε / 2 * (1 + Real.sin (2 / ε * (x - 1 / 2))) with hF
  have hFc : ContDiff ℝ ⊤ F := by
    rw [hF]
    exact contDiff_const.mul (contDiff_const.add
      (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))))
  have hFb : ∀ x, 0 ≤ F x ∧ F x ≤ ε := by
    intro x
    have h1 := Real.neg_one_le_sin (2 / ε * (x - 1 / 2))
    have h2 := Real.sin_le_one (2 / ε * (x - 1 / 2))
    simp only [hF]
    constructor <;> nlinarith
  refine ⟨fun x => (4*x*(1-x))^m * F x, ?_, ?_, ⟨F, hFc, fun x => rfl⟩, ?_⟩
  · exact ((contDiff_const.mul contDiff_id).mul (contDiff_const.sub contDiff_id)).pow m |>.mul hFc
  · intro x hx
    obtain ⟨hp0, hp1⟩ := P_bounds x hx
    obtain ⟨hf0, hf1⟩ := hFb x
    have hm0 : 0 ≤ (4 * x * (1 - x)) ^ m := pow_nonneg hp0 m
    have hm1 : (4 * x * (1 - x)) ^ m ≤ 1 := pow_le_one₀ hp0 hp1
    constructor
    · exact mul_nonneg hm0 hf0
    · calc (4 * x * (1 - x)) ^ m * F x ≤ 1 * F x := mul_le_mul_of_nonneg_right hm1 hf0
        _ = F x := one_mul _
        _ ≤ ε := hf1
  · have hP : HasDerivAt (fun x : ℝ => 4 * x * (1 - x)) (4 * 1 * (1 - 1 / 2) + 4 * (1 / 2) * (0 - 1)) (1 / 2) :=
      ((hasDerivAt_id (1 / 2 : ℝ)).const_mul 4).mul ((hasDerivAt_const (1 / 2 : ℝ) (1 : ℝ)).sub (hasDerivAt_id _))
    have hPm : HasDerivAt (fun x : ℝ => (4 * x * (1 - x)) ^ m)
        (↑m * (4 * (1 / 2) * (1 - 1 / 2)) ^ (m - 1) * (4 * 1 * (1 - 1 / 2) + 4 * (1 / 2) * (0 - 1)))
        (1 / 2) := hP.pow m
    have hin : HasDerivAt (fun x : ℝ => 2 / ε * (x - 1 / 2)) (2 / ε * (1 - 0)) (1 / 2) :=
      ((hasDerivAt_id (1 / 2 : ℝ)).sub (hasDerivAt_const _ (1 / 2 : ℝ))).const_mul (2 / ε)
    have hsin := hin.sin
    have hFd : HasDerivAt F (ε / 2 * (0 + Real.cos (2 / ε * (1 / 2 - 1 / 2)) * (2 / ε * (1 - 0)))) (1 / 2) :=
      ((hasDerivAt_const (1 / 2 : ℝ) (1 : ℝ)).add hsin).const_mul (ε / 2)
    have hH : HasDerivAt (fun x : ℝ => (4 * x * (1 - x)) ^ m * F x) _ (1 / 2) := hPm.mul hFd
    rw [hH.deriv]
    have hs : Real.sqrt 2 < 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    norm_num
    field_simp
    linarith

end OMA66613

theorem OMA.solution : type_of% @OMA.S_mo_66613.main := OMA66613.solution_aux
