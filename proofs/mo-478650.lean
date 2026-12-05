import OMAStatements.S_mo_478650
import Mathlib
open OMA.S_mo_478650
open MeasureTheory Set
namespace OMAAux_S_mo_478650

theorem main_aux : ¬ (∃ μ : ℝ, ∀ x : ℝ, 0 ≤ x →
      ∫ y in Ioi (0 : ℝ), Real.exp (-(x + y) ^ 2 / 2) * Real.exp (-y ^ 2 / 2) =
        μ * Real.exp (-x ^ 2 / 2)) := by
  rintro ⟨μ, h⟩
  have h0 := h 0 le_rfl
  have h1 := h 1 zero_le_one
  have e0 : (fun y : ℝ => Real.exp (-(0 + y) ^ 2 / 2) * Real.exp (-y ^ 2 / 2))
      = fun y => Real.exp (-y^2) := by
    funext y
    rw [← Real.exp_add]
    congr 1; ring
  have e1 : (fun y : ℝ => Real.exp (-(1 + y) ^ 2 / 2) * Real.exp (-y ^ 2 / 2))
      = fun y => Real.exp (-1/2) * (Real.exp (-y^2) * Real.exp (-y)) := by
    funext y
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  rw [e0] at h0
  rw [e1, integral_const_mul] at h1
  have e2 : (-1 : ℝ)^2 = 1 := by norm_num
  have hμ0 : ∫ y in Ioi (0:ℝ), Real.exp (-y^2) = μ := by
    rw [h0]; simp
  have hμ1 : ∫ y in Ioi (0:ℝ), Real.exp (-y^2) * Real.exp (-y) = μ := by
    have : μ * Real.exp (-1 ^ 2 / 2) = Real.exp (-1/2) * μ := by
      rw [mul_comm]; norm_num
    rw [this] at h1
    exact mul_left_cancel₀ (Real.exp_ne_zero _) h1
  have hi : IntegrableOn (fun y : ℝ => Real.exp (-y^2)) (Ioi 0) := by
    have := (integrable_exp_neg_mul_sq (b := 1) one_pos).integrableOn (s := Ioi (0:ℝ))
    simpa using this
  have hi2 : IntegrableOn (fun y : ℝ => Real.exp (-y^2) * Real.exp (-y)) (Ioi 0) := by
    refine Integrable.mono' hi (by fun_prop) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun y hy => ?_)
    have hy' : (0:ℝ) < y := hy
    rw [Real.norm_of_nonneg (by positivity)]
    calc Real.exp (-y^2) * Real.exp (-y) ≤ Real.exp (-y^2) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          exact Real.exp_le_one_iff.2 (by linarith)
      _ = _ := mul_one _
  have hpos : 0 < ∫ y in Ioi (0:ℝ), (Real.exp (-y^2) - Real.exp (-y^2) * Real.exp (-y)) := by
    have hnn : ∀ y ∈ Ioi (0:ℝ), 0 < Real.exp (-y^2) - Real.exp (-y^2) * Real.exp (-y) := by
      intro y hy
      have hy' : (0:ℝ) < y := hy
      have : Real.exp (-y) < 1 := Real.exp_lt_one_iff.2 (by linarith)
      have := mul_lt_mul_of_pos_left this (Real.exp_pos (-y^2))
      linarith
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · have : Function.support (fun y : ℝ => Real.exp (-y^2) - Real.exp (-y^2) * Real.exp (-y)) ∩ Ioi 0
          = Ioi 0 := by
        ext y
        constructor
        · exact fun h => h.2
        · exact fun hy => ⟨(hnn y hy).ne', hy⟩
      rw [this, Real.volume_Ioi]
      exact ENNReal.zero_lt_top
    · exact (ae_restrict_iff' measurableSet_Ioi).2
        (Filter.Eventually.of_forall fun y hy => (hnn y hy).le)
    · exact hi.sub hi2
  rw [integral_sub hi hi2, hμ0, hμ1] at hpos
  linarith
end OMAAux_S_mo_478650

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478650.main) := by exact @OMAAux_S_mo_478650.main_aux
