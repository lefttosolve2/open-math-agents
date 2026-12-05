import OMAReductions.R_mo_350448_R1_H2_R1
import Mathlib.Tactic
-- Step mo-350448.R1.H2.R1.H1: hypothesis H1 of reduction mo-350448.R1.H2.R1
-- Credit: @ehsanmok
-- Take c = 1/sqrt K: from |G| <= K Sid^2 we get sqrt |G| <= sqrt K * Sid, i.e. c sqrt |G| <= Sid.

open OMA.S_mo_350448

theorem OMA.solution : OMA.R_mo_350448_R1_H2_R1.H1 := by
  rintro ⟨K, hK, hb⟩
  have hKpos : (0 : ℝ) < Real.sqrt K := Real.sqrt_pos.mpr (by exact_mod_cast hK)
  refine ⟨1 / Real.sqrt K, one_div_pos.mpr hKpos, fun G _ _ hG => ?_⟩
  have h' : (Fintype.card G : ℝ) ≤ (K : ℝ) * (Sid G : ℝ) ^ 2 := by exact_mod_cast hb G hG
  have hsq : (K : ℝ) * (Sid G : ℝ) ^ 2 = (Real.sqrt K * (Sid G : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  rw [hsq] at h'
  have hs : Real.sqrt (Fintype.card G) ≤ Real.sqrt K * (Sid G : ℝ) :=
    (Real.sqrt_le_sqrt h').trans_eq (Real.sqrt_sq (by positivity))
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hKpos]
  linarith [mul_comm (Real.sqrt K) (Sid G : ℝ)]
