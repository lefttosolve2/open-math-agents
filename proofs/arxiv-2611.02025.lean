import OMAStatements.S_arxiv_2611_02025
import Mathlib

open OMA.S_arxiv_2611_02025

namespace OMA.P_arxiv_2611_02025
end OMA.P_arxiv_2611_02025

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_02025.main := by
  intro ε hε a
  have ha : 0 < a := Real.sqrt_pos.mpr (by linarith)
  set s := Real.sqrt 2 with hs_def
  have hs2 : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : 0 < s := by positivity
  have hs1 : 1 < s := by nlinarith
  have hz1 : (a / s) ^ 2 = a ^ 2 / 2 := by rw [div_pow, hs2]
  have has : a / s + a / s = s * a := by
    field_simp; nlinarith
  have hsq : Real.sqrt (a ^ 2 - (a / s) ^ 2) = a / s := by
    rw [hz1, show a ^ 2 - a ^ 2 / 2 = (a / s) ^ 2 by rw [hz1]; ring]
    exact Real.sqrt_sq (by positivity)
  have hΦ : Φ₁ a (a / s) = s * a := by
    simp only [Φ₁]; rw [hsq, has]
  have hF : F a (a / s) (a / s) = s * a := by
    simp only [F]
    rw [hz1, show a ^ 2 - a ^ 2 / 2 - a ^ 2 / 2 = 0 by ring, max_self, zero_div, add_zero, has]
  refine ⟨⟨⟨a / s, by simp only [Set.mem_Ici]; positivity, hF⟩, ?_⟩, hF,
    ⟨⟨a / s, ⟨by positivity, ?_⟩, hΦ⟩, ?_⟩, hΦ⟩
  · rintro _ ⟨z, hz, rfl⟩
    simp only [Set.mem_Ici] at hz
    simp only [F]
    rw [hz1]
    have h3 : a / s = s * a / 2 := by field_simp; nlinarith [hs2]
    by_cases h1 : a ^ 2 / 2 ≤ z ^ 2
    · rw [max_eq_right (by linarith)]
      have : a / s ≤ z :=
        (pow_le_pow_iff_left₀ (by positivity) hz two_ne_zero).mp (by rw [hz1]; exact h1)
      simp; linarith
    · push Not at h1
      have hzlt : z < a / s :=
        (pow_lt_pow_iff_left₀ hz (by positivity) two_ne_zero).mp (by rw [hz1]; exact h1)
      rw [max_eq_left (by linarith)]
      by_cases h2 : a / 2 ≤ z
      · have hz0 : 0 < z := by linarith
        rw [max_eq_left h2]
        have e : (a ^ 2 - a ^ 2 / 2 - z ^ 2) / z = a ^ 2 / (2 * z) - z := by
          field_simp; ring
        rw [e]
        have hsz : s * z < a := by rw [lt_div_iff₀ hs, mul_comm] at hzlt; exact hzlt
        have h4 : s * a / 2 ≤ a ^ 2 / (2 * z) := by
          rw [le_div_iff₀ (by positivity)]; nlinarith
        linarith
      · push Not at h2
        rw [max_eq_right h2.le]
        have e : (a ^ 2 - a ^ 2 / 2 - z ^ 2) / (a / 2) = a - 2 * z ^ 2 / a := by
          field_simp; ring
        rw [e]
        have h5 : 0 ≤ z - 2 * z ^ 2 / a := by
          rw [show z - 2 * z ^ 2 / a = z * (a - 2 * z) / a by field_simp]
          exact div_nonneg (mul_nonneg hz (by linarith)) ha.le
        have hs2' : s < 2 := by nlinarith
        nlinarith
  · exact div_le_self ha.le hs1.le
  · rintro _ ⟨z, ⟨hz0, hza⟩, rfl⟩
    simp only [Φ₁]
    have hnn : 0 ≤ a ^ 2 - z ^ 2 := by nlinarith
    have hw := Real.sq_sqrt hnn
    have hw0 := Real.sqrt_nonneg (a ^ 2 - z ^ 2)
    nlinarith [sq_nonneg (z - Real.sqrt (a ^ 2 - z ^ 2)), mul_pos hs ha]
