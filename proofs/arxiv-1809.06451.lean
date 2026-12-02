import OMAStatements.S_arxiv_1809_06451
import Mathlib

namespace OMAHelp

open OMA.S_arxiv_1809_06451

lemma rw_target (q k : ℝ) (hq : 3 ≤ q) (hk : q ≤ k) :
    target q k = (1 - 1 / q) * (k ^ 2 / (k ^ 2 - 2 * k + q - 1)) := by
  have hk0 : 0 < k := by linarith
  have hD : 0 < k ^ 2 - 2 * k + q - 1 := by nlinarith
  unfold target
  have hD' : k - (k - q + 1) / k - 1 = (k ^ 2 - 2 * k + q - 1) / k := by
    field_simp; ring
  rw [hD']
  field_simp

end OMAHelp

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_06451.main := by
  intro q hq
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Set.mem_Ici] at hx hy
    rw [OMAHelp.rw_target _ _ hq3 hx, OMAHelp.rw_target _ _ hq3 hy]
    have hc : 0 < 1 - 1 / (q : ℝ) := by
      have : 1 / (q : ℝ) < 1 := by rw [div_lt_one] <;> linarith
      linarith
    apply mul_lt_mul_of_pos_left _ hc
    have hDx : 0 < x ^ 2 - 2 * x + q - 1 := by nlinarith
    have hDy : 0 < y ^ 2 - 2 * y + q - 1 := by nlinarith
    rw [div_lt_div_iff₀ hDy hDx]
    have key : x ^ 2 * (y ^ 2 - 2 * y + q - 1) - y ^ 2 * (x ^ 2 - 2 * x + q - 1)
        = (y - x) * (x * (y - q + 1) + y * (x - q + 1)) := by ring
    have h1 : 0 < y - x := by linarith
    have h2 : 0 < x * (y - q + 1) + y * (x - q + 1) := by nlinarith
    nlinarith [mul_pos h1 h2]
  · unfold OMA.S_arxiv_1809_06451.target
    have hq0 : (q : ℝ) ≠ 0 := by positivity
    have hD : (q : ℝ) ^ 2 - q - 1 ≠ 0 := by nlinarith
    have hD2 : (q : ℝ) - ((q : ℝ) - q + 1) / q - 1 = ((q : ℝ) ^ 2 - q - 1) / q := by
      rw [sub_self, zero_add]
      field_simp
      ring
    rw [hD2, div_div_eq_mul_div, one_add_div hD, div_self hq0, div_eq_div_iff hD hD]
    ring
