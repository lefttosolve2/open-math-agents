import OMAStatements.S_mse_3131506
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3131506.main := by
  refine ⟨?_, ?_⟩
  · intro n a b ha hb hab
    have ha2 := ha.two_le
    have hb2 := hb.two_le
    rcases le_total a b with h | h
    · refine ⟨b, hb, by omega, by omega, fun hn => ?_⟩
      rcases Nat.lt_or_ge n b with h1 | h1
      · exact h1
      · exfalso
        have e : b = n := by omega
        exact hn (e ▸ hb)
    · refine ⟨a, ha, by omega, by omega, fun hn => ?_⟩
      rcases Nat.lt_or_ge n a with h1 | h1
      · exact h1
      · exfalso
        have e : a = n := by omega
        exact hn (e ▸ ha)
  · intro n p q r hn h1 h2 h3 h4 hr hs
    have hpr : p < r := lt_trans h2 h3
    have hq : q ≤ r := by
      by_contra hc
      exact hs r hpr (by omega) hr
    have hn2 : 0 < n ^ 2 := by positivity
    calc q * n ^ 2 ≤ r * n ^ 2 := Nat.mul_le_mul_right _ hq
      _ < (n + 2) ^ 2 * n ^ 2 := by nlinarith [h4, hn2]
      _ ≤ (n + 2) ^ 2 * p := Nat.mul_le_mul_left _ h1
      _ = p * (n + 2) ^ 2 := Nat.mul_comm _ _
