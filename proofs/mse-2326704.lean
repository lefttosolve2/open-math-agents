import OMAStatements.S_mse_2326704
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2326704.main := by
  intro a b c d e h
  have key : ∀ x : ℕ, ¬ 5 ∣ x → x ^ 5 % 25 = 1 ∨ x ^ 5 % 25 = 7 ∨ x ^ 5 % 25 = 18 ∨ x ^ 5 % 25 = 24 := by
    intro x hx
    have h1 : x % 25 < 25 := Nat.mod_lt _ (by norm_num)
    have h2 : ¬ 5 ∣ x % 25 := by omega
    rw [Nat.pow_mod]
    generalize x % 25 = r at h1 h2 ⊢
    interval_cases r <;> first | omega | norm_num
  by_contra hne
  have ha : ¬ 5 ∣ a := fun h' => hne ((((h'.mul_right b).mul_right c).mul_right d).mul_right e)
  have hb : ¬ 5 ∣ b := fun h' => hne ((((h'.mul_left a).mul_right c).mul_right d).mul_right e)
  have hc : ¬ 5 ∣ c := fun h' => hne (((h'.mul_left (a * b)).mul_right d).mul_right e)
  have hd : ¬ 5 ∣ d := fun h' => hne ((h'.mul_left (a * b * c)).mul_right e)
  have he : ¬ 5 ∣ e := fun h' => hne (h'.mul_left (a * b * c * d))
  have ka := key a ha
  have kb := key b hb
  have kc := key c hc
  have kd := key d hd
  have ke := key e he
  clear key ha hb hc hd he hne
  omega
