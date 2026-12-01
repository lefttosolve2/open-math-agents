import OMAStatements.S_oeis_a224217
import Mathlib

namespace OMA.A224217proof

theorem thm : type_of% @OMA.S_oeis_a224217.main := by
  intro b hp
  have hn : 9 ≤ b ^ 2 + 4 * b + 9 := by omega
  have hb : b = 6 * (b / 6) + b % 6 := (Nat.div_add_mod b 6).symm
  have hr : b % 6 < 6 := Nat.mod_lt _ (by norm_num)
  generalize b / 6 = q at hb
  generalize b % 6 = r at hb hr ⊢
  subst hb
  interval_cases r
  · have := hp.eq_one_or_self_of_dvd 3 ⟨12 * q ^ 2 + 8 * q + 3, by ring⟩
    omega
  · have := hp.eq_one_or_self_of_dvd 2 ⟨18 * q ^ 2 + 18 * q + 7, by ring⟩
    omega
  · have := hp.eq_one_or_self_of_dvd 3 ⟨12 * q ^ 2 + 16 * q + 7, by ring⟩
    omega
  · have := hp.eq_one_or_self_of_dvd 2 ⟨18 * q ^ 2 + 30 * q + 15, by ring⟩
    omega
  · rfl
  · have := hp.eq_one_or_self_of_dvd 2 ⟨18 * q ^ 2 + 42 * q + 27, by ring⟩
    omega

end OMA.A224217proof

theorem OMA.solution : type_of% @OMA.S_oeis_a224217.main := OMA.A224217proof.thm
