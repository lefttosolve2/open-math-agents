import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
import Mathlib

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro p hp h4 h3
  have := Fact.mk hp
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hp3 : p ≠ 3 := by
    rintro rfl
    norm_num at h3
  have h30 : ((3 : ℕ) : ZMod p) ≠ 0 := by
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h)
  have hns : ¬ IsSquare ((3 : ℕ) : ZMod p) := by
    rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h4 (by norm_num : (3 : ℕ) ≠ 2)]
    rintro ⟨r, hr⟩
    have hv : r.val < 3 := ZMod.val_lt r
    have hr' : ((p : ℕ) : ZMod 3) = ((r.val * r.val : ℕ) : ZMod 3) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val]
      exact hr
    rw [ZMod.natCast_eq_natCast_iff', h3] at hr'
    generalize r.val = k at hv hr'
    interval_cases k <;> first | omega | simp at hr'
  have h30' : (3 : ZMod p) ≠ 0 := by exact_mod_cast h30
  rcases ZMod.pow_div_two_eq_neg_one_or_one p h30' with h | h
  · exfalso
    apply hns
    have hsq := (ZMod.euler_criterion p h30').mpr h
    exact_mod_cast hsq
  · exact h
