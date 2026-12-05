import OMAStatements.S_mse_3100189
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3100189.main := by
  intro k h1 h2 hp
  rcases Nat.lt_or_ge k 2 with hk | hk
  · obtain rfl : k = 1 := by omega
    haveI : Fact (Nat.Prime 101) := ⟨by norm_num⟩
    have hw : ((Nat.factorial 100 : ℕ) : ZMod 101) = -1 := ZMod.wilsons_lemma (p := 101)
    have hd : 101 ∣ Nat.factorial 100 + 1 := by
      apply (ZMod.natCast_eq_zero_iff _ 101).mp
      push_cast
      rw [hw]
      ring
    have he := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp hd
    have hl : 100 < Nat.factorial 100 := Nat.lt_factorial_self (by norm_num)
    omega
  · have hd : k ∣ Nat.factorial 100 + k := dvd_add (Nat.dvd_factorial (by omega) h2) dvd_rfl
    rcases hp.eq_one_or_self_of_dvd k hd with h | h
    · omega
    · have := Nat.factorial_pos 100
      omega
