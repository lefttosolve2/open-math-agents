import OMAStatements.S_mse_867413
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_867413.main := by
  intro p a b hp hp3 h
  haveI := Fact.mk hp
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hz : (a : ZMod p) ^ 2 + a * b + (b : ZMod p) ^ 2 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ 2 + a * b + b ^ 2) p).mpr h
    push_cast at this
    exact this
  have hb : (b : ZMod p) = 0 := by
    by_contra hb
    have hb' : (b : ZMod p) ≠ 0 := hb
    set x := (a : ZMod p) / b with hx
    have hx2 : x ^ 2 + x + 1 = 0 := by
      rw [hx]
      field_simp
      linear_combination hz
    have hx3 : x ^ 3 = 1 := by linear_combination (x - 1) * hx2
    have hx1 : x ≠ 1 := by
      intro h1
      rw [h1] at hx2
      have h3 : ((3 : ℤ) : ZMod p) = 0 := by
        push_cast
        linear_combination hx2
      have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd 3 p).mp h3
      have hp3' : p ∣ 3 := by exact_mod_cast hd
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hp3'
      omega
    have hord : orderOf x = 3 := orderOf_eq_prime hx3 hx1
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0] at hx3
      norm_num at hx3
    have hdvd := ZMod.orderOf_dvd_card_sub_one hx0
    rw [hord] at hdvd
    omega
  have ha : (a : ZMod p) = 0 := by
    rw [hb] at hz
    have h0 : (a : ZMod p) ^ 2 = 0 := by linear_combination hz
    exact (pow_eq_zero_iff two_ne_zero).mp h0
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha, (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb⟩
