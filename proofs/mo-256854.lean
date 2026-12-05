import OMAStatements.S_mo_256854
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_256854.main := by
  intro x y h
  have hz : (3 * y) * (3 * y) = ((9*x^5 - 54*x^3 + 2*x^2 - 27*x : ℤ) : ℚ) := by
    push_cast
    linear_combination 9 * h
  have hden : ((3 * y) * (3 * y)).den = 1 := by
    rw [hz]; exact Rat.den_intCast _
  rw [Rat.mul_self_den] at hden
  have hd1 : (3 * y).den = 1 := by
    have hpos := (3 * y).den_pos
    nlinarith
  have hzm : (((3 * y).num : ℤ) : ℚ) = 3 * y := Rat.coe_int_num_of_den_eq_one hd1
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (m : ℚ) = 3 * y := ⟨_, hzm⟩
  rw [← hm] at hz
  have hmz : m * m = 9*x^5 - 54*x^3 + 2*x^2 - 27*x := by exact_mod_cast hz
  have h3 : ((m : ℤ) : ZMod 3)^2 = 2 * ((x : ℤ) : ZMod 3)^2 := by
    have hc := congrArg (Int.cast : ℤ → ZMod 3) hmz
    push_cast at hc
    have e9 : (9 : ZMod 3) = 0 := by decide
    have e54 : (54 : ZMod 3) = 0 := by decide
    have e27 : (27 : ZMod 3) = 0 := by decide
    rw [e9, e54, e27] at hc
    rw [pow_two, hc]
    ring
  have key : ∀ a b : ZMod 3, a^2 = 2 * b^2 → b = 0 := by decide
  have hx0 : ((x : ℤ) : ZMod 3) = 0 := key _ _ h3
  have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd x 3).mp hx0
  exact_mod_cast hdvd
