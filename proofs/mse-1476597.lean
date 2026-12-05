import OMAStatements.S_mse_1476597
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1476597.main := by
  intro n hn
  constructor
  · intro h
    have h2 := h 2 (by norm_num)
    have h3 := h 3 (by norm_num)
    norm_num at h2 h3
    have h2' : n ∣ 33554430 := by exact_mod_cast h2
    have h3' : n ∣ 847288609440 := by exact_mod_cast h3
    have h4 := Nat.dvd_gcd h2' h3'
    norm_num at h4
    exact h4
  · intro h a _
    have key : ∀ q : ℕ, (∀ r : ZMod q, r ^ 25 - r = 0) → (q : ℤ) ∣ a ^ 25 - a := by
      intro q hq
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp
      push_cast
      exact hq _
    have d2 := key 2 (by decide)
    have d3 := key 3 (by decide)
    have d5 := key 5 (by decide)
    have d7 := key 7 (by decide)
    have d13 := key 13 (by decide)
    push_cast at d2 d3 d5 d7 d13
    have h2730 : (2730 : ℤ) ∣ a ^ 25 - a := by omega
    exact (Int.natCast_dvd_natCast.mpr h).trans (by exact_mod_cast h2730)
