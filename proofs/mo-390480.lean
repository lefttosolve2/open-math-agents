import OMAStatements.S_mo_390480
import Mathlib

namespace P11j0R390480
open OMA.S_mo_390480


theorem mainP : ∀ p g : ℕ, p.Prime → ¬ p ∣ g → ∀ n : ℕ, a p g (n + (p - 1)) = a p g n := by
  intro p g hp hpg n
  haveI := Fact.mk hp
  have hg : (g : ZMod p) ≠ 0 := by
    intro h
    apply hpg
    have : ((g : ℕ) : ZMod p) = ((0 : ℕ) : ZMod p) := by simpa using h
    rw [ZMod.natCast_eq_natCast_iff'] at this
    exact Nat.dvd_of_mod_eq_zero (by simpa using this)
  have key : g ^ (n + (p - 1)) % p = g ^ n % p := by
    rw [← ZMod.natCast_eq_natCast_iff']
    push_cast
    rw [pow_add, ZMod.pow_card_sub_one_eq_one hg, mul_one]
  unfold a
  rw [key]

end P11j0R390480

theorem OMA.solution : type_of% @OMA.S_mo_390480.main := P11j0R390480.mainP
