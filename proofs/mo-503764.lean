import OMAStatements.S_mo_503764
import Mathlib

/-! Modulo `p` each `k^(p-1)` with `1 ≤ k < p` is `1` (Fermat), so the sum is `1 + (p - 1) = p`. -/

theorem OMA.solution : type_of% @OMA.S_mo_503764.main := by
  intro p hp
  haveI := Fact.mk hp
  apply Nat.mod_eq_zero_of_dvd
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  have h : ∀ k ∈ Finset.Ico 1 p, ((k : ZMod p)) ^ (p - 1) = 1 := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    apply ZMod.pow_card_sub_one_eq_one
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
  rw [Finset.sum_congr rfl h, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
  have : (1 : ZMod p) + ((p - 1 : ℕ) : ZMod p) = ((1 + (p - 1) : ℕ) : ZMod p) := by push_cast; ring
  rw [this, show 1 + (p - 1) = p by have := hp.two_le; omega, ZMod.natCast_self]
