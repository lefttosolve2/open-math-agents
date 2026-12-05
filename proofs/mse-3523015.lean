import OMAStatements.S_mse_3523015
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3523015.main := by
  intro a b c h hcb
  obtain rfl : c = b + 1 := by omega
  have ha2 : a ^ 2 = 2 * b + 1 := by
    have hz : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = ((b : ℤ) + 1) ^ 2 := by exact_mod_cast h
    have : (a : ℤ) ^ 2 = 2 * b + 1 := by linear_combination hz
    exact_mod_cast this
  have hodd : Odd a := by
    rcases Nat.even_or_odd a with ⟨k, rfl⟩ | ho
    · exfalso
      ring_nf at ha2
      omega
    · exact ho
  obtain ⟨k, rfl⟩ := hodd
  have hb : b = 2 * (k * (k + 1)) := by
    ring_nf at ha2 ⊢
    omega
  obtain ⟨t, ht⟩ := Nat.even_mul_succ_self k
  have hb4 : b = 4 * t := by rw [hb, ht]; ring
  refine ⟨⟨k, rfl⟩, ⟨t, hb4⟩, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  have hb1 : (b : ZMod (b + 1)) = -1 := by
    have h0 : ((b + 1 : ℕ) : ZMod (b + 1)) = 0 := ZMod.natCast_self _
    push_cast at h0
    linear_combination h0
  have ha2' : (2 * (k : ZMod (b + 1)) + 1) ^ 2 = -1 := by
    have := congrArg (fun m : ℕ => (m : ZMod (b + 1))) ha2
    push_cast at this
    rw [this, hb1]
    ring
  have e1 : (2 * (k : ZMod (b + 1)) + 1) ^ b = 1 := by
    calc (2 * (k : ZMod (b + 1)) + 1) ^ b = (2 * (k : ZMod (b + 1)) + 1) ^ (2 * (2 * t)) := by
          rw [← show b = 2 * (2 * t) by omega]
      _ = ((2 * (k : ZMod (b + 1)) + 1) ^ 2) ^ (2 * t) := by rw [pow_mul]
      _ = 1 := by rw [ha2', pow_mul]; norm_num
  have e2 : (b : ZMod (b + 1)) ^ (2 * k + 1) = -1 := by
    rw [hb1]
    exact Odd.neg_one_pow ⟨k, rfl⟩
  rw [e1, e2]
  ring
