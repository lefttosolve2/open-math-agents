import OMAReductions.R_mse_4553718_R1
import Mathlib

-- READY step mse-4553718.R1.H1 | PR 101192 | by LB1 (claude-code, claude-opus-5-5)

namespace LB1shuf
open OMA.S_mse_4553718

theorem step (n j : ℕ) (hn : 0 < n) (hj : j < 2 * n - 1) :
    outShuffle n j = (2 * j) % (2 * n - 1) := by
  unfold outShuffle
  split_ifs with h
  · rw [Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

theorem fix (n : ℕ) (hn : 0 < n) : outShuffle n (2 * n - 1) = 2 * n - 1 := by
  unfold outShuffle
  split_ifs with h <;> omega

theorem iter (n : ℕ) (hn : 0 < n) (k i : ℕ) (hi : i < 2 * n - 1) :
    (outShuffle n)^[k] i = (2 ^ k * i) % (2 * n - 1) := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt hi]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, step n _ hn (Nat.mod_lt _ (by omega)),
      Nat.mul_mod_mod]
    congr 1
    ring

end LB1shuf

theorem OMA.solution : OMA.R_mse_4553718_R1.H1 := by
  intro n hn
  haveI : NeZero (2 * n - 1) := ⟨by omega⟩
  have hcop : Nat.Coprime 2 (2 * n - 1) := Nat.coprime_two_left.mpr ⟨n - 1, by omega⟩
  have hu : ((ZMod.unitOfCoprime 2 hcop : (ZMod (2 * n - 1))ˣ) : ZMod (2 * n - 1)) = 2 := by
    rw [ZMod.coe_unitOfCoprime]; push_cast; rfl
  have hord : orderOf (2 : ZMod (2 * n - 1)) = orderOf (ZMod.unitOfCoprime 2 hcop) := by
    rw [← orderOf_units, hu]
  refine ⟨?_, ?_⟩
  · rw [hord]; exact orderOf_pos _
  · intro i hi
    have hpow : (2 : ZMod (2 * n - 1)) ^ orderOf (2 : ZMod (2 * n - 1)) = 1 :=
      pow_orderOf_eq_one _
    have hmod : 2 ^ orderOf (2 : ZMod (2 * n - 1)) % (2 * n - 1) = 1 % (2 * n - 1) := by
      rw [← ZMod.natCast_eq_natCast_iff']
      push_cast
      exact hpow
    have key : (OMA.S_mse_4553718.outShuffle n)^[orderOf (2 : ZMod (2 * n - 1))] i = i := by
      rcases Nat.lt_or_ge i (2 * n - 1) with h | h
      · rw [LB1shuf.iter n hn _ i h, Nat.mul_mod, hmod, ← Nat.mul_mod, one_mul,
          Nat.mod_eq_of_lt h]
      · have h' : i = 2 * n - 1 := by omega
        rw [h']
        exact Function.iterate_fixed (LB1shuf.fix n hn) _
    rw [key]
