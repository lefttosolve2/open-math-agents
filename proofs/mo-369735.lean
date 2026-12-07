import OMAStatements.S_mo_369735
import Mathlib

namespace OMA.S_mo_369735

theorem oddSum_eq (k : ℕ) : oddSum k = k ^ 2 := by
  induction k with
  | zero => simp [oddSum]
  | succ k ih =>
      simp only [oddSum, Finset.sum_range_succ] at *
      rw [ih]
      ring

end OMA.S_mo_369735

theorem OMA.solution : type_of% @OMA.S_mo_369735.main := by
  open OMA.S_mo_369735 in
  constructor
  · intro n
    apply Nat.findGreatest_eq_iff.mpr
    refine ⟨Nat.sqrt_le_self n, ?_, ?_⟩
    · intro _
      simpa [oddSum_eq] using Nat.sqrt_le' n
    · intro k hk _ hk'
      have : k ≤ Nat.sqrt n := Nat.le_sqrt'.2 (by simpa [oddSum_eq] using hk')
      omega
  · intro n d
    rw [← Real.nat_floor_real_sqrt_eq_nat_sqrt]
    congr 1
    push_cast
    rw [Real.sqrt_mul (by positivity : (0:ℝ) ≤ n)]
    have he : (100 : ℝ) ^ d = ((10 : ℝ) ^ d) ^ 2 := by
      rw [← pow_mul]
      convert (show ((10 : ℝ) ^ 2) ^ d = _ by rw [← pow_mul]) using 1 <;> ring_nf
    rw [he, Real.sqrt_sq (by positivity)]
