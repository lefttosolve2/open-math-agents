import OMAReductions.R_Erdos349_erdos_349_variants_floor_3_halves_odd_R1
import Mathlib

namespace Erdos349Floor

private theorem fl32 (n : ℕ) : ⌊(3 / 2 : ℝ) ^ n⌋ = ((3 ^ n / 2 ^ n : ℕ) : ℤ) := by
  rw [Int.floor_eq_iff]
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have e : (3 / 2 : ℝ) ^ n = (3 : ℝ) ^ n / 2 ^ n := by rw [div_pow]
  rw [e]
  constructor
  · rw [le_div_iff₀ h2]
    have := Nat.div_mul_le_self (3 ^ n) (2 ^ n)
    have h : (((3 ^ n / 2 ^ n * 2 ^ n : ℕ)) : ℝ) ≤ ((3 ^ n : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h ⊢
    exact h
  · rw [div_lt_iff₀ h2]
    have := Nat.lt_div_mul_add (a := 3 ^ n) (b := 2 ^ n) (by positivity)
    have h : (((3 ^ n : ℕ)) : ℝ) < ((3 ^ n / 2 ^ n * 2 ^ n + 2 ^ n : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h ⊢
    first | (rw [add_mul, one_mul]; exact h) | nlinarith [h]

private theorem modsplit (n : ℕ) : 3 ^ n % 2 ^ (n + 1) = 3 ^ n % 2 ^ n + 2 ^ n * (3 ^ n / 2 ^ n % 2) := by
  rw [pow_succ, Nat.mod_mul]

end Erdos349Floor

open Erdos349Floor in
theorem OMA.solution : OMA.R_Erdos349_erdos_349_variants_floor_3_halves_odd_R1.H1 := by
  unfold OMA.R_Erdos349_erdos_349_variants_floor_3_halves_odd_R1.H1
  intro h
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨n, hn, hle⟩ := h (a + 1)
  refine ⟨n, ?_, by omega⟩
  show Odd ⌊(3 / 2 : ℝ) ^ n⌋
  rw [fl32, Int.odd_coe_nat, Nat.odd_iff]
  have hm := modsplit n
  have hlt : 3 ^ n % 2 ^ n < 2 ^ n := Nat.mod_lt _ (by positivity)
  rcases Nat.mod_two_eq_zero_or_one (3 ^ n / 2 ^ n) with h0 | h1
  · rw [h0] at hm; omega
  · exact h1
