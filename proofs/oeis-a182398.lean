import OMAStatements.S_oeis_a182398
import Mathlib

namespace OMA.S_oeis_a182398

/-- Modulo 13, an exponent congruent to 6 modulo 12 can be replaced by 6. -/
theorem pow_red (x : ZMod 13) (r : ℕ) : x ^ (12 * r + 6) = x ^ 6 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have h : ∀ y : ZMod 13, y ^ 18 = y ^ 6 := by decide
    rw [show 12 * (r + 1) + 6 = (12 * r + 6) + 12 by ring, pow_add, ih, ← pow_add]
    exact h x

/-- The sixth powers of 1, ..., 13q sum to 0 modulo 13. -/
theorem block (q : ℕ) :
    ∑ k ∈ Finset.range (13 * q), ((k + 1 : ℕ) : ZMod 13) ^ 6 = 0 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 13 * (q + 1) = 13 * q + 13 by ring, Finset.sum_range_add, ih, zero_add]
    have : ∀ j : ℕ, ((13 * q + j + 1 : ℕ) : ZMod 13) = ((j + 1 : ℕ) : ZMod 13) := by
      intro j
      push_cast
      rw [show ((13 : ZMod 13)) = 0 by decide]
      ring
    simp only [this]
    decide

theorem key (q r : ℕ) :
    ((∑ k ∈ Finset.Icc 1 (13 * q), k ^ (12 * r + 6) : ℕ) : ZMod 13) = 0 := by
  have h : Finset.Icc 1 (13 * q) = (Finset.range (13 * q)).map ⟨(· + 1), add_left_injective 1⟩ := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨x - 1, by omega, by omega⟩
    · rintro ⟨y, hy, rfl⟩
      omega
  rw [h, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  rw [Nat.cast_sum]
  simp only [Nat.cast_pow, pow_red]
  exact block q

theorem s5 : s 5 = 3263442 := by decide

end OMA.S_oeis_a182398

open OMA.S_oeis_a182398 in
/-- The claim fails at n = 5: 2 * (s 5 / 2) = 3263442 = 13 * 251034 = 12 * 271953 + 6, and the
power sum is divisible by 13, so its residue modulo 3263442 cannot be 1. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a182398.main) := by
  intro h
  have h5 := h 5 (by norm_num)
  rw [s5, a, show 2 * (3263442 / 2) = 13 * 251034 by norm_num] at h5
  have hk := key 251034 271953
  rw [show 12 * 271953 + 6 = 13 * 251034 by norm_num] at hk
  generalize (∑ k ∈ Finset.Icc 1 (13 * 251034), k ^ (13 * 251034)) = S at h5 hk
  have hd : 13 ∣ S := (ZMod.natCast_eq_zero_iff S 13).1 hk
  omega
