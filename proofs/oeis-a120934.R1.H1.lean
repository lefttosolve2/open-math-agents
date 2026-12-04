import OMAReductions.R_oeis_a120934_R1
import Mathlib

-- Step oeis-a120934.R1.H1: hypothesis H1 of reduction oeis-a120934.R1
-- Credit: @YevhenDiachenko0
-- H1 := ∀ n, 1 ≤ n → n ≤ 3 → ∃ p, p prime ∧ primesInLogInterval p = n
--
-- Proof: witnesses p = 2, 11, 457. From 2.7 < e < 2.72 (Mathlib's 9-digit bounds):
-- ⌊log 2⌋ = 0, ⌊log 11⌋ = 2 (e² < 11 < e³) and ⌊log 457⌋ = 6 (e⁶ < 457 < e⁷), so the intervals
-- are [2, 2], [11, 13] and [457, 463], holding the primes {2}, {11, 13} and {457, 461, 463}.

namespace OMA.A120934R1H1

open OMA.S_oeis_a120934

lemma e_lo : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9

lemma e_hi : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)

lemma exp_nat (k : ℕ) : Real.exp k = Real.exp 1 ^ k := by
  rw [← Real.exp_nat_mul, mul_one]

/-- `⌊log x⌋₊ = k` from `e^k ≤ x < e^(k+1)`. -/
lemma floor_log (x : ℝ) (k : ℕ) (hx : 0 < x) (h1 : Real.exp 1 ^ k ≤ x)
    (h2 : x < Real.exp 1 ^ (k + 1)) : ⌊Real.log x⌋₊ = k := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [Nat.floor_eq_iff (le_trans hk ((Real.le_log_iff_exp_le hx).mpr (by rwa [exp_nat])))]
  refine ⟨(Real.le_log_iff_exp_le hx).mpr (by rwa [exp_nat]), ?_⟩
  rw [Real.log_lt_iff_lt_exp hx]
  have : ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
  rwa [this, exp_nat]

lemma fl2 : ⌊Real.log ((2 : ℕ) : ℝ)⌋₊ = 0 := by
  apply floor_log _ 0 (by norm_num) (by norm_num)
  have := e_lo
  push_cast
  linarith

lemma fl11 : ⌊Real.log ((11 : ℕ) : ℝ)⌋₊ = 2 := by
  have h0 : (0 : ℝ) ≤ Real.exp 1 := (Real.exp_pos 1).le
  apply floor_log _ 2 (by norm_num)
  · calc Real.exp 1 ^ 2 ≤ (2.72 : ℝ) ^ 2 := pow_le_pow_left₀ h0 e_hi.le 2
      _ ≤ ((11 : ℕ) : ℝ) := by norm_num
  · calc ((11 : ℕ) : ℝ) < (2.7 : ℝ) ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) e_lo.le 3

lemma fl457 : ⌊Real.log ((457 : ℕ) : ℝ)⌋₊ = 6 := by
  have h0 : (0 : ℝ) ≤ Real.exp 1 := (Real.exp_pos 1).le
  apply floor_log _ 6 (by norm_num)
  · calc Real.exp 1 ^ 6 ≤ (2.72 : ℝ) ^ 6 := pow_le_pow_left₀ h0 e_hi.le 6
      _ ≤ ((457 : ℕ) : ℝ) := by norm_num
  · calc ((457 : ℕ) : ℝ) < (2.7 : ℝ) ^ 7 := by norm_num
      _ ≤ Real.exp 1 ^ 7 := pow_le_pow_left₀ (by norm_num) e_lo.le 7

lemma c2 : primesInLogInterval 2 = 1 := by
  unfold primesInLogInterval
  rw [fl2]
  have : (Finset.Icc 2 (2 + 0)).filter Nat.Prime = {2} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, _⟩
      omega
    · rintro rfl
      exact ⟨⟨le_rfl, le_rfl⟩, Nat.prime_two⟩
  rw [this, Finset.card_singleton]

lemma c11 : primesInLogInterval 11 = 2 := by
  unfold primesInLogInterval
  rw [fl11]
  have : (Finset.Icc 11 (11 + 2)).filter Nat.Prime = {11, 13} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      interval_cases x <;> first | decide | (exfalso; norm_num at hp)
    · rintro (rfl | rfl) <;> norm_num
  rw [this]
  rfl

lemma c457 : primesInLogInterval 457 = 3 := by
  unfold primesInLogInterval
  rw [fl457]
  have : (Finset.Icc 457 (457 + 6)).filter Nat.Prime = {457, 461, 463} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      interval_cases x <;> first | decide | (exfalso; norm_num at hp)
    · rintro (rfl | rfl | rfl) <;> norm_num
  rw [this]
  rfl

end OMA.A120934R1H1

open OMA.A120934R1H1 in
theorem OMA.solution : OMA.R_oeis_a120934_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact ⟨2, Nat.prime_two, c2⟩
  · exact ⟨11, by norm_num, c11⟩
  · exact ⟨457, by norm_num, c457⟩
