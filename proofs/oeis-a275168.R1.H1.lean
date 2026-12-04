import OMAReductions.R_oeis_a275168_R1
import Mathlib

/-!
The set of represented numbers is built as a bit mask: the mask of squares, then the union of its
shifts by 3 y ^ 2, then by cubes. A general lemma describes the bits of such a union of shifts.
The kernel checks that the low bits of the mask together with the bits of the 150 listed
exceptions fill every position up to 182842 and that no listed bit lies in the mask. The set in
the statement is therefore the finite set of listed exceptions.
-/

namespace A275168Bounded

/-- The union of the shifts of `S` by `f 0, ..., f (k - 1)`. -/
private def orShift (S : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => orShift S f k ||| (S <<< f k)

private theorem testBit_orShift (S : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    ∀ k, (orShift S f k).testBit n = true ↔
      ∃ i, i < k ∧ f i ≤ n ∧ S.testBit (n - f i) = true
  | 0 => by simp [orShift]
  | k + 1 => by
    rw [orShift, Nat.testBit_lor, Bool.or_eq_true, testBit_orShift S f n k, Nat.testBit_shiftLeft]
    simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
    constructor
    · rintro (⟨i, hi, h⟩ | h)
      · exact ⟨i, by omega, h⟩
      · exact ⟨k, by omega, h⟩
    · rintro ⟨i, hi, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | rfl
      · exact Or.inl ⟨i, h', h⟩
      · exact Or.inr h

private theorem testBit_one_iff (m : ℕ) : Nat.testBit 1 m = true ↔ m = 0 := by
  rw [show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow]
  simp [eq_comm]

private def S1 : ℕ := orShift 1 (fun z => z ^ 2) 428
private def S2 : ℕ := orShift S1 (fun y => 3 * y ^ 2) 247
private def S3 : ℕ := orShift S2 (fun x => x ^ 3) 57

private def L : List ℕ := [
  6, 18, 23, 41, 42, 59, 78, 86, 96, 114, 115, 123, 142, 187, 195, 205, 213, 214, 240, 261, 262,
  266, 303, 322, 329, 330, 383, 423, 478, 501, 510, 581, 610, 618, 642, 682, 690, 698, 761, 774,
  807, 865, 870, 906, 959, 963, 990, 1206, 1222, 1230, 1234, 1302, 1312, 1314, 1320, 1346, 1411,
  1697, 1706, 1781, 1896, 2067, 2086, 2111, 2130, 2194, 2310, 2427, 2446, 2571, 2607, 2656, 2688,
  2706, 2762, 2886, 2903, 3066, 3274, 3390, 3750, 3930, 3966, 4174, 4272, 4290, 4446, 4570, 4758,
  4778, 4866, 5155, 5315, 5478, 5713, 5920, 6270, 6334, 6602, 6622, 6944, 7146, 7179, 7187, 7242,
  7773, 7854, 7926, 8070, 8530, 8658, 9041, 9635, 10278, 10710, 11022, 11115, 11418, 12633, 13410,
  13982, 14082, 14290, 15874, 16126, 16315, 16434, 18730, 19670, 19998, 20606, 23562, 25730, 30094,
  30282, 32118, 37886, 44510, 47842, 49029, 51198, 51810, 55590, 60270, 61206, 70286, 78486,
  100266, 137490, 182842]

private def mask : List ℕ → ℕ
  | [] => 0
  | e :: t => 2 ^ e ||| mask t

private theorem testBit_mask (n : ℕ) : ∀ l : List ℕ, (mask l).testBit n = true ↔ n ∈ l
  | [] => by simp [mask]
  | e :: t => by
    rw [mask, Nat.testBit_lor, Bool.or_eq_true, Nat.testBit_two_pow, testBit_mask n t]
    simp [eq_comm]

private def M : ℕ := 2 ^ 182843

private theorem M_eq : M = 2 ^ 182843 := rfl

private theorem check : (S3 % M) ||| mask L = M - 1 ∧ S3 &&& mask L = 0 := by
  decide +kernel

private theorem L_range : ∀ e ∈ L, 0 < e ∧ e ≤ 182842 := by decide +kernel

private theorem L_nodup : L.Nodup := by decide +kernel

private theorem L_len : L.length = 150 := by decide +kernel

private theorem L_last : 182842 ∈ L := by decide +kernel

private theorem low_bit (x m N n : ℕ) (hm : m = 2 ^ N) (hn : n < N) :
    (x % m).testBit n = x.testBit n := by
  subst hm
  rw [Nat.testBit_mod_two_pow]
  simp [hn]

private theorem full_bit (m N n : ℕ) (hm : m = 2 ^ N) (hn : n < N) :
    (m - 1).testBit n = true := by
  subst hm
  rw [Nat.testBit_two_pow_sub_one]
  simp [hn]

private theorem pow_bound {x n B : ℕ} (k : ℕ) (hk : k ≠ 0) (h : x ^ k ≤ n) (hB : n < B ^ k) :
    x < B := by
  by_contra hx
  exact absurd (lt_of_le_of_lt ((Nat.pow_le_pow_left (Nat.le_of_not_lt hx) k).trans h) hB)
    (lt_irrefl _)

private theorem bit_iff (n : ℕ) (hn : n ≤ 182842) :
    S3.testBit n = true ↔ ∃ x y z : ℕ, n = x ^ 3 + 3 * y ^ 2 + z ^ 2 := by
  simp only [S3, S2, S1, testBit_orShift, testBit_one_iff]
  constructor
  · rintro ⟨x, -, hx, y, -, hy, z, -, hz, h⟩
    exact ⟨x, y, z, by omega⟩
  · rintro ⟨x, y, z, rfl⟩
    have hz : z < 428 := pow_bound 2 (by norm_num) (show z ^ 2 ≤ 182842 by omega) (by norm_num)
    have hy : y < 247 := pow_bound 2 (by norm_num) (show y ^ 2 ≤ 60947 by omega) (by norm_num)
    have hx : x < 57 := pow_bound 3 (by norm_num) (show x ^ 3 ≤ 182842 by omega) (by norm_num)
    exact ⟨x, hx, by omega, y, hy, by omega, z, hz, by omega, by omega⟩

private theorem exc_iff (n : ℕ) (hn : n ≤ 182842) :
    (¬ ∃ x y z : ℕ, n = x ^ 3 + 3 * y ^ 2 + z ^ 2) ↔ n ∈ L := by
  rw [← bit_iff n hn, ← testBit_mask n L]
  have h1 : ((S3 % M) ||| mask L).testBit n = true := by
    rw [check.1]
    exact full_bit M 182843 n M_eq (by omega)
  have h2 : (S3 &&& mask L).testBit n = false := by
    rw [check.2]
    exact Nat.zero_testBit n
  rw [Nat.testBit_lor, low_bit S3 M 182843 n M_eq (by omega)] at h1
  rw [Nat.testBit_land] at h2
  revert h1 h2
  cases S3.testBit n <;> cases (mask L).testBit n <;> simp

end A275168Bounded

open A275168Bounded in
theorem OMA.solution : OMA.R_oeis_a275168_R1.H1 := by
  refine ⟨?_, (exc_iff 182842 le_rfl).mpr L_last⟩
  have hset : {n : ℕ | 0 < n ∧ n ≤ 182842 ∧ ¬ ∃ x y z : ℕ, n = x ^ 3 + 3 * y ^ 2 + z ^ 2} =
      (↑L.toFinset : Set ℕ) := by
    ext n
    simp only [Set.mem_setOf_eq, Finset.mem_coe, List.mem_toFinset]
    constructor
    · rintro ⟨-, hn, h⟩
      exact (exc_iff n hn).mp h
    · intro h
      obtain ⟨h0, hn⟩ := L_range n h
      exact ⟨h0, hn, (exc_iff n hn).mpr h⟩
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup L_nodup, L_len]
