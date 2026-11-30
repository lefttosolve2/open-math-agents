import OMAStatements.S_oeis_a364414
import Mathlib

open OMA.S_oeis_a364414

namespace OMA.A364414Proof
lemma small21 : isA364414 21 := by
  norm_num [isA364414, a364639Row, srsRowLen, a237591, srsLegTail, List.range_succ]

set_option maxHeartbeats 4000000 in
lemma small (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 20) : ¬ isA364414 n := by
  interval_cases n <;> norm_num [isA364414, a364639Row, srsRowLen, a237591, srsLegTail, List.range_succ] <;> simp

lemma tail_eq (j k : ℕ) (h1 : 1 ≤ k) (h2 : k * (k + 1) ≤ 2 * j) :
    srsLegTail j k = (2 * (j + 1) - k * (k + 1) + 2 * k - 1) / (2 * k) := if_pos ⟨h1, h2⟩

lemma rowlen (n : ℕ) (hn : 21 ≤ n) : 6 ≤ srsRowLen n := by
  unfold srsRowLen
  have : 13 ≤ Nat.sqrt (8 * n + 1) := Nat.le_sqrt.2 (by omega)
  omega

lemma T_eq (n k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ 5) (hn : 22 ≤ n) :
    a237591 n k - a237591 (n - 1) k =
      (((2 * (n + 1) - k * (k + 1) + 2 * k - 1) / (2 * k) -
        (2 * (n + 1) - (k + 1) * (k + 1 + 1) + 2 * (k + 1) - 1) / (2 * (k + 1)) : ℕ) : ℤ) -
      (((2 * (n - 1 + 1) - k * (k + 1) + 2 * k - 1) / (2 * k) -
        (2 * (n - 1 + 1) - (k + 1) * (k + 1 + 1) + 2 * (k + 1) - 1) / (2 * (k + 1)) : ℕ) : ℤ) := by
  have r1 := rowlen n (by omega)
  have r2 := rowlen (n - 1) (by omega)
  have m1 : k * (k + 1) ≤ 30 := Nat.mul_le_mul hk (show k + 1 ≤ 6 by omega)
  have m2 : (k + 1) * (k + 1 + 1) ≤ 42 := Nat.mul_le_mul (show k + 1 ≤ 6 by omega) (show k + 1 + 1 ≤ 7 by omega)
  unfold a237591
  rw [if_pos ⟨hk1, by omega⟩, if_pos ⟨hk1, by omega⟩,
    tail_eq n k hk1 (by omega), tail_eq n (k + 1) (by omega) (by omega),
    tail_eq (n - 1) k hk1 (by omega), tail_eq (n - 1) (k + 1) (by omega) (by omega)]

lemma take5 (n : ℕ) (hn : 22 ≤ n) : (a364639Row n).take 5 =
    [a237591 n 1 - a237591 (n - 1) 1, a237591 n 2 - a237591 (n - 1) 2,
     a237591 n 3 - a237591 (n - 1) 3, a237591 n 4 - a237591 (n - 1) 4,
     a237591 n 5 - a237591 (n - 1) 5] := by
  have r1 := rowlen n (by omega)
  unfold a364639Row
  rw [← List.map_take, List.take_range, show min 5 (srsRowLen n) = 5 by omega]
  simp [List.range_succ]

lemma big (n : ℕ) (hn : 22 ≤ n) :
    isA364414 n ↔ (n % 30 = 3 ∨ n % 30 = 9 ∨ n % 30 = 21 ∨ n % 30 = 27) := by
  unfold isA364414
  rw [take5 n hn, T_eq n 1 le_rfl (by norm_num) hn, T_eq n 2 (by norm_num) (by norm_num) hn,
    T_eq n 3 (by norm_num) (by norm_num) hn, T_eq n 4 (by norm_num) (by norm_num) hn,
    T_eq n 5 (by norm_num) (by norm_num) hn]
  simp only [List.cons.injEq, and_true]
  constructor
  · rintro ⟨-, h1, h2, h3, h4, h5⟩
    omega
  · intro h
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

lemma widths (n : ℕ) (h6 : n % 6 = 3) (h5 : n % 10 ≠ 5) :
    srsLegWidth n 1 = 1 ∧ srsLegWidth n 2 = 0 ∧ srsLegWidth n 3 = 1 ∧
      srsLegWidth n 4 = 1 ∧ srsLegWidth n 5 = 1 ∧ srsLegWidth n 6 = 0 := by
  simp only [srsLegWidth, Finset.sum_Icc_succ_top (show 1 ≤ 1 + 1 by norm_num),
    Finset.sum_Icc_succ_top (show 1 ≤ 2 + 1 by norm_num), Finset.sum_Icc_succ_top (show 1 ≤ 3 + 1 by norm_num),
    Finset.sum_Icc_succ_top (show 1 ≤ 4 + 1 by norm_num), Finset.sum_Icc_succ_top (show 1 ≤ 5 + 1 by norm_num)]
  simp [a237048, Nat.dvd_iff_mod_eq_zero]
  omega

theorem X :
    ∀ n : ℕ, 1 ≤ n →
      (isA364414 n ↔ (9 < n ∧ (n % 30 = 3 ∨ n % 30 = 9 ∨ n % 30 = 21 ∨ n % 30 = 27))) ∧
      (isA364414 n ↔ (9 < n ∧ n % 6 = 3 ∧ n % 10 ≠ 5)) ∧
      (isA364414 n →
        6 ≤ srsRowLen n ∧
        srsLegWidth n 1 = 1 ∧ srsLegWidth n 2 = 0 ∧ srsLegWidth n 3 = 1 ∧
        srsLegWidth n 4 = 1 ∧ srsLegWidth n 5 = 1 ∧ srsLegWidth n 6 = 0) := by
  intro n hn
  have key : isA364414 n ↔ (9 < n ∧ (n % 30 = 3 ∨ n % 30 = 9 ∨ n % 30 = 21 ∨ n % 30 = 27)) := by
    rcases Nat.lt_or_ge n 21 with h | h
    · have := small n hn (by omega)
      constructor
      · intro h'; exact absurd h' this
      · intro h'; omega
    · rcases h.lt_or_eq with h' | h'
      · rw [big n h']; omega
      · subst h'; exact ⟨fun _ => by omega, fun _ => small21⟩
  refine ⟨key, ?_, ?_⟩
  · rw [key]; omega
  · intro h
    have := key.1 h
    exact ⟨rowlen n (by omega), widths n (by omega) (by omega)⟩

end OMA.A364414Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a364414.main := OMA.A364414Proof.X
