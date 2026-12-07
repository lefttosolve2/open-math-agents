import OMAReductions.R_oeis_a047949_R1_H2_R1

-- Step oeis-a047949.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a047949.R1.H2.R1
-- Credit: @manolosake
-- H1 := ∀ n : ℕ, 2 ≤ n → 1001 < n → n ≤ 1501 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m)

-- Find two distinct primes around each midpoint using only displacements from 1 to 120.
private theorem positiveOffsets (n : ℕ) (lo : 1002 ≤ n) (hi : n ≤ 1501) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 120 ∧ (n-d).Prime ∧ (n+d).Prime := by
  let codes : List ℕ := [
    11, 6, 27, 8, 15, 24, 11, 12, 39, 2, 21, 36, 5, 6, 3, 4,
    21, 42, 1, 12, 9, 10, 15, 6, 5, 6, 75, 10, 9, 18, 1, 36,
    15, 4, 3, 24, 25, 30, 9, 8, 9, 60, 5, 6, 15, 14, 15, 102,
    1, 12, 39, 34, 15, 6, 5, 6, 39, 10, 9, 30, 1, 24, 33, 4,
    3, 36, 19, 18, 21, 20, 21, 24, 13, 12, 15, 14, 9, 18, 11, 12,
    21, 14, 33, 24, 17, 36, 75, 2, 3, 60, 1, 24, 3, 2, 27, 6,
    5, 30, 3, 8, 15, 6, 13, 12, 3, 10, 15, 78, 7, 18, 51, 4,
    117, 66, 7, 54, 69, 10, 3, 30, 29, 6, 27, 28, 3, 24, 25, 42,
    21, 22, 39, 30, 17, 18, 27, 14, 15, 42, 11, 12, 39, 20, 27, 36,
    17, 24, 39, 32, 21, 42, 1, 60, 63, 26, 93, 6, 5, 42, 57, 10,
    9, 54, 67, 36, 15, 4, 45, 18, 17, 42, 9, 20, 57, 12, 5, 24,
    15, 8, 51, 78, 11, 30, 3, 32, 15, 6, 25, 60, 3, 10, 21, 30,
    7, 42, 33, 4, 81, 18, 13, 30, 15, 10, 33, 12, 25, 6, 15, 8,
    39, 18, 11, 84, 63, 2, 15, 66, 5, 18, 3, 8, 9, 6, 7, 12,
    3, 4, 75, 48, 1, 18, 45, 4, 3, 42, 13, 66, 21, 10, 9, 18,
    41, 6, 15, 14, 33, 30, 11, 48, 27, 28, 39, 24, 5, 24, 27, 20,
    21, 30, 23, 30, 39, 14, 15, 36, 17, 30, 9, 10, 21, 12, 35, 24,
    15, 16, 27, 84, 1, 42, 3, 2, 45, 6, 5, 6, 3, 4, 9, 12,
    1, 12, 9, 4, 3, 6, 5, 6, 9, 2, 3, 18, 1, 24, 3, 2,
    15, 120, 11, 12, 9, 8, 9, 6, 7, 12, 57, 10, 81, 42, 1, 108,
    39, 4, 3, 36, 35, 96, 39, 32, 51, 30, 29, 96, 27, 32, 45, 30,
    35, 42, 21, 20, 39, 24, 17, 54, 27, 20, 51, 60, 23, 30, 75, 46,
    27, 54, 53, 66, 51, 40, 39, 72, 61, 36, 3, 44, 63, 6, 41, 78,
    3, 10, 51, 54, 7, 48, 57, 4, 51, 60, 19, 78, 99, 16, 63, 24,
    13, 60, 21, 62, 9, 18, 31, 66, 33, 14, 75, 30, 25, 72, 27, 28,
    21, 30, 5, 24, 33, 26, 81, 42, 29, 12, 39, 14, 15, 96, 7, 36,
    9, 10, 39, 12, 49, 24, 15, 2, 3, 54, 1, 30, 3, 2, 51, 6,
    5, 12, 3, 10, 9, 12, 7, 12, 9, 4, 15, 6, 7, 24, 39, 2,
    3, 42, 1, 6, 27, 4, 3, 24, 25, 12, 21, 10, 9, 24, 17, 6,
    15, 14, 15, 18, 11, 12, 21, 14, 15, 24, 5, 6, 45, 8, 9, 30,
    1, 60, 3, 2, 3, 6, 1, 42, 3, 2, 39, 6, 5, 36, 3, 14,
    45, 12, 11, 30]
  let : (p : ℕ) → Decidable (Nat.Prime p) := Nat.decidablePrime'
  have checked : (List.range 500).all (fun i =>
      let m := 1002 + i
      let code := codes.getD i 0
      decide (0 < code ∧ code ≤ 120 ∧ (m-code).Prime ∧ (m+code).Prime)) = true := by
    unfold codes
    decide +kernel
  have h := List.all_eq_true.mp checked (n - 1002) (List.mem_range.mpr (by omega))
  dsimp only at h
  rw [decide_eq_true_eq, show 1002 + (n - 1002) = n by omega] at h
  exact ⟨_, h⟩

-- Requiring the two primes to be distinct makes this uniform bound optimal.
private theorem lowerBound (d : ℕ) (hd : 0 < d) (hlt : d < 120) :
    ¬ ((1307-d).Prime ∧ (1307+d).Prime) := by
  let : (p : ℕ) → Decidable (Nat.Prime p) := Nat.decidablePrime'
  have h : (List.range 120).all (fun j =>
      decide (0 < j → ¬ ((1307-j).Prime ∧ (1307+j).Prime))) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h d (List.mem_range.mpr hlt)) hd

theorem OMA.solution : OMA.R_oeis_a047949_R1_H2_R1.H1 := by
  intro n _ lo hi
  obtain ⟨d, _, h, p, q⟩ := positiveOffsets n lo hi
  exact ⟨d, by omega, p, q⟩
