import OMAReductions.R_oeis_a143226_R1_H2_R1

-- Step oeis-a143226.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a143226.R1.H2.R1
-- Credit: @manolosake
-- The parent reduction by @josephabickel includes H1_holds for its original range.
-- This independent certificate proves a stronger bound on a longer interval.

-- The offset is bounded by 58 through 1024. This is best possible at 873.
set_option maxHeartbeats 1200000 in
private theorem shortInterval (n : ℕ) (lo : 501 ≤ n) (hi : n ≤ 1024) :
    ∃ x : ℕ, 0 < x ∧ x ≤ 58 ∧ (n^2+x).Prime := by
  let codes : List ℕ := [
    2, 9, 4, 5, 18, 13, 4, 3, 18, 11, 6, 3, 2, 15, 6, 5,
    10, 19, 16, 7, 10, 23, 22, 3, 16, 31, 12, 17, 6, 9, 10, 3,
    4, 5, 18, 1, 14, 9, 6, 19, 12, 3, 10, 1, 24, 37, 4, 13,
    2, 7, 12, 5, 12, 3, 2, 1, 24, 7, 28, 3, 2, 7, 22, 7,
    12, 21, 20, 3, 6, 1, 16, 9, 2, 13, 16, 1, 4, 9, 8, 3,
    22, 7, 18, 1, 8, 15, 18, 5, 12, 49, 10, 39, 4, 1, 6, 45,
    32, 7, 10, 7, 10, 3, 2, 13, 4, 7, 4, 9, 2, 7, 6, 13,
    4, 15, 4, 3, 18, 13, 10, 3, 16, 3, 4, 5, 22, 3, 8, 9,
    16, 19, 10, 9, 14, 1, 16, 1, 12, 3, 16, 9, 18, 7, 12, 1,
    46, 1, 22, 17, 6, 37, 2, 3, 12, 1, 18, 7, 8, 15, 12, 19,
    36, 9, 4, 7, 4, 5, 4, 3, 8, 7, 16, 17, 24, 1, 2, 3,
    4, 7, 10, 1, 2, 9, 28, 11, 4, 1, 28, 7, 16, 1, 16, 7,
    38, 3, 6, 1, 10, 7, 2, 1, 16, 35, 4, 1, 16, 3, 4, 7,
    6, 3, 2, 19, 4, 1, 12, 1, 4, 15, 12, 11, 22, 15, 8, 13,
    16, 5, 30, 3, 16, 7, 6, 25, 18, 7, 8, 3, 18, 7, 16, 1,
    8, 13, 4, 7, 4, 3, 8, 7, 18, 1, 12, 3, 2, 7, 4, 5,
    52, 33, 8, 1, 12, 19, 4, 1, 26, 13, 4, 5, 16, 3, 8, 25,
    10, 11, 6, 3, 2, 25, 6, 1, 18, 7, 8, 1, 4, 5, 4, 3,
    8, 19, 16, 5, 12, 15, 4, 7, 40, 5, 22, 7, 22, 9, 28, 5,
    4, 3, 2, 7, 10, 13, 22, 9, 4, 21, 18, 1, 12, 3, 2, 39,
    16, 29, 4, 13, 8, 1, 4, 7, 36, 7, 22, 15, 54, 5, 34, 3,
    2, 13, 22, 13, 12, 15, 14, 3, 4, 11, 4, 15, 28, 9, 10, 5,
    4, 13, 8, 13, 22, 17, 6, 1, 16, 3, 22, 1, 24, 15, 2, 3,
    10, 19, 30, 27, 58, 3, 24, 5, 18, 13, 8, 27, 12, 53, 4, 25,
    2, 7, 34, 5, 6, 1, 8, 3, 24, 23, 12, 13, 2, 43, 10, 13,
    18, 9, 2, 21, 4, 1, 18, 13, 2, 1, 28, 7, 24, 3, 32, 15,
    18, 5, 40, 1, 10, 9, 24, 17, 16, 37, 32, 7, 6, 1, 16, 15,
    2, 13, 4, 1, 28, 15, 8, 13, 6, 13, 12, 15, 4, 1, 28, 13,
    6, 1, 40, 9, 4, 5, 6, 7, 2, 3, 10, 1, 18, 3, 4, 7,
    12, 1, 4, 7, 2, 3, 6, 19, 4, 31, 8, 7, 10, 19, 18, 19,
    2, 9, 4, 7, 6, 1, 8, 3, 28, 7, 6, 19, 4, 15, 12, 5,
    4, 7, 8, 3, 16, 23, 12, 1, 8, 7, 12, 5, 10, 1, 2, 7,
    28, 5, 16, 3, 20, 3, 22, 7, 10, 25, 28, 7]
  let : (p : ℕ) → Decidable (Nat.Prime p) := Nat.decidablePrime'
  have checked : (List.range 524).all (fun i =>
      let m := 501 + i
      let code := codes.getD i 0
      decide (0 < code ∧ code ≤ 58 ∧ (m^2+code).Prime)) = true := by
    unfold codes
    decide +kernel
  have h := List.all_eq_true.mp checked (n - 501) (List.mem_range.mpr (by omega))
  dsimp only at h
  rw [decide_eq_true_eq, show 501 + (n - 501) = n by omega] at h
  exact ⟨_, h⟩

-- A least witness of size 58 is necessary at 873.
private theorem obstruction (x : ℕ) (hx : x < 58) : ¬ (0 < x ∧ (873^2+x).Prime) := by
  let : (p : ℕ) → Decidable (Nat.Prime p) := Nat.decidablePrime'
  have all : (List.range 58).all (fun x => decide (¬ (0 < x ∧ (873^2+x).Prime))) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all x (List.mem_range.mpr hx))

theorem OMA.solution : OMA.R_oeis_a143226_R1_H2_R1.H1 := by
  intro n lo hi
  obtain ⟨x, hx, h58, hp⟩ := shortInterval n lo (by omega)
  refine ⟨n^2+x, hp, by omega, ?_⟩
  nlinarith
