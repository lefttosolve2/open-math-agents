import OMAReductions.R_oeis_a254041_R1_H2_R1

-- Step oeis-a254041.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a254041.R1.H2.R1
-- Credit: @manolosake
-- H1 := ∀ n : ℕ, 300 < n → n ≤ 450 → 4 < n →     ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * n

-- Decode two strictly ordered primes from a single offset. Check both possible neighbours for each.
private theorem distinctSix (n : ℕ) (lo : 301 ≤ n) (hi : n ≤ 700) :
    ∃ p q : ℕ, p < q ∧ p.Prime ∧ ((p-6).Prime ∨ (p+6).Prime) ∧ q.Prime ∧ ((q-6).Prime ∨ (q+6).Prime) ∧ p+q = 2*n := by
  let codes : List ℕ := [
    30, 45, 34, 27, 42, 67, 24, 39, 2, 3, 42, 1, 120, 3, 2, 117,
    66, 35, 12, 63, 10, 9, 60, 7, 12, 57, 10, 45, 18, 17, 48, 15,
    20, 3, 18, 23, 30, 21, 8, 27, 102, 5, 30, 105, 8, 33, 36, 11,
    18, 3, 38, 15, 6, 85, 18, 3, 10, 21, 90, 7, 78, 99, 4, 93,
    18, 7, 90, 15, 10, 3, 12, 61, 6, 15, 8, 3, 66, 5, 222, 63,
    2, 51, 66, 5, 48, 3, 56, 51, 72, 43, 228, 75, 40, 63, 48, 37,
    60, 45, 40, 33, 42, 55, 30, 45, 38, 27, 54, 25, 30, 51, 22, 45,
    30, 25, 42, 27, 44, 39, 30, 37, 42, 39, 34, 117, 36, 37, 114, 39,
    112, 117, 72, 115, 324, 75, 68, 3, 120, 5, 102, 123, 2, 105, 60, 5,
    12, 3, 14, 9, 60, 7, 12, 9, 4, 87, 6, 7, 84, 9, 2, 3,
    102, 1, 84, 3, 2, 135, 120, 35, 102, 87, 32, 99, 30, 35, 96, 27,
    94, 99, 30, 23, 252, 21, 20, 117, 18, 23, 54, 21, 110, 51, 102, 49,
    54, 105, 46, 117, 144, 49, 42, 57, 40, 39, 54, 37, 42, 3, 40, 69,
    48, 47, 228, 45, 50, 57, 48, 53, 54, 51, 52, 57, 72, 19, 84, 63,
    16, 87, 60, 19, 72, 27, 68, 69, 24, 67, 72, 27, 34, 75, 30, 31,
    78, 99, 34, 3, 42, 107, 180, 39, 8, 177, 42, 5, 174, 45, 8, 15,
    90, 11, 12, 3, 52, 15, 6, 7, 186, 3, 4, 189, 108, 1, 30, 15,
    4, 3, 12, 245, 30, 9, 8, 33, 12, 5, 36, 15, 8, 15, 234, 11,
    12, 3, 22, 15, 6, 7, 18, 3, 4, 21, 42, 1, 138, 39, 4, 3,
    36, 7, 6, 39, 10, 3, 42, 35, 6, 27, 38, 3, 24, 41, 240, 21,
    20, 255, 24, 17, 252, 27, 14, 195, 30, 11, 192, 45, 14, 93, 42, 17,
    90, 39, 20, 93, 42, 35, 96, 3, 32, 105, 6, 29, 78, 3, 32, 75,
    6, 85, 78, 3, 70, 81, 18, 67, 90, 15, 64, 63, 12, 67, 60, 9,
    70, 57, 12, 79, 54, 207, 76, 57, 210, 79, 60, 3, 140, 69, 174, 43,
    66, 177, 40, 69, 132, 37, 378, 129, 34, 423, 126, 37, 126, 129, 40, 123]
  let : (p : ℕ) → Decidable (Nat.Prime p) := Nat.decidablePrime'
  have checked : (List.range 400).all (fun i =>
      let m := 301 + i
      let code := codes.getD i 0
      let p := m - code
      let q := m + code
      decide (p < q ∧ p.Prime ∧ ((p-6).Prime ∨ (p+6).Prime) ∧ q.Prime ∧ ((q-6).Prime ∨ (q+6).Prime) ∧ p+q = 2*m)) = true := by
    unfold codes
    decide +kernel
  have h := List.all_eq_true.mp checked (n - 301) (List.mem_range.mpr (by omega))
  dsimp only at h
  rw [decide_eq_true_eq, show 301 + (n - 301) = n by omega] at h
  exact ⟨_, _, h⟩

theorem OMA.solution : OMA.R_oeis_a254041_R1_H2_R1.H1 := by
  intro n lo hi _
  obtain ⟨p, q, _, hp, ap, hq, aq, e⟩ := distinctSix n lo (by omega)
  exact ⟨p, q, ⟨hp, ap⟩, ⟨hq, aq⟩, e⟩
