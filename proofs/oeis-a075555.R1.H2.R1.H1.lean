import OMAReductions.R_oeis_a075555_R1_H2_R1

-- Step oeis-a075555.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a075555.R1.H2.R1
-- Credit: @manolosake
-- H1 := ∀ n : ℕ, Odd n → (¬ ∃ m : ℕ, n = m ^ 2) → n ≤ 300 →     ∃ p r : ℕ, Nat.Prime p ∧ p + n = r ^ 2

-- Check each odd argument through 699. Store only the square root and derive the difference.
private theorem oddIndex (n : ℕ) (lo : 0 ≤ n) (hi : n ≤ 349) :
    ∃ r : ℕ, 2*n+1 = r^2 ∨ (Nat.Prime (r^2-(2*n+1)) ∧ (r^2-(2*n+1))+(2*n+1) = r^2) := by
  let codes : List ℕ := [
    1, 4, 4, 3, 3, 4, 4, 14, 6, 6, 8, 5, 5, 8, 6, 6,
    6, 8, 12, 10, 8, 12, 8, 7, 7, 8, 8, 12, 8, 8, 8, 10,
    12, 18, 10, 10, 12, 16, 10, 9, 9, 10, 12, 10, 10, 12, 10, 10,
    10, 14, 12, 12, 16, 12, 24, 22, 12, 12, 14, 11, 11, 14, 12, 12,
    14, 12, 12, 14, 12, 12, 12, 14, 18, 16, 14, 18, 14, 14, 18, 14,
    18, 42, 14, 13, 13, 20, 14, 18, 14, 14, 30, 14, 14, 18, 14, 14,
    14, 16, 16, 30, 20, 16, 36, 20, 16, 18, 16, 16, 18, 16, 18, 15,
    15, 16, 24, 38, 16, 18, 16, 16, 18, 16, 16, 30, 16, 16, 16, 22,
    18, 24, 20, 18, 18, 26, 20, 18, 20, 26, 18, 26, 18, 18, 22, 17,
    17, 20, 18, 18, 20, 20, 18, 20, 18, 18, 26, 18, 18, 32, 18, 18,
    18, 26, 24, 20, 20, 30, 20, 22, 24, 20, 20, 24, 22, 20, 24, 28,
    20, 36, 20, 19, 19, 20, 24, 36, 20, 20, 48, 22, 20, 24, 20, 20,
    24, 20, 20, 30, 20, 20, 20, 26, 22, 24, 22, 26, 24, 22, 22, 36,
    22, 24, 30, 22, 22, 24, 34, 22, 30, 26, 22, 21, 21, 22, 24, 22,
    24, 30, 22, 22, 30, 46, 22, 24, 22, 22, 24, 22, 22, 24, 22, 22,
    22, 26, 26, 24, 44, 28, 24, 26, 24, 30, 28, 24, 24, 28, 24, 30,
    26, 24, 24, 26, 28, 24, 26, 23, 23, 40, 24, 24, 26, 24, 30, 28,
    24, 24, 26, 28, 24, 28, 24, 24, 28, 24, 24, 26, 24, 24, 24, 26,
    36, 26, 32, 30, 28, 26, 30, 28, 26, 36, 26, 34, 42, 26, 26, 30,
    26, 28, 36, 26, 26, 30, 28, 25, 25, 28, 26, 30, 26, 26, 30, 26,
    32, 30, 26, 26, 30, 32, 26, 36, 26, 26, 30, 26, 26, 30, 26, 26,
    26, 28, 28, 36, 28, 28, 48, 28, 30, 48, 32, 28, 36, 34]
  let : (p : ℕ) → Decidable (Nat.Prime p) := Nat.decidablePrime'
  have checked : (List.range 350).all (fun i =>
      let m := 0 + i
      let code := codes.getD i 0
      let x := 2*m+1
      let p := code^2-x
      decide (x = code^2 ∨ (Nat.Prime p ∧ p + x = code^2))) = true := by
    unfold codes
    decide +kernel
  have h := List.all_eq_true.mp checked (n - 0) (List.mem_range.mpr (by omega))
  dsimp only at h
  rw [decide_eq_true_eq, show 0 + (n - 0) = n by omega] at h
  exact ⟨_, h⟩

theorem OMA.solution : OMA.R_oeis_a075555_R1_H2_R1.H1 := by
  intro n ho ns hi
  obtain ⟨k, rfl⟩ := ho
  obtain ⟨r, h⟩ := oddIndex k (by omega) (by omega)
  rcases h with hs | hp
  · exact (ns ⟨r, hs⟩).elim
  · exact ⟨_, r, hp⟩
