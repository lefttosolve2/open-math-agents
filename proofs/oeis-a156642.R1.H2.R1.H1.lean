import OMAReductions.R_oeis_a156642_R1_H2_R1

-- Step oeis-a156642.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a156642.R1.H2.R1
-- Credit: @manolosake
-- H1 := ∀ n : ℕ, 300 < n → n ≤ 450 →     ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * n + 2

-- The smaller prime determines the larger one. Both residues are checked independently.
private theorem twoResidues (n : ℕ) (lo : 301 ≤ n) (hi : n ≤ 600) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4 * n + 2 := by
  let codes : List ℕ := [
    19, 23, 43, 31, 59, 3, 7, 3, 7, 11, 23, 19,
    23, 71, 3, 7, 11, 43, 19, 3, 3, 7, 3, 7,
    11, 3, 3, 7, 11, 3, 7, 3, 7, 11, 23, 19,
    23, 47, 31, 43, 47, 3, 7, 11, 79, 19, 23, 67,
    31, 3, 7, 11, 47, 19, 23, 3, 3, 7, 11, 3,
    7, 3, 3, 7, 3, 7, 11, 3, 7, 11, 3, 3,
    7, 11, 3, 7, 11, 3, 7, 11, 3, 7, 3, 7,
    11, 3, 7, 11, 47, 3, 7, 3, 3, 7, 3, 3,
    7, 11, 19, 19, 23, 3, 7, 11, 3, 7, 3, 7,
    11, 23, 19, 23, 47, 31, 43, 3, 3, 7, 11, 19,
    19, 23, 31, 31, 3, 7, 11, 47, 19, 23, 3, 7,
    11, 71, 19, 23, 3, 7, 11, 3, 7, 11, 107, 19,
    23, 3, 3, 7, 11, 19, 19, 23, 3, 7, 11, 3,
    7, 3, 7, 11, 23, 3, 7, 11, 31, 19, 3, 3,
    7, 3, 7, 11, 23, 19, 23, 59, 3, 7, 11, 43,
    19, 23, 3, 7, 11, 67, 19, 3, 7, 11, 59, 19,
    23, 47, 3, 7, 3, 7, 11, 3, 3, 7, 3, 7,
    11, 23, 3, 7, 11, 3, 7, 11, 43, 19, 23, 3,
    7, 11, 67, 19, 3, 3, 7, 11, 3, 7, 11, 3,
    7, 11, 43, 19, 3, 7, 11, 3, 7, 11, 47, 19,
    23, 59, 31, 47, 3, 7, 11, 83, 19, 23, 3, 3,
    7, 11, 19, 19, 23, 31, 31, 3, 3, 7, 3, 7,
    11, 23, 3, 7, 11, 31, 19, 3, 7, 11, 59, 19,
    23, 3, 7, 11, 59, 19, 23, 71, 3, 7, 3, 3,
    7, 11, 19, 19, 3, 7, 11, 3, 7, 11, 47, 3]
  let : (p : ℕ) → Decidable (Nat.Prime p) := Nat.decidablePrime'
  have checked : (List.range 300).all (fun i =>
      let m := 301 + i
      let code := codes.getD i 0
      let p := code
      let q := 4*m + 2 - p
      decide (p < q ∧ p.Prime ∧ q.Prime ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ p + q = 4*m+2)) = true := by
    unfold codes
    decide +kernel
  have h := List.all_eq_true.mp checked (n - 301) (List.mem_range.mpr (by omega))
  dsimp only at h
  rw [decide_eq_true_eq, show 301 + (n - 301) = n by omega] at h
  exact ⟨_, _, h.2⟩

theorem OMA.solution : OMA.R_oeis_a156642_R1_H2_R1.H1 := by
  intro n lo hi
  exact twoResidues n lo (by omega)
