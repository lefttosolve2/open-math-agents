import OMAReductions.R_oeis_a316141_R1_H2_R1

-- Step oeis-a316141.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a316141.R1.H2.R1
-- Credit: @manolosake
-- H1 := ∀ n : ℕ, 300 < n → n ≤ 450 →     ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n

open OMA.S_oeis_a316141

-- Two small indices determine the third witness by subtraction. In fact k is always at least two.
private theorem fibLucasThrough600 (n : ℕ) (lo : 301 ≤ n) (hi : n ≤ 600) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n := by
  let codes : List ℕ := [
    51, 36, 83, 68, 52, 69, 67, 18, 19, 34, 50, 18,
    19, 18, 50, 34, 50, 18, 19, 34, 50, 36, 35, 66,
    51, 36, 67, 68, 52, 23, 67, 18, 19, 34, 50, 21,
    35, 18, 19, 34, 50, 82, 35, 66, 51, 36, 99, 18,
    19, 18, 50, 34, 50, 18, 19, 34, 50, 36, 35, 18,
    19, 34, 50, 82, 35, 66, 51, 18, 19, 34, 50, 21,
    35, 18, 19, 34, 50, 82, 35, 18, 19, 34, 50, 18,
    19, 34, 50, 36, 35, 18, 19, 34, 50, 68, 35, 66,
    51, 18, 19, 34, 50, 18, 19, 34, 50, 36, 35, 66,
    51, 18, 19, 34, 50, 21, 35, 66, 51, 36, 83, 18,
    19, 18, 50, 34, 50, 66, 35, 66, 51, 36, 52, 18,
    19, 18, 50, 34, 50, 66, 35, 18, 19, 34, 50, 18,
    19, 34, 50, 36, 35, 18, 19, 34, 50, 68, 35, 66,
    51, 18, 19, 34, 50, 18, 19, 18, 50, 34, 50, 18,
    19, 34, 50, 36, 35, 66, 51, 36, 67, 68, 52, 18,
    19, 34, 50, 68, 35, 66, 51, 18, 19, 34, 50, 18,
    19, 34, 50, 36, 35, 66, 51, 18, 19, 34, 50, 18,
    19, 34, 50, 36, 35, 18, 19, 34, 50, 82, 35, 66,
    51, 36, 53, 68, 52, 18, 19, 18, 50, 34, 50, 66,
    35, 66, 51, 36, 52, 82, 67, 84, 67, 37, 98, 71,
    53, 18, 19, 34, 50, 21, 35, 18, 19, 34, 50, 82,
    35, 66, 51, 36, 99, 18, 19, 34, 50, 68, 35, 18,
    19, 34, 50, 68, 35, 18, 19, 18, 50, 34, 50, 66,
    35, 18, 19, 34, 50, 82, 35, 66, 51, 36, 98, 18,
    19, 34, 50, 68, 35, 18, 19, 34, 50, 68, 35, 18]
  let : (p : ℕ) → Decidable (Nat.Prime p) := Nat.decidablePrime'
  have checked : (List.range 300).all (fun i =>
      let m := 301 + i
      let code := codes.getD i 0
      let k := code % 16
      let j := code / 16
      let q := m - Nat.fib k * lucas j
      decide (Nat.Prime q ∧ q ≠ 2 ∧ 1 < k ∧ 0 < j ∧ q + Nat.fib k * lucas j = m)) = true := by
    unfold codes
    decide +kernel
  have h := List.all_eq_true.mp checked (n - 301) (List.mem_range.mpr (by omega))
  dsimp only at h
  rw [decide_eq_true_eq, show 301 + (n - 301) = n by omega] at h
  exact ⟨_, _, _, h.1, h.2.1, Nat.lt_trans (by decide : 0 < 1) h.2.2.1, h.2.2.2⟩

theorem OMA.solution : OMA.R_oeis_a316141_R1_H2_R1.H1 := by
  intro n lo hi
  exact fibLucasThrough600 n lo (by omega)
