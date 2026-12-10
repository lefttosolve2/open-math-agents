import OMAReductions.R_oeis_a069748_R1_H1_R1

-- Step oeis-a069748.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a069748.R1.H1.R1
-- Credit: @para1lel
-- H1 := ∀ k d : ℕ, 10 ≤ k → k < 1000 → k % 10 = 7 → (Nat.digits 10 k).length = d + 1 →     (Nat.digits 10 (k ^ 3)).length = 3 * d + 3 → IsPalindrome10 k → ¬ IsPalindrome10 (k ^ 3)

set_option maxRecDepth 2048 in
private theorem noPalindromicCubeEndingInSeven :
    ∀ a : Fin 99,
      let k := 10 * (a.val + 1) + 7
      (Nat.digits 10 k).reverse = Nat.digits 10 k →
      (Nat.digits 10 (k ^ 3)).reverse ≠ Nat.digits 10 (k ^ 3) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a069748_R1_H1_R1.H1 := by
  intro k _ hlo hhi hmod _ _
  let a : Fin 99 := ⟨k / 10 - 1, by omega⟩
  have hk : 10 * (a.val + 1) + 7 = k := by
    dsimp [a]
    omega
  simpa only [hk, OMA.S_oeis_a069748.IsPalindrome10] using noPalindromicCubeEndingInSeven a

