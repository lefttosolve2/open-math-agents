import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R1_H2_R1
import Mathlib

/-! Proof of step `CollatzConjecture.collatz_conjecture.R3.H1.R4.H2.R1.H2.R1.H1`. -/

-- Step CollatzConjecture.collatz_conjecture.R3.H1.R4.H2.R1.H2.R1.H1: dyadic shell comparison
-- Credit: @wqty123

theorem OMA.solution :
    OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R1_H2_R1.H1 := by
  classical
  intro S hS k
  let A : Finset ℕ := (Finset.range (2 ^ k)).filter S
  have hmaps : ∀ m ∈ A, Nat.log 2 m ∈ Finset.range k := by
    intro m hm
    rw [Finset.mem_range]
    have hmA := Finset.mem_filter.mp hm
    have hmrange : m < 2 ^ k := Finset.mem_range.mp hmA.1
    have hm1 : 1 ≤ m := hS m hmA.2
    exact Nat.log_lt_of_lt_pow (by omega) hmrange
  have hpart := Finset.sum_fiberwise_of_maps_to (s := A) (t := Finset.range k)
    (g := fun m => Nat.log 2 m) (f := fun m => (1 : ℚ) / m) hmaps
  change ∑ m ∈ A, (1 : ℚ) / m ≤ _
  rw [← hpart]
  apply Finset.sum_le_sum
  intro j hj
  let F : Finset ℕ := A.filter fun m => Nat.log 2 m = j
  let Shell : Finset ℕ := (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter S
  change ∑ m ∈ F, (1 : ℚ) / m ≤ (Shell.card : ℚ) / (2 ^ j : ℚ)
  have hpoint : ∀ m ∈ F, (1 : ℚ) / m ≤ (1 : ℚ) / (2 ^ j : ℚ) := by
    intro m hm
    have hmF := Finset.mem_filter.mp hm
    have hmA := Finset.mem_filter.mp hmF.1
    have hm1 : 1 ≤ m := hS m hmA.2
    have hj : Nat.log 2 m = j := hmF.2
    have hpow : 2 ^ j ≤ m := by
      rw [← hj]
      exact Nat.pow_log_le_self 2 (by omega)
    have hpowq : (2 ^ j : ℚ) ≤ m := by exact_mod_cast hpow
    exact one_div_le_one_div_of_le (by positivity) hpowq
  have hsum := Finset.sum_le_sum hpoint
  rw [Finset.sum_const] at hsum
  have hsub : F ⊆ Shell := by
    intro m hm
    have hmF := Finset.mem_filter.mp hm
    have hmA := Finset.mem_filter.mp hmF.1
    have hm1 : 1 ≤ m := hS m hmA.2
    have hj : Nat.log 2 m = j := hmF.2
    have hlo : 2 ^ j ≤ m := by
      rw [← hj]
      exact Nat.pow_log_le_self 2 (by omega)
    have hhi : m < 2 ^ (j + 1) := by
      rw [← hj]
      exact Nat.lt_pow_succ_log_self (by norm_num) m
    rw [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨hlo, hhi⟩, hmA.2⟩
  have hcard : F.card ≤ Shell.card := Finset.card_le_card hsub
  have hcardq : (F.card : ℚ) ≤ Shell.card := by exact_mod_cast hcard
  have hmul := mul_le_mul_of_nonneg_right hcardq
    (by positivity : (0 : ℚ) ≤ (2 ^ j : ℚ)⁻¹)
  have hsum' : (∑ m ∈ F, (1 : ℚ) / m) ≤ (F.card : ℚ) * (2 ^ j : ℚ)⁻¹ := by
    simpa [nsmul_eq_mul, div_eq_mul_inv] using hsum
  exact hsum'.trans (by simpa [div_eq_mul_inv] using hmul)
