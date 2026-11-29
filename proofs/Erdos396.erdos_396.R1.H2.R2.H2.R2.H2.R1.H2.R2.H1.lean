import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R2

/-! Valuation of (k+1)! * choose n (k+1) = descFactorial n (k+1) equals sum of v_p(n - i). -/

open Finset

private lemma sum_padic_eq_desc (p n : ℕ) (hp : p.Prime) :
    ∀ k : ℕ, k < n → ∑ i ∈ range (k + 1), padicValNat p (n - i) =
      (Nat.descFactorial n (k + 1)).factorization p := by
  have : Fact p.Prime := ⟨hp⟩
  intro k
  induction k with
  | zero =>
    intro _
    simp [Nat.factorization_def n hp]
  | succ k ih =>
    intro hkn
    have hpos1 : n - (k + 1) ≠ 0 := by omega
    have hpos2 : Nat.descFactorial n (k + 1) ≠ 0 := (Nat.descFactorial_pos.mpr (by omega)).ne'
    have hstep : Nat.descFactorial n (k + 1 + 1) = (n - (k + 1)) * Nat.descFactorial n (k + 1) :=
      Nat.descFactorial_succ n (k + 1)
    rw [Finset.sum_range_succ, ih (by omega), hstep,
      Nat.factorization_mul hpos1 hpos2, Finsupp.add_apply,
      Nat.factorization_def (n - (k + 1)) hp, add_comm]

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R2.H1 := by
  intro p k n hp hkn
  have h1 : Nat.factorial (k + 1) ≠ 0 := Nat.factorial_ne_zero (k + 1)
  have h2 : Nat.choose n (k + 1) ≠ 0 := (Nat.choose_pos hkn).ne'
  rw [← Finsupp.add_apply, ← Nat.factorization_mul h1 h2,
    ← Nat.descFactorial_eq_factorial_mul_choose, sum_padic_eq_desc p n hp k (by omega)]
