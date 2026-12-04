import OMAReductions.R_OeisA130911_conjecture_R1_H2_R1

/-! The odd-weight count bounds the signed sum after the first four primes. -/

open scoped BigOperators

theorem OMA.solution : OMA.R_OeisA130911_conjecture_R1_H2_R1.H1 := by
  intro hcount n hn
  have hfour : 4 ≤ n := by omega
  have hsplit := Finset.sum_range_add_sum_Ico
    (fun i => OeisA130911.signWeight (Nat.nth Nat.Prime i)) hfour
  change OeisA130911.a 4 + _ = OeisA130911.a n at hsplit
  rw [OeisA130911.a_4, zero_add] at hsplit
  have hsum :
      (∑ i ∈ Finset.Ico 4 n, OeisA130911.signWeight (Nat.nth Nat.Prime i)) =
        2 * (((Finset.Ico 4 n).filter
          (fun i => (Nat.digits 2 (Nat.nth Nat.Prime i)).sum % 2 = 1)).card : ℤ) -
          ((n - 4 : ℕ) : ℤ) := by
    calc
      _ = ∑ i ∈ Finset.Ico 4 n,
          (2 * (if (Nat.digits 2 (Nat.nth Nat.Prime i)).sum % 2 = 1 then (1 : ℤ) else 0) - 1) := by
        apply Finset.sum_congr rfl
        intro i _
        unfold OeisA130911.signWeight
        split_ifs <;> decide
      _ = _ := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const,
          nsmul_one, Nat.card_Ico]
  rw [← hsplit, hsum]
  have h := hcount n hn
  omega
