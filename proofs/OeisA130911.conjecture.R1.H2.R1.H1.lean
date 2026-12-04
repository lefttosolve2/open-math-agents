import OMAReductions.R_OeisA130911_conjecture_R1_H2_R1

/-!
Proof of `OMA.R_OeisA130911_conjecture_R1_H2_R1.H1`: splits `OeisA130911.a n` at 4 using
`OeisA130911.a_4` and converts the signed sum over `Finset.Ico 4 n` into a counting inequality.
-/

theorem OMA.solution : OMA.R_OeisA130911_conjecture_R1_H2_R1.H1 := by
  intro hcount n hn
  have h4n : 4 ≤ n := by omega
  have hc := hcount n hn
  have hsplit : OeisA130911.a n =
      ∑ i ∈ Finset.Ico 4 n, OeisA130911.signWeight (Nat.nth Nat.Prime i) := by
    have hsum := Finset.sum_range_add_sum_Ico
      (fun i => OeisA130911.signWeight (Nat.nth Nat.Prime i)) h4n
    have ha4 : ∑ i ∈ Finset.range 4, OeisA130911.signWeight (Nat.nth Nat.Prime i) = 0 :=
      OeisA130911.a_4
    rw [ha4, zero_add] at hsum
    exact hsum.symm
  rw [hsplit]
  have hrew : ∀ i ∈ Finset.Ico 4 n,
      OeisA130911.signWeight (Nat.nth Nat.Prime i) =
      (if (Nat.digits 2 (Nat.nth Nat.Prime i)).sum % 2 = 1 then (2 : ℤ) else 0) - 1 := by
    intro i _
    unfold OeisA130911.signWeight
    split_ifs <;> norm_num
  rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, Finset.sum_ite,
    Finset.sum_const, Finset.sum_const_zero, add_zero, Finset.sum_const,
    Nat.card_Ico]
  simp only [nsmul_eq_mul, mul_one]
  omega
