import OMAStatements.S_mo_262500

private lemma sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
    have h0 : 0 ≤ 2 * f a * ∑ i ∈ s, f i := Nat.zero_le _
    omega

private lemma two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right]
  have h2 : 2 ∣ m * (m - 1) := Nat.even_mul_pred_self m |>.two_dvd
  exact Nat.mul_div_cancel' h2

theorem OMA.solution : type_of% @OMA.S_mo_262500.main := by
  intro n q i hq hi hsum
  let x : Fin q → ℕ := fun j => i j - 1
  have hix : ∀ j, i j = x j + 1 := fun j => (Nat.sub_add_cancel (hi j)).symm
  have hxsum : ∑ j, x j = n - q := by
    have hsum' : ∑ j : Fin q, (x j + 1) = n := by
      simpa only [← hix] using hsum
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one] at hsum'
    omega
  have h2lhs : 2 * ∑ j, (i j).choose 2 = ∑ j, (x j ^ 2 + x j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hix j, two_mul_choose_two]
    simp only [Nat.add_sub_cancel]
    rw [Nat.add_mul, Nat.one_mul, ← sq, Nat.add_comm]
  have h2rhs : 2 * (n - q + 1).choose 2 = (n - q) ^ 2 + (n - q) := by
    rw [two_mul_choose_two]
    simp only [Nat.add_sub_cancel]
    rw [Nat.add_mul, Nat.one_mul, ← sq, Nat.add_comm]
  have hsq : ∑ j, x j ^ 2 ≤ (n - q) ^ 2 := by
    rw [← hxsum]
    exact sum_sq_le_sq_sum Finset.univ x
  have hcomb : 2 * ∑ j, (i j).choose 2 ≤ 2 * (n - q + 1).choose 2 := by
    rw [h2lhs, h2rhs, Finset.sum_add_distrib, hxsum]
    omega
  omega
