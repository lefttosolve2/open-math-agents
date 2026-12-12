import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1_H2_R2_H2_R1

-- Step Erdos1052.erdos_1052.R2.H2.R4.H1.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R4.H1.R1.H2.R2.H2.R1
-- Credit: @NathanNT
-- H1 := ∀ x e m : ℕ, 0 < x → Odd m →     x * (∏ p ∈ m.primeFactors, (1+p)^m.factorization p) = 2^e * m →     ∀ d : ℕ,       let expand := fun v : ℕ → ℕ => fun r : ℕ =>         x.factorization r + ∑ p ∈ (Finset.range (x+1)).filter (fun p => Nat.Prime p ∧ 2 < p),           v p * (1+p).factorization r       let v := expand^[d] (fun _ => 0)       v 2 ≤ e ∧ ∀ r, Nat.Prime r → r ≠ 2 → v r ≤ m.factorization r  -- Only finitely many squarefree composite Fermat numbers stay within -- both budgets at every finite depth of their prime expansions.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1_H2_R2_H2_R1.H1 := by
  classical
  intro x e m hx hm he d
  let S := (Finset.range (x + 1)).filter (fun p => Nat.Prime p ∧ 2 < p)
  let step (w : ℕ → ℕ) (r : ℕ) :=
    x.factorization r + ∑ p ∈ S, w p * (1 + p).factorization r
  let cap (r : ℕ) := (2 ^ e * m).factorization r
  have mod2 := Nat.odd_iff.mp hm
  have hm0 : m ≠ 0 := by omega
  have budget (r : ℕ) : cap r =
      x.factorization r + ∑ p ∈ m.primeFactors, m.factorization p * (1 + p).factorization r := by
    unfold cap
    rw [← he, Nat.factorization_mul hx.ne' (by positivity), Finsupp.add_apply,
      Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply]
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  have atOdd (r : ℕ) (hr : r ≠ 2) : cap r = m.factorization r := by
    unfold cap
    rw [Nat.factorization_mul (by positivity) hm0, Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne hr, zero_add]
  have atTwo : cap 2 = e := by
    have nd : ¬2 ∣ m := by omega
    unfold cap
    rw [Nat.factorization_mul (by positivity) hm0, Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd nd, add_zero]
  -- Terms outside the support of m vanish, and every index in S is odd.
  have inv (k : ℕ) : ∀ r, step^[k] (fun _ => 0) r ≤ cap r := by
    induction k with
    | zero => intro r; exact Nat.zero_le _
    | succ k ih =>
      intro r
      rw [Function.iterate_succ_apply', budget r]
      apply Nat.add_le_add_left
      let g (p : ℕ) := m.factorization p * (1 + p).factorization r
      calc
        _ ≤ ∑ p ∈ S, g p := by
          refine Finset.sum_le_sum fun p hp => Nat.mul_le_mul_right _ ?_
          have h := (Finset.mem_filter.mp hp).2.2
          exact (ih p).trans_eq (atOdd p (by omega))
        _ = ∑ p ∈ S ∩ m.primeFactors, g p := by
          symm
          refine Finset.sum_subset (Finset.inter_subset_left) ?_
          intro p hp hmem
          have hd : ¬p ∣ m := fun hd => hmem (Finset.mem_inter.mpr ⟨hp,
            Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hp).2.1, hd, hm0⟩⟩)
          simp only [g, Nat.factorization_eq_zero_of_not_dvd hd, zero_mul]
        _ ≤ ∑ p ∈ m.primeFactors, g p :=
          Finset.sum_le_sum_of_subset Finset.inter_subset_right
  exact ⟨(inv d 2).trans_eq atTwo, fun r _ hr => (inv d r).trans_eq (atOdd r hr)⟩
