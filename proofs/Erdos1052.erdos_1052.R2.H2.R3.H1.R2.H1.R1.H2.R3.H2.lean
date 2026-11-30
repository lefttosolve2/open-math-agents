import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H2_R3

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R1.H2.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R1.H2.R3
-- Credit: @azmiozgen
-- Proof: each factor 1 + p^e with p = 2 mod 3 and e odd is divisible by 3; valuations add over the product.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H2_R3.H2 := by
  intro P e
  have key : ∀ e : ℕ, (2 : ℕ) ^ e % 3 = if Even e then 1 else 2 := by
    intro e
    induction e with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Nat.mul_mod, ih]
      by_cases h : Even n <;> simp [h, Nat.even_add_one]
  rw [Nat.factorization_prod (fun p _ => by positivity), Finset.sum_apply']
  calc (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card
      = ∑ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), 1 := by simp
    _ ≤ ∑ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), (1 + p ^ e p).factorization 3 := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨hp3, he⟩ := (Finset.mem_filter.1 hp).2
        have h2 : p ^ e p % 3 = 2 := by
          rw [Nat.pow_mod, hp3, key]; simp [Nat.not_even_iff_odd.2 he]
        exact Nat.Prime.factorization_pos_of_dvd Nat.prime_three (by positivity) (by omega)
    _ ≤ ∑ p ∈ P, (1 + p ^ e p).factorization 3 :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
