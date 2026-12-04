import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R16_H1_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro c a u S hc hp he hu
  have primeSum : (∑ p ∈ S, p.factorization 3) = (if 3 ∈ S then 1 else 0) := by
    calc
      _ = ∑ p ∈ S, (if p = 3 then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro p h
        simp [(hp p h).factorization, Finsupp.single_apply]
      _ = _ := by simp
  have hs : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p h => (hp p h).pos
  have ht : 0 < ∏ p ∈ S, (1+p) := Finset.prod_pos fun p _ => by omega
  have eq := congrArg (fun n : ℕ => n.factorization 3) he
  rw [Nat.factorization_mul hu.ne' ht.ne', Nat.factorization_mul (by positivity) hs.ne',
    Nat.factorization_mul (by decide) (by positivity),
    Nat.factorization_mul (by positivity) hc.ne'] at eq
  simp only [Finsupp.add_apply, Nat.prime_two.factorization_pow,
    Nat.prime_two.factorization, Finsupp.single_apply, Nat.reduceEqDiff, if_false] at eq
  rw [Nat.factorization_prod_apply (fun p (_ : p ∈ S) => by omega : ∀ p ∈ S, 1+p ≠ 0),
    Nat.factorization_prod_apply (fun p h => (hp p h).ne_zero), primeSum] at eq
  have count : (S.filter (fun p => p % 3 ≠ 1)).card ≤
      (∑ p ∈ S, (1+p).factorization 3) + (∑ p ∈ S, (if p = 3 then 1 else 0)) := by
    rw [← Finset.sum_add_distrib]
    rw [Finset.card_filter]
    apply Finset.sum_le_sum
    intro p h
    by_cases h₃ : p = 3
    · subst p
      simp
    by_cases h₁ : p % 3 = 1
    · simp [h₁]
    have hn : ¬ 3 ∣ p := fun d => h₃ (((hp p h).eq_one_or_self_of_dvd 3 d).resolve_left (by decide)).symm
    have hd : 3 ∣ 1+p := by omega
    have := Nat.prime_three.factorization_pos_of_dvd (by omega : 1+p ≠ 0) hd
    simp [h₁, h₃]
    omega
  have oneSum : (∑ p ∈ S, (if p = 3 then 1 else 0 : ℕ)) = (if 3 ∈ S then 1 else 0) := by simp
  rw [oneSum] at count
  split_ifs at * <;> omega
