import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R3

-- Step Erdos1052.erdos_1052.R1.H2.R3.H2.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R3.H2.R3
-- Credit: @Lexovian

private lemma prime_dvd_finset_prod {q : ℕ} (hq : q.Prime) (P : Finset ℕ) (f : ℕ → ℕ)
    (hd : q ∣ ∏ p ∈ P, f p) : ∃ p ∈ P, q ∣ f p := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    simp at hd
    exact absurd hd hq.ne_one
  | @insert x s hxs ih =>
    rw [Finset.prod_insert hxs] at hd
    rcases hq.dvd_mul.mp hd with hx | hs
    · exact ⟨x, Finset.mem_insert_self x s, hx⟩
    · obtain ⟨p, hp, hqp⟩ := ih hs
      exact ⟨p, Finset.mem_insert_of_mem hp, hqp⟩

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R3.H1 := by
  intro a P e ha hP heq
  have h2dvd : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
  have hodd : ¬ 2 ∣ 1 + 2 ^ a := by
    intro h
    have h1 : 2 ∣ 1 + 2 ^ a - 2 ^ a := Nat.dvd_sub h h2dvd
    norm_num at h1
  have hcop : Nat.Coprime (1 + 2 ^ a) (2 ^ (a + 1)) :=
    ((Nat.prime_two.coprime_iff_not_dvd.mpr hodd).symm).pow_right (a + 1)
  have hdvd_rhs : 1 + 2 ^ a ∣ 2 ^ (a + 1) * ∏ p ∈ P, p ^ e p := by
    rw [← heq]
    exact dvd_mul_right _ _
  have hdvd : 1 + 2 ^ a ∣ ∏ p ∈ P, p ^ e p := hcop.dvd_of_dvd_mul_left hdvd_rhs
  refine ⟨hdvd, fun q hq hqdvd => ?_⟩
  have hqprod : q ∣ ∏ p ∈ P, p ^ e p := dvd_trans hqdvd hdvd
  obtain ⟨p, hpP, hqp⟩ := prime_dvd_finset_prod hq P (fun p => p ^ e p) hqprod
  have hqp1 : q ∣ p := hq.dvd_of_dvd_pow hqp
  have hqeq : q = p := (Nat.prime_dvd_prime_iff_eq hq (hP p hpP)).mp hqp1
  exact hqeq ▸ hpP
