import OMAReductions.R_OeisA17666_conjecture_R1_H1_R1_H2_R1_H2_R2

-- Step OeisA17666.conjecture.R1.H1.R1.H2.R1.H2.R2.H1: hypothesis H1 of reduction OeisA17666.conjecture.R1.H1.R1.H2.R1.H2.R2
-- Credit: @josusanmartin
-- sigma of b is sigma of the p-power part times sigma of the cofactor; the first is 1 mod p and p does not divide the second, so p does not divide sigma b while p divides 2b.

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

lemma oma_sigma_pp_not_dvd (p k : ℕ) (hp : p.Prime) : ¬ p ∣ σ 1 (p ^ k) := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp, Finset.sum_range_succ']
  intro h
  have h1 : p ∣ ∑ i ∈ Finset.range k, p ^ (i + 1) :=
    Finset.dvd_sum (fun i _ => dvd_pow_self p (Nat.succ_ne_zero i))
  have h2 : p ∣ p ^ 0 := (Nat.dvd_add_right h1).mp h
  simp at h2
  exact hp.one_lt.ne' h2

theorem OMA.solution : OMA.R_OeisA17666_conjecture_R1_H1_R1_H2_R1_H2_R2.H1 := by
  intro b p hb _ _ hp hpb hnd heq
  have hb0 : b ≠ 0 := by omega
  have hcop : Nat.Coprime (p ^ b.factorization p) (b / p ^ b.factorization p) :=
    Nat.Coprime.pow_left _ (Nat.coprime_ordCompl hp hb0)
  have hsplit := Nat.ordProj_mul_ordCompl_eq_self b p
  have hmul : σ 1 b = σ 1 (p ^ b.factorization p) * σ 1 (b / p ^ b.factorization p) := by
    conv_lhs => rw [← hsplit]
    exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
  have hdv : p ∣ σ 1 b := by
    rw [heq]
    exact Dvd.dvd.mul_left hpb 2
  rw [hmul] at hdv
  rcases (Nat.Prime.dvd_mul hp).mp hdv with h | h
  · exact oma_sigma_pp_not_dvd p _ hp h
  · exact hnd h
