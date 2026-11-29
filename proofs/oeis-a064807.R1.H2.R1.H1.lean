import OMAReductions.R_oeis_a064807_R1_H2_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc

open scoped ArithmeticFunction.sigma

private theorem prime_not_dvd_sigma_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ¬ p ∣ σ 1 (p ^ e) := by
  have hsum : p ∣ ∑ i ∈ Finset.range e, p ^ (i + 1) := by
    apply Finset.dvd_sum
    intro i _
    rw [pow_succ]
    exact Nat.dvd_mul_left p (p ^ i)
  intro h
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp, Finset.sum_range_succ', pow_zero] at h
  exact hp.not_dvd_one ((Nat.dvd_add_iff_right hsum).mpr h)

theorem OMA.solution : OMA.R_oeis_a064807_R1_H2_R1.H1 := by
  intro n p hn hmult _ _ hp hpn hrest
  exfalso
  have hsplit : p ^ n.factorization p * (n / p ^ n.factorization p) = n :=
    Nat.ordProj_mul_ordCompl_eq_self n p
  have hcop : (p ^ n.factorization p).Coprime (n / p ^ n.factorization p) :=
    (Nat.coprime_ordCompl hp (Nat.ne_of_gt hn)).pow_left _
  have hdiv : p ∣ σ 1 n := hpn.trans hmult
  rw [← hsplit, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop] at hdiv
  exact hrest ((hp.dvd_mul.mp hdiv).resolve_left (prime_not_dvd_sigma_pow hp _))
