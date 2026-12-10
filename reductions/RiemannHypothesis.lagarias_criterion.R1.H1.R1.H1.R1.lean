import OMAReductions.R_RiemannHypothesis_lagarias_criterion_R1_H1_R1

/-!
# Forward Robin Inequality (Lagarias Criterion Step R1.H1.R1.H1): Euler-Product Closure & Range Split

Reduces `OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R1.H1` (the forward Robin inequality
`RiemannHypothesis → ∀ n > 5040, σ(n) < e^γ n log(log n)`) by proving unconditionally:

1. **Lower bound `1/2 < γ` (`half_lt_eulerMascheroniConstant`)**: From
   `eulerMascheroniSeq 7 = H_7 - log 8 = 363/140 - 3 log 2 < γ` and `Real.log_two_lt_d9`.
2. **Lower bound `3 < e^γ log(log n)` for all `n > 5040` (`three_lt_exp_gamma_mul_log_log`)**:
   Using `e < 2.7182818286` (`Real.exp_one_lt_d9`), `e^8 < 5040 < n`, `e^2 < 8 < log n`,
   and `3/2 < e^(1/2) < e^γ`.
3. **Exact Euler-product upper bound (`sigma_div_le_euler_prod`)**: For every `n > 0`,
   `(σ 1 n : ℝ) / n ≤ ∏ p ∈ n.primeFactors, (p : ℝ) / (p - 1)`.
4. **Unconditional closure of all `n > 5040` with Euler product `≤ 3` (`robin_of_euler_prod_le_three`)**:
   Unconditionally proves Robin's inequality (without assuming RH) for every `n > 5040` satisfying
   `∏ p ∈ n.primeFactors, (p : ℝ) / (p - 1) ≤ 3` — covering all primes, all prime powers, all
   integers with at most 2 distinct prime factors (`2 * 3/2 = 3`), all odd integers with at most 4
   distinct prime factors (`(3/2)(5/4)(7/6)(11/10) < 3`), etc.
5. **Finite vs. analytic range split**: Splits the remaining `3 < ∏ p ∈ n.primeFactors, p / (p - 1)`
   integers into:
   - `H1`: Finite verification range (`5040 < n`, `log n ≤ exp 30`, `3 < ∏ p ∈ n.primeFactors, p/(p-1)`).
   - `H2`: Analytic RH range (`exp 30 < log n`, `3 < ∏ p ∈ n.primeFactors, p/(p-1)`) in logarithmic form.
-/

namespace OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R1_H1_R1

open Real
open scoped ArithmeticFunction.sigma

private lemma half_lt_eulerMascheroniConstant : (1 / 2 : ℝ) < Real.eulerMascheroniConstant := by
  have h7 : Real.eulerMascheroniSeq 7 < Real.eulerMascheroniConstant :=
    Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 7
  have hH7 : (harmonic 7 : ℝ) = 363 / 140 := by
    norm_num [harmonic, Finset.sum_range_succ]
  have hlog8 : Real.log ((7 : ℕ) + 1 : ℝ) = 3 * Real.log 2 := by
    have h8 : ((7 : ℕ) + 1 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [h8, Real.log_pow]
    norm_num
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hseq : Real.eulerMascheroniSeq 7 = (harmonic 7 : ℝ) - Real.log ((7 : ℕ) + 1 : ℝ) := by
    simp [Real.eulerMascheroniSeq]
  rw [hseq, hH7, hlog8] at h7
  linarith

private lemma three_lt_exp_gamma_mul_log_log {n : ℕ} (hn : 5040 < n) :
    (3 : ℝ) < Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (n : ℝ)) := by
  have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he1_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have he8 : Real.exp 8 < (n : ℝ) := by
    have h1 : Real.exp 8 = (Real.exp 1) ^ (8 : ℕ) := by
      rw [← Real.exp_nat_mul]; norm_num
    have h2 : (Real.exp 1) ^ (8 : ℕ) < (2.7182818286 : ℝ) ^ (8 : ℕ) :=
      pow_lt_pow_left₀ he1 he1_pos.le (by norm_num)
    have h3 : (2.7182818286 : ℝ) ^ (8 : ℕ) < (5040 : ℝ) := by norm_num
    have h4 : (5040 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    linarith
  have hlogn : (8 : ℝ) < Real.log (n : ℝ) := by
    rwa [Real.lt_log_iff_exp_lt hn_pos]
  have he2 : Real.exp 2 < Real.log (n : ℝ) := by
    have h1 : Real.exp 2 = (Real.exp 1) ^ (2 : ℕ) := by
      rw [← Real.exp_nat_mul]; norm_num
    have h2 : (Real.exp 1) ^ (2 : ℕ) < (2.7182818286 : ℝ) ^ (2 : ℕ) :=
      pow_lt_pow_left₀ he1 he1_pos.le (by norm_num)
    have h3 : (2.7182818286 : ℝ) ^ (2 : ℕ) < 8 := by norm_num
    linarith
  have hloglogn : (2 : ℝ) < Real.log (Real.log (n : ℝ)) := by
    rwa [Real.lt_log_iff_exp_lt (by linarith : (0 : ℝ) < Real.log (n : ℝ))]
  have hexp_gamma : (3 / 2 : ℝ) < Real.exp Real.eulerMascheroniConstant := by
    have h1 : (3 / 2 : ℝ) < Real.exp (1 / 2 : ℝ) := by
      have hsq := Real.add_one_lt_exp (by norm_num : (1 / 2 : ℝ) ≠ 0)
      linarith
    exact lt_trans h1 (Real.exp_lt_exp.mpr half_lt_eulerMascheroniConstant)
  nlinarith

private lemma sigma_prime_pow_div_le {p k : ℕ} (hp : p.Prime) :
    ((σ 1 (p ^ k) : ℕ) : ℝ) / ((p ^ k : ℕ) : ℝ) ≤ (p : ℝ) / ((p : ℝ) - 1) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hpk : (0 : ℝ) < (p : ℝ) ^ k := pow_pos (by linarith) k
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  push_cast
  rw [div_le_div_iff₀ hpk hpm1]
  have hgeom : (∑ i ∈ Finset.range (k + 1), (p : ℝ) ^ i) * ((p : ℝ) - 1) =
      (p : ℝ) ^ (k + 1) - 1 := by
    simpa [mul_comm] using geom_sum_mul (p : ℝ) (k + 1)
  rw [hgeom, pow_succ]
  linarith

private lemma sigma_prod_of_pairwise_coprime {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hcop : Set.Pairwise (s : Set ι) (fun i j => Nat.Coprime (f i) (f j))) :
    σ 1 (∏ i ∈ s, f i) = ∏ i ∈ s, σ 1 (f i) := by
  induction s using Finset.cons_induction with
  | empty => exact (ArithmeticFunction.isMultiplicative_sigma (k := 1)).1
  | cons a s has ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    have ha_cop : Nat.Coprime (f a) (∏ i ∈ s, f i) :=
      Nat.Coprime.prod_right fun i hi =>
        hcop (Finset.mem_cons_self a s) (Finset.mem_cons_of_mem hi) (by rintro rfl; exact has hi)
    rw [(ArithmeticFunction.isMultiplicative_sigma (k := 1)).2 ha_cop,
      ih (hcop.mono (by intro x hx; exact Finset.mem_cons_of_mem hx))]

private lemma sigma_div_le_euler_prod {n : ℕ} (hn : n ≠ 0) :
    ((σ 1 n : ℕ) : ℝ) / (n : ℝ) ≤ ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
  have hfac : ∏ p ∈ n.primeFactors, p ^ (n.factorization p) = n :=
    Nat.prod_factorization_pow_eq_self hn
  have hcop : Set.Pairwise (n.primeFactors : Set ℕ)
      (fun p q => Nat.Coprime (p ^ (n.factorization p)) (q ^ (n.factorization q))) := by
    intro p hp q hq hpq
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _
  have hsig : σ 1 n = ∏ p ∈ n.primeFactors, σ 1 (p ^ (n.factorization p)) := by
    calc σ 1 n = σ 1 (∏ p ∈ n.primeFactors, p ^ (n.factorization p)) := by rw [hfac]
      _ = ∏ p ∈ n.primeFactors, σ 1 (p ^ (n.factorization p)) :=
        sigma_prod_of_pairwise_coprime n.primeFactors _ hcop
  have hdiv : ((σ 1 n : ℕ) : ℝ) / (n : ℝ) =
      ∏ p ∈ n.primeFactors, ((σ 1 (p ^ (n.factorization p)) : ℕ) : ℝ) /
        ((p ^ (n.factorization p) : ℕ) : ℝ) := by
    calc ((σ 1 n : ℕ) : ℝ) / (n : ℝ)
        = ((∏ p ∈ n.primeFactors, σ 1 (p ^ (n.factorization p)) : ℕ) : ℝ) /
            ((∏ p ∈ n.primeFactors, p ^ (n.factorization p) : ℕ) : ℝ) := by
          rw [hsig, hfac]
      _ = (∏ p ∈ n.primeFactors, ((σ 1 (p ^ (n.factorization p)) : ℕ) : ℝ)) /
            (∏ p ∈ n.primeFactors, ((p ^ (n.factorization p) : ℕ) : ℝ)) := by
          push_cast; rfl
      _ = ∏ p ∈ n.primeFactors, ((σ 1 (p ^ (n.factorization p)) : ℕ) : ℝ) /
            ((p ^ (n.factorization p) : ℕ) : ℝ) := by
          rw [Finset.prod_div_distrib]
  rw [hdiv]
  refine Finset.prod_le_prod (fun p _ => by positivity) (fun p hp => ?_)
  exact sigma_prime_pow_div_le (Nat.prime_of_mem_primeFactors hp)

/-- Unconditional Robin inequality for all `n > 5040` with Euler product `∏_{p ∣ n} p/(p-1) ≤ 3`. -/
private lemma robin_of_euler_prod_le_three {n : ℕ} (hn : 5040 < n)
    (heuler : (∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1)) ≤ 3) :
    (σ 1 n : ℝ) < Real.exp Real.eulerMascheroniConstant * (n : ℝ) * Real.log (Real.log (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h1 : ((σ 1 n : ℕ) : ℝ) / (n : ℝ) ≤ 3 :=
    (sigma_div_le_euler_prod (by omega)).trans heuler
  have h2 : (3 : ℝ) < Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (n : ℝ)) :=
    three_lt_exp_gamma_mul_log_log hn
  have h3 : ((σ 1 n : ℕ) : ℝ) / (n : ℝ) <
      Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (n : ℝ)) :=
    lt_of_le_of_lt h1 h2
  rw [div_lt_iff₀ hn_pos] at h3
  linarith

/-- Finite range (`5040 < n`, `log n ≤ exp 30`) restricted to integers with large Euler product
`3 < ∏_{p ∣ n} p / (p - 1)`. -/
def H1 : Prop :=
  ∀ n : ℕ, 5040 < n → Real.log (n : ℝ) ≤ Real.exp 30 →
    (3 : ℝ) < (∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1)) →
    (σ 1 n : ℝ) < Real.exp Real.eulerMascheroniConstant * (n : ℝ) * Real.log (Real.log (n : ℝ))

/-- Analytic RH range (`exp 30 < log n`) in logarithmic form, restricted to integers with large
Euler product `3 < ∏_{p ∣ n} p / (p - 1)`. -/
def H2 : Prop :=
  RiemannHypothesis → ∀ n : ℕ, 5040 < n → Real.exp 30 < Real.log (n : ℝ) →
    (3 : ℝ) < (∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1)) →
    Real.log ((σ 1 n : ℝ) / (n : ℝ)) <
      Real.eulerMascheroniConstant + Real.log (Real.log (Real.log (n : ℝ)))

theorem main : H1 → H2 → OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R1.H1 := by
  intro hfin hana hRH n hn
  by_cases heuler : (∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1)) ≤ 3
  · exact robin_of_euler_prod_le_three hn heuler
  · push Not at heuler
    by_cases hlog : Real.log (n : ℝ) ≤ Real.exp 30
    · exact hfin n hn hlog heuler
    · push Not at hlog
      have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hσpos : (0 : ℝ) < (σ 1 n : ℝ) := by
        have : 0 < σ 1 n := by rw [ArithmeticFunction.sigma_pos_iff]; omega
        exact_mod_cast this
      have hlog1 : 1 < Real.log (n : ℝ) := by
        have hexp := Real.add_one_le_exp (30 : ℝ)
        linarith
      have hlt := Real.exp_lt_exp.mpr (hana hRH n hn hlog heuler)
      rw [Real.exp_log (div_pos hσpos hn0), Real.exp_add, Real.exp_log (Real.log_pos hlog1)] at hlt
      rw [div_lt_iff₀ hn0] at hlt
      simpa only [mul_assoc, mul_comm (Real.log (Real.log (n : ℝ))) (n : ℝ)] using hlt

end OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R1_H1_R1
