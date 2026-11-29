import OMAReductions.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R1_H2_R1

-- Step HyperperfectNumber.mccranie_odd_hyperperfect_conjecture.R1.H2.R1.H1: hypothesis H1 of reduction HyperperfectNumber.mccranie_odd_hyperperfect_conjecture.R1.H2.R1
-- Credit: @josusanmartin
-- For a k-hyperperfect n and a prime p dividing n, reducing n = 1 + k (s(n) - 1) modulo p with sigma(p^a) = 1 mod p shows p always divides 1 + k (sigma(n / p^a) - 1), so the hypothesis is contradictory.

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

-- verbatim copy of HyperperfectNumber.IsHyperperfect, used only by the scratch test
def oma_IsHyperperfect (k n : ℕ) : Prop :=
  0 < k ∧ 1 < n ∧ n = 1 + k * ((∑ d ∈ n.properDivisors, d) - 1)

lemma oma_sigma_pp_mod (p a : ℕ) (hp : p.Prime) : ∃ t, σ 1 (p ^ a) = 1 + p * t := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp, Finset.sum_range_succ']
  refine ⟨∑ i ∈ Finset.range a, p ^ i, ?_⟩
  rw [Finset.mul_sum, pow_zero, add_comm]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

lemma oma_hyper_dvd (k n p : ℕ) (hn1 : 1 < n) (heq : n = 1 + k * ((∑ d ∈ n.properDivisors, d) - 1))
    (hp : p.Prime) (hpn : p ∣ n) : p ∣ 1 + k * (σ 1 (n / p ^ n.factorization p) - 1) := by
  have hn0 : n ≠ 0 := by omega
  set a := n.factorization p with ha
  set m := n / p ^ a with hm
  have ha1 : 0 < a := hp.factorization_pos_of_dvd hn0 hpn
  have hnm : p ^ a * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hcop : Nat.Coprime (p ^ a) m := Nat.Coprime.pow_left a (Nat.coprime_ordCompl hp hn0)
  have hsig : σ 1 n = σ 1 (p ^ a) * σ 1 m := by
    rw [← hnm]; exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
  obtain ⟨t, ht⟩ := oma_sigma_pp_mod p a hp
  have hsum : σ 1 n = (∑ d ∈ n.properDivisors, d) + n := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have hs1 : 1 ≤ ∑ d ∈ n.properDivisors, d := by
    have h1 : 1 ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd n, hn1⟩
    exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) h1
  have hm0 : m ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hnm; omega
  have hsm1 : 1 ≤ σ 1 m := by
    rw [ArithmeticFunction.sigma_one_apply]
    exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
      (Nat.one_mem_divisors.mpr hm0)
  set s := ∑ d ∈ n.properDivisors, d with hs
  set σm := σ 1 m with hσm
  have hpa : p ∣ p ^ a := dvd_pow_self p (by omega)
  obtain ⟨w, hw⟩ := hpa
  rw [← Int.natCast_dvd_natCast]
  have e1 : ((1 + k * (σm - 1) : ℕ) : ℤ) = 1 + (k : ℤ) * ((σm : ℤ) - 1) := by
    push_cast [Nat.cast_sub hsm1]; ring
  have e2 : (n : ℤ) = 1 + (k : ℤ) * ((s : ℤ) - 1) := by
    have := congrArg (fun x : ℕ => (x : ℤ)) heq
    rw [this]; push_cast [Nat.cast_sub hs1]; ring
  have e3 : (s : ℤ) + n = (1 + p * t) * σm := by
    have := congrArg (fun x : ℕ => (x : ℤ)) (hsum.symm.trans (hsig.trans (by rw [ht])))
    simpa using this
  have e4 : (n : ℤ) = p * w * m := by
    have h' : p * w * m = n := by rw [← hw]; exact hnm
    exact_mod_cast h'.symm
  rw [e1]
  refine ⟨w * m + k * (w * m - t * σm), ?_⟩
  linear_combination -e2 - (k : ℤ) * e3 + (1 + (k : ℤ)) * e4

theorem OMA.solution : OMA.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R1_H2_R1.H1 := by
  intro k n p _ _ hH _ _ _ hp hpn hnd
  exfalso
  obtain ⟨_, hn1, heq⟩ := hH
  exact hnd (oma_hyper_dvd k n p hn1 heq hp hpn)
