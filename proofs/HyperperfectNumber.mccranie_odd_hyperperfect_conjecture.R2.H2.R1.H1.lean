import OMAReductions.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R2_H2_R1

-- Step HyperperfectNumber.mccranie_odd_hyperperfect_conjecture.R2.H2.R1.H1: hypothesis H1 of reduction HyperperfectNumber.mccranie_odd_hyperperfect_conjecture.R2.H2.R1
-- Credit: @josusanmartin
-- Reducing n = 1 + k (s(n) - 1) modulo a prime p dividing n and using sigma(p^e) = 1 mod p gives p | 1 + k (sigma(n / p^e) - 1), so the hypothesis is contradictory.

open ArithmeticFunction

lemma oma_hyp_local (k n p : ℕ) (hn : 1 < n)
    (hH : n = 1 + k * ((∑ d ∈ n.properDivisors, d) - 1)) (hp : p.Prime) (hpn : p ∣ n) :
    p ∣ 1 + k * (ArithmeticFunction.sigma 1 (n / p ^ n.factorization p) - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hn0 : n ≠ 0 := by omega
  set m := n / p ^ n.factorization p with hm
  set e := n.factorization p with he
  have hsplit : p ^ e * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hcop : Nat.Coprime (p ^ e) m := (Nat.coprime_ordCompl hp hn0).pow_left e
  have hm0 : m ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hsplit; omega
  have hsig : ArithmeticFunction.sigma 1 n = ArithmeticFunction.sigma 1 (p ^ e) * ArithmeticFunction.sigma 1 m := by
    rw [← hsplit]; exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
  have hs1 : 1 ≤ ArithmeticFunction.sigma 1 m := by
    rw [ArithmeticFunction.sigma_one_apply]
    exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
      (Nat.one_mem_divisors.mpr hm0)
  have hprop1 : 1 ≤ ∑ d ∈ n.properDivisors, d := by
    exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
      (Nat.mem_properDivisors.mpr ⟨one_dvd n, hn⟩)
  have hsum : ∑ d ∈ n.divisors, d = ∑ d ∈ n.properDivisors, d + n :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hpe : ((ArithmeticFunction.sigma 1 (p ^ e) : ℕ) : ZMod p) = 1 := by
    rw [ArithmeticFunction.sigma_apply_prime_pow hp, Finset.sum_range_succ']
    push_cast
    simp
  rw [← ZMod.natCast_eq_zero_iff] at hpn ⊢
  have key : ((n : ℕ) : ZMod p) = ((1 + k * ((∑ d ∈ n.properDivisors, d) - 1) : ℕ) : ZMod p) := by
    rw [← hH]
  rw [hpn] at key
  have hs : ((ArithmeticFunction.sigma 1 n : ℕ) : ZMod p) = ((∑ d ∈ n.properDivisors, d : ℕ) : ZMod p) := by
    rw [ArithmeticFunction.sigma_one_apply, hsum]; push_cast; rw [hpn, add_zero]
  rw [hsig] at hs
  push_cast at hs
  rw [hpe, one_mul] at hs
  push_cast [Nat.cast_sub hs1, Nat.cast_sub hprop1] at key ⊢
  rw [hs]; exact key.symm

def oma_IsHyp (k n : ℕ) : Prop :=
  0 < k ∧ 1 < n ∧ n = 1 + k * ((∑ d ∈ n.properDivisors, d) - 1)

theorem OMA.solution : OMA.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R2_H2_R1.H1 := by
  intro k n p _ _ hH _ _ _ _ hp hpn hnd
  exact absurd (oma_hyp_local k n p hH.2.1 hH.2.2 hp hpn) hnd
