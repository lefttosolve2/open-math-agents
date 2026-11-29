import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace E1052P54886H1

open ArithmeticFunction Finset
open scoped BigOperators Classical

lemma cardFactors_prod_primes {α : Type*} [DecidableEq α] (T : Finset α) (f : α → ℕ)
    (hf : ∀ x ∈ T, (f x).Prime) :
    cardFactors (∏ x ∈ T, f x) = T.card := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have haP : (f a).Prime := hf a (Finset.mem_insert_self a s)
    have hsP : ∀ x ∈ s, (f x).Prime := fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have hprod_ne : (∏ x ∈ s, f x) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun x hx => (hsP x hx).ne_zero)
    rw [Finset.prod_insert ha, cardFactors_mul haP.ne_zero hprod_ne,
      cardFactors_eq_one_iff_prime.mpr haP, ih hsP, Finset.card_insert_of_notMem ha, Nat.add_comm]

theorem h1_sol :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro c hc _hsq a S
  dsimp only
  intro _ha _hcard _hRange hS heq
  classical
  let d : ℕ → ℕ := fun p => (S.filter (fun r => r ∣ 1 + p)).card
  let T : Finset ℕ := S.filter (fun p => d p = 0 ∧ ordCompl[2] (1 + p) ≠ 1)
  change T.card ≤ cardFactors c
  let f : ℕ → ℕ := fun p => (ordCompl[2] (1 + p)).minFac
  have hf_prime (p : ℕ) (hp : p ∈ T) : (f p).Prime :=
    Nat.minFac_prime (Finset.mem_filter.mp hp).2.2
  have hf_dvd_succ (p : ℕ) (_hp : p ∈ T) : f p ∣ 1 + p := by
    have h1 : f p ∣ ordCompl[2] (1 + p) := Nat.minFac_dvd (ordCompl[2] (1 + p))
    have h2 : ordCompl[2] (1 + p) ∣ 1 + p := Nat.div_dvd_of_dvd (Nat.ordProj_dvd (1 + p) 2)
    exact dvd_trans h1 h2
  have hf_ne_two (p : ℕ) (_hp : p ∈ T) : f p ≠ 2 := by
    intro h2
    have hdvd : f p ∣ ordCompl[2] (1 + p) := Nat.minFac_dvd (ordCompl[2] (1 + p))
    rw [h2] at hdvd
    exact Nat.not_dvd_ordCompl Nat.prime_two (by omega) hdvd
  have hf_not_S (p : ℕ) (hp : p ∈ T) : f p ∉ S := by
    intro hmemS
    have hd0 : (S.filter (fun r => r ∣ 1 + p)).card = 0 := (Finset.mem_filter.mp hp).2.1
    have hmemF : f p ∈ S.filter (fun r => r ∣ 1 + p) :=
      Finset.mem_filter.mpr ⟨hmemS, hf_dvd_succ p hp⟩
    exact Finset.card_ne_zero_of_mem hmemF hd0
  have hf_cop (p : ℕ) (hp : p ∈ T) :
      (f p).Coprime ((2 * 2 ^ a) * ∏ q ∈ S, q) := by
    have hprime := hf_prime p hp
    have hcop2 : (f p).Coprime 2 :=
      (hprime.coprime_iff_not_dvd).mpr fun hdvd =>
        hf_ne_two p hp ((Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp hdvd)
    have hcop2a : (f p).Coprime (2 * 2 ^ a) := hcop2.mul_right (hcop2.pow_right a)
    have hcopS : (f p).Coprime (∏ q ∈ S, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      refine (hprime.coprime_iff_not_dvd).mpr fun hdvd => ?_
      have hfq : f p = q := (Nat.prime_dvd_prime_iff_eq hprime (hS q hq).1).mp hdvd
      exact hf_not_S p hp (hfq ▸ hq)
    exact hcop2a.mul_right hcopS
  have hprod_cop : (∏ p ∈ T, f p).Coprime ((2 * 2 ^ a) * ∏ q ∈ S, q) :=
    Nat.Coprime.prod_left hf_cop
  have hprod_dvd_T : (∏ p ∈ T, f p) ∣ ∏ p ∈ T, (1 + p) :=
    Finset.prod_dvd_prod_of_dvd f (fun p => 1 + p) hf_dvd_succ
  have hT_dvd_S : (∏ p ∈ T, (1 + p)) ∣ ∏ p ∈ S, (1 + p) :=
    Finset.prod_dvd_prod_of_subset T S (fun p => 1 + p) (Finset.filter_subset _ _)
  have hprod_dvd_rhs : (∏ p ∈ T, f p) ∣ ((2 * 2 ^ a) * ∏ q ∈ S, q) * c := by
    have h1 : (∏ p ∈ T, f p) ∣ (∏ p ∈ (2 ^ a * c).primeFactors,
        (1 + p ^ (2 ^ a * c).factorization p)) * ∏ p ∈ S, (1 + p) :=
      dvd_trans (dvd_trans hprod_dvd_T hT_dvd_S) (dvd_mul_left _ _)
    rw [heq] at h1
    have hring : (2 * (2 ^ a * c)) * (∏ q ∈ S, q) = ((2 * 2 ^ a) * ∏ q ∈ S, q) * c := by ring
    rwa [hring] at h1
  have hdvd_c : (∏ p ∈ T, f p) ∣ c := hprod_cop.dvd_of_dvd_mul_left hprod_dvd_rhs
  obtain ⟨k, hk⟩ := hdvd_c
  have hc_ne : c ≠ 0 := hc.pos.ne'
  have hprod_ne : (∏ p ∈ T, f p) ≠ 0 := left_ne_zero_of_mul (hk ▸ hc_ne)
  have hk_ne : k ≠ 0 := right_ne_zero_of_mul (hk ▸ hc_ne)
  calc
    T.card = cardFactors (∏ p ∈ T, f p) := (cardFactors_prod_primes T f hf_prime).symm
    _ ≤ cardFactors (∏ p ∈ T, f p) + cardFactors k := Nat.le_add_right _ _
    _ = cardFactors c := by rw [hk, cardFactors_mul hprod_ne hk_ne]

end E1052P54886H1

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H2_R1_H2_R1.H1 :=
  E1052P54886H1.h1_sol
