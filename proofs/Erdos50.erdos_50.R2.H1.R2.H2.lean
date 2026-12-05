import OMAReductions.R_Erdos50_erdos_50_R2_H1_R2
import Mathlib

/-!
# Proof of Erdos50.erdos_50.R2.H1.R2.H2

For every positive integer `d`, its squarefree kernel `r = ∏ p ∈ d.primeFactors, p`
satisfies `Squarefree r`, `0 < r`, `r ≤ d`, and `(r.totient : ℝ) / r = (d.totient : ℝ) / d`.
-/

namespace OMA.P_Erdos50_erdos_50_R2_H1_R2_H2

private lemma totient_div_eq_prod_primeFactors {n : ℕ} (hn : 0 < n) :
    (Nat.totient n : ℝ) / n = ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
  have hQ : (Nat.totient n : ℚ) = (n : ℚ) * ∏ p ∈ n.primeFactors, (1 - (p : ℚ)⁻¹) :=
    Nat.totient_eq_mul_prod_factors n
  have hR : (Nat.totient n : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have := congrArg (fun q : ℚ => (q : ℝ)) hQ
    simpa [Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_inv, Rat.cast_natCast] using this
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [hR, mul_div_cancel_left₀ _ hnR]

private lemma primeFactors_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).primeFactors = S := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp]
    have hp_prime : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hs_ne : ∏ q ∈ s, q ≠ 0 :=
      (Finset.prod_pos fun q hq => (hs_prime q hq).pos).ne'
    rw [Nat.primeFactors_mul hp_prime.ne_zero hs_ne, hp_prime.primeFactors, ih hs_prime]
    ext q; simp

private lemma primeFactors_prod_primeFactors (d : ℕ) :
    (∏ p ∈ d.primeFactors, p).primeFactors = d.primeFactors :=
  primeFactors_prod_primes d.primeFactors fun _ hp => Nat.prime_of_mem_primeFactors hp

private lemma squarefree_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp]
    have hp_prime : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hne : p ≠ q := fun h => hp (h ▸ hq)
      exact (Nat.coprime_primes hp_prime (hs_prime q hq)).mpr hne
    exact (Nat.squarefree_mul hcop).mpr ⟨hp_prime.squarefree, ih hs_prime⟩

end OMA.P_Erdos50_erdos_50_R2_H1_R2_H2

theorem OMA.solution : OMA.R_Erdos50_erdos_50_R2_H1_R2.H2 := by
  intro d hd
  let r : ℕ := ∏ p ∈ d.primeFactors, p
  have hr_pos : 0 < r := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hr_dvd : r ∣ d := Nat.prod_primeFactors_dvd d
  have hr_le : r ≤ d := Nat.le_of_dvd hd hr_dvd
  have hr_sq : Squarefree r :=
    OMA.P_Erdos50_erdos_50_R2_H1_R2_H2.squarefree_prod_primes d.primeFactors
      (fun p hp => Nat.prime_of_mem_primeFactors hp)
  refine ⟨r, hr_sq, hr_pos, hr_le, ?_⟩
  rw [OMA.P_Erdos50_erdos_50_R2_H1_R2_H2.totient_div_eq_prod_primeFactors hr_pos,
    OMA.P_Erdos50_erdos_50_R2_H1_R2_H2.totient_div_eq_prod_primeFactors hd,
    OMA.P_Erdos50_erdos_50_R2_H1_R2_H2.primeFactors_prod_primeFactors]
