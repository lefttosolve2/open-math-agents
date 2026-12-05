import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
A valuation bound for the balance equation of a unitary perfect number.
For each exceptional shift p+1, choose an odd prime divisor r. The product
of the chosen primes outside S divides c, so their number with multiplicity
is at most Ω(c). A prime inside S divides at most one shift. Each chosen
one is 2 modulo 3 and uses one unit of the 3-adic budget of the balance
equation. Together these give Ω(c) + v₃(c) + 1.

Rob Van registered this step and developed the uniqueness argument for divisors
inside S in https://github.com/lefttosolve2/open-math-agents/pull/98881.
For @follperson, OpenAI Codex (gpt-6.1-sol) proved the valuation estimates,
multiplicity count and full step. OpenAI Codex (gpt-6.2-astra) identified the
target, reviewed the proof and coordinated verification.
-/
namespace PrimeCapacity
open Finset ArithmeticFunction

lemma prime_product_valuation (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (r : ℕ) (hr : r.Prime) :
    (∏ p ∈ S, p).factorization r = if r ∈ S then 1 else 0 := by
  rw [Nat.factorization_prod_apply (fun p hp => (hS p hp).ne_zero)]
  by_cases h : r ∈ S
  · rw [if_pos h, Finset.sum_eq_single_of_mem r h]
    · exact hr.factorization_self
    · intro p hp hpr
      exact Nat.factorization_eq_zero_of_not_dvd (fun hd =>
        hpr (((Nat.prime_dvd_prime_iff_eq hr (hS p hp)).mp hd).symm))
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro p hp
    exact Nat.factorization_eq_zero_of_not_dvd (fun hd =>
      h ((Nat.prime_dvd_prime_iff_eq hr (hS p hp)).mp hd ▸ hp))

lemma balance_budget {c a u : ℕ} {S : Finset ℕ} (hc : c ≠ 0)
    (hS : ∀ p ∈ S, p.Prime)
    (hbal : u * (∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S,p))
    {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) :
    (∑ p ∈ S, (1+p).factorization r) ≤ c.factorization r + if r ∈ S then 1 else 0 := by
  have hp : ∀ p ∈ S, p ≠ 0 := fun p h => (hS p h).ne_zero
  have hR : 2*(2^a*c)*(∏ p ∈ S,p) ≠ 0 := by
    exact Nat.mul_ne_zero (Nat.mul_ne_zero (by decide) (Nat.mul_ne_zero (pow_ne_zero _ (by decide)) hc))
      (Finset.prod_ne_zero_iff.mpr hp)
  have hL : (∏ p ∈ S, (1+p)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p _ => by omega)
  have hd : (∏ p ∈ S, (1+p)) ∣ 2*(2^a*c)*(∏ p ∈ S,p) := hbal ▸ dvd_mul_left _ _
  have hv := (Nat.factorization_le_iff_dvd hL hR).mpr hd r
  rw [Nat.factorization_prod_apply (fun p hp => by omega),
    Nat.factorization_mul (Nat.mul_ne_zero (by decide) (Nat.mul_ne_zero (pow_ne_zero _ (by decide)) hc))
      (Finset.prod_ne_zero_iff.mpr hp),
    Nat.factorization_mul (by decide) (Nat.mul_ne_zero (pow_ne_zero _ (by decide)) hc),
    Nat.factorization_mul (pow_ne_zero _ (by decide)) hc,
    Nat.factorization_pow] at hv
  simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at hv
  rw [prime_product_valuation S hS r hr] at hv
  have hz : (2:ℕ).factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun hd => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hd))
  simpa [hz] using hv

lemma omega_prod (S : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ p ∈ S, (f p).Prime) :
    cardFactors (∏ p ∈ S, f p) = S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hS : ∀ q ∈ S, (f q).Prime := fun q hq => hf q (by simp [hq])
    rw [Finset.prod_insert hp,
      cardFactors_mul (hf p (by simp)).ne_zero (Finset.prod_ne_zero_iff.mpr (fun q hq => (hS q hq).ne_zero)),
      cardFactors_apply_prime (hf p (by simp)), ih hS, Finset.card_insert_of_notMem hp]
    omega

lemma outside_count {c a u : ℕ} {S B : Finset ℕ} (hc : c ≠ 0)
    (hS : ∀ p ∈ S, p.Prime)
    (hbal : u * (∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S,p))
    (hBS : B ⊆ S) (f : ℕ → ℕ)
    (hf : ∀ p ∈ B, (f p).Prime ∧ f p ≠ 2 ∧ f p ∉ S ∧ f p ∣ 1+p) :
    B.card ≤ ∑ r ∈ c.primeFactors, c.factorization r := by
  have hprime : ∀ p ∈ B, (f p).Prime := fun p hp => (hf p hp).1
  have hd : (∏ p ∈ B, f p) ∣ 2*(2^a*c)*(∏ p ∈ S,p) := by
    apply dvd_trans (Finset.prod_dvd_prod_of_dvd f (fun p => 1+p) (fun p hp => (hf p hp).2.2.2))
    apply dvd_trans (Finset.prod_dvd_prod_of_subset B S (fun p => 1+p) hBS)
    exact hbal ▸ dvd_mul_left _ _
  have cop : (∏ p ∈ B, f p).Coprime (2^(a+1)*(∏ p ∈ S,p)) := by
    apply Nat.Coprime.prod_left
    intro p hp
    apply (hprime p hp).coprime_iff_not_dvd.mpr
    intro h
    rcases (hprime p hp).dvd_mul.mp h with h | h
    · exact (hf p hp).2.1 ((Nat.prime_dvd_prime_iff_eq (hprime p hp) Nat.prime_two).mp
        ((hprime p hp).dvd_of_dvd_pow h))
    · obtain ⟨q,hq,hdq⟩ := ((hprime p hp).prime.dvd_finsetProd_iff _).mp h
      exact (hf p hp).2.2.1 (((Nat.prime_dvd_prime_iff_eq (hprime p hp) (hS q hq)).mp hdq).symm ▸ hq)
  have hdiv : (∏ p ∈ B, f p) ∣ c := cop.dvd_of_dvd_mul_left (by
    convert hd using 1
    rw [pow_succ]
    ring)
  obtain ⟨t,ht⟩ := hdiv
  have hprod : (∏ p ∈ B, f p) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hp => (hprime p hp).ne_zero)
  have ht0 : t ≠ 0 := by rintro rfl; simp_all
  have hΩ : cardFactors c = B.card + cardFactors t := by
    rw [ht,cardFactors_mul hprod ht0,omega_prod B f hprime]
  have heq : cardFactors c = ∑ r ∈ c.primeFactors, c.factorization r := by
    rw [cardFactors_eq_sum_factorization,Finsupp.sum]
    rfl
  omega

lemma inside_count {c a u : ℕ} {S B : Finset ℕ} (hc : c ≠ 0)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c)
    (hbal : u * (∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S,p))
    (hBS : B ⊆ S) (f : ℕ → ℕ)
    (hf : ∀ p ∈ B, f p ∈ S ∧ f p % 3 = 2 ∧ f p ∣ 1+p)
    (hf2 : ∀ p ∈ B, f p ≠ 2) :
    B.card ≤ c.factorization 3 + 1 := by
  have hinj : Set.InjOn f B := by
    intro p hp q hq heq
    by_contra hpq
    let r := f p
    have hr : r ∈ S := (hf p hp).1
    have hrprime := (hS r hr).1
    have hr2 : r ≠ 2 := hf2 p hp
    have hr0 : c.factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd
      (fun h => (hS r hr).2 (dvd_mul_of_dvd_right h _))
    have bound := balance_budget hc (fun z hz => (hS z hz).1) hbal hrprime hr2
    rw [hr0,if_pos hr,zero_add] at bound
    have sub : ({p,q} : Finset ℕ) ⊆ S := by
      intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact hBS hp
      · exact hBS hq
    have hv := Finset.sum_le_sum_of_subset sub (f := fun z => (1+z).factorization r)
    rw [Finset.sum_pair hpq] at hv
    have h1 := hrprime.factorization_pos_of_dvd (by omega : 1+p ≠ 0) (hf p hp).2.2
    have h2 := hrprime.factorization_pos_of_dvd (by omega : 1+q ≠ 0)
      (show r ∣ 1+q by simpa only [r,heq] using (hf q hq).2.2)
    omega
  let R := B.image f
  have hRS : R ⊆ S := by
    rintro r hr
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hr
    exact (hf p hp).1
  have hmod : ∀ r ∈ R, r%3=2 := by
    rintro r hr
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hr
    exact (hf p hp).2.1
  have bound := balance_budget hc (fun z hz => (hS z hz).1) hbal Nat.prime_three (by decide : 3≠2)
  have cnt : R.card ≤ ∑ p ∈ S, (1+p).factorization 3 := by
    calc
      R.card = ∑ _p ∈ R, 1 := by simp
      _ ≤ ∑ p ∈ R, (1+p).factorization 3 := Finset.sum_le_sum (fun p hp =>
        Nat.prime_three.factorization_pos_of_dvd (by omega) (by have := hmod p hp; omega))
      _ ≤ _ := Finset.sum_le_sum_of_subset hRS
  have heq : R.card = B.card := Finset.card_image_of_injOn hinj
  split_ifs at bound <;> omega

end PrimeCapacity


namespace PrimeCapacity
open Finset

/-- Every bad shifted prime is charged either to Ω(c), or to a distinct
supplier whose own shift consumes a factor of three. -/
theorem complete (c a u : ℕ) (S : Finset ℕ) (hc : c ≠ 0)
    (hS : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2^a*c)
    (hbal : u * (∏ q ∈ S, (1+q)) = 2*(2^a*c)*(∏ q ∈ S,q)) :
    (S.filter (fun p => p%3=1 ∧ ∃ r ∈ (ordCompl[2] (1+p)).primeFactors,
      r ∉ S ∨ r%3 ≠ 1)).card ≤ (∑ r ∈ c.primeFactors, c.factorization r) + c.factorization 3 + 1 := by
  classical
  let B := S.filter (fun p => p%3=1 ∧ ∃ r ∈ (ordCompl[2] (1+p)).primeFactors,
    r ∉ S ∨ r%3 ≠ 1)
  have hBS : B ⊆ S := Finset.filter_subset _ _
  have witnesses : ∀ p ∈ B, ∃ r : ℕ,
      r.Prime ∧ r ≠ 2 ∧ r ∣ 1+p ∧ (r ∉ S ∨ r%3 ≠ 1) := by
    intro p hp
    obtain ⟨_,_,r,hr,hs⟩ := Finset.mem_filter.mp hp
    obtain ⟨hprime,hdiv,_⟩ := Nat.mem_primeFactors.mp hr
    refine ⟨r,hprime,?_,hdiv.trans (Nat.ordCompl_dvd _ _),hs⟩
    intro heq
    subst r
    exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1+p ≠ 0) hdiv
  choose! f hf using witnesses
  have inside := inside_count hc hS hbal
    (Finset.Subset.trans (Finset.filter_subset (fun p => f p ∈ S) B) hBS) f
    (by
      intro p hp
      obtain ⟨hpB,hfS⟩ := Finset.mem_filter.mp hp
      obtain ⟨hprime,_,hdiv,hbad⟩ := hf p hpB
      have hpmod := (Finset.mem_filter.mp hpB).2.1
      have hnot1 : f p % 3 ≠ 1 := hbad.resolve_left (not_not.mpr hfS)
      have hnot0 : f p % 3 ≠ 0 := by
        intro hzero
        have heq : 3 = f p := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hprime).mp
          (Nat.dvd_of_mod_eq_zero hzero)
        have hdiv3 : 3 ∣ 1+p := by simpa only [← heq] using hdiv
        have := Nat.mod_eq_zero_of_dvd hdiv3
        omega
      exact ⟨hfS,by have := Nat.mod_lt (f p) (by decide : 0<3); omega,hdiv⟩)
    (by intro p hp; exact (hf p (Finset.mem_filter.mp hp).1).2.1)
  have outside := outside_count hc (fun p hp => (hS p hp).1) hbal
    (Finset.Subset.trans (Finset.filter_subset (fun p => ¬f p ∈ S) B) hBS) f
    (by
      intro p hp
      obtain ⟨hpB,hout⟩ := Finset.mem_filter.mp hp
      obtain ⟨hprime,h2,hdiv,_⟩ := hf p hpB
      exact ⟨hprime,h2,hout,hdiv⟩)
  have hsum := Finset.card_filter_add_card_filter_not (s := B) (fun p => f p ∈ S)
  change B.card ≤ _
  omega

end PrimeCapacity

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R1_H2_R1_H1_R1.H1 := PrimeCapacity.complete
