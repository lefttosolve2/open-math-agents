import OMAReductions.R_Erdos1060_erdos_1060_parts_ii_R1_H2_R1_H1_R1

/-!
# Counting shallow shared-prime projections

Each odd prime in the shallow projection divides both k and σ(k), but its
cube does not divide n. It therefore has exponent one in k. Its Euler
factor p + 1 in σ(k) supplies a factor of two, so each projection uses
at most v₂(n) distinct primes. Counting the subsets of this size or smaller
gives the required bound.
-/


open Finset ArithmeticFunction
open scoped BigOperators ArithmeticFunction.sigma

namespace ShallowPrimeCount

private def smallSets (S : Finset ℕ) (r : ℕ) : Finset (Finset ℕ) :=
  S.powerset.filter fun T => T.card ≤ r

private theorem small_sets_bound (S : Finset ℕ) (r : ℕ) :
    (smallSets S r).card ≤ (S.card + 1) ^ r := by
  classical
  induction r with
  | zero =>
    have h : smallSets S 0 ⊆ {∅} := by
      intro T hT
      have hs := (Finset.mem_filter.mp hT).2
      exact Finset.mem_singleton.mpr (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hs))
    simpa using Finset.card_le_card h
  | succ r ih =>
    let choices : Finset (Option ℕ) := insert none (S.image some)
    let put (v : Option ℕ × Finset ℕ) : Finset ℕ := v.1.elim v.2 (fun p => insert p v.2)
    have card_choices : choices.card = S.card + 1 := by
      rw [show choices = insert none (S.image some) by rfl, Finset.card_insert_of_notMem (by simp)]
      rw [Finset.card_image_of_injective S (Option.some_injective ℕ)]
    have covered : smallSets S (r + 1) ⊆ (choices ×ˢ smallSets S r).image put := by
      intro T ht
      obtain ⟨hsub, hcard⟩ := Finset.mem_filter.mp ht
      have hsub := Finset.mem_powerset.mp hsub
      by_cases hemp : T = ∅
      · subst T
        refine Finset.mem_image.mpr ⟨(none, ∅), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
        · simp [choices]
        · simp [smallSets]
      · obtain ⟨p,hp⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        refine Finset.mem_image.mpr ⟨(some p, T.erase p), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
        · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem some (hsub hp))
        · refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hsub), ?_⟩
          rw [Finset.card_erase_of_mem hp]
          omega
        · exact Finset.insert_erase hp
    calc
      _ ≤ ((choices ×ˢ smallSets S r).image put).card := Finset.card_le_card covered
      _ ≤ (choices ×ˢ smallSets S r).card := Finset.card_image_le
      _ = (S.card + 1) * (smallSets S r).card := by rw [Finset.card_product, card_choices]
      _ ≤ _ := by rw [pow_succ']; exact Nat.mul_le_mul_left _ ih

private def shallowSupport (n k : ℕ) : Finset ℕ :=
  k.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ σ 1 k ∧ ¬ p ^ 3 ∣ n)

private theorem shallow_exp {n k p : ℕ} (hkn : k * σ 1 k = n) (hp : p ∈ shallowSupport n k) :
    k.factorization p = 1 := by
  obtain ⟨hpk, _, hshared, hshallow⟩ := Finset.mem_filter.mp hp
  obtain ⟨hprime, hdiv, hk0⟩ := Nat.mem_primeFactors.mp hpk
  have hpos : 0 < k.factorization p := hprime.factorization_pos_of_dvd hk0 hdiv
  by_contra hn
  have h2 : p ^ 2 ∣ k := (hprime.pow_dvd_iff_le_factorization hk0).mpr (by omega)
  have h3 := Nat.mul_dvd_mul h2 hshared
  exact hshallow (by simpa only [← pow_succ, hkn] using h3)

private theorem support_subset {n k : ℕ} (hn : 0 < n) (hkn : k * σ 1 k = n) :
    shallowSupport n k ⊆ n.primeFactors := by
  intro p hp
  obtain ⟨hprime, hpk, _⟩ := Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1
  have hkn' : k ∣ n := ⟨σ 1 k, hkn.symm⟩
  exact Nat.mem_primeFactors.mpr ⟨hprime, hpk.trans hkn', hn.ne'⟩

private theorem support_card {n k : ℕ} (hn : 0 < n) (hkn : k * σ 1 k = n) :
    (shallowSupport n k).card ≤ n.factorization 2 := by
  have hk : k ≠ 0 := by intro h; simp [h, hn.ne'.symm] at hkn
  let piece (p : ℕ) := ∑ x ∈ Finset.range (k.factorization p + 1), p ^ (x * 1)
  have hprod : 2 ^ (shallowSupport n k).card ∣ σ 1 k := by
    rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hk]
    have localDiv : ∀ p ∈ shallowSupport n k, 2 ∣ piece p := by
      intro p hp
      have hr := shallow_exp hkn hp
      have hprime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have hp2 := (Finset.mem_filter.mp hp).2.1
      obtain ⟨j,hj⟩ := hprime.odd_of_ne_two hp2
      dsimp [piece]
      rw [hr]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_mul, one_mul, pow_zero, pow_one, zero_add]
      exact ⟨j + 1, by omega⟩
    have hmin : (∏ _p ∈ shallowSupport n k, (2 : ℕ)) ∣ ∏ p ∈ shallowSupport n k, piece p :=
      Finset.prod_dvd_prod_of_dvd _ _ localDiv
    have hmax := Finset.prod_dvd_prod_of_subset (shallowSupport n k) k.primeFactors piece (Finset.filter_subset _ _)
    have hwhole := hmin.trans hmax
    simpa only [Finset.prod_const] using hwhole
  have hN : 2 ^ (shallowSupport n k).card ∣ n :=
    hkn ▸ (dvd_mul_of_dvd_right hprod k : 2 ^ (shallowSupport n k).card ∣ k * σ 1 k)
  exact (Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mp hN

end ShallowPrimeCount

open ShallowPrimeCount

theorem OMA.solution : OMA.R_Erdos1060_erdos_1060_parts_ii_R1_H2_R1_H1_R1.H1 := by
  intro n hn
  classical
  let admissible := n.divisors.filter fun k => k ≤ Nat.sqrt n ∧ k * σ 1 k = n
  let core (k : ℕ) := ∏ p ∈ k.primeFactors with p ∣ σ 1 k, p ^ k.factorization p
  let project (c : ℕ) := ∏ p ∈ c.primeFactors with p ≠ 2 ∧ ¬ p ^ 3 ∣ n, p ^ c.factorization p
  let values := (admissible.image core).image project
  change values.card ≤ (n.primeFactors.card + 1) ^ n.factorization 2
  let catalog := smallSets n.primeFactors (n.factorization 2)
  let value (S : Finset ℕ) := ∏ p ∈ S, p
  have covered : values ⊆ catalog.image value := by
    intro q hq
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hc
    have hkn := (Finset.mem_filter.mp hk).2.2
    refine Finset.mem_image.mpr ⟨shallowSupport n k, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (support_subset hn hkn), support_card hn hkn⟩
    · change (∏ p ∈ shallowSupport n k, p) = project (core k)
      have hp : project (core k) = ∏ p ∈ shallowSupport n k, p ^ k.factorization p :=
        E1060Parts.shallow_core_eq n k
      rw [hp]
      apply Finset.prod_congr rfl
      intro p hp
      rw [shallow_exp hkn hp, pow_one]
  calc
    _ ≤ (catalog.image value).card := Finset.card_le_card covered
    _ ≤ catalog.card := Finset.card_image_le
    _ ≤ _ := small_sets_bound _ _
