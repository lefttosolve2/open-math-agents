import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
Credit: @bennybuoy

For an odd exact prime power q^e with even e, choose an odd prime r dividing
1 + q^e. The unitary divisor product forces r to divide n. Distinct chosen
primes give a matching. At a fixed r, the half powers lie in at most two
residue classes, and k sources force r^k to divide n.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R4

open OMA.R_Erdos1052_erdos_1052_R1

private lemma half_power_sq {r q e : ℕ} (he : Even e) (hd : r ∣ 1 + q ^ e) :
    ((q : ZMod r) ^ (e / 2)) ^ 2 = -1 := by
  obtain ⟨k, hk⟩ := he
  rw [← pow_mul, show e / 2 * 2 = e by omega]
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at h
  linear_combination h

private lemma exists_receiver {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q ∈ n.primeFactors) (hq2 : q ≠ 2) (he : 2 ≤ n.factorization q)
    (hev : Even (n.factorization q)) :
    ∃ r ∈ n.primeFactors, r % 4 = 1 ∧ r ∣ 1 + q ^ n.factorization q := by
  obtain ⟨k, hk⟩ := hev
  have hp := Nat.prime_of_mem_primeFactors hq
  obtain ⟨t, ht⟩ := (hp.odd_of_ne_two hq2).pow (n := k)
  have hlarge := Nat.le_self_pow (by omega : k ≠ 0) q
  have htpos : 0 < t := by have := hp.two_le; omega
  let d := 2 * (t * (t + 1)) + 1
  have hd : d ≠ 1 := by dsimp [d]; nlinarith
  obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hd
  have hr2 : r ≠ 2 := by
    rintro rfl
    dsimp [d] at hrd
    omega
  have hval : 1 + q ^ n.factorization q = 2 * d := by
    rw [hk, pow_add, ht]
    dsimp [d]
    ring
  have hdiv : r ∣ 1 + q ^ n.factorization q := hval ▸ hrd.trans (dvd_mul_left _ _)
  have hprod := Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hq
  rw [prod_eq_two_mul hn] at hprod
  have hrn := (hr.odd_of_ne_two hr2).coprime_two_right.dvd_of_dvd_mul_left (hdiv.trans hprod)
  have : Fact r.Prime := ⟨hr⟩
  have hmod := ZMod.mod_four_ne_three_of_sq_eq_neg_one (half_power_sq ⟨k, hk⟩ hdiv)
  obtain ⟨j, hj⟩ := hr.odd_of_ne_two hr2
  exact ⟨r, Nat.mem_primeFactors.mpr ⟨hr, hrn, hn.2.ne'⟩, by omega, hdiv⟩

private lemma pow_card_dvd {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : Odd r) {S : Finset ℕ} (hS : S ⊆ n.primeFactors)
    (hd : ∀ q ∈ S, r ∣ 1 + q ^ n.factorization q) : r ^ S.card ∣ n := by
  apply (hr.coprime_two_right.pow_left _).dvd_of_dvd_mul_left
  rw [← prod_eq_two_mul hn, ← Finset.prod_const]
  exact (Finset.prod_dvd_prod_of_dvd _ _ hd).trans
    (Finset.prod_dvd_prod_of_subset _ _ _ hS)

/-- Bound the size of a matching between even-exponent sources and distinct
prime divisors of n congruent to one modulo four. -/
def H1 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ (S : Finset ℕ) (f : ℕ → ℕ), S ⊆ n.primeFactors →
      Set.InjOn f S → (∀ q ∈ S, q ≠ 2 ∧ 2 ≤ n.factorization q ∧
        Even (n.factorization q) ∧ f q ∈ n.primeFactors ∧
        f q % 4 = 1 ∧ f q ∣ 1 + q ^ n.factorization q) → S.card ≤ M

/-- Bound the number of odd prime powers q^e exactly dividing n for which
the half powers q^(e/2) occupy one root class of minus one modulo r, when
n contains at least one copy of r per source. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ r ∈ n.primeFactors, r % 4 = 1 → ∀ a : ZMod r, a ^ 2 = -1 →
      ∀ S : Finset ℕ, S ⊆ n.primeFactors → r ^ S.card ∣ n →
        (∀ q ∈ S, q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Even (n.factorization q) ∧
          (q : ZMod r) ^ (n.factorization q / 2) = a) → S.card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R4.H2 := by
  classical
  rintro ⟨M, hM⟩ ⟨B, hB⟩
  refine ⟨(B * 2) * M, fun n hn hnsq => ?_⟩
  let E := n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Even (n.factorization q))
  change E.card ≤ _
  have hex (q : ℕ) (hq : q ∈ E) := by
    obtain ⟨hp, hne, he, hev⟩ := Finset.mem_filter.mp hq
    exact exists_receiver hn hp hne he hev
  let f (q : ℕ) := if hq : q ∈ E then (hex q hq).choose else 0
  have hf (q : ℕ) (hq : q ∈ E) :
      f q ∈ n.primeFactors ∧ f q % 4 = 1 ∧ f q ∣ 1 + q ^ n.factorization q := by
    simpa [f, hq] using (hex q hq).choose_spec
  have hImage : (E.image f).card ≤ M := by
    obtain ⟨S, hS, hinj, himg⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn
      (E : Set ℕ) (E.image f) (by simpa using (Set.surjOn_image (s := (E : Set ℕ)) (f := f)))
    rw [← himg, Finset.card_image_of_injOn hinj]
    apply hM n hn hnsq S f (fun q hq => (Finset.mem_filter.mp (hS hq)).1) hinj
    intro q hq
    obtain ⟨_, hne, he, hev⟩ := Finset.mem_filter.mp (hS hq)
    exact ⟨hne, he, hev, hf q (hS hq)⟩
  refine (Finset.card_le_mul_card_image E (B * 2) (f := f) ?_).trans
    (Nat.mul_le_mul_left _ hImage)
  intro r hr
  obtain ⟨p, hp, hpr⟩ := Finset.mem_image.mp hr
  subst r
  obtain ⟨hrn, hmod, _⟩ := hf p hp
  have hrprime := Nat.prime_of_mem_primeFactors hrn
  have : Fact (f p).Prime := ⟨hrprime⟩
  have hodd := hrprime.odd_of_ne_two (by omega)
  let F := E.filter (fun q => f q = f p)
  let root (q : ℕ) := (q : ZMod (f p)) ^ (n.factorization q / 2)
  have hdiv (q : ℕ) (hq : q ∈ F) : f p ∣ 1 + q ^ n.factorization q := by
    obtain ⟨hqE, heq⟩ := Finset.mem_filter.mp hq
    exact heq ▸ (hf q hqE).2.2
  have hsquare (q : ℕ) (hq : q ∈ F) : (root q) ^ 2 = -1 := by
    have hqE := (Finset.mem_filter.mp hq).1
    exact half_power_sq (Finset.mem_filter.mp hqE).2.2.2 (hdiv q hq)
  let roots : Finset (ZMod (f p)) := {root p, -root p}
  have hpsq := hsquare p (Finset.mem_filter.mpr ⟨hp, rfl⟩)
  have hmap (q : ℕ) (hq : q ∈ F) : root q ∈ roots := by
    simpa [roots] using sq_eq_sq_iff_eq_or_eq_neg.mp ((hsquare q hq).trans hpsq.symm)
  have hcard : roots.card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  refine (Finset.card_le_mul_card_image_of_maps_to hmap B ?_).trans (Nat.mul_le_mul_left B hcard)
  intro a ha
  let S := F.filter (fun q => root q = a)
  have hSF : S ⊆ F := Finset.filter_subset _ _
  have hSE : S ⊆ E := hSF.trans (Finset.filter_subset _ _)
  have hSn : S ⊆ n.primeFactors := hSE.trans (Finset.filter_subset _ _)
  have ha_sq : a ^ 2 = -1 := by
    rcases (by simpa [roots] using ha : a = root p ∨ a = -root p) with rfl | rfl
    · exact hpsq
    · simpa using hpsq
  apply hB n hn hnsq (f p) hrn hmod a ha_sq S hSn
    (pow_card_dvd hn hodd hSn (fun q hq => hdiv q (hSF hq)))
  intro q hq
  obtain ⟨_, hne, he, hev⟩ := Finset.mem_filter.mp (hSE hq)
  exact ⟨hne, he, hev, (Finset.mem_filter.mp hq).2⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R4
