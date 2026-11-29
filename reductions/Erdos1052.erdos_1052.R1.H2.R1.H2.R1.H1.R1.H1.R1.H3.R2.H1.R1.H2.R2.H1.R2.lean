import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R2
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H1.R1.H2.R2.H1.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H1.R1.H2.R2.H1
-- Credit: @proxical

/-!
The 2-adic valuation of the component product is the sum of the valuations
of the component successors. The repeated odd-prime support has at most
twenty elements, and the finite small-prime list has bounded contribution.

H1 bounds the number of large simple divisors of the binary component
successor. H2 counts the large simple primes supplied by other components.
H3 bounds the 2-adic valuation of the successor of a large prime in the
only residue and exponent classes that can contribute more than one.
-/

open scoped BigOperators

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R2_H1_R2

-- The base 5 is simple, so its component successor uses the sole factor 3.
private theorem large_odd_exponent_mod_three {n p : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hnine : ¬ 9 ∣ n)
    (hfive : 5 ∣ n) (htwentyFive : ¬ 25 ∣ n)
    (hp : p ∈ n.primeFactors) (hlarge : 1899 ≤ p)
    (hexponent : Odd (n.factorization p)) : p % 3 = 1 := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hpzero : p % 3 ≠ 0 := by
    intro heq
    have hdvd : 3 ∣ p := by omega
    have heq' := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hprime).mp hdvd
    omega
  have hpnotFive : p ≠ 5 := by omega
  have hfivePrime : Nat.Prime 5 := by decide
  have e5lo := (hfivePrime.dvd_iff_one_le_factorization hn.2.ne').mp hfive
  have e5hi : ¬ 2 ≤ n.factorization 5 := fun h =>
    htwentyFive ((hfivePrime.pow_dvd_iff_le_factorization hn.2.ne').mpr h)
  have e5 : n.factorization 5 = 1 := by omega
  by_contra hnotOne
  have hd : 3 ∣ p + 1 := by omega
  have hpShift : 3 ∣ 1 + p ^ n.factorization p := by
    have hpow := hexponent.nat_add_dvd_pow_add_pow p 1
    simpa only [one_pow, Nat.add_comm] using hd.trans hpow
  have hfiveShift : 3 ∣ 1 + 5 ^ n.factorization 5 := by rw [e5]; decide
  have hsub : ({p, 5} : Finset ℕ) ⊆ n.primeFactors := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hp, Nat.mem_primeFactors.mpr ⟨hfivePrime, hfive, hn.2.ne'⟩⟩
  have hprod := Finset.prod_dvd_prod_of_subset _ _ (fun q => 1 + q ^ n.factorization q) hsub
  rw [Finset.prod_pair hpnotFive] at hprod
  change _ ∣ ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) at hprod
  rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn] at hprod
  have h9 : 9 ∣ 2 * n := (mul_dvd_mul hpShift hfiveShift).trans hprod
  exact hnine (by omega)

-- The parity calculation follows the merged UnitaryParity lemmas in d870e4c7b7.
private theorem odd_charge {p e : ℕ} (hp : Odd p) (he : Odd e) :
    padicValNat 2 (1 + p ^ e) = padicValNat 2 (p + 1) := by
  rw [Nat.add_comm 1 (p ^ e)]
  have hpn : ¬ (2 : ℤ) ∣ (p : ℤ) := by
    exact_mod_cast hp.not_two_dvd_nat
  have hen : ¬ (2 : ℤ) ∣ (e : ℤ) := by
    exact_mod_cast he.not_two_dvd_nat
  have hsum : (2 : ℤ) ∣ (p : ℤ) - (-1) := by
    simpa using (show (2 : ℤ) ∣ ((p + 1 : ℕ) : ℤ) by
      exact_mod_cast hp.add_one.two_dvd)
  have h := emultiplicity_pow_sub_pow_of_prime Int.prime_two hsum hpn hen
  have hcast : emultiplicity (2 : ℕ) (p ^ e + 1) = emultiplicity (2 : ℕ) (p + 1) := by
    rw [← Int.natCast_emultiplicity, ← Int.natCast_emultiplicity]
    simpa [he.neg_pow] using h
  rw [← padicValNat_eq_emultiplicity (by omega : p ^ e + 1 ≠ 0),
    ← padicValNat_eq_emultiplicity (by omega : p + 1 ≠ 0)] at hcast
  exact_mod_cast hcast

private theorem charge_le_of_not_four_dvd {m : ℕ} (hm : m ≠ 0) (hfour : ¬ 4 ∣ m) :
    padicValNat 2 m ≤ 1 := by
  by_contra! h
  exact hfour ((padicValNat_dvd_iff_le hm).mpr (by omega : 2 ≤ padicValNat 2 m))

private theorem even_charge_le_one {p e : ℕ} (hp : Odd p) (he : Even e) :
    padicValNat 2 (1 + p ^ e) ≤ 1 := by
  obtain ⟨k, rfl⟩ := he
  have hsq : (p ^ k) ^ 2 % 4 = 1 := by
    exact_mod_cast Int.sq_mod_four_eq_one_of_odd
      (show Odd ((p ^ k : ℕ) : ℤ) by exact_mod_cast hp.pow)
  have hmod : (1 + p ^ (k + k)) % 4 = 2 := by
    rw [show k + k = k * 2 by omega, pow_mul, Nat.add_mod, hsq]
  exact charge_le_of_not_four_dvd (by omega) (by omega)

private theorem small_successor_charge {p : ℕ}
    (hp : p ∈ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ)) :
    padicValNat 2 (p + 1) ≤ 5 := by
  have hcert : ∀ q ∈ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ),
      ¬ (2 ^ 6 : ℕ) ∣ q + 1 := by decide
  by_contra! h
  exact hcert p hp ((padicValNat_dvd_iff_le (by omega : p + 1 ≠ 0)).mpr
    (by omega : 6 ≤ padicValNat 2 (p + 1)))

private theorem component_sum {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < padicValNat 2 n) :
    (∑ p ∈ n.primeFactors.erase 2, padicValNat 2 (1 + p ^ n.factorization p)) =
      1 + padicValNat 2 n := by
  have h2f : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have htwo : 2 ∈ n.primeFactors := by
    apply Nat.mem_primeFactors.mpr
    refine ⟨Nat.prime_two, (Nat.prime_two.dvd_iff_one_le_factorization hn.2.ne').mpr ?_, hn.2.ne'⟩
    omega
  have hb := congrArg (fun m : ℕ => m.factorization 2)
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn)
  rw [Nat.factorization_prod_apply (fun _ _ => by omega),
    Nat.factorization_mul (by decide : 2 ≠ 0) hn.2.ne', Finsupp.add_apply] at hb
  have h20 : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
    rw [Nat.factorization_def _ Nat.prime_two]
    apply padicValNat.eq_zero_of_not_dvd
    have hd : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
    omega
  rw [← Finset.insert_erase htwo, Finset.sum_insert (Finset.notMem_erase 2 _),
    h20, zero_add] at hb
  simpa only [Nat.factorization_def _ Nat.prime_two, padicValNat.self (by decide : 1 < 2)] using hb

private theorem bound_from_support {n K J V : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (ha : 0 < padicValNat 2 n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hmin : ∀ p ∈ S, 128 ≤ p) (hcard : S.card ≤ 20) (hfive : 5 ∣ n)
    (hgap : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (hK : (n.primeFactors.filter (fun p => 1899 ≤ p ∧ n.factorization p = 1 ∧
        p % 3 = 1 ∧ p ∣ 2 ^ padicValNat 2 n + 1)).card ≤ K)
    (hJ : (n.primeFactors.filter (fun p => 1899 ≤ p ∧ n.factorization p = 1 ∧
        p % 3 = 1 ∧ ¬ p ∣ 2 ^ padicValNat 2 n + 1)).card ≤ J)
    (hV : ∀ p ∈ n.primeFactors, 1899 ≤ p → p % 3 = 1 → p % 4 = 3 →
      Odd (n.factorization p) → padicValNat 2 (p + 1) ≤ V) :
    padicValNat 2 n ≤ 40 + (20 + K + J) * (V + 1) := by
  classical
  let small := (n.primeFactors.erase 2).filter (fun p => p < 1899)
  let large := n.primeFactors.filter (fun p => 1899 ≤ p)
  let seed := n.primeFactors.filter (fun p => 1899 ≤ p ∧ n.factorization p = 1 ∧
    p % 3 = 1 ∧ p ∣ 2 ^ padicValNat 2 n + 1)
  let nonseed := n.primeFactors.filter (fun p => 1899 ≤ p ∧ n.factorization p = 1 ∧
    p % 3 = 1 ∧ ¬ p ∣ 2 ^ padicValNat 2 n + 1)
  let fixed : Finset ℕ := {3, 5, 7, 19, 31, 223, 991, 1783}
  let charge (p : ℕ) := padicValNat 2 (1 + p ^ n.factorization p)
  have hsquare {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hlt : p < 128) : ¬ p ^ 2 ∣ n :=
    fun hd => (Nat.not_le_of_lt hlt) (hmin p ((hS p).mpr ⟨hp, hp2, hd⟩))
  have hthree {p : ℕ} (hp : p ∈ n.primeFactors) (hlt : 1899 ≤ p)
      (ho : Odd (n.factorization p)) : p % 3 = 1 :=
    large_odd_exponent_mod_three hn (hsquare (by decide : Nat.Prime 3) (by decide) (by decide))
      hfive (hsquare (by decide : Nat.Prime 5) (by decide) (by decide)) hp hlt ho
  have hsmall : small ⊆ fixed := by
    intro p hp
    obtain ⟨hp', hlt⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp2, hpn⟩ := Finset.mem_erase.mp hp'
    obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hpn
    have h := (hgap p hprime hdvd hlt).resolve_left hp2
    simpa [fixed] using h
  have hlarge : large ⊆ S ∪ (seed ∪ nonseed) := by
    intro p hp
    obtain ⟨hpn, hlt⟩ := Finset.mem_filter.mp hp
    obtain ⟨hprime, hdvd, hzero⟩ := Nat.mem_primeFactors.mp hpn
    by_cases hs : p ^ 2 ∣ n
    · exact Finset.mem_union_left _ ((hS p).mpr ⟨hprime, by omega, hs⟩)
    · have hlo := (hprime.dvd_iff_one_le_factorization hzero).mp hdvd
      have hhi := mt (hprime.pow_dvd_iff_le_factorization hzero).mpr hs
      have he : n.factorization p = 1 := by omega
      have ho : Odd (n.factorization p) := by rw [he]; exact ⟨0, rfl⟩
      have hm := hthree hpn hlt ho
      apply Finset.mem_union_right
      by_cases hd : p ∣ 2 ^ padicValNat 2 n + 1
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpn, hlt, he, hm, hd⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpn, hlt, he, hm, hd⟩)
  have hlargeCard : large.card ≤ 20 + K + J := by
    have hcover := Finset.card_le_card hlarge
    have hleft := Finset.card_union_le S (seed ∪ nonseed)
    have hright := Finset.card_union_le seed nonseed
    change seed.card ≤ K at hK
    change nonseed.card ≤ J at hJ
    omega
  have hsmallCard : small.card ≤ 8 :=
    (Finset.card_le_card hsmall).trans (by decide : fixed.card ≤ 8)
  have hsmallCharge (p : ℕ) (hp : p ∈ small) : charge p ≤ 5 := by
    obtain ⟨hp2, hpn⟩ := Finset.mem_erase.mp (Finset.mem_filter.mp hp).1
    have ho := (Nat.prime_of_mem_primeFactors hpn).odd_of_ne_two hp2
    rcases Nat.even_or_odd (n.factorization p) with he | he
    · exact (even_charge_le_one ho he).trans (by decide)
    · exact (odd_charge ho he).le.trans (small_successor_charge (hsmall hp))
  have hlargeCharge (p : ℕ) (hp : p ∈ large) : charge p ≤ V + 1 := by
    obtain ⟨hpn, hlt⟩ := Finset.mem_filter.mp hp
    have ho := (Nat.prime_of_mem_primeFactors hpn).odd_of_ne_two (by omega)
    rcases Nat.even_or_odd (n.factorization p) with he | he
    · exact (even_charge_le_one ho he).trans (by omega)
    · have hcharge := odd_charge ho he
      change padicValNat 2 (1 + p ^ n.factorization p) ≤ V + 1
      rw [hcharge]
      by_cases hm : p % 4 = 3
      · exact (hV p hpn hlt (hthree hpn hlt he) hm he).trans (Nat.le_succ _)
      · have hfour : ¬ 4 ∣ p + 1 := by
          intro hd
          have hd' := Nat.mod_eq_zero_of_dvd hd
          omega
        exact (charge_le_of_not_four_dvd (by omega) hfour).trans (by omega)
  have hdisj : Disjoint small large := Finset.disjoint_left.mpr fun p hsp hlp => by
    have hs := (Finset.mem_filter.mp hsp).2
    have hl := (Finset.mem_filter.mp hlp).2
    omega
  have hpartition : small ∪ large = n.primeFactors.erase 2 := by
    ext p
    simp only [small, large, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    omega
  have hsumSmall : ∑ p ∈ small, charge p ≤ 40 := by
    calc
      _ ≤ ∑ _p ∈ small, 5 := Finset.sum_le_sum hsmallCharge
      _ = small.card * 5 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 40 := by omega
  have hsumLarge : ∑ p ∈ large, charge p ≤ (20 + K + J) * (V + 1) := by
    calc
      _ ≤ ∑ _p ∈ large, (V + 1) := Finset.sum_le_sum hlargeCharge
      _ = large.card * (V + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ hlargeCard
  have hb := component_sum hn ha
  change (∑ p ∈ n.primeFactors.erase 2, charge p) = _ at hb
  rw [← hpartition, Finset.sum_union hdisj] at hb
  omega

def H1 : Prop :=
  ∀ r : ℕ, (r = 110849 ∨ r = 143873) → ∃ K : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ a) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ a → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ a → a % 64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 64 ≤ a →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → S.card ≤ 20 → r ∈ S →
    r ∣ 2 ^ a + 1 → a % 128 = 64 → ¬ 3 ∣ a →
    67280421310721 ∈ S → (274177 ∈ S ∨ 137089 ∈ S) → 2 ≤ S.card →
    8 ∣ n.factorization 67280421310721 →
    n.factorization 67280421310721 % 32 ≠ 16 →
    n.factorization 67280421310721 % 128 ≠ 64 →
    (64 ∣ n.factorization r ∧ n.factorization r % 256 ≠ 128 ∧
     (r = 110849 → n.factorization r % 128 = 64 →
      163841 ∈ S ∧ ∃ p ∈ S, p % 3 = 2 ∧ p ≠ 163841 ∧ p ≠ 110849 ∧ p ≠ 67280421310721)) →
    (n.primeFactors.filter (fun p =>
      1899 ≤ p ∧ n.factorization p = 1 ∧ p % 3 = 1 ∧ p ∣ 2 ^ a + 1)).card ≤ K

def H2 : Prop :=
  ∀ r : ℕ, (r = 110849 ∨ r = 143873) → ∃ K : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ a) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ a → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ a → a % 64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 64 ≤ a →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → S.card ≤ 20 → r ∈ S →
    r ∣ 2 ^ a + 1 → a % 128 = 64 → ¬ 3 ∣ a →
    67280421310721 ∈ S → (274177 ∈ S ∨ 137089 ∈ S) → 2 ≤ S.card →
    8 ∣ n.factorization 67280421310721 →
    n.factorization 67280421310721 % 32 ≠ 16 →
    n.factorization 67280421310721 % 128 ≠ 64 →
    (64 ∣ n.factorization r ∧ n.factorization r % 256 ≠ 128 ∧
     (r = 110849 → n.factorization r % 128 = 64 →
      163841 ∈ S ∧ ∃ p ∈ S, p % 3 = 2 ∧ p ≠ 163841 ∧ p ≠ 110849 ∧ p ≠ 67280421310721)) →
    (n.primeFactors.filter (fun p =>
      1899 ≤ p ∧ n.factorization p = 1 ∧ p % 3 = 1 ∧ ¬ p ∣ 2 ^ a + 1)).card ≤ K

def H3 : Prop :=
  ∀ r : ℕ, (r = 110849 ∨ r = 143873) → ∃ K : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ a) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ a → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ a → a % 64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 64 ≤ a →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → S.card ≤ 20 → r ∈ S →
    r ∣ 2 ^ a + 1 → a % 128 = 64 → ¬ 3 ∣ a →
    67280421310721 ∈ S → (274177 ∈ S ∨ 137089 ∈ S) → 2 ≤ S.card →
    8 ∣ n.factorization 67280421310721 →
    n.factorization 67280421310721 % 32 ≠ 16 →
    n.factorization 67280421310721 % 128 ≠ 64 →
    (64 ∣ n.factorization r ∧ n.factorization r % 256 ≠ 128 ∧
     (r = 110849 → n.factorization r % 128 = 64 →
      163841 ∈ S ∧ ∃ p ∈ S, p % 3 = 2 ∧ p ≠ 163841 ∧ p ≠ 110849 ∧ p ≠ 67280421310721)) →
    ∀ p ∈ n.primeFactors, 1899 ≤ p → p % 3 = 1 → p % 4 = 3 →
      Odd (n.factorization p) → padicValNat 2 (p + 1) ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R2.H1 := by
  intro h1 h2 h3 r _ _ _ _ _ _ hr
  obtain ⟨K, hK⟩ := h1 r hr
  obtain ⟨J, hJ⟩ := h2 r hr
  obtain ⟨V, hV⟩ := h3 r hr
  refine ⟨40 + (20 + K + J) * (V + 1), ?_⟩
  intro n hn hodd S hS hsize hadm h4 hd3 hd5 hd7 hd19 hN h16 h64 hd31 hgap
    hd223 hd991 hd1783 ha hthick hcard hrS hseed hres h3a hQ hF htwo h8 h32 h128 hrExp
  have kb := hK n hn hodd S hS hsize hadm h4 hd3 hd5 hd7 hd19 hN h16 h64 hd31 hgap
    hd223 hd991 hd1783 ha hthick hcard hrS hseed hres h3a hQ hF htwo h8 h32 h128 hrExp
  have jb := hJ n hn hodd S hS hsize hadm h4 hd3 hd5 hd7 hd19 hN h16 h64 hd31 hgap
    hd223 hd991 hd1783 ha hthick hcard hrS hseed hres h3a hQ hF htwo h8 h32 h128 hrExp
  have vb := hV n hn hodd S hS hsize hadm h4 hd3 hd5 hd7 hd19 hN h16 h64 hd31 hgap
    hd223 hd991 hd1783 ha hthick hcard hrS hseed hres h3a hQ hF htwo h8 h32 h128 hrExp
  exact bound_from_support hn (by omega) hS (fun p hp => (hsize p hp).1)
    hcard hd5 hgap kb jb vb

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R2_H1_R2
