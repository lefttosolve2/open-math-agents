import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H1_R1
import Mathlib

namespace Scratch1052R2H1

open scoped BigOperators

private lemma odd_prime_ge_three {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : 3 ≤ p := by
  have := hp.two_le
  omega

private lemma prime_dvd_support_of_gt {c a q p : ℕ} {S : Finset ℕ}
    (hc : Odd c) (hq : q ∈ S) (hp : p.Prime) (hgt : max 2 c < p)
    (hS : ∀ s ∈ S, s.Prime ∧ ¬ s ∣ 2 ^ a * c)
    (hbal : (∏ x ∈ (2 ^ a * c).primeFactors, (1 + x ^ (2 ^ a * c).factorization x)) *
      (∏ s ∈ S, (1 + s)) = (2 * (2 ^ a * c)) * (∏ s ∈ S, s))
    (hdvd : p ∣ 1 + q) : p ∈ S := by
  have hprod : p ∣ ∏ s ∈ S, (1 + s) := dvd_trans hdvd (Finset.dvd_prod_of_mem _ hq)
  have hlhs : p ∣ (2 * (2 ^ a * c)) * (∏ s ∈ S, s) := by
    rw [← hbal]
    exact dvd_mul_of_dvd_right hprod _
  have hp2 : ¬ p ∣ 2 := fun h => by
    have := Nat.le_of_dvd (by decide) h
    omega
  have hp2a : ¬ p ∣ 2 ^ a := fun h => hp2 (hp.dvd_of_dvd_pow h)
  have hpc : ¬ p ∣ c := fun h => by
    have := Nat.le_of_dvd hc.pos h
    omega
  have hp2ac : ¬ p ∣ 2 ^ a * c := fun h => by
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact hp2a h1
    · exact hpc h2
  have hp2b : ¬ p ∣ 2 * (2 ^ a * c) := fun h => by
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact hp2 h1
    · exact hp2ac h2
  have hSprod : p ∣ ∏ s ∈ S, s := (hp.dvd_mul.mp hlhs).resolve_left hp2b
  obtain ⟨s, hs, hps⟩ := (hp.prime.dvd_finsetProd_iff _).mp hSprod
  have hEq : p = s := (Nat.prime_dvd_prime_iff_eq hp (hS s hs).1).mp hps
  rwa [hEq]

private lemma two_mul_dvd_of_odd_prime_pair {q p r : ℕ}
    (hq : q.Prime) (hq3 : 3 ≤ q) (hp : p.Prime) (hr : r.Prime)
    (hp3 : 3 ≤ p) (hr3 : 3 ≤ r) (hdiv : p * r ∣ 1 + q) :
    2 * (p * r) ∣ 1 + q := by
  have hqodd : Odd q := hq.odd_of_ne_two (by omega)
  have h2q : 2 ∣ 1 + q := by
    rcases hqodd with ⟨k, rfl⟩
    exact ⟨k + 1, by omega⟩
  have hcp : Nat.Coprime 2 p := (Nat.prime_two.coprime_iff_not_dvd).mpr fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
    omega
  have hcr : Nat.Coprime 2 r := (Nat.prime_two.coprime_iff_not_dvd).mpr fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp h
    omega
  exact (hcp.mul_right hcr).mul_dvd_of_dvd_of_dvd h2q hdiv

private lemma edge_halving {S : Finset ℕ} {a c x y : ℕ}
    (hsub : S ⊆ Finset.Icc 3 (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)))
    (hS : ∀ s ∈ S, s.Prime ∧ ¬ s ∣ 2 ^ a * c)
    (hx : x ∈ S) (hy : y ∈ S) (hdvd : y ∣ 1 + x) :
    2 * y ≤ 1 + x ∧ y < x := by
  have hx3 : 3 ≤ x := (Finset.mem_Icc.mp (hsub hx)).1
  have hy3 : 3 ≤ y := (Finset.mem_Icc.mp (hsub hy)).1
  have hxodd : Odd x := (hS x hx).1.odd_of_ne_two (by omega)
  have h2x : 2 ∣ 1 + x := by
    rcases hxodd with ⟨k, rfl⟩
    exact ⟨k + 1, by omega⟩
  have hcy : Nat.Coprime 2 y := (Nat.prime_two.coprime_iff_not_dvd).mpr fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hS y hy).1).mp h
    omega
  have h2y : 2 * y ∣ 1 + x := hcy.mul_dvd_of_dvd_of_dvd h2x hdvd
  have hle : 2 * y ≤ 1 + x := Nat.le_of_dvd (by omega) h2y
  exact ⟨hle, by omega⟩

theorem r1_h1 :
    ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
      ∀ a : ℕ, ∀ S : Finset ℕ,
        let b := 2 ^ a * c
        let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
        5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
        u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
        ∀ q ∈ S, ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 1 + q → max 2 c < min p r →
          p ∈ S ∧ r ∈ S ∧ 2 * (p * r) ∣ 1 + q := by
  intro c hc _ a S b u _ _ hsub hS hbal q hq p r hp hr hdiv hgt
  have hp_gt : max 2 c < p := lt_of_lt_of_le hgt (min_le_left p r)
  have hr_gt : max 2 c < r := lt_of_lt_of_le hgt (min_le_right p r)
  have hpS : p ∈ S := prime_dvd_support_of_gt hc hq hp hp_gt hS hbal (dvd_trans (dvd_mul_right p r) hdiv)
  have hrS : r ∈ S := prime_dvd_support_of_gt hc hq hr hr_gt hS hbal (dvd_trans (dvd_mul_left r p) hdiv)
  have hq3 : 3 ≤ q := (Finset.mem_Icc.mp (hsub hq)).1
  have hp3 : 3 ≤ p := by omega
  have hr3 : 3 ≤ r := by omega
  exact ⟨hpS, hrS, two_mul_dvd_of_odd_prime_pair (hS q hq).1 hq3 hp hr hp3 hr3 hdiv⟩

theorem r1_h2 :
    ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
      ∀ a : ℕ, ∀ S : Finset ℕ,
        let b := 2 ^ a * c
        let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
        5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
        let edge := fun (x y : ℕ) => y ∈ S ∧ y ∣ 1 + x
        let sole := fun x y => edge x y ∧ ∀ z, edge x z → z = y
        ∀ t ∈ S, ∀ q : ℕ, Relation.ReflTransGen sole t q →
          q ∈ S ∧ q ≤ t ∧ (t = q ∨ 2 * q ≤ 1 + t) := by
  intro c _ _ a S b u _ _ hsub hS edge sole t ht q hpath
  induction hpath with
  | refl => exact ⟨ht, le_rfl, Or.inl rfl⟩
  | @tail x y _ hxy ih =>
    obtain ⟨hxS, hxt, _⟩ := ih
    have hyS : y ∈ S := hxy.1.1
    have hstep := edge_halving hsub hS hxS hyS hxy.1.2
    refine ⟨hyS, by omega, Or.inr (by omega)⟩

theorem r2_h1 :
    ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
      ∀ a : ℕ, ∀ S : Finset ℕ,
        let b := 2 ^ a * c
        let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
        5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
        ∀ q ∈ S, ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 1 + q → 3 ≤ min p r →
          p * r ∣ ordCompl[2] (1 + q) ∧ 2 * (min p r) ^ 2 ≤ 1 + q := by
  intro c _ _ a S b u _ _ hsub hS q hq p r hp hr hdiv h3
  have hq3 : 3 ≤ q := (Finset.mem_Icc.mp (hsub hq)).1
  have hp3 : 3 ≤ p := le_trans h3 (min_le_left p r)
  have hr3 : 3 ≤ r := le_trans h3 (min_le_right p r)
  have h2pr : 2 * (p * r) ∣ 1 + q :=
    two_mul_dvd_of_odd_prime_pair (hS q hq).1 hq3 hp hr hp3 hr3 hdiv
  have hle : 2 * (p * r) ≤ 1 + q := Nat.le_of_dvd (by omega) h2pr
  have hsq : 2 * (min p r) ^ 2 ≤ 1 + q := by
    have hm1 : min p r ≤ p := min_le_left p r
    have hm2 : min p r ≤ r := min_le_right p r
    have hmul : (min p r) ^ 2 ≤ p * r := by
      rw [sq]
      exact Nat.mul_le_mul hm1 hm2
    omega
  have hcp : Nat.Coprime (2 ^ (1 + q).factorization 2) p :=
    ((Nat.prime_two.coprime_iff_not_dvd).mpr fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
      omega).pow_left _
  have hcr : Nat.Coprime (2 ^ (1 + q).factorization 2) r :=
    ((Nat.prime_two.coprime_iff_not_dvd).mpr fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp h
      omega).pow_left _
  have hcop : Nat.Coprime (p * r) (2 ^ (1 + q).factorization 2) := (hcp.mul_right hcr).symm
  have hfac : 2 ^ (1 + q).factorization 2 * ordCompl[2] (1 + q) = 1 + q :=
    Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  have hdvd_oc : p * r ∣ ordCompl[2] (1 + q) := by
    rw [← hfac] at hdiv
    exact hcop.dvd_of_dvd_mul_left hdiv
  exact ⟨hdvd_oc, hsq⟩

theorem r2_h2 :
    ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
      ∀ a : ℕ, ∀ S : Finset ℕ,
        let b := 2 ^ a * c
        let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
        5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
        let edge := fun (x y : ℕ) => y ∈ S ∧ y ∣ 1 + x
        let sole := fun x y => edge x y ∧ ∀ z, edge x z → z = y
        ∀ t ∈ S, ∀ q : ℕ, Relation.ReflTransGen sole t q →
          ∃ k : ℕ, k ≤ Nat.log 2 t ∧ 2 ^ k * (q - 1) ≤ t - 1 := by
  intro c _ _ a S b u _ _ hsub hS edge sole t ht q hpath
  have hdecay : ∀ {q : ℕ}, Relation.ReflTransGen sole t q →
      q ∈ S ∧ ∃ k : ℕ, 2 ^ k * (q - 1) ≤ t - 1 := by
    intro q hp
    induction hp with
    | refl => exact ⟨ht, 0, by simp⟩
    | @tail x y _ hxy ih =>
      obtain ⟨hxS, k, hk⟩ := ih
      have hyS : y ∈ S := hxy.1.1
      have hstep := (edge_halving hsub hS hxS hyS hxy.1.2).1
      have hy3 : 3 ≤ y := (Finset.mem_Icc.mp (hsub hyS)).1
      refine ⟨hyS, k + 1, ?_⟩
      calc 2 ^ (k + 1) * (y - 1) = 2 ^ k * (2 * (y - 1)) := by ring
        _ ≤ 2 ^ k * (x - 1) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ t - 1 := hk
  obtain ⟨hqS, k, hk⟩ := hdecay hpath
  have hq3 : 3 ≤ q := (Finset.mem_Icc.mp (hsub hqS)).1
  have ht3 : 3 ≤ t := (Finset.mem_Icc.mp (hsub ht)).1
  have h2k : 2 ^ k ≤ t := by
    have h1 : 2 ^ k * 2 ≤ 2 ^ k * (q - 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  exact ⟨k, Nat.le_log_of_pow_le (by decide) h2k, hk⟩

theorem r3_h1 :
    ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
      ∀ a : ℕ, ∀ S : Finset ℕ,
        let b := 2 ^ a * c
        let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
        5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
        u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
        let edge := fun (x y : ℕ) => y ∈ S ∧ y ∣ 1 + x
        let sole := fun x y => edge x y ∧ ∀ z, edge x z → z = y
        ∀ q ∈ S, ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 1 + q → max 2 c < min p r →
          (p ≠ r ∧ edge q p ∧ edge q r ∧ ∀ y, ¬ sole q y) ∨
          (p = r ∧ edge q p ∧ 2 * p ^ 2 ∣ 1 + q) := by
  intro c hc hcore a S b u ha hcard hsub hS hbal edge sole q hq p r hp hr hdiv hgt
  obtain ⟨hpS, hrS, h2pr⟩ := r1_h1 c hc hcore a S ha hcard hsub hS hbal q hq p r hp hr hdiv hgt
  have hep : edge q p := ⟨hpS, dvd_trans (dvd_mul_right p r) hdiv⟩
  have her : edge q r := ⟨hrS, dvd_trans (dvd_mul_left r p) hdiv⟩
  by_cases hpr : p = r
  · right
    refine ⟨hpr, hep, ?_⟩
    subst hpr
    simpa [sq] using h2pr
  · left
    refine ⟨hpr, hep, her, fun y hy => ?_⟩
    have h1 : p = y := hy.2 p hep
    have h2 : r = y := hy.2 r her
    exact hpr (h1.trans h2.symm)

theorem r3_h2 :
    ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
      ∀ a : ℕ, ∀ S : Finset ℕ,
        let b := 2 ^ a * c
        let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
        5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
        let edge := fun (x y : ℕ) => y ∈ S ∧ y ∣ 1 + x
        let sole := fun x y => edge x y ∧ ∀ z, edge x z → z = y
        ∀ t ∈ S, t ∣ 2 ^ a + 1 → ∀ q ∈ S, Relation.ReflTransGen sole t q →
          3 ≤ q ∧ q ≤ t ∧ t ≤ 2 ^ a + 1 := by
  intro c hc hcore a S b u ha hcard hsub hS edge sole t ht htseed q hq hpath
  obtain ⟨_, hqt, _⟩ := r1_h2 c hc hcore a S ha hcard hsub hS t ht q hpath
  have hq3 : 3 ≤ q := (Finset.mem_Icc.mp (hsub hq)).1
  have ht_le : t ≤ 2 ^ a + 1 := Nat.le_of_dvd (by positivity) htseed
  exact ⟨hq3, hqt, ht_le⟩

end Scratch1052R2H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H1_R1.H1 := Scratch1052R2H1.r1_h1
