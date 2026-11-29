import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R1
import Mathlib
-- own proof: unitary divisors correspond to subsets of the prime factors (Finset.prod_one_add), parity by counting even factors
namespace OMA.S33u
open Finset
open scoped BigOperators

noncomputable def g (n : ℕ) (t : Finset ℕ) : ℕ := ∏ p ∈ t, p ^ n.factorization p

lemma g_full {n : ℕ} (hn : n ≠ 0) : g n n.primeFactors = n := by
  have h := Nat.prod_factorization_pow_eq_self hn
  rwa [Finsupp.prod, Nat.support_factorization] at h

lemma g_coprime (n : ℕ) {s t : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (ht : ∀ p ∈ t, p.Prime)
    (hd : Disjoint s t) : (g n s).Coprime (g n t) := by
  unfold g
  refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
  have hne : p ≠ q := fun h => (Finset.disjoint_left.mp hd hp) (h ▸ hq)
  exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (hs p hp) (ht q hq)).mpr hne)

lemma g_mul {n : ℕ} (hn : n ≠ 0) {t : Finset ℕ} (ht : t ⊆ n.primeFactors) :
    g n (n.primeFactors \ t) * g n t = n := by
  unfold g
  rw [Finset.prod_sdiff ht]
  exact g_full hn

lemma dvd_g_iff {n : ℕ} {t : Finset ℕ} (ht : t ⊆ n.primeFactors) {p : ℕ} (hp : p ∈ n.primeFactors) :
    p ∣ g n t ↔ p ∈ t := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  constructor
  · intro h
    by_contra hnot
    have hc : (g n {p}).Coprime (g n t) :=
      g_coprime n (fun q hq => by rw [Finset.mem_singleton.mp hq]; exact hpp)
        (fun q hq => Nat.prime_of_mem_primeFactors (ht hq))
        (Finset.disjoint_singleton_left.mpr hnot)
    have hpos : 0 < n.factorization p :=
      hpp.factorization_pos_of_dvd (Nat.mem_primeFactors.mp hp).2.2 (Nat.dvd_of_mem_primeFactors hp)
    have hpg : p ∣ g n {p} := by
      unfold g; rw [Finset.prod_singleton]; exact dvd_pow_self p hpos.ne'
    have := Nat.eq_one_of_dvd_coprimes hc hpg h
    exact hpp.one_lt.ne' this
  · intro h
    have hpos : 0 < n.factorization p :=
      hpp.factorization_pos_of_dvd (Nat.mem_primeFactors.mp hp).2.2 (Nat.dvd_of_mem_primeFactors hp)
    exact (dvd_pow_self p hpos.ne').trans (Finset.dvd_prod_of_mem _ h)

lemma sum_unitary {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ (Nat.divisors n).filter (fun d => d.Coprime (n / d)), d
      = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  symm
  refine Finset.sum_bij (fun t _ => g n t) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro t ht
    have ht' := Finset.mem_powerset.mp ht
    have hm := g_mul hn ht'
    have hdvd : g n t ∣ n := Dvd.intro_left _ hm
    have hpos : 0 < g n t := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hn)
    have hq : n / g n t = g n (n.primeFactors \ t) := Nat.div_eq_of_eq_mul_left hpos hm.symm
    rw [Finset.mem_filter, Nat.mem_divisors, hq]
    refine ⟨⟨hdvd, hn⟩, ?_⟩
    exact g_coprime n (fun p hp => Nat.prime_of_mem_primeFactors (ht' hp))
      (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1)
      (Finset.disjoint_sdiff)
  · intro s hs t ht hst
    have hs' := Finset.mem_powerset.mp hs
    have ht' := Finset.mem_powerset.mp ht
    ext p
    constructor
    · intro hp
      exact (dvd_g_iff ht' (hs' hp)).mp (hst ▸ (dvd_g_iff hs' (hs' hp)).mpr hp)
    · intro hp
      exact (dvd_g_iff hs' (ht' hp)).mp (hst ▸ (dvd_g_iff ht' (ht' hp)).mpr hp)
  · intro d hd
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdn, _⟩, hcop⟩ := hd
    have hd0 : d ≠ 0 := fun h => hn (by rw [h] at hdn; exact Nat.eq_zero_of_zero_dvd hdn)
    have he0 : n / d ≠ 0 := Nat.div_ne_zero_iff_of_dvd hdn |>.mpr ⟨hn, hd0⟩
    refine ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hdn hn), ?_⟩
    have hfac : ∀ p ∈ d.primeFactors, n.factorization p = d.factorization p := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpd := Nat.dvd_of_mem_primeFactors hp
      have hnd : ¬ p ∣ n / d := fun h =>
        hpp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hcop hpd h)
      have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hdn).symm
      conv_lhs => rw [hmul]
      rw [Nat.factorization_mul hd0 he0, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
    unfold g
    rw [Finset.prod_congr rfl (fun p hp => by rw [hfac p hp])]
    exact g_full hd0

lemma core {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ 2 ∣ n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hsum, hpos⟩ := h
  have hn : n ≠ 0 := hpos.ne'
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
    rw [← sum_unitary hn]
    have hmem : n ∈ (Nat.divisors n).filter (fun d => d.Coprime (n / d)) := by
      rw [Finset.mem_filter, Nat.mem_divisors, Nat.div_self hpos]
      exact ⟨⟨dvd_rfl, hn⟩, Nat.coprime_one_right n⟩
    rw [← Finset.sum_erase_add _ _ hmem]
    have heq : ((Nat.divisors n).filter (fun d => d.Coprime (n / d))).erase n
        = Erdos1052.properUnitaryDivisors n := by
      ext d
      simp only [Erdos1052.properUnitaryDivisors, Finset.mem_erase, Finset.mem_filter,
        Nat.mem_divisors, Finset.mem_Ico]
      constructor
      · rintro ⟨hne, ⟨hd, _⟩, hc⟩
        have hle := Nat.le_of_dvd hpos hd
        have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd hpos
        exact ⟨⟨hd1, by omega⟩, hd, hc⟩
      · rintro ⟨⟨_, hlt⟩, hd, hc⟩
        exact ⟨by omega, ⟨hd, hn⟩, hc⟩
    rw [heq, hsum]
    ring
  refine ⟨hpos, ?_, hprod⟩
  by_contra h2
  have hev : ∀ p ∈ n.primeFactors, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    have hp2 : ¬ 2 ∣ p := fun h => h2 (h.trans (Nat.dvd_of_mem_primeFactors hp))
    have ho : Odd (p ^ n.factorization p) := (Nat.odd_iff.mpr (by omega)).pow
    have := Nat.odd_iff.mp ho
    omega
  have hpow : 2 ^ n.primeFactors.card ∣ 2 * n := by
    rw [← hprod, ← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ hev
  have hcard : n.primeFactors.card ≤ 1 := by
    by_contra hc
    have h4 : 2 ^ 2 ∣ 2 * n := (pow_dvd_pow 2 (by omega)).trans hpow
    omega
  have hfull := g_full hn
  unfold g at hfull
  rcases Nat.lt_or_ge n.primeFactors.card 1 with h0 | h1
  · have he : n.primeFactors = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [he, Finset.prod_empty] at hprod
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (le_antisymm hcard h1)
    rw [hp, Finset.prod_singleton] at hprod hfull
    have h1n : n = 1 := by omega
    rw [h1n] at hp
    simp at hp
end OMA.S33u

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R1.H1 := fun _ h => OMA.S33u.core h
