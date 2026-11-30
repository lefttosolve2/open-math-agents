import FormalConjectures.Wikipedia.AgohGiuga

/-!
Giuga's lower bound on the number of prime factors of a strong Giuga number.
The characterization lemmas below are from TheWaler's accepted proof of
AgohGiuga.isStrongGiuga_iff in this repository, commit 258a518 (PR 449).
The final argument proves the stronger lower bound 27. If 3 is absent, the
26 smallest eligible primes have reciprocal sum below 1. If 3 is present,
Korselt's criterion excludes every prime congruent to 1 modulo 3, again
forcing the reciprocal sum of any 26 factors below 1.
This is a formalization of a known lower-bound argument, not a new bound.
Reference: Borwein, Maitland and Skerritt, Computation of an improved lower
bound to Giuga's primality conjecture (2013), section 2.
https://carmamaths.org/resources/jon/giuga2013.pdf
-/

namespace AgohGiugaStrongProof

open AgohGiuga
open scoped Nat

private lemma dvd_of_squarefree_forall_primeFactors_dvd {n m : ℕ}
    (hsq : Squarefree n) (h : ∀ p ∈ n.primeFactors, p ∣ m) : n ∣ m := by
  by_cases hm : m = 0
  · simp [hm]
  rw [← Nat.prod_primeFactors_of_squarefree hsq, Nat.prod_primeFactors_dvd_iff hm]
  exact fun p hp => Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, h p hp, hm⟩

private lemma squarefree_of_forall_primeFactors_dvd_div_sub_one {n : ℕ} (hn0 : n ≠ 0)
    (h : ∀ p ∈ n.primeFactors, p ∣ n / p - 1) : Squarefree n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hpn : p ∣ n := dvd_trans (dvd_mul_right p p) hpp
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩
  have hdvd1 : p ∣ n / p - 1 := h p hmem
  rcases hpp with ⟨k, hk⟩
  have hdiv : n / p = p * k := by
    rw [hk, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
  have hdvd2 : p ∣ n / p := ⟨k, hdiv⟩
  have hge1 : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpn) hp.pos
  have h1 : p ∣ 1 := by
    have hadd : n / p - 1 + 1 = n / p := Nat.sub_add_cancel hge1
    exact (Nat.dvd_add_right hdvd1).mp (hadd.symm ▸ hdvd2)
  exact hp.not_dvd_one h1

private lemma sum_range_pow_zmod_mul (q d k : ℕ) :
    ((∑ i ∈ Finset.range (q * d), i ^ k : ℕ) : ZMod d) =
      (q : ZMod d) * ∑ r ∈ Finset.range d, (r : ZMod d) ^ k := by
  induction q with
  | zero =>
    simp
  | succ q ih =>
    rw [add_mul, one_mul, Finset.sum_range_add, Nat.cast_add, ih]
    have hblock : ((∑ r ∈ Finset.range d, (q * d + r) ^ k : ℕ) : ZMod d) =
        ∑ r ∈ Finset.range d, (r : ZMod d) ^ k := by
      push_cast
      refine Finset.sum_congr rfl fun r _ => ?_
      simp
    rw [hblock]
    push_cast
    ring

private lemma sum_Ioo_eq_sum_range {n k : ℕ} (hk : 0 < k) :
    ∑ i ∈ Finset.Ioo 0 n, i ^ k = ∑ i ∈ Finset.range n, i ^ k := by
  by_cases hn : n = 0
  · subst hn; simp
  simpa [zero_pow hk.ne', Nat.Ico_zero_eq_range] using
    (Finset.add_sum_Ioo_eq_sum_Ico (f := fun i : ℕ => i ^ k) (Nat.pos_of_ne_zero hn))

private lemma sum_range_pow_zmod {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    ∑ r ∈ Finset.range p, (r : ZMod p) ^ k = if p - 1 ∣ k then -1 else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hrange : ∑ r ∈ Finset.range p, (r : ZMod p) ^ k = ∑ x : ZMod p, x ^ k := by
    let e : Fin p ≃ ZMod p := ⟨fun i => i.val, fun x => ⟨x.val, ZMod.val_lt x⟩,
      fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt), ZMod.natCast_zmod_val⟩
    rw [← Fin.sum_univ_eq_sum_range]
    exact e.sum_comp (fun x : ZMod p => x ^ k)
  rw [hrange]
  let unitsEmbedding : (ZMod p)ˣ ↪ ZMod p := ⟨fun x ↦ x, Units.val_injective⟩
  have himage : Finset.univ.map unitsEmbedding = Finset.univ \ {(0 : ZMod p)} := by
    ext x
    simpa only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
      true_and, Finset.mem_sdiff, Finset.mem_singleton, unitsEmbedding] using! isUnit_iff_ne_zero
  calc
    _ = ∑ x ∈ Finset.univ \ {(0 : ZMod p)}, x ^ k := by
      rw [← Finset.sum_sdiff (Finset.subset_univ {(0 : ZMod p)}),
        Finset.sum_singleton, zero_pow hk.ne', add_zero]
    _ = ∑ x : (ZMod p)ˣ, (x ^ k : ZMod p) := by
      simp [unitsEmbedding, ← himage, Finset.sum_map]
    _ = _ := by simpa using FiniteField.sum_pow_units (ZMod p) k

private lemma sum_primeFactors_of_char {n : ℕ} (hn : n.Composite) (hsq : Squarefree n)
    (hall : ∀ p ∈ n.primeFactors, p ∣ n / p - 1) :
    ∃ m : ℕ, ∑ p ∈ n.primeFactors, (1 / p : ℚ) - 1 / n = m := by
  have hn1 : 1 < n := hn.1
  have hn0 : n ≠ 0 := by omega
  have hn_q_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  set S : ℕ := ∑ p ∈ n.primeFactors, n / p
  have hS_ge1 : 1 ≤ S := by
    rcases Nat.nonempty_primeFactors.mpr hn1 with ⟨p0, hp0⟩
    have h1 : 1 ≤ n / p0 := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp0))
      (Nat.prime_of_mem_primeFactors hp0).pos
    exact le_trans h1 (Finset.single_le_sum (f := fun p => n / p) (fun _ _ => Nat.zero_le _) hp0)
  have hclear : (n : ℚ) * (∑ p ∈ n.primeFactors, (1 / p : ℚ) - 1 / n) = ((S - 1 : ℕ) : ℚ) := by
    rw [mul_sub, Finset.mul_sum, mul_one_div_cancel hn_q_ne, Nat.cast_sub hS_ge1, Nat.cast_one]
    congr 1
    push_cast [S]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
    have hmul : ((n / p : ℕ) : ℚ) * (p : ℚ) = (n : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hpn
    rw [mul_one_div, div_eq_iff hp_ne]
    exact hmul.symm
  have hp_sum : ∀ p ∈ n.primeFactors, p ∣ S - 1 := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hge1 : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpn) hp_prime.pos
    have hsplit : S = n / p + ∑ q ∈ n.primeFactors.erase p, n / q :=
      (Finset.add_sum_erase n.primeFactors (fun q => n / q) hp).symm
    have hsub_eq : S - 1 = (n / p - 1) + ∑ q ∈ n.primeFactors.erase p, n / q := by
      omega
    have herase_dvd : p ∣ ∑ q ∈ n.primeFactors.erase p, n / q := by
      refine Finset.dvd_sum fun q hq => ?_
      rcases Finset.mem_erase.mp hq with ⟨hqp, hq_mem⟩
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
      have hqn : q ∣ n := Nat.dvd_of_mem_primeFactors hq_mem
      have hcop : Nat.Coprime p q := (Nat.coprime_primes hp_prime hq_prime).mpr (Ne.symm hqp)
      have hmul : p ∣ (n / q) * q := by rwa [Nat.div_mul_cancel hqn]
      exact hcop.dvd_of_dvd_mul_right hmul
    rw [hsub_eq, Nat.dvd_add_left herase_dvd]
    exact hall p hp
  obtain ⟨m, hm⟩ := dvd_of_squarefree_forall_primeFactors_dvd hsq
    hp_sum
  refine ⟨m, ?_⟩
  apply mul_left_cancel₀ hn_q_ne
  rw [hclear, hm, Nat.cast_mul]

private lemma isStrongGiuga_char {a : ℕ} (ha : a.Composite) :
    IsStrongGiuga a → Squarefree a ∧ ∀ p ∈ a.primeFactors, (p - 1) ∣ (a - 1) ∧ p ∣ a / p - 1 := by
  have ha1 : 1 < a := ha.1
  have ha0 : a ≠ 0 := by omega
  have ha_sub_pos : 0 < a - 1 := by omega
  have hp_iff : ∀ p ∈ a.primeFactors,
      p ∣ 1 + ∑ i ∈ Finset.Ioo 0 a, i ^ (a - 1) ↔ (p - 1) ∣ (a - 1) ∧ p ∣ a / p - 1 := by
    intro p hp_mem
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have : Fact p.Prime := ⟨hp⟩
    have hpa : p ∣ a := Nat.dvd_of_mem_primeFactors hp_mem
    have hge1 : 1 ≤ a / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpa) hp.pos
    rw [sum_Ioo_eq_sum_range ha_sub_pos, ← ZMod.natCast_eq_zero_iff]
    have hsum_mod : ((∑ i ∈ Finset.range a, i ^ (a - 1) : ℕ) : ZMod p) =
        ((a / p : ℕ) : ZMod p) * ∑ r ∈ Finset.range p, (r : ZMod p) ^ (a - 1) := by
      have h := sum_range_pow_zmod_mul (a / p) p (a - 1)
      rwa [Nat.div_mul_cancel hpa] at h
    rw [Nat.cast_add, Nat.cast_one, hsum_mod]
    by_cases hdvd : p - 1 ∣ a - 1
    · rw [sum_range_pow_zmod hp ha_sub_pos, if_pos hdvd, mul_neg_one,
        ← ZMod.natCast_eq_zero_iff (a / p - 1) p, Nat.cast_sub hge1, Nat.cast_one]
      constructor
      · intro h
        exact ⟨hdvd, by linear_combination -h⟩
      · rintro ⟨_, h⟩
        linear_combination -h
    · rw [sum_range_pow_zmod hp ha_sub_pos, if_neg hdvd, mul_zero, add_zero]
      exact ⟨fun h => absurd h one_ne_zero, fun h => absurd h.1 hdvd⟩
  rintro ⟨_, hdvd⟩
  have hall : ∀ p ∈ a.primeFactors, (p - 1) ∣ (a - 1) ∧ p ∣ a / p - 1 := fun p hp =>
    (hp_iff p hp).mp (dvd_trans (Nat.dvd_of_mem_primeFactors hp) hdvd)
  exact ⟨squarefree_of_forall_primeFactors_dvd_div_sub_one ha0 fun p hp => (hall p hp).2, hall⟩

end AgohGiugaStrongProof

open AgohGiuga AgohGiugaStrongProof

private theorem strong_characterization {a : ℕ} (ha : a.Composite) :
    IsStrongGiuga a → IsCarmichael a ∧ ∃ n : ℕ,
      ∑ p ∈ a.primeFactors, (1 / p : ℚ) - 1 / a = n := by
  intro hg
  have ha0 : a ≠ 0 := by have := ha.1; omega
  obtain ⟨hsq, hall⟩ := isStrongGiuga_char ha hg
  exact ⟨(korselts_criterion a ha).mpr ⟨hsq,
    fun p hp hpa => (hall p (Nat.mem_primeFactors.mpr ⟨hp, hpa, ha0⟩)).1⟩,
    sum_primeFactors_of_char ha hsq (fun p hp => (hall p hp).2)⟩

private theorem two_not_mem_factors {a : ℕ} (ha : a.Composite) (hc : IsCarmichael a) :
    2 ∉ a.primeFactors := by
  intro htwo
  obtain ⟨hsq, hk⟩ := (korselts_criterion a ha).mp hc
  have heven : 2 ∣ a := Nat.dvd_of_mem_primeFactors htwo
  have hfact : a.primeFactors = {2} := by
    ext p
    simp only [Finset.mem_singleton]
    constructor
    · intro hp
      by_contra hne
      have hp' := Nat.prime_of_mem_primeFactors hp
      have hdiv : 2 ∣ a - 1 := (even_iff_two_dvd.mp (hp'.even_sub_one hne)).trans
        (hk p hp' (Nat.dvd_of_mem_primeFactors hp))
      have := ha.1
      omega
    · rintro rfl
      exact htwo
  have hprod := Nat.prod_primeFactors_of_squarefree hsq
  rw [hfact] at hprod
  have ha2 : a = 2 := by simpa using hprod.symm
  exact ha.2 (ha2 ▸ Nat.prime_two)

private theorem reciprocal_cap (s small : Finset ℕ) (B : ℕ) (hB : 0 < B)
    (hsmall : ∀ p ∈ small, 0 < p ∧ p ≤ B)
    (hcover : ∀ p ∈ s, p ∉ small → B ≤ p) :
    ∑ p ∈ s, (1 / p : ℚ) ≤ (s.card : ℚ) / B +
      ∑ p ∈ small, ((1 : ℚ) / p - 1 / B) := by
  have hnonneg : ∀ p ∈ small, (0 : ℚ) ≤ 1 / p - 1 / B := by
    intro p hp
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by exact_mod_cast (hsmall p hp).1)
      (by exact_mod_cast (hsmall p hp).2))
  have hcorr := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun p : ℕ => (1 : ℚ) / p - 1 / B)
    (show s.filter (· ∈ small) ⊆ small from fun _ hp => (Finset.mem_filter.mp hp).2)
    (fun p hp _ => hnonneg p hp)
  calc
    _ ≤ ∑ p ∈ s, ((1 / B : ℚ) + if p ∈ small then (1 : ℚ) / p - 1 / B else 0) := by
      apply Finset.sum_le_sum
      intro p hp
      by_cases h : p ∈ small
      · simp [h]
      · simp only [h, if_false, add_zero]
        exact one_div_le_one_div_of_le (by exact_mod_cast hB) (by exact_mod_cast hcover p hp h)
    _ = (s.card : ℚ) / B + ∑ p ∈ s.filter (· ∈ small), ((1 : ℚ) / p - 1 / B) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_filter]
      simp only [div_eq_mul_inv, one_mul]
    _ ≤ _ := add_le_add le_rfl hcorr

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem reciprocal_bound_26 (s : Finset ℕ)
    (hprime : ∀ p ∈ s, p.Prime) (hodd : 2 ∉ s)
    (hnormal : 3 ∈ s → ∀ p ∈ s, p % 3 ≠ 1) (hcard : s.card ≤ 26) :
    ∑ p ∈ s, (1 / p : ℚ) < 1 := by
  by_cases hthree : 3 ∈ s
  · let small : Finset ℕ := {3,5,11,17,23,29,41,47,53,59,71,83,89,101,107,113}
    have hsmall : ∀ p : Fin 127, p.val.Prime → p.val ≠ 2 → p.val % 3 ≠ 1 → p.val ∈ small := by decide
    have hcap := reciprocal_cap s small 127 (by decide) (by decide) (by
      intro p hp hnot
      by_contra! hlt
      exact hnot (hsmall ⟨p,hlt⟩ (hprime p hp) (fun heq => hodd (heq ▸ hp)) (hnormal hthree p hp)))
    have hc : (s.card : ℚ) ≤ 26 := by exact_mod_cast hcard
    have hnum : (26 : ℚ) / 127 + ∑ p ∈ small, ((1 : ℚ) / p - 1 / 127) < 1 := by
      norm_num [small, Finset.sum_insert]
    linarith
  · let small : Finset ℕ := {5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103}
    have hsmall : ∀ p : Fin 107, p.val.Prime → p.val ≠ 2 → p.val ≠ 3 → p.val ∈ small := by decide
    have hcap := reciprocal_cap s small 107 (by decide) (by decide) (by
      intro p hp hnot
      by_contra! hlt
      exact hnot (hsmall ⟨p,hlt⟩ (hprime p hp) (fun heq => hodd (heq ▸ hp))
        (fun heq => hthree (heq ▸ hp))))
    have hc : (s.card : ℚ) ≤ 26 := by exact_mod_cast hcard
    have hnum : (26 : ℚ) / 107 + ∑ p ∈ small, ((1 : ℚ) / p - 1 / 107) < 1 := by
      norm_num [small, Finset.sum_insert]
    linarith

theorem OMA.primeFactors_card_ge_twenty_seven (a : ℕ) (ha : IsStrongGiuga a) :
    27 ≤ a.primeFactors.card := by
  obtain ⟨hc, m, hm⟩ := strong_characterization ha.1 ha
  have ha1 : 1 < a := ha.1.1
  have hprime := Nat.minFac_prime (show a ≠ 1 by omega)
  have hlt := (Nat.not_prime_iff_minFac_lt (show 2 ≤ a by omega)).mp ha.1.2
  have hp : a.minFac ∈ a.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hprime, Nat.minFac_dvd a, by omega⟩
  have hterm := Finset.single_le_sum (f := fun p : ℕ => (1 / p : ℚ))
    (fun p _ => by positivity) hp
  have hrec : (1 : ℚ) / a < 1 / a.minFac := one_div_lt_one_div_of_lt
    (by exact_mod_cast hprime.pos) (by exact_mod_cast hlt)
  have hm1 : (1 : ℚ) ≤ m := by
    norm_cast
    exact_mod_cast (show (0 : ℚ) < m by linarith)
  by_contra! hcard
  have hnormal : 3 ∈ a.primeFactors → ∀ p ∈ a.primeFactors, p % 3 ≠ 1 := by
    intro hthree p hp hmod
    have h3a := Nat.dvd_of_mem_primeFactors hthree
    have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_le
    have h3p : 3 ∣ p - 1 := by omega
    have hpa := ((korselts_criterion a ha.1).mp hc).2 p
      (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
    have h3a1 := h3p.trans hpa
    omega
  have hbound := reciprocal_bound_26 a.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    (two_not_mem_factors ha.1 hc) hnormal (by omega)
  have hapos : (0 : ℚ) < 1 / a := by positivity
  linarith

theorem OMA.solution : type_of% @AgohGiuga.agoh_giuga.variants.le_primeFactors_card_of_isStrongGiuga := by
  intro a ha
  exact (by decide : 9 ≤ 27).trans (OMA.primeFactors_card_ge_twenty_seven a ha)
