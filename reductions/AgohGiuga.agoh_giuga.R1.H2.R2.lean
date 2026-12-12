import OMAReductions.R_AgohGiuga_agoh_giuga_R1

-- Reduction AgohGiuga.agoh_giuga.R1.H2.R2 of step AgohGiuga.agoh_giuga.R1.H2
-- Credit: @bravehon8690

namespace OMA.R_AgohGiuga_agoh_giuga_R1_H2_R2

open AgohGiuga

/- Local congruences and numerator identity from
AgohGiuga.agoh_giuga.variants.giuga.R3. -/
lemma sum_pow_zmod_eq_zero_of_not_dvd {p k : ℕ} [Fact p.Prime] (hk : ¬ (p - 1 ∣ k)) :
    ∑ x : ZMod p, x ^ k = 0 := by
  have hp : p.Prime := Fact.out
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hgk_ne : (g : ZMod p) ^ k ≠ 1 := by
    intro h
    have h1 : g ^ k = 1 := by
      ext
      simpa [Units.val_pow_eq_pow_val] using h
    rw [← orderOf_dvd_iff_pow_eq_one, hord] at h1
    exact hk h1
  have hmul : (g : ZMod p) ^ k * ∑ x : ZMod p, x ^ k = ∑ x : ZMod p, x ^ k := by
    rw [Finset.mul_sum]
    have hbij : ∑ x : ZMod p, ((g : ZMod p) * x) ^ k = ∑ x : ZMod p, x ^ k := by
      refine Fintype.sum_bijective (fun x : ZMod p => (g : ZMod p) * x) ?_ _ _ (fun _ => rfl)
      exact (Units.mulLeft g).bijective
    simpa [mul_pow] using hbij
  have hsub : ((g : ZMod p) ^ k - 1) * ∑ x : ZMod p, x ^ k = 0 := by
    rw [sub_mul, one_mul, hmul, sub_self]
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hgk_ne)

lemma sum_pow_zmod_eq_neg_one_of_dvd {p k : ℕ} [Fact p.Prime] (hk0 : 0 < k) (hk : p - 1 ∣ k) :
    ∑ x : ZMod p, x ^ k = -1 := by
  have hp : p.Prime := Fact.out
  obtain ⟨m, rfl⟩ := hk
  have hterm : ∀ x : ZMod p, x ^ ((p - 1) * m) = if x = 0 then 0 else 1 := by
    intro x
    split_ifs with hx
    · subst hx
      exact zero_pow (Nat.ne_of_gt hk0)
    · rw [pow_mul, ZMod.pow_card_sub_one_eq_one hx, one_pow]
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
    nsmul_eq_mul, mul_one]
  have hcard : (Finset.univ.filter (fun x : ZMod p => ¬ x = 0)).card = p - 1 := by
    have h1 : Finset.univ.filter (fun x : ZMod p => ¬ x = 0) = Finset.univ.erase (0 : ZMod p) := by
      ext x
      simp
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  rw [hcard, Nat.cast_sub hp.one_le, ZMod.natCast_self, Nat.cast_one, zero_sub]

lemma sum_range_pow_zmod_mul (q p k : ℕ) :
    ((∑ i ∈ Finset.range (q * p), i ^ k : ℕ) : ZMod p) =
      (q : ZMod p) * ∑ r ∈ Finset.range p, (r : ZMod p) ^ k := by
  induction q with
  | zero =>
    simp
  | succ q ih =>
    rw [add_mul, one_mul, Finset.sum_range_add, Nat.cast_add, ih]
    have hblock : ((∑ r ∈ Finset.range p, (q * p + r) ^ k : ℕ) : ZMod p) =
        ∑ r ∈ Finset.range p, (r : ZMod p) ^ k := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      push_cast
      rw [ZMod.natCast_self, mul_zero, zero_add]
    rw [hblock]
    push_cast
    ring

lemma sum_range_eq_sum_univ_zmod {p k : ℕ} [Fact p.Prime] :
    ∑ r ∈ Finset.range p, (r : ZMod p) ^ k = ∑ x : ZMod p, x ^ k := by
  refine Finset.sum_bij (fun r _ => (r : ZMod p)) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a ha b hb hab
    rw [Finset.mem_range] at ha hb
    have ha' : (a : ZMod p).val = a := ZMod.val_natCast_of_lt ha
    have hb' : (b : ZMod p).val = b := ZMod.val_natCast_of_lt hb
    rw [← ha', ← hb', hab]
  · intro x _
    exact ⟨x.val, Finset.mem_range.mpr x.val_lt, ZMod.natCast_zmod_val x⟩
  · intro _ _; rfl

lemma sum_Ioo_eq_sum_range_pow {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    ∑ i ∈ Finset.Ioo 0 n, i ^ k = ∑ i ∈ Finset.range n, i ^ k := by
  have hset : Finset.range n = insert 0 (Finset.Ioo 0 n) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]
    omega
  rw [hset, Finset.sum_insert (by simp), zero_pow (Nat.ne_of_gt hk), zero_add]

/- ### Section 2: Giuga's characterization, squarefreeness, oddness, normal-set property -/

lemma strongGiuga_korselt_and_giuga {n : ℕ} (hsg : IsStrongGiuga n) :
    ∀ p ∈ n.primeFactors, (p - 1) ∣ (n - 1) ∧ p ∣ (n / p - 1) := by
  rcases hsg with ⟨hcomp, hdvd_n⟩
  have hn2 : 2 ≤ n := hcomp.1
  have hn0 : 0 < n := by omega
  have hnm1 : 0 < n - 1 := by omega
  intro p hp
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_dvd_sum : p ∣ 1 + ∑ i ∈ Finset.Ioo 0 n, i ^ (n - 1 : ℕ) :=
    dvd_trans hp_dvd hdvd_n
  have hz : ((1 + ∑ i ∈ Finset.Ioo 0 n, i ^ (n - 1 : ℕ) : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ p).mpr hp_dvd_sum
  rw [Nat.cast_add, Nat.cast_one, sum_Ioo_eq_sum_range_pow hn0 hnm1] at hz
  have hrange : Finset.range n = Finset.range ((n / p) * p) := by
    rw [Nat.div_mul_cancel hp_dvd]
  rw [hrange, sum_range_pow_zmod_mul, sum_range_eq_sum_univ_zmod] at hz
  have hkorselt : (p - 1) ∣ (n - 1) := by
    by_contra hndvd
    rw [sum_pow_zmod_eq_zero_of_not_dvd hndvd, mul_zero, add_zero] at hz
    exact one_ne_zero hz
  have hgiuga : p ∣ (n / p - 1) := by
    rw [sum_pow_zmod_eq_neg_one_of_dvd hnm1 hkorselt, mul_neg_one] at hz
    have hq1 : ((n / p : ℕ) : ZMod p) = 1 := by
      have h1 : (1 : ZMod p) + -((n / p : ℕ) : ZMod p) = 0 := hz
      exact (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h1)).symm
    have hge1 : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd hn0 hp_dvd) hp_prime.pos
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hge1, hq1, Nat.cast_one, sub_self]
  exact ⟨hkorselt, hgiuga⟩

lemma strongGiuga_squarefree {n : ℕ} (hsg : IsStrongGiuga n) : Squarefree n := by
  have hn0 : n ≠ 0 := by have := hsg.1.1; omega
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hpn : p ∣ n := dvd_trans (dvd_mul_right p p) hpp
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩
  have hdvd1 : p ∣ n / p - 1 := (strongGiuga_korselt_and_giuga hsg p hmem).2
  rcases hpp with ⟨k, hk⟩
  have hdiv : n / p = p * k := by
    rw [hk, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
  have hdvd2 : p ∣ n / p := ⟨k, hdiv⟩
  have hge1 : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpn) hp.pos
  have h1 : p ∣ 1 := by
    have hadd : n / p - 1 + 1 = n / p := Nat.sub_add_cancel hge1
    exact (Nat.dvd_add_right hdvd1).mp (hadd.symm ▸ hdvd2)
  exact hp.not_dvd_one h1

lemma strongGiuga_div_p_mul_pred {n : ℕ} (hsg : IsStrongGiuga n) :
    ∀ p ∈ n.primeFactors, p * (p - 1) ∣ (n / p - 1) := by
  intro p hp
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  have hn0 : 0 < n := by have := hsg.1.1; omega
  have hge1 : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd hn0 hp_dvd) hp_prime.pos
  rcases strongGiuga_korselt_and_giuga hsg p hp with ⟨hkorselt, hgiuga⟩
  have hident : n - 1 = p * (n / p - 1) + (p - 1) := by
    have hmul : p * (n / p) = n := Nat.mul_div_cancel' hp_dvd
    have hp1 : 1 ≤ p := hp_prime.one_le
    zify [hp1, hge1, show 1 ≤ n by omega]
    have hmulZ : (p : ℤ) * ((n / p : ℕ) : ℤ) = (n : ℤ) := by exact_mod_cast hmul
    linarith
  have hdvd_pmul : (p - 1) ∣ p * (n / p - 1) := by
    rw [hident] at hkorselt
    exact (Nat.dvd_add_left (dvd_refl (p - 1))).mp hkorselt
  have hcop : Nat.Coprime (p - 1) p := by
    have h1 : p - 1 + 1 = p := Nat.sub_add_cancel hp_prime.one_le
    rw [← h1]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hpred : (p - 1) ∣ (n / p - 1) := hcop.dvd_of_dvd_mul_left hdvd_pmul
  exact hcop.symm.mul_dvd_of_dvd_of_dvd hgiuga hpred

lemma dvd_of_squarefree_forall_primeFactors_dvd {n m : ℕ} (hsq : Squarefree n)
    (h : ∀ p ∈ n.primeFactors, p ∣ m) : n ∣ m := by
  rw [← Nat.prod_primeFactors_of_squarefree hsq]
  have haux : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ p ∣ m) → ∏ p ∈ s, p ∣ m := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s ha ih =>
      intro hs
      rw [Finset.prod_insert ha]
      have ha_p : a.Prime := (hs a (Finset.mem_insert_self a s)).1
      have ha_d : a ∣ m := (hs a (Finset.mem_insert_self a s)).2
      have hs_d : ∏ p ∈ s, p ∣ m := ih fun p hp => hs p (Finset.mem_insert_of_mem hp)
      have hcop : Nat.Coprime a (∏ p ∈ s, p) := Nat.Coprime.prod_right fun p hp =>
        (Nat.coprime_primes ha_p (hs p (Finset.mem_insert_of_mem hp)).1).mpr
          (fun hEq => ha (hEq ▸ hp))
      exact hcop.mul_dvd_of_dvd_of_dvd ha_d hs_d
  exact haux n.primeFactors fun p hp => ⟨Nat.prime_of_mem_primeFactors hp, h p hp⟩

lemma two_le_primeFactors_card_of_composite_squarefree {n : ℕ} (hcomp : n.Composite)
    (hsq : Squarefree n) : 2 ≤ n.primeFactors.card := by
  have hn0 : n ≠ 0 := by have := hcomp.1; omega
  have hprod := Nat.prod_primeFactors_of_squarefree hsq
  by_contra hlt
  have hle : n.primeFactors.card ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · rw [Finset.card_eq_zero.mp h0, Finset.prod_empty] at hprod
    have := hcomp.1; omega
  · rcases Finset.card_eq_one.mp h1 with ⟨p, hp⟩
    have hmem : p ∈ n.primeFactors := by rw [hp]; simp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hmem
    rw [hp, Finset.prod_singleton] at hprod
    exact hcomp.2 (hprod ▸ hp_prime)

lemma strongGiuga_odd {n : ℕ} (hsg : IsStrongGiuga n) : Odd n := by
  have hsq := strongGiuga_squarefree hsg
  have hcard := two_le_primeFactors_card_of_composite_squarefree hsg.1 hsq
  have hne : (n.primeFactors.erase 2).Nonempty := by
    have hle : n.primeFactors.card - 1 ≤ (n.primeFactors.erase 2).card :=
      Finset.pred_card_le_card_erase
    exact Finset.card_pos.mp (by omega)
  rcases hne with ⟨q, hq⟩
  have hq_ne2 : q ≠ 2 := (Finset.mem_erase.mp hq).1
  have hq_mem : q ∈ n.primeFactors := (Finset.mem_erase.mp hq).2
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : q % 2 = 1 := by
    rcases hq_prime.eq_two_or_odd with rfl | hodd
    · exact absurd rfl hq_ne2
    · exact hodd
  have h2_dvd_q1 : 2 ∣ q - 1 := by omega
  have h2_dvd_n1 : 2 ∣ n - 1 := dvd_trans h2_dvd_q1 (strongGiuga_korselt_and_giuga hsg q hq_mem).1
  have hn2 : 2 ≤ n := hsg.1.1
  rcases h2_dvd_n1 with ⟨k, hk⟩
  exact ⟨k, by omega⟩


lemma numerator_eq_one_mod {n : ℕ} (hsg : IsStrongGiuga n) :
    ∃ k : ℕ, (∑ r ∈ n.primeFactors, n / r) = n * k + 1 := by
  have hn2 : 2 ≤ n := hsg.1.1
  have hn0 : n ≠ 0 := by omega
  have hsq := strongGiuga_squarefree hsg
  have hcard := two_le_primeFactors_card_of_composite_squarefree hsg.1 hsq
  set S : ℕ := ∑ p ∈ n.primeFactors, n / p
  have hS_ge2 : 2 ≤ S := by
    have h1 : ∀ p ∈ n.primeFactors, 1 ≤ n / p := fun p hp =>
      Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp))
        (Nat.prime_of_mem_primeFactors hp).pos
    have hsum_ge : n.primeFactors.card ≤ S := by
      simpa using Finset.sum_le_sum h1
    omega
  have hn_dvd : n ∣ S - 1 := by
    refine dvd_of_squarefree_forall_primeFactors_dvd hsq fun p hp => ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hsplit : S = n / p + ∑ q ∈ n.primeFactors.erase p, n / q :=
      (Finset.add_sum_erase _ _ hp).symm
    have hge1 : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hp_dvd) hp_prime.pos
    have hsub_eq : S - 1 = (n / p - 1) + ∑ q ∈ n.primeFactors.erase p, n / q := by omega
    rw [hsub_eq]
    refine dvd_add (strongGiuga_korselt_and_giuga hsg p hp).2 ?_
    refine Finset.dvd_sum fun q hq => ?_
    have hq_ne : q ≠ p := (Finset.mem_erase.mp hq).1
    have hq_mem : q ∈ n.primeFactors := (Finset.mem_erase.mp hq).2
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hq_dvd : q ∣ n := Nat.dvd_of_mem_primeFactors hq_mem
    have hcop : Nat.Coprime p q := (Nat.coprime_primes hp_prime hq_prime).mpr (Ne.symm hq_ne)
    rcases hcop.mul_dvd_of_dvd_of_dvd hp_dvd hq_dvd with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [hm, mul_comm p q, mul_assoc, Nat.mul_div_cancel_left _ hq_prime.pos]
  rcases hn_dvd with ⟨k, hk⟩
  exact ⟨k, by omega⟩


/- Prefix decomposition and fixed correction adapted from
AgohGiuga.agoh_giuga.R1.H2.R1.H3.R1.H2.R1.H2.R1.
Here two distinct primes suffice and there is no restriction mod 4. -/
open Finset

/-- Peel the two largest factors off a squarefree number and keep
the exact factor set and cardinality of the prefix. -/
theorem largest_two {n : ℕ} (hsq : Squarefree n) (hc : 2 ≤ n.primeFactors.card) :
    ∃ D q r : ℕ, Squarefree D ∧ 0 < D ∧ q.Prime ∧ r.Prime ∧ q < r ∧
      (∀ p ∈ D.primeFactors, p < q) ∧
      n = D*q*r ∧ n.primeFactors = insert r (insert q D.primeFactors) ∧
      D.primeFactors.card + 2 = n.primeFactors.card := by
  let S := n.primeFactors
  have hS : S.Nonempty := card_pos.mp (by simpa [S] using (show 0<n.primeFactors.card by omega))
  let r := S.max' hS
  have hr : r ∈ S := max'_mem _ _
  let T := S.erase r
  have hTc : T.card = S.card-1 := card_erase_of_mem hr
  have hT : T.Nonempty := card_pos.mp (by
    rw [hTc]
    change 0 < n.primeFactors.card-1
    omega)
  let q := T.max' hT
  have hq : q ∈ T := max'_mem _ _
  have hqs := mem_erase.mp hq
  have hqr : q < r := lt_of_le_of_ne (le_max' _ _ hqs.2) hqs.1
  let P := T.erase q
  let D := ∏ p ∈ P, p
  have hprimes : ∀ p ∈ P, p.Prime := by
    intro p hp
    exact Nat.prime_of_mem_primeFactors (mem_erase.mp (mem_erase.mp hp).2).2
  have hset : D.primeFactors = P := Nat.primeFactors_prod hprimes
  have hD : 0 < D := prod_pos (fun p hp ↦ (hprimes p hp).pos)
  have hN : n = D*q*r := by
    calc
      n = ∏ p ∈ S, p := (Nat.prod_primeFactors_of_squarefree hsq).symm
      _ = (∏ p ∈ T, p)*r := (prod_erase_mul _ _ hr).symm
      _ = D*q*r := by rw [prod_erase_mul _ _ hq]
  have hsqD : Squarefree D := Squarefree.squarefree_of_dvd ⟨q*r,by simpa [mul_assoc] using hN⟩ hsq
  have hqP {p : ℕ} (hp : p ∈ D.primeFactors) : p < q := by
    rw [hset] at hp
    obtain ⟨hne,hm⟩ := mem_erase.mp hp
    exact lt_of_le_of_ne (le_max' _ _ hm) hne
  have hs : n.primeFactors = insert r (insert q D.primeFactors) := by
    rw [hset, show insert q P = T from insert_erase hq]
    exact (insert_erase hr).symm
  have hPc : P.card=T.card-1 := card_erase_of_mem hq
  have hcard : D.primeFactors.card+2=n.primeFactors.card := by
    rw [hset,hPc,hTc]
    change n.primeFactors.card - 1 - 1 + 2 = n.primeFactors.card
    omega
  exact ⟨D,q,r,hsqD,hD,Nat.prime_of_mem_primeFactors hqs.2,Nat.prime_of_mem_primeFactors hr,
    hqr,fun _ ↦ hqP,hN,hs,hcard⟩

/-- Divide a product by a prime of its prefix. -/
private theorem prefix_quotient {D q r p : ℕ} (hp : p ∣ D) (hpos : 0<p) :
    (D*q*r)/p = (D/p)*q*r := by
  have h := Nat.div_mul_cancel hp
  calc
    (D*q*r)/p = (((D/p)*q*r)*p)/p := by rw [show ((D/p)*q*r)*p=(D/p*p)*q*r by ac_rfl,h]
    _ = (D/p)*q*r := Nat.mul_div_cancel _ hpos

/-- The reciprocal-sum numerator separates at the two largest primes. -/
theorem weighted_prefix_sum {n D q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hqr : q<r)
    (horder : ∀ p ∈ D.primeFactors, p<q)
    (hn : n=D*q*r) (hs : n.primeFactors=insert r (insert q D.primeFactors)) :
    (∑ p ∈ n.primeFactors, n/p) =
      (∑ p ∈ D.primeFactors, D/p)*q*r+D*q+D*r := by
  have hqout : q ∉ D.primeFactors := fun h ↦ (lt_irrefl q) (horder q h)
  have hrout : r ∉ insert q D.primeFactors :=
    fun h ↦ (mem_insert.mp h).elim (fun hn ↦ hqr.ne hn.symm)
      (fun h ↦ (lt_asymm hqr) (horder r h))
  have hnr : n/r=D*q := by rw [hn,Nat.mul_div_cancel _ hr.pos]
  have hnq : n/q=D*r := by
    rw [hn,show D*q*r=D*r*q by ac_rfl,Nat.mul_div_cancel _ hq.pos]
  rw [hs,sum_insert hrout,sum_insert hqout,hnr,hnq]
  have he : ∑ p ∈ D.primeFactors, n/p = ∑ p ∈ D.primeFactors, (D/p)*q*r := by
    apply sum_congr rfl
    intro p hp
    rw [hn,prefix_quotient (Nat.dvd_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hp).pos]
  rw [he,←sum_mul,←sum_mul]
  ring



/-- A positive reciprocal-sum correction smaller than the prefix is
fixed by the residue of the prefix numerator. -/
theorem fixed_correction {D E K k : ℕ} (hD : 0<D) (hk : 0<k) (hkD : k<D)
    (h : k+E=D*K) : k = D-E%D := by
  have hmod : (k+E%D)%D=0 := by
    have h0 : (k+E)%D=0 := by rw [h,Nat.mul_mod_right]
    simpa only [Nat.add_mod,Nat.mod_mod] using h0
  obtain ⟨t,ht⟩ := Nat.dvd_of_mod_eq_zero hmod
  have ht0 : 0<t := by
    by_contra! hn
    have hz : t=0 := by omega
    rw [hz,mul_zero] at ht
    omega
  have ht1 : t<2 := by
    by_contra! hn
    have hb := Nat.mul_le_mul_left D hn
    have hh := Nat.mod_lt E hD
    omega
  have ht' : t=1 := by omega
  rw [ht',mul_one] at ht
  omega

/-- The correction is a unit modulo the squarefree prefix. -/
theorem correction_coprime {D k K : ℕ} (hD : 0<D) (hsq : Squarefree D)
    (h : k+(∑ p ∈ D.primeFactors, D/p)=D*K) : Nat.Coprime D k := by
  by_contra hnc
  obtain ⟨p,hp,hpD,hpk⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  have hmem : p ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hpD,hD.ne'⟩
  have hpSum : p ∣ k+(∑ q ∈ D.primeFactors, D/q) := by
    rw [h]
    exact dvd_mul_of_dvd_left hpD _
  have hpE : p ∣ ∑ q ∈ D.primeFactors, D/q := by
    have h := Nat.dvd_sub hpSum hpk
    rwa [Nat.add_sub_cancel_left] at h
  have hpErase : p ∣ ∑ q ∈ D.primeFactors.erase p, D/q := by
    apply dvd_sum
    intro q hq
    obtain ⟨hne,hm⟩ := mem_erase.mp hq
    have hqD := Nat.dvd_of_mem_primeFactors hm
    have hql : p ∣ q*(D/q) := by rwa [Nat.mul_div_cancel' hqD]
    rcases hp.dvd_mul.mp hql with hc | hc
    · exact (hne ((Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hm)).mp hc).symm).elim
    · exact hc
  rw [← sum_erase_add _ _ hmem] at hpE
  have hpQ := Nat.dvd_sub hpE hpErase
  rw [Nat.add_sub_cancel_left] at hpQ
  apply (Nat.squarefree_iff_prime_squarefree.mp hsq) p hp
  rw [← Nat.mul_div_cancel' hpD]
  exact mul_dvd_mul dvd_rfl hpQ


/-- The small divisor determines the two missing primes by a square root. -/
theorem recover_tail {D k q r u : ℕ} (hD : 0<D) (hq : 2≤q) (hr : q<r)
    (h : k*q*r+1 = D*q+D*r) (hu : D*q = 1+r*(r-1)*u) :
    0 < k ∧ k < D ∧ 0 < u ∧ 2*u < k ∧ u ∣ D^2-k ∧
    let L := (D^2-k)/u
    let t := (Nat.sqrt ((D-k)^2 + 4*k*L) + (D-k))/(2*k)
    t+1 = r ∧ (D+u*t)/k = q := by
  have h1 := Nat.mul_le_mul_left D hq
  have hk : 0 < k := by
    by_contra! h0; rw [show k=0 by omega,zero_mul,zero_mul] at h; omega
  have uk : 0 < u := by
    by_contra! h0; rw [show u=0 by omega,mul_zero] at hu; omega
  have hkr : k < D := by
    have hl : q+r < q*r := by nlinarith
    by_contra! hkd
    nlinarith only [Nat.mul_lt_mul_of_pos_left hl hD,
      Nat.mul_le_mul_right (q*r) hkd,h]
  let t := r-1
  have ht : t+1=r := by unfold t; omega
  change D*q = 1+r*t*u at hu
  have ha : k*q = D+u*t := by
    apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < r)
    nlinarith only [h,hu]
  have hbig : D<k*r := by
    have := Nat.mul_lt_mul_of_pos_left hr hk
    omega
  have ident : u*t*(q+r)+1=k*q^2 := by
    nlinarith only [h,congrArg (fun z => z*(q+r)) ha]
  have small : 2*u<k := by
    have le : q*(2*q) ≤ t*(q+r) := Nat.mul_le_mul (by omega) (by omega)
    by_contra! hn
    nlinarith only [ident,Nat.mul_le_mul_left u le,Nat.mul_le_mul_right (q^2) hn]
  let b := k*r-D
  have hb : b+D=k*r := Nat.sub_add_cancel hbig.le
  have fac : u*(t*b)+k=D^2 := by
    have e1 := congrArg (fun z => z*k) h
    have eq1 : (k*q)*(k*r)+k=D*(k*q)+D*(k*r) := by nlinarith only [e1]
    rw [ha,←hb] at eq1
    nlinarith only [eq1]
  have fx : D^2-k=u*(t*b) := by omega
  refine ⟨hk,hkr,uk,small,⟨t*b,fx⟩,?_⟩
  have rise : D-k+b=k*t := by
    have hh := congrArg (fun z => k*z) ht
    rw [mul_add,mul_one] at hh
    omega
  have sq : (D-k)^2 + 4*k*(t*b) = (k*t+b)^2 := by
    have ex := congrArg (fun z => z^2) rise
    nlinarith only [ex,congrArg (fun z => z*b) rise]
  dsimp only
  rw [fx,Nat.mul_div_cancel_left _ uk,sq,Nat.sqrt_eq']
  have top : k*t+b+(D-k)=2*k*t := by nlinarith only [rise]
  rw [top,Nat.mul_div_cancel_left _ (by positivity : 0 < 2*k),←ha,Nat.mul_div_cancel_left _ hk]
  exact ⟨ht,rfl⟩

/-- If the index is one, every prime factor other than 3 of the
cofactor sees a primitive cube root. -/
theorem cyclotomic_three {q r : ℕ} (hq : q.Prime) (h3 : 3 < q)
    (hd : q ∣ 1+r*(r-1)) (hr : 0 < r) : 3 ∣ q-1 := by
  let : Fact q.Prime := ⟨hq⟩
  let x : ZMod q := -(r : ZMod q)
  have h : x^2+x+1=0 := by
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_sub hr,Nat.cast_one] at hz
    unfold x
    linear_combination hz
  have ne : x ≠ 1 := by
    intro he
    rw [he] at h
    have h0 : ((3:ℕ):ZMod q) = 0 := by push_cast; linear_combination h
    exact h3.not_ge (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).mp h0))
  have cube : x^3=1 := by linear_combination (x-1)*h
  have nz : x ≠ 0 := by intro he; simp [he] at cube
  rw [← orderOf_eq_prime cube ne]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)

/-- Index one forces the full prime support into the class 1 mod 3. -/
def H1 : Prop :=
  ∀ r : ℕ, r.Prime → 3 < r → r%3 = 1 →
    let M := 1+r*(r-1)
    Squarefree M →
    (∀ p ∈ M.primeFactors, p < r ∧ p%3=1) →
    ¬ (∀ p ∈ M.primeFactors, p*(p-1) ∣ (M/p)*r-1)

/-- General case. The only search after D is over divisors u of
D^2-k below k/2. There are no free missing primes. -/
def H2 : Prop :=
  ∀ D : ℕ, 1 < D → Odd D → Squarefree D →
    let k := D-(∑ p ∈ D.primeFactors, D/p)%D
    0 < k → k < D → Nat.Coprime D k →
    ∀ u : ℕ, 2 ≤ u → 2*u < k → u ∣ D^2-k →
    let L := (D^2-k)/u
    let t := (Nat.sqrt ((D-k)^2+4*k*L)+(D-k))/(2*k)
    let r := t+1
    let q := (D+u*t)/k
    q.Prime → r.Prime → q < r →
    D*q = 1+r*(r-1)*u → k*q*r+1 = D*q+D*r →
    q*(q-1) ∣ D*r-1 →
    ¬ (∀ p ∈ D.primeFactors, p < q ∧ p*(p-1) ∣ (D/p)*q*r-1)

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_AgohGiuga_agoh_giuga_R1.H2 := by
  intro one many n hsg
  have hsq := strongGiuga_squarefree hsg
  have hcard := two_le_primeFactors_card_of_composite_squarefree hsg.1 hsq
  have hdiv := strongGiuga_div_p_mul_pred hsg
  have hOdd := strongGiuga_odd hsg
  obtain ⟨K,hsum⟩ := numerator_eq_one_mod hsg
  obtain ⟨D,q,r,hDsf,hDpos,hq,hr,hqr,hprefix,hn,hset,hsize⟩ := largest_two hsq hcard
  have hqm : q ∈ n.primeFactors := by rw [hset]; simp
  have hrm : r ∈ n.primeFactors := by rw [hset]; simp
  have hpm {p : ℕ} (hp : p ∈ D.primeFactors) : p ∈ n.primeFactors := by
    rw [hset]
    simp [hp]
  have hnq : n/q=D*r := by rw [hn,show D*q*r=D*r*q by ac_rfl,Nat.mul_div_cancel _ hq.pos]
  have hnr : n/r=D*q := by rw [hn,Nat.mul_div_cancel _ hr.pos]
  have hqdiv := hdiv q hqm
  have hrdiv := hdiv r hrm
  rw [hnq] at hqdiv
  rw [hnr] at hrdiv
  let E := ∑ p ∈ D.primeFactors, D/p
  have hweight := weighted_prefix_sum hq hr hqr hprefix hn hset
  change (∑ p ∈ n.primeFactors, n/p) = E*q*r+D*q+D*r at hweight
  have hs : E*q*r + (D*q+D*r) = D*K*q*r+1 := by
    calc
      _ = E*q*r+D*q+D*r := by ring
      _ = n*K+1 := hweight.symm.trans hsum
      _ = _ := by rw [hn]; ring
  have hED : E ≤ D*K := by
    have hz : 1 ≤ D*q+D*r := by
      have hqpos := Nat.mul_pos hDpos hq.pos
      omega
    have hh : E*(q*r) ≤ (D*K)*(q*r) := by
      simp only [← mul_assoc]
      omega
    exact Nat.le_of_mul_le_mul_right hh (mul_pos hq.pos hr.pos)
  let k := D*K-E
  have hkE : k+E=D*K := Nat.sub_add_cancel hED
  have hk_eq : k*q*r+1=D*q+D*r := by
    have h := congrArg (fun z : ℕ ↦ z*q*r) hkE
    simp only [add_mul] at h
    omega
  have hq2 := hq.two_le
  have hqrpos := Nat.mul_le_mul_left D hq2
  obtain ⟨u,hu⟩ := hrdiv
  have hoff : D*q=1+r*(r-1)*u := by omega
  obtain ⟨hk,hkD,hupos,hub,hdu,tail⟩ := recover_tail hDpos hq2 hqr hk_eq hoff
  have hfix : k=D-E%D := fixed_correction hDpos hk hkD hkE
  have hcop : Nat.Coprime D k := correction_coprime hDpos hDsf hkE
  have hDodd : Odd D := hOdd.of_dvd_nat ⟨q*r,by rw [hn,mul_assoc]⟩
  by_cases hu1 : u=1
  · let M := 1+r*(r-1)
    have hM : D*q = M := by simpa [hu1,M] using hoff
    have hN : n=M*r := by rw [hn,hM]
    have hMd : M ∣ n := ⟨r,hN⟩
    have hsM := Squarefree.squarefree_of_dvd hMd hsq
    have hq3 : 3 < q := by
      obtain ⟨p,hp,hpD⟩ := Nat.exists_prime_and_dvd (show D ≠ 1 by omega)
      have lt := hprefix p (Nat.mem_primeFactors.mpr ⟨hp,hpD,hDpos.ne'⟩)
      have := Nat.odd_iff.mp (hDodd.of_dvd_nat hpD)
      have := hp.two_le
      omega
    have h3 : 3 ∣ q-1 := cyclotomic_three hq hq3
      (show q ∣ M by rw [←hM]; exact dvd_mul_left _ _) hr.pos
    have h3n := h3.trans (strongGiuga_korselt_and_giuga hsg q hqm).1
    have hn1 := hsg.1.1
    have hnmod : n%3=1 := by omega
    have rmod : r%3=1 := by
      rw [hN,Nat.mul_mod] at hnmod
      have mm : M%3=(1+(r%3*((r-1)%3))%3)%3 := by
        unfold M
        rw [Nat.add_mod,Nat.mul_mod]
      rw [mm] at hnmod
      have : r%3=0 ∨ r%3=1 ∨ r%3=2 := by omega
      rcases this with h|h|h
      · rw [h] at hnmod; norm_num at hnmod
      · exact h
      · have h' : (r-1)%3=1 := by omega
        rw [h,h'] at hnmod; norm_num at hnmod
    have mmod : M%3=1 := by
      have h' : (r-1)%3=0 := by omega
      unfold M
      rw [Nat.add_mod,Nat.mul_mod,rmod,h']
    have sub : ∀ p ∈ M.primeFactors, p < r ∧ p%3=1 := by
      intro p hp
      obtain ⟨prime,dvd,_⟩ := Nat.mem_primeFactors.mp hp
      have bound : p < r := by
        rw [←hM] at dvd
        rcases prime.dvd_mul.mp dvd with d|d
        · exact (hprefix p (Nat.mem_primeFactors.mpr ⟨prime,d,hDpos.ne'⟩)).trans hqr
        · rwa [(Nat.prime_dvd_prime_iff_eq prime hq).mp d]
      have ne3 : p≠3 := by
        intro eq
        rw [eq] at dvd
        have := Nat.mod_eq_zero_of_dvd dvd
        omega
      have po := Nat.odd_iff.mp (hOdd.of_dvd_nat (dvd.trans hMd))
      have p2 := prime.two_le
      have := cyclotomic_three prime (by omega) dvd hr.pos
      exact ⟨bound,by omega⟩
    apply one r hr (by omega) rmod hsM sub
    intro p hp
    have hp' := Nat.mem_primeFactors.mp hp
    have hpn := Nat.mem_primeFactors.mpr ⟨hp'.1,hp'.2.1.trans hMd,show n≠0 by omega⟩
    have div := hdiv p hpn
    have hrel : n / p = (M/p)*r := by
      apply Nat.div_eq_of_eq_mul_left hp'.1.pos
      rw [hN,show M/p*r*p = M/p*p*r by ring,Nat.div_mul_cancel hp'.2.1]
    rwa [hrel] at div
  · have test := many D (by omega) hDodd hDsf
    dsimp only at test
    unfold E at hfix
    rw [←hfix] at test
    have use := test hk hkD hcop u (by omega) hub hdu
    let t := (Nat.sqrt ((D-k)^2+4*k*((D^2-k)/u))+(D-k))/(2*k)
    change t+1=r ∧ (D+u*t)/k=q at tail
    change ((D+u*t)/k).Prime → (t+1).Prime → (D+u*t)/k < t+1 →
      D*((D+u*t)/k) = 1+(t+1)*((t+1)-1)*u →
      k*((D+u*t)/k)*(t+1)+1 = D*((D+u*t)/k)+D*(t+1) →
      ((D+u*t)/k)*((D+u*t)/k-1) ∣ D*(t+1)-1 →
      ¬ (∀ p ∈ D.primeFactors, p < (D+u*t)/k ∧
         p*(p-1) ∣ (D/p)*((D+u*t)/k)*(t+1)-1) at use
    rw [tail.1,tail.2] at use
    apply use hq hr hqr hoff hk_eq hqdiv
    intro p hp
    have hd := hdiv p (hpm hp)
    rw [hn,prefix_quotient (Nat.dvd_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hp).pos] at hd
    exact ⟨hprefix p hp,hd⟩

end OMA.R_AgohGiuga_agoh_giuga_R1_H2_R2
