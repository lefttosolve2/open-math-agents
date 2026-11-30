import OMAStatements.S_oeis_a375745
import Mathlib

/-!
# Proof of OEIS A375745 (reduced discriminant vector sum of cyclotomic polynomials)

Conjecture by Darío Clavijo (https://oeis.org/A375745 and https://oeis.org/A070537).
Lean statement by @OriRune (PR #115538).
Written proof by @NOELOO6 (PR #115538#issuecomment-7264972965).
Supporting formalization of the derivative matrix identification by @hristovassilev
(desk notes #741264-#741307) and of the cyclotomic support classification and
Chebyshev sum bounds by @Air-crypto (PR #160910).

This file completes the proof by constructing explicit unimodular ℤ-bases
diagonalizing multiplication by `Φ_n'(ζ_n)` on `ℤ[X]/(Φ_n)` for all `n ≥ 1`:
1. Prime conductors `n = p` via explicit unimodular bases giving diagonal `[1, p, ..., p]`.
2. Prime-power conductors `n = p^e` by lifting along `expand ℤ (p^(e-1))`.
3. General conductors `n = a * p^e` (`p ∤ a`) via the tensor product isomorphism
   `ℤ[X]/(Φ_a) ⊗ ℤ[X]/(Φ_{p^e}) ≃ ℤ[X]/(Φ_n)`, the derivative factorization up to a unit
   `Φ_n'(ζ_n) = u * ι₁(Φ_a'(ζ_a)) * ι₂(Φ_{p^e}'(ζ_{p^e}))`, and explicit 2×2 coprime
   unimodular swaps sorting the local `p`-power factor while preserving divisibility order.
-/

open Polynomial Finset
open scoped TensorProduct BigOperators

namespace OEISA375745Proof

open OMA.S_oeis_a375745

private noncomputable def residueRepresentative {K : Type*} [Field K] (p : ℕ) (b : K) (F : K[X]) : K[X] :=
  ∑ j ∈ F.support, monomial (j % p) (F.coeff j * b ^ (j / p))

private theorem residue_eq {K : Type*} [Field K] (p : ℕ) (hp : 0 < p) (b : K) (F : K[X]) :
    F %ₘ (X^p-C b) = residueRepresentative p b F := by
  classical
  let Q : K[X] := X^p-C b
  have hmon : Q.Monic := monic_X_pow_sub_C b hp.ne'
  have hdiv : Q ∣ F - residueRepresentative p b F := by
    unfold residueRepresentative
    nth_rw 1 [← sum_monomial_eq F]
    rw [Polynomial.sum_def, ← sum_sub_distrib]
    apply Finset.dvd_sum
    intro j hj
    rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, map_mul, C_pow]
    have hpow : (X : K[X]) ^ j = (X ^ p) ^ (j/p) * X ^ (j%p) := by
      rw [← pow_mul, ← pow_add, Nat.add_comm, Nat.mod_add_div]
    rw [hpow]
    have H := sub_dvd_pow_sub_pow ((X : K[X])^p) (C b) (j/p)
    convert dvd_mul_of_dvd_right (dvd_mul_of_dvd_left H ((X : K[X])^(j%p))) (C (F.coeff j)) using 1
    ring
  have hdeg : (residueRepresentative p b F).degree < Q.degree := by
    rw [show Q.degree = p from degree_X_pow_sub_C hp b]
    apply (degree_lt_iff_coeff_zero _ _).2
    intro k hk
    unfold residueRepresentative
    simp only [finsetSum_coeff]
    apply sum_eq_zero
    intro j hj
    rw [coeff_monomial, if_neg (by have := Nat.mod_lt j hp; omega)]
  calc
    F %ₘ Q = residueRepresentative p b F %ₘ Q := modByMonic_eq_of_dvd_sub hmon hdiv
    _ = residueRepresentative p b F := (modByMonic_eq_self_iff hmon).2 hdeg

private theorem rootRemainder {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (a : K) (G : K[X]) :
    ((X-C a)^(p-1)*G) %ₘ (X^p-C (a^p)) = C (G.eval a) * (X-C a)^(p-1) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hq : (X-C a : K[X])^p = X^p-C (a^p) := by
    have := sub_pow_char (R := K[X]) (X : K[X]) (C a) (p := p)
    simpa [map_pow] using this
  have H : (X-C a) ∣ G-C (G.eval a) := by
    rw [dvd_iff_isRoot]
    simp [IsRoot]
  have hh : X^p-C (a^p) ∣ (X-C a)^(p-1)*G - C (G.eval a)*(X-C a)^(p-1) := by
    have hq' := hq.symm.trans (show (X-C a : K[X])^p = (X-C a)^(p-1)*(X-C a) from by rw [← pow_succ, Nat.sub_add_cancel hp])
    rw [hq']
    convert mul_dvd_mul_left ((X-C a)^(p-1)) H using 1
    ring
  refine (modByMonic_eq_of_dvd_sub (monic_X_pow_sub_C _ hp.ne') hh).trans ?_
  apply (modByMonic_eq_self_iff (monic_X_pow_sub_C _ hp.ne')).mpr
  by_cases hg : G.eval a = 0
  · rw [hg, C_0, zero_mul, degree_zero, degree_X_pow_sub_C hp]
    exact WithBot.bot_lt_coe _
  rw [degree_C_mul hg, degree_X_pow_sub_C hp, degree_pow, degree_X_sub_C, nsmul_eq_mul, mul_one]
  exact_mod_cast (show p-1 < p by omega)

private theorem geom_coeff {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (a : K) {i : ℕ} (hi : i < p) :
    (((X-C a)^(p-1) : K[X]).coeff i) = a^(p-1-i) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hq : (X-C a : K[X])^p = X^p-C (a^p) := by
    simpa [map_pow] using sub_pow_char (R := K[X]) (X : K[X]) (C a) (p := p)
  have hxp : (X-C a : K[X]) ≠ 0 := X_sub_C_ne_zero a
  have E : (X-C a : K[X])^(p-1) = ∑ i ∈ range p, X^i * (C a)^(p-1-i) := by
    apply mul_right_cancel₀ hxp
    rw [← pow_succ, Nat.sub_add_cancel hp]
    have H := geom_sum₂_mul (X : K[X]) (C a) p
    rw [← C_pow] at H
    exact hq.trans H.symm
  rw [E, finsetSum_coeff, sum_eq_single i]
  · simp only [← C_pow, coeff_mul_C, coeff_X_pow_self, one_mul]
  · intro j hj hji
    rw [← C_pow, coeff_mul_C, coeff_X_pow, if_neg hji.symm, zero_mul]
  · intro hn
    exact (hn (mem_range.mpr hi)).elim

/-- If a polynomial has a root of multiplicity exactly p−1 away from zero in
characteristic p, its support meets every exponent class modulo p. When it has
exactly p terms, its linear and constant coefficients determine the root. -/
theorem support_of_multiplicity {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (a : K) (ha : a ≠ 0) (G : K[X]) (hG : G.eval a ≠ 0)
    (F : K[X]) (hF : F = (X-C a)^(p-1)*G) :
    p ≤ F.support.card ∧
      (F.support.card = p → F.coeff 0 ≠ 0 → F.coeff 1 ≠ 0 →
        F.coeff 1 * a = F.coeff 0) := by
  classical
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp : 0 < p := by omega
  have rem : residueRepresentative p (a^p) F = C (G.eval a) * (X-C a)^(p-1) := by
    rw [← residue_eq p hp, hF, rootRemainder]
  have hcoeff (i : ℕ) (hi : i < p) :
      (residueRepresentative p (a^p) F).coeff i =
      G.eval a * a^(p-1-i) := by
    rw [rem, coeff_C_mul, geom_coeff p a hi]
  let hmod := fun i : ℕ => i%p
  have himage : F.support.image hmod = range p := by
    ext i
    constructor
    · rintro hi
      obtain ⟨j, _, rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (Nat.mod_lt _ hp)
    · intro hi
      by_contra hn
      have hv : (residueRepresentative p (a^p) F).coeff i = 0 := by
        unfold residueRepresentative
        rw [finsetSum_coeff]
        apply sum_eq_zero
        intro j hj
        rw [coeff_monomial, if_neg]
        exact fun he => hn (mem_image.mpr ⟨j,hj,he⟩)
      rw [hcoeff i (mem_range.mp hi)] at hv
      exact mul_ne_zero hG (pow_ne_zero _ ha) hv
  refine ⟨?_,?_⟩
  · simpa [himage] using (card_image_le (s := F.support) (f := hmod))
  · intro hsize h0 h1
    have ht : (F.support.image hmod).card = F.support.card := by rw [himage, card_range, hsize]
    have hi : Set.InjOn hmod F.support := card_image_iff.mp ht
    have value (i : ℕ) (hip : i<p) (hv : F.coeff i ≠ 0) :
        (residueRepresentative p (a^p) F).coeff i = F.coeff i := by
      have hs : i ∈ F.support := mem_support_iff.mpr hv
      unfold residueRepresentative
      rw [finsetSum_coeff, sum_eq_single i]
      · rw [coeff_monomial, Nat.mod_eq_of_lt hip, if_pos rfl, Nat.div_eq_of_lt hip, pow_zero, mul_one]
      · intro j hj hj'
        rw [coeff_monomial, if_neg]
        intro he
        apply hj'
        exact hi hj hs (by simpa [hmod, Nat.mod_eq_of_lt hip] using he)
      · exact fun hn => False.elim (hn hs)
    rw [← value 0 hp h0, ← value 1 (by omega) h1, hcoeff 0 hp, hcoeff 1 (by omega)]
    rw [mul_assoc, ← pow_succ, show p-1-1+1=p-1 by omega, Nat.sub_zero]


private theorem coeff_one_prod_of_constant_one {K I : Type*} [CommRing K]
    (S : Finset I) (f : I → K[X]) (hf : ∀ i ∈ S, (f i).coeff 0 = 1) :
    (∏ i ∈ S, f i).coeff 1 = ∑ i ∈ S, (f i).coeff 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [coeff_one]
  | insert i S hn ih =>
    rw [prod_insert hn, sum_insert hn, mul_coeff_one,
      coeff_zero_prod, hf i (mem_insert_self ..), ih]
    · rw [prod_congr rfl (fun j hj => hf j (mem_insert_of_mem hj)), prod_const_one]
      ring
    · exact fun j hj => hf j (mem_insert_of_mem hj)

open ArithmeticFunction in
private theorem cyclotomic_coeff_one_int (n : ℕ) (hn : 1 < n) :
    (cyclotomic n ℤ).coeff 1 = -moebius n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hsum : ∑ i ∈ n.divisors.erase 1, (cyclotomic i ℤ).coeff 1 = 1 := by
      rw [← coeff_one_prod_of_constant_one, prod_cyclotomic_eq_geom_sum (by omega : 0<n) ℤ,
        finsetSum_coeff, sum_eq_single 1]
      · exact coeff_X_pow_self 1
      · intro i hi hne
        simp [coeff_X_pow, Ne.symm hne]
      · exact fun h => (h (mem_range.mpr hn)).elim
      · intro i hi
        have hp := Nat.pos_of_mem_divisors (mem_erase.mp hi).2
        exact cyclotomic_coeff_zero ℤ (by have := (mem_erase.mp hi).1; omega)
    have hsum' : ∑ i ∈ n.divisors.erase 1, -moebius i = 1 := by
      have h := congrArg (fun F : ArithmeticFunction ℤ => F n) moebius_mul_coe_zeta
      rw [coe_mul_zeta_apply, one_apply_ne (by omega : n ≠ 1)] at h
      rw [← sum_erase_add _ _ (Nat.one_mem_divisors.mpr (by omega : n ≠ 0)),
        moebius_apply_one] at h
      rw [sum_neg_distrib]
      linarith
    let S := n.divisors.erase 1
    have hm : n ∈ S := mem_erase.mpr ⟨by omega, Nat.mem_divisors_self n (by omega)⟩
    change ∑ i ∈ S, (cyclotomic i ℤ).coeff 1 = 1 at hsum
    change ∑ i ∈ S, -moebius i = 1 at hsum'
    rw [← sum_erase_add _ _ hm] at hsum hsum'
    have H : ∑ i ∈ S.erase n, (cyclotomic i ℤ).coeff 1 =
        ∑ i ∈ S.erase n, -moebius i := by
      apply sum_congr rfl
      intro i hi
      have hi' := mem_erase.mp hi
      have hi1 := mem_erase.mp hi'.2
      have hn' := Nat.le_of_dvd (by omega : 0 < n) (Nat.dvd_of_mem_divisors hi1.2)
      have hp := Nat.pos_of_mem_divisors hi1.2
      exact ih i (by omega) (by omega)
    rw [H] at hsum
    linarith


/-- For a squarefree index with cofactor m greater than two, the cyclotomic
polynomial has strictly more terms than any prime factor p with index m*p. -/
theorem squarefree_cyclotomic_support_gt {m p : ℕ} (hm : 2 < m) (hp : p.Prime)
    (hcop : ¬ p ∣ m) (hsf : Squarefree (m*p)) :
    p < (cyclotomic (m*p) ℤ).support.card := by
  let : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod p)
  let : NeZero (m : K) := ⟨(CharP.cast_eq_zero_iff K p m).not.mpr hcop⟩
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root (cyclotomic m K)
    (degree_cyclotomic_pos m K (by omega)).ne'
  have hap := (isRoot_cyclotomic_iff (R:=K)).mp ha
  have hane : a ≠ 0 := hap.ne_zero (by omega)
  have ha1 : a ≠ 1 := by
    intro h
    exact (Nat.not_dvd_of_pos_of_lt (by decide) hm) (hap.dvd_of_pow_eq_one 2 (by rw [h]; simp))
  have haN : a ≠ -1 := by
    intro h
    exact (Nat.not_dvd_of_pos_of_lt (by decide) hm) (hap.dvd_of_pow_eq_one 2 (by rw [h]; norm_num))
  obtain ⟨Q,hQ⟩ := (dvd_iff_isRoot.mpr ha)
  have hg : Q.eval a ≠ 0 := by
    have H := (separable_cyclotomic m K).eval₂_derivative_ne_zero (RingHom.id K)
      (by simpa using ha : (cyclotomic m K).eval₂ (RingHom.id K) a = 0)
    rw [eval₂_id, hQ, derivative_mul] at H
    simpa using H
  let F := cyclotomic (m*p) K
  have hF : F = (X-C a)^(p-1)*Q^(p-1) := by
    dsimp [F]
    rw [cyclotomic_mul_prime_eq_pow_of_not_dvd K hcop, hQ, mul_pow]
  have H := support_of_multiplicity p a hane (Q^(p-1))
    (by rw [eval_pow]; exact pow_ne_zero _ hg) F hF
  have h0 : F.coeff 0 = 1 := cyclotomic_coeff_zero K (by have := hp.two_le; nlinarith)
  have h1 : F.coeff 1 = 1 ∨ F.coeff 1 = -1 := by
    have h1Z := cyclotomic_coeff_one_int (m*p) (by have := hp.two_le; nlinarith)
    have hsq := ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsf
    have hd := sq_eq_one_iff.mp hsq
    change (cyclotomic (m*p) K).coeff 1 = 1 ∨ (cyclotomic (m*p) K).coeff 1 = -1
    rw [← map_cyclotomic_int (m*p) K, coeff_map, h1Z]
    rcases hd with hh | hh
    · right
      simp [hh]
    · left
      simp [hh]
  have hlt : p < F.support.card := by
    refine lt_of_le_of_ne H.1 ?_
    intro he
    have h := H.2 he.symm (h0 ▸ one_ne_zero)
      (by rcases h1 with e|e <;> rw [e] <;> simp)
    rw [h0] at h
    rcases h1 with e|e
    · rw [e, one_mul] at h
      exact ha1 h
    · rw [e, neg_one_mul, neg_eq_iff_eq_neg] at h
      exact haN h
  have hsubset := support_map_subset (Int.castRingHom K) (cyclotomic (m*p) ℤ)
  rw [map_cyclotomic_int] at hsubset
  exact hlt.trans_le (card_le_card hsubset)


private theorem expand_support_card (r : ℕ) (hr : 0 < r) (F : ℤ[X]) :
    (expand ℤ r F).support.card = F.support.card := by
  have he : (expand ℤ r F).support = F.support.image (fun i => i*r) := by
    ext i
    rw [mem_support_iff, coeff_expand hr]
    by_cases hi : r ∣ i
    · obtain ⟨j,rfl⟩ := hi
      rw [if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hr]
      constructor
      · intro h
        exact mem_image.mpr ⟨j,mem_support_iff.mpr h,Nat.mul_comm _ _⟩
      · rintro h
        obtain ⟨k,hk,hek⟩ := mem_image.mp h
        have e : k = j := Nat.eq_of_mul_eq_mul_right hr (by simpa [Nat.mul_comm] using hek)
        simpa [e,mem_support_iff] using hk
    · rw [if_neg hi]
      constructor
      · simp
      · intro h
        obtain ⟨j,_,rfl⟩ := mem_image.mp h
        exact (hi (dvd_mul_left _ _)).elim
  rw [he, card_image_of_injective]
  exact fun _ _ h => Nat.eq_of_mul_eq_mul_right hr h

private theorem keep_dvd {p r m : ℕ} (hp : p.Prime) (h : p ∣ m*r) (hr : r.Prime)
    (hrm : r ∣ m) : p ∣ m := by
  rcases hp.dvd_mul.mp h with H | H
  · exact H
  · have e := (Nat.prime_dvd_prime_iff_eq hp hr).mp H
    simpa [e] using hrm

theorem cyclotomic_support_gt_of_odd_divisor {n p q : ℕ} (hn : 0 < n)
    (hp : p.Prime) (hq : q.Prime) (h2q : 2 < q) (hpq : p ≠ q)
    (hpn : p ∣ n) (hqn : q ∣ n) :
    p < (cyclotomic n ℤ).support.card := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : Squarefree n
    · obtain ⟨m,hm⟩ := hpn
      have he : n = m*p := by simpa [Nat.mul_comm] using hm
      rw [he] at hn hs hqn ⊢
      have hnd : ¬p ∣ m := by
        intro h
        exact (Nat.squarefree_iff_prime_squarefree.mp hs p hp) (mul_dvd_mul h (dvd_refl p))
      have hqm := (hq.dvd_mul.mp hqn).resolve_right (by
        intro h
        exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm)
      have hl := Nat.le_of_dvd (Nat.pos_of_ne_zero (by rintro rfl; simp at hn)) hqm
      exact squarefree_cyclotomic_support_gt (by omega) hp hnd hs
    · have h := Nat.squarefree_iff_prime_squarefree.not.mp hs
      push Not at h
      obtain ⟨r,hr,hr2⟩ := h
      obtain ⟨u,hu⟩ := hr2
      let m := r*u
      have he : n = m*r := by dsimp [m]; rw [hu]; ring
      have hm : 0 < m := by by_contra! h; simp [show m=0 by omega] at he; omega
      have hlt : m < n := by rw [he]; nlinarith [hr.two_le]
      have hrm : r ∣ m := dvd_mul_right _ _
      have hv : p < (cyclotomic m ℤ).support.card :=
        ih m hlt hm (keep_dvd hp (he ▸ hpn) hr hrm) (keep_dvd hq (he ▸ hqn) hr hrm)
      rw [he, ← cyclotomic_expand_eq_cyclotomic hr hrm, expand_support_card _ hr.pos]
      exact hv

private theorem cyclotomic_support_le_of_two {n p : ℕ} (hn : 0 < n)
    (hp : p.Prime) (hpn : p ∣ n)
    (honly : ∀ q, q.Prime → q ∣ n → q = 2 ∨ q = p) :
    (cyclotomic n ℤ).support.card ≤ p := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : Squarefree n
    · let t := n.primeFactors
      have hpMem : p ∈ t := Nat.mem_primeFactors.mpr ⟨hp,hpn,hn.ne'⟩
      have hsub : t ⊆ {2,p} := by
        intro q hq
        obtain ⟨hprime,hdvd,_⟩ := Nat.mem_primeFactors.mp hq
        simpa [or_comm] using honly q hprime hdvd
      have ht : t = {p} ∨ (p ≠ 2 ∧ t = {2,p}) := by
        by_cases h2 : 2 ∈ t
        · by_cases e : p = 2
          · left
            simpa [e] using (Finset.Subset.antisymm hsub (by simpa [e] using hpMem))
          · right
            exact ⟨e, Finset.Subset.antisymm hsub (by
              intro k hk
              simp only [mem_insert, mem_singleton] at hk
              rcases hk with rfl | rfl <;> assumption)⟩
        · left
          apply Finset.Subset.antisymm _ (by simpa using hpMem)
          intro k hk
          have h := hsub hk
          simp only [mem_insert,mem_singleton] at h ⊢
          exact h.resolve_left (by rintro rfl; exact h2 hk)
      have hdegree : (cyclotomic n ℤ).natDegree + 1 = p := by
        rw [natDegree_cyclotomic]
        have hnprod : ∏ q ∈ t, q = n := Nat.prod_primeFactors_of_squarefree hs
        rcases ht with ht | ⟨hne,ht⟩
        · rw [ht,prod_singleton] at hnprod
          rw [← hnprod,Nat.totient_prime hp]
          omega
        · rw [ht,prod_insert (by simpa using Ne.symm hne),prod_singleton] at hnprod
          have hc : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hne)
          rw [← hnprod,Nat.totient_mul hc,Nat.totient_prime hp]
          norm_num
          omega
      simpa [hdegree] using card_le_card (supp_subset_range_natDegree_succ (p:=cyclotomic n ℤ))
    · have h := Nat.squarefree_iff_prime_squarefree.not.mp hs
      push Not at h
      obtain ⟨r,hr,hr2⟩ := h
      obtain ⟨u,hu⟩ := hr2
      let m := r*u
      have he : n = m*r := by dsimp [m]; rw [hu]; ring
      have hm : 0 < m := by by_contra! hz; simp [show m=0 by omega] at he; omega
      have hlt : m < n := by rw [he]; nlinarith [hr.two_le]
      have hrm : r ∣ m := dvd_mul_right _ _
      have hv := ih m hlt hm (keep_dvd hp (he ▸ hpn) hr hrm)
        (fun q hq hd => honly q hq (he ▸ dvd_mul_of_dvd_left hd r))
      rw [he, ← cyclotomic_expand_eq_cyclotomic hr hrm, expand_support_card _ hr.pos]
      exact hv

theorem largestPrime_lt_cyclotomic_support {n : ℕ} (hn : 2 ≤ n) :
    n.primeFactors.sup id < (cyclotomic n ℤ).support.card ↔
      ∃ p q, p ∈ n.primeFactors ∧ q ∈ n.primeFactors ∧ 2 < p ∧ 2 < q ∧ p ≠ q := by
  have hn0 : n ≠ 0 := by omega
  have hn1 : n ≠ 1 := by omega
  have hnon : n.primeFactors.Nonempty :=
    ⟨n.minFac,Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hn1,Nat.minFac_dvd n,hn0⟩⟩
  obtain ⟨p,hpm,hpmax⟩ := exists_mem_eq_sup n.primeFactors hnon id
  change _ = p at hpmax
  rw [hpmax]
  obtain ⟨hp,hpn,_⟩ := Nat.mem_primeFactors.mp hpm
  constructor
  · intro hs
    by_contra! h
    have honly : ∀ q, q.Prime → q ∣ n → q = 2 ∨ q = p := by
      intro q hq hqn
      by_contra! hd
      have hqm := Nat.mem_primeFactors.mpr ⟨hq,hqn,hn0⟩
      have hqp : q ≤ p := by rw [← hpmax]; exact Finset.le_sup (f:=id) hqm
      exact hd.2 ((h q p hqm hpm (by have := hq.two_le; omega) (by have := hq.two_le; omega)))
    exact (not_lt_of_ge (cyclotomic_support_le_of_two (by omega) hp hpn honly)) hs
  · rintro ⟨r,q,hrm,hqm,hr2,hq2,hrq⟩
    by_cases e : p = q
    · have ⟨hr,hrn,_⟩ := Nat.mem_primeFactors.mp hrm
      exact cyclotomic_support_gt_of_odd_divisor (by omega) hp hr hr2 (e ▸ hrq.symm) hpn hrn
    · have ⟨hq,hqn,_⟩ := Nat.mem_primeFactors.mp hqm
      exact cyclotomic_support_gt_of_odd_divisor (by omega) hp hq hq2 e hpn hqn

private theorem cov_strict {d : ℕ} {f g : Fin d → ℝ}
    (hf : Monotone f) (hg : Monotone g)
    (i j : Fin d) (hfi : f i < f j) (hgi : g i < g j) :
    (∑ k, f k) * (∑ k, g k) < d * (∑ k, f k * g k) := by
  have hnon (u v : Fin d) : 0 ≤ (f u - f v) * (g u - g v) := by
    rcases le_total u v with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf h)) (sub_nonpos.mpr (hg h))
    · exact mul_nonneg (sub_nonneg.mpr (hf h)) (sub_nonneg.mpr (hg h))
  have ht : 0 < ∑ u, ∑ v, (f u - f v) * (g u - g v) := by
    apply sum_pos' (fun u _ => sum_nonneg (fun v _ => hnon u v))
    exact ⟨j, mem_univ _, sum_pos' (fun v _ => hnon j v)
      ⟨i, mem_univ _, mul_pos (sub_pos.mpr hfi) (sub_pos.mpr hgi)⟩⟩
  have he : (∑ u, ∑ v, (f u - f v) * (g u - g v)) =
      2 * (d * (∑ i, f i * g i) - (∑ i, f i) * (∑ i, g i)) := by
    simp only [sub_mul, mul_sub, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← mul_sum, ← sum_mul]
    simp only [← mul_assoc]

    ring
  rw [he] at ht
  linarith



private theorem monotone_product {d : ℕ} {t : Finset ℕ} {f : ℕ → Fin d → ℝ}
    (hm : ∀ p ∈ t, Monotone (f p)) (hp : ∀ p ∈ t, ∀ i, 0 < f p i) :
    Monotone (fun i => ∏ p ∈ t, f p i) := by
  intro i j hij
  exact prod_le_prod (fun p hp' => (hp p hp' i).le) (fun p hp' => hm p hp' hij)

private theorem product_strict {d : ℕ} {t : Finset ℕ} {f : ℕ → Fin d → ℝ}
    (hm : ∀ p ∈ t, Monotone (f p)) (hp : ∀ p ∈ t, ∀ i, 0 < f p i)
    {p : ℕ} (hpt : p ∈ t) {i j : Fin d} (hij : i ≤ j) (h : f p i < f p j) :
    (∏ q ∈ t, f q i) < ∏ q ∈ t, f q j := by
  classical
  rw [← insert_erase hpt, prod_insert (notMem_erase p t), prod_insert (notMem_erase p t)]
  have hpos : 0 < ∏ q ∈ t.erase p, f q j :=
    prod_pos (fun q hq => hp q (mem_of_mem_erase hq) j)
  have hle : (∏ q ∈ t.erase p, f q i) ≤ ∏ q ∈ t.erase p, f q j :=
    monotone_product (fun q hq => hm q (mem_of_mem_erase hq))
      (fun q hq => hp q (mem_of_mem_erase hq)) hij
  exact (mul_le_mul_of_nonneg_left hle (hp p hpt i).le).trans_lt
    (mul_lt_mul_of_pos_right h hpos)

private theorem sum_product_lower {d : ℕ} (hd : 0 < d) (t : Finset ℕ)
    (f : ℕ → Fin d → ℝ) (hm : ∀ p ∈ t, Monotone (f p))
    (hp : ∀ p ∈ t, ∀ i, 0 < f p i) (ha : ∀ p ∈ t, ∑ i, f p i = d) :
    (d : ℝ) ≤ ∑ i, ∏ p ∈ t, f p i := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    have hsub : t ⊆ insert a t := subset_insert _ _
    have hmt := fun p hp' => hm p (hsub hp')
    have hpt := fun p hp' => hp p (hsub hp')
    have aMem : a ∈ insert a t := mem_insert_self _ _
    have hv := (hm a aMem).monovary (monotone_product hmt hpt)
    have hcheb := hv.sum_mul_sum_le_card_mul_sum
    simp only [Fintype.card_fin, ha a aMem] at hcheb
    simpa only [prod_insert hat] using
      (ih hmt hpt (fun p hp' => ha p (hsub hp'))).trans
        (le_of_mul_le_mul_left hcheb (by exact_mod_cast hd))

private theorem sum_product_gt_of_pair {d : ℕ} (hd : 0 < d)
    {t : Finset ℕ} (f : ℕ → Fin d → ℝ) (hm : ∀ p ∈ t, Monotone (f p))
    (hp : ∀ p ∈ t, ∀ i, 0 < f p i) (ha : ∀ p ∈ t, ∑ i, f p i = d)
    {p q : ℕ} (hpt : p ∈ t) (hqt : q ∈ t) (hpq : p ≠ q)
    {i j : Fin d} (hij : i ≤ j) (hpi : f p i < f p j) (hqi : f q i < f q j) :
    (d : ℝ) < ∑ k, ∏ r ∈ t, f r k := by
  classical
  let u := t.erase p
  have hu : u ⊆ t := erase_subset _ _
  have hmt := fun r hr => hm r (hu hr)
  have hpt' := fun r hr => hp r (hu hr)
  have hq' : q ∈ u := mem_erase.mpr ⟨hpq.symm,hqt⟩
  have h := cov_strict (hm p hpt) (monotone_product hmt hpt') i j hpi
    (product_strict hmt hpt' hq' hij hqi)
  rw [ha p hpt] at h
  have he (k : Fin d) : (∏ r ∈ t, f r k) = f p k * ∏ r ∈ u, f r k := by
    conv_lhs => rw [← insert_erase hpt]
    exact prod_insert (notMem_erase p t)
  simp_rw [he]
  exact (sum_product_lower hd u f hmt hpt' (fun r hr => ha r (hu hr))).trans_lt
    (lt_of_mul_lt_mul_left h (by positivity))



private noncomputable def component (n p : ℕ) (i : Fin n.totient) : ℝ :=
  (if i.val < n.totient / (p - 1) then 1 else (p : ℝ)) / (p - 1 : ℕ)

private lemma component_pos {n p} (hp : p.Prime) (i : Fin n.totient) :
    0 < component n p i := by
  have hq : 0 < p - 1 := by have := hp.two_le; omega
  unfold component
  apply div_pos _ (by exact_mod_cast hq)
  split
  · norm_num
  · exact_mod_cast hp.pos

private lemma component_mono {n p} (hp : p.Prime) : Monotone (component n p) := by
  have hq : 0 < p - 1 := by have := hp.two_le; omega
  intro i j hij
  have he : i.val ≤ j.val := hij
  unfold component
  apply div_le_div_of_nonneg_right _ (by exact_mod_cast hq.le)
  split <;> split
  · rfl
  · exact_mod_cast hp.one_lt.le
  · omega
  · rfl

private lemma component_sum {n p} (hn : 0 < n) (hp : p.Prime) (hpn : p ∣ n) :
    ∑ i, component n p i = n.totient := by
  have hq : 0 < p-1 := by have := hp.two_le; omega
  have hd : 0 < n.totient := Nat.totient_pos.mpr (by omega)
  have hdiv : p-1 ∣ n.totient := by
    simpa [Nat.totient_prime hp] using Nat.totient_dvd_of_dvd hpn
  let d := n.totient
  let k := d / (p-1)
  have hk : k * (p-1) = d := Nat.div_mul_cancel hdiv
  have hkd : k ≤ d := Nat.div_le_self _ _
  have count : #{i : Fin d | i.val < k} = k := by
    rw [Fin.card_filter_val_lt, min_eq_right hkd]
  have count' : #{i : Fin d | ¬i.val < k} = d-k := by
    have h := card_filter_add_card_filter_not (s := univ) (fun i : Fin d => i.val < k)
    rw [count, card_univ, Fintype.card_fin] at h
    omega
  change (∑ i : Fin d, (if i.val < k then (1:ℝ) else p) / ((p-1:ℕ):ℝ)) = d
  rw [← sum_div, sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, count, count']
  have hqR : (0:ℝ) < ((p-1:ℕ):ℝ) := by exact_mod_cast hq
  have hsub : ((p-1:ℕ):ℝ) = (p:ℝ)-1 := by exact_mod_cast Nat.cast_sub (R:=ℝ) (show 1 ≤ p by omega)
  have hex : (k:ℝ) * ((p-1:ℕ):ℝ) = d := by exact_mod_cast hk
  apply (div_eq_iff hqR.ne').2
  rw [Nat.cast_sub hkd]
  rw [hsub] at hex ⊢
  nlinarith



private lemma component_two {n : ℕ} (i : Fin n.totient) :
    component n 2 i = 1 := by
  simp [component, i.isLt]

private lemma component_endpoints {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hpn : p ∣ n) (hp2 : 2 < p) (i j : Fin n.totient)
    (hi : i.val = 0) (hj : j.val = n.totient - 1) :
    component n p i < component n p j := by
  have hd := Nat.totient_pos.mpr hn
  have hq : 1 < p-1 := by omega
  have hdiv : p-1 ∣ n.totient := by
    simpa [Nat.totient_prime hp] using Nat.totient_dvd_of_dvd hpn
  have hpos : 0 < n.totient/(p-1) := Nat.div_pos (Nat.le_of_dvd hd hdiv) (by omega)
  have hlt := Nat.div_lt_self hd hq
  have hni : i.val < n.totient/(p-1) := by omega
  have hnj : ¬ j.val < n.totient/(p-1) := by omega
  rw [component,component,if_pos hni,if_neg hnj]
  exact div_lt_div_of_pos_right (by exact_mod_cast hp.one_lt)
    (by exact_mod_cast (show 0 < p-1 by omega))

private lemma component_sum_product {n : ℕ} (hn : 0 < n) :
    (n.totient : ℝ) ≤ ∑ i, ∏ p ∈ n.primeFactors, component n p i := by
  exact sum_product_lower (Nat.totient_pos.mpr hn) _ _
    (fun p h => component_mono (Nat.mem_primeFactors.mp h).1)
    (fun p h => component_pos (Nat.mem_primeFactors.mp h).1)
    (fun p h => component_sum hn (Nat.mem_primeFactors.mp h).1 (Nat.mem_primeFactors.mp h).2.1)

private lemma component_sum_product_strict {n : ℕ} (hn : 0 < n) :
    (n.totient : ℝ) < ∑ i, ∏ p ∈ n.primeFactors, component n p i ↔
      ∃ p q, p ∈ n.primeFactors ∧ q ∈ n.primeFactors ∧ 2 < p ∧ 2 < q ∧ p ≠ q := by
  classical
  have hd := Nat.totient_pos.mpr hn
  constructor
  · intro h
    by_contra! hno
    have hconst (p : ℕ) (hp : p ∈ n.primeFactors) (h2 : ¬ 2 < p)
        (i : Fin n.totient) : component n p i = 1 := by
      have hprim := (Nat.mem_primeFactors.mp hp).1.two_le
      rw [show p=2 by omega, component_two]
    by_cases hex : ∃ p ∈ n.primeFactors, 2 < p
    · obtain ⟨p,hp,h2⟩ := hex
      have he (i : Fin n.totient) :
          (∏ q ∈ n.primeFactors, component n q i) = component n p i :=
        prod_eq_single_of_mem p hp (fun q hq hne =>
          hconst q hq (fun hq2 => hne (hno q p hq hp hq2 h2)) i)
      simp_rw [he, component_sum hn (Nat.mem_primeFactors.mp hp).1
        (Nat.mem_primeFactors.mp hp).2.1] at h
      exact (lt_irrefl _ h)
    · have he (i : Fin n.totient) :
          (∏ q ∈ n.primeFactors, component n q i) = 1 :=
        prod_eq_one (fun q hq => hconst q hq (fun hq2 => hex ⟨q,hq,hq2⟩) i)
      simp [he] at h
  · rintro ⟨p,q,hp,hq,hp2,hq2,hne⟩
    let i : Fin n.totient := ⟨0,hd⟩
    let j : Fin n.totient := ⟨n.totient-1,by omega⟩
    obtain ⟨hpp,hpd,_⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨hqp,hqd,_⟩ := Nat.mem_primeFactors.mp hq
    exact sum_product_gt_of_pair hd _
      (fun r h => component_mono (Nat.mem_primeFactors.mp h).1)
      (fun r h => component_pos (Nat.mem_primeFactors.mp h).1)
      (fun r h => component_sum hn (Nat.mem_primeFactors.mp h).1 (Nat.mem_primeFactors.mp h).2.1)
      hp hq hne (show i ≤ j from Nat.zero_le _)
      (component_endpoints hn hpp hpd hp2 i j rfl rfl)
      (component_endpoints hn hqp hqd hq2 i j rfl rfl)

/-- The explicit proposed Smith factors, indexed in increasing order.
For each prime divisor p, the smaller p-power occurs in the first φ(n)/(p-1) entries. -/
def candidate (n : ℕ) (i : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1) *
    (if i < n.totient / (p - 1) then 1 else p)

private lemma candidate_eq {n : ℕ} (hn : 0 < n) (i : Fin n.totient) :
    (candidate n i : ℝ) = n.totient * ∏ p ∈ n.primeFactors, component n p i := by
  have ht : (n.totient : ℝ) = ∏ p ∈ n.primeFactors, (p:ℝ)^(n.factorization p-1)*((p-1:ℕ):ℝ) := by
    exact_mod_cast Nat.totient_eq_prod_factorization hn.ne'
  rw [candidate, Nat.cast_prod, ht, ← prod_mul_distrib]
  apply prod_congr rfl
  intro p hp'
  have hp := (Nat.mem_primeFactors.mp hp').1
  have hq : 0 < p-1 := by have := hp.two_le; omega
  have hqR : (0:ℝ) < ((p-1:ℕ):ℝ) := by exact_mod_cast hq
  simp only [Nat.cast_mul, Nat.cast_pow, component]
  split <;> push_cast <;> field_simp

theorem candidate_sum {n : ℕ} (hn : 0 < n) :
    n.totient^2 ≤ ∑ i : Fin n.totient, candidate n i ∧
    (n.totient^2 < ∑ i : Fin n.totient, candidate n i ↔
      ∃ p q, p ∈ n.primeFactors ∧ q ∈ n.primeFactors ∧ 2 < p ∧ 2 < q ∧ p ≠ q) := by
  have hd := Nat.totient_pos.mpr hn
  have hdR : (0:ℝ) < n.totient := by exact_mod_cast hd
  have he : ((∑ i : Fin n.totient, candidate n i : ℕ) : ℝ) =
      n.totient * ∑ i, ∏ p ∈ n.primeFactors, component n p i := by
    simp only [Nat.cast_sum, candidate_eq hn, mul_sum]
  constructor
  · have h := mul_le_mul_of_nonneg_left (component_sum_product hn) hdR.le
    rw [← he, ← pow_two] at h
    exact_mod_cast h
  · rw [← component_sum_product_strict hn]
    constructor
    · intro h
      have hr : (n.totient : ℝ)^2 <
          ((∑ i : Fin n.totient, candidate n i : ℕ) : ℝ) := by exact_mod_cast h
      rw [he,pow_two] at hr
      exact lt_of_mul_lt_mul_left hr hdR.le
    · intro h
      have hr := mul_lt_mul_of_pos_left h hdR
      rw [← he,← pow_two] at hr
      exact_mod_cast hr



theorem candidate_pos (n i : ℕ) : 0 < candidate n i := by
  apply prod_pos
  intro p hp
  have h := (Nat.mem_primeFactors.mp hp).1.pos
  split <;> positivity

theorem candidate_dvd (n : ℕ) {i j : ℕ} (hij : i ≤ j) :
    candidate n i ∣ candidate n j := by
  unfold candidate
  apply prod_dvd_prod_of_dvd
  intro p hp
  apply mul_dvd_mul_left
  split <;> split
  · exact dvd_rfl
  · exact one_dvd _
  · omega
  · exact dvd_rfl

def Diagonalizes (n : ℕ) : Prop :=
  let f := cyclotomic n ℤ
  ∃ U V : Matrix (Fin f.natDegree) (Fin f.natDegree) ℤ,
    IsUnit U.det ∧ IsUnit V.det ∧
      U * derivativeMatrix f * V = Matrix.diagonal (fun i => (candidate n i.val : ℤ))

/-! ## Part 1: Unimodular diagonal equivalence and 2×2 coprime sorting -/

def DiagEquiv {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℤ) : Prop :=
  ∃ U V : Matrix (Fin d) (Fin d) ℤ, IsUnit U.det ∧ IsUnit V.det ∧ U * M * V = N

theorem DiagEquiv.refl {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) : DiagEquiv M M :=
  ⟨1, 1, by simp, by simp, by simp⟩

theorem DiagEquiv.trans {d : ℕ} {M N P : Matrix (Fin d) (Fin d) ℤ}
    (h1 : DiagEquiv M N) (h2 : DiagEquiv N P) : DiagEquiv M P := by
  rcases h1 with ⟨U1, V1, hU1, hV1, hM1⟩
  rcases h2 with ⟨U2, V2, hU2, hV2, hM2⟩
  refine ⟨U2 * U1, V1 * V2, ?_, ?_, ?_⟩
  · rw [Matrix.det_mul]; exact hU2.mul hU1
  · rw [Matrix.det_mul]; exact hV1.mul hV2
  · calc (U2 * U1) * M * (V1 * V2) = U2 * (U1 * M * V1) * V2 := by simp [Matrix.mul_assoc]
      _ = P := by rw [hM1, hM2]

theorem DiagEquiv.of_basis {M : Type*} [AddCommGroup M] [Module ℤ M] {d : ℕ}
    (b e₁ e₂ : Module.Basis (Fin d) ℤ M) (T : M →ₗ[ℤ] M) (s : Fin d → ℕ)
    (hT : ∀ i, T (e₂ i) = (s i : ℤ) • e₁ i) :
    DiagEquiv (LinearMap.toMatrix b b T) (Matrix.diagonal (fun i => (s i : ℤ))) := by
  let U : Matrix (Fin d) (Fin d) ℤ := e₁.toMatrix b
  let V : Matrix (Fin d) (Fin d) ℤ := b.toMatrix e₂
  have hUinv : U * b.toMatrix e₁ = 1 := e₁.toMatrix_mul_toMatrix_flip b
  have hVinv : V * e₂.toMatrix b = 1 := b.toMatrix_mul_toMatrix_flip e₂
  have hU : IsUnit U.det := isUnit_iff_exists_inv.mpr ⟨(b.toMatrix e₁).det, by rw [← Matrix.det_mul, hUinv, Matrix.det_one]⟩
  have hV : IsUnit V.det := isUnit_iff_exists_inv.mpr ⟨(e₂.toMatrix b).det, by rw [← Matrix.det_mul, hVinv, Matrix.det_one]⟩
  refine ⟨U, V, hU, hV, ?_⟩
  have hcomp : U * LinearMap.toMatrix b b T * V = LinearMap.toMatrix e₂ e₁ T := by
    have h1 : U = LinearMap.toMatrix b e₁ LinearMap.id := (LinearMap.toMatrix_id_eq_basis_toMatrix b e₁).symm
    have h2 : V = LinearMap.toMatrix e₂ b LinearMap.id := (LinearMap.toMatrix_id_eq_basis_toMatrix e₂ b).symm
    rw [h1, h2, ← LinearMap.toMatrix_comp b b e₁ LinearMap.id T,
      ← LinearMap.toMatrix_comp e₂ b e₁ (LinearMap.id.comp T) LinearMap.id]
    simp
  rw [hcomp]
  ext i j
  rw [LinearMap.toMatrix_apply, hT j, map_zsmul, e₁.repr_self]
  by_cases hij : i = j
  · subst hij; simp [Matrix.diagonal]
  · simp [Matrix.diagonal, hij]

private lemma diagEquiv_swap_two {d : ℕ} {A B : Fin d → ℕ} {u v : Fin d} (huv : u ≠ v)
    (hA : A u ∣ A v) (hB : B v ∣ B u) (hcop : Nat.Coprime (A v) (B u)) :
    DiagEquiv (Matrix.diagonal (fun i => (A i * B i : ℤ)))
      (Matrix.diagonal (fun i => (A i * B (Equiv.swap u v i) : ℤ))) := by
  obtain ⟨α, hα⟩ := hA
  obtain ⟨β, hβ⟩ := hB
  have hcop' : Nat.Coprime α β := by
    have h1 : α ∣ A v := ⟨A u, by linarith⟩
    have h2 : β ∣ B u := ⟨B v, by linarith⟩
    exact hcop.coprime_dvd_left h1 |>.coprime_dvd_right h2
  let s : ℤ := Nat.gcdA α β
  let r : ℤ := Nat.gcdB α β
  have hbez : r * (β : ℤ) + s * (α : ℤ) = 1 := by
    have h := Nat.gcd_eq_gcd_ab α β
    rw [hcop'.gcd_eq_one] at h
    push_cast at h
    linarith
  let U : Matrix (Fin d) (Fin d) ℤ := fun i j =>
    if i = u ∧ j = u then r
    else if i = u ∧ j = v then s
    else if i = v ∧ j = u then -(α : ℤ)
    else if i = v ∧ j = v then (β : ℤ)
    else if i = j then 1 else 0
  let Uinv : Matrix (Fin d) (Fin d) ℤ := fun i j =>
    if i = u ∧ j = u then (β : ℤ)
    else if i = u ∧ j = v then -s
    else if i = v ∧ j = u then (α : ℤ)
    else if i = v ∧ j = v then r
    else if i = j then 1 else 0
  let V : Matrix (Fin d) (Fin d) ℤ := fun i j =>
    if i = u ∧ j = u then 1
    else if i = u ∧ j = v then -(s * (α : ℤ))
    else if i = v ∧ j = u then 1
    else if i = v ∧ j = v then r * (β : ℤ)
    else if i = j then 1 else 0
  let Vinv : Matrix (Fin d) (Fin d) ℤ := fun i j =>
    if i = u ∧ j = u then r * (β : ℤ)
    else if i = u ∧ j = v then s * (α : ℤ)
    else if i = v ∧ j = u then -1
    else if i = v ∧ j = v then 1
    else if i = j then 1 else 0
  have hUU : U * Uinv = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hiu : i = u
    · rw [hiu]
      rw [Finset.sum_eq_add u v huv (fun k _ ⟨hku, hkv⟩ => by simp [U, hku, hkv, hku.symm]) (fun h => absurd (mem_univ u) h) (fun h => absurd (mem_univ v) h)]
      by_cases hju : j = u
      · rw [hju]; simp [U, Uinv, huv, huv.symm]; linarith
      · by_cases hjv : j = v
        · rw [hjv]; simp [U, Uinv, huv, huv.symm]; ring
        · simp [U, Uinv, huv, huv.symm, hju, hjv, Ne.symm hju, Ne.symm hjv]
    · by_cases hiv : i = v
      · rw [hiv]
        rw [Finset.sum_eq_add u v huv (fun k _ ⟨hku, hkv⟩ => by simp [U, hku, hkv, hkv.symm]) (fun h => absurd (mem_univ u) h) (fun h => absurd (mem_univ v) h)]
        by_cases hju : j = u
        · rw [hju]; simp [U, Uinv, huv, huv.symm]; ring
        · by_cases hjv : j = v
          · rw [hjv]; simp [U, Uinv, huv, huv.symm]; linarith
          · simp [U, Uinv, huv, huv.symm, hju, hjv, Ne.symm hju, Ne.symm hjv]
      · rw [Finset.sum_eq_single i]
        · by_cases hij : i = j
          · rw [hij]; simp [U, Uinv, hij ▸ hiu, hij ▸ hiv]
          · simp [U, Uinv, hiu, hiv, hij]
        · intro k _ hki; simp [U, hiu, hiv, hki.symm]
        · intro h; exact absurd (mem_univ i) h
  have hVV : V * Vinv = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hiu : i = u
    · rw [hiu]
      rw [Finset.sum_eq_add u v huv (fun k _ ⟨hku, hkv⟩ => by simp [V, hku, hkv, hku.symm]) (fun h => absurd (mem_univ u) h) (fun h => absurd (mem_univ v) h)]
      by_cases hju : j = u
      · rw [hju]; simp [V, Vinv, huv, huv.symm]; linarith
      · by_cases hjv : j = v
        · rw [hjv]; simp [V, Vinv, huv, huv.symm]
        · simp [V, Vinv, huv, huv.symm, hju, hjv, Ne.symm hju, Ne.symm hjv]
    · by_cases hiv : i = v
      · rw [hiv]
        rw [Finset.sum_eq_add u v huv (fun k _ ⟨hku, hkv⟩ => by simp [V, hku, hkv, hkv.symm]) (fun h => absurd (mem_univ u) h) (fun h => absurd (mem_univ v) h)]
        by_cases hju : j = u
        · rw [hju]; simp [V, Vinv, huv, huv.symm]
        · by_cases hjv : j = v
          · rw [hjv]; simp [V, Vinv, huv, huv.symm]; linarith
          · simp [V, Vinv, huv, huv.symm, hju, hjv, Ne.symm hju, Ne.symm hjv]
      · rw [Finset.sum_eq_single i]
        · by_cases hij : i = j
          · rw [hij]; simp [V, Vinv, hij ▸ hiu, hij ▸ hiv]
          · simp [V, Vinv, hiu, hiv, hij]
        · intro k _ hki; simp [V, hiu, hiv, hki.symm]
        · intro h; exact absurd (mem_univ i) h
  have hU : IsUnit U.det := isUnit_iff_exists_inv.mpr ⟨Uinv.det, by rw [← Matrix.det_mul, hUU, Matrix.det_one]⟩
  have hV : IsUnit V.det := isUnit_iff_exists_inv.mpr ⟨Vinv.det, by rw [← Matrix.det_mul, hVV, Matrix.det_one]⟩
  refine ⟨U, V, hU, hV, ?_⟩
  ext i j
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  have hdiag : ∀ k l, (Matrix.diagonal (fun a => (A a * B a : ℤ)) * V) k l = (A k * B k : ℤ) * V k l := by
    intro k l; rw [Matrix.diagonal_mul]
  simp_rw [hdiag]
  have hαZ : (A v : ℤ) = (A u : ℤ) * (α : ℤ) := by exact_mod_cast hα
  have hβZ : (B u : ℤ) = (B v : ℤ) * (β : ℤ) := by exact_mod_cast hβ
  by_cases hiu : i = u
  · rw [hiu]
    rw [Finset.sum_eq_add u v huv (fun k _ ⟨hku, hkv⟩ => by simp [U, hku, hkv, hku.symm]) (fun h => absurd (mem_univ u) h) (fun h => absurd (mem_univ v) h)]
    by_cases hju : j = u
    · rw [hju]
      simp [U, V, huv, huv.symm, Matrix.diagonal]
      rw [hαZ, hβZ]
      linear_combination (A u : ℤ) * (B v : ℤ) * hbez
    · by_cases hjv : j = v
      · rw [hjv]
        simp [U, V, huv, huv.symm, Matrix.diagonal]
        rw [hαZ, hβZ]; ring
      · simp [U, V, huv, huv.symm, hju, hjv, Ne.symm hju, Ne.symm hjv, Matrix.diagonal]
  · by_cases hiv : i = v
    · rw [hiv]
      rw [Finset.sum_eq_add u v huv (fun k _ ⟨hku, hkv⟩ => by simp [U, hku, hkv, hkv.symm]) (fun h => absurd (mem_univ u) h) (fun h => absurd (mem_univ v) h)]
      by_cases hju : j = u
      · rw [hju]
        simp [U, V, huv, huv.symm, Matrix.diagonal]
        rw [hαZ, hβZ]; ring
      · by_cases hjv : j = v
        · rw [hjv]
          simp [U, V, huv, huv.symm, Matrix.diagonal]
          rw [hαZ, hβZ]
          linear_combination (A u : ℤ) * (B v : ℤ) * (α : ℤ) * (β : ℤ) * hbez
        · simp [U, V, huv, huv.symm, hju, hjv, Ne.symm hju, Ne.symm hjv, Matrix.diagonal]
    · rw [Finset.sum_eq_single i]
      · by_cases hij : i = j
        · rw [hij]
          simp [U, V, hij ▸ hiu, hij ▸ hiv, Matrix.diagonal, Equiv.swap_apply_of_ne_of_ne (hij ▸ hiu) (hij ▸ hiv)]
        · simp [U, V, hiu, hiv, hij, Matrix.diagonal]
      · intro k _ hki; simp [U, hiu, hiv, hki.symm]
      · intro h; exact absurd (mem_univ i) h

theorem diagEquiv_coprime_sort_two {d h p : ℕ} (hh : 0 < h) (hp : 1 < p)
    {A B : Fin d → ℕ}
    (hA : ∀ i j, i ≤ j → A i ∣ A j)
    (hB : ∀ i, B i = h ∨ B i = h * p)
    (hcop : ∀ i j, Nat.Coprime (A i) (B j)) :
    let m := (Finset.univ.filter (fun k : Fin d => B k = h)).card
    DiagEquiv (Matrix.diagonal (fun i => (A i * B i : ℤ)))
      (Matrix.diagonal (fun i => (A i * (if i.val < m then h else h * p) : ℤ))) := by
  dsimp only
  have hne : h ≠ h * p := by nlinarith
  -- Strong induction on the weight ∑_{B k = h} k.val
  suffices ∀ w : ℕ, ∀ B : Fin d → ℕ,
      (∀ i, B i = h ∨ B i = h * p) →
      (∀ i j, Nat.Coprime (A i) (B j)) →
      (∑ k ∈ Finset.univ.filter (fun k : Fin d => B k = h), k.val) = w →
      DiagEquiv (Matrix.diagonal (fun i => (A i * B i : ℤ)))
        (Matrix.diagonal (fun i => (A i * (if i.val < (Finset.univ.filter (fun k : Fin d => B k = h)).card then h else h * p) : ℤ))) by
    exact this _ B hB hcop rfl
  intro w
  induction w using Nat.strong_induction_on with
  | h w ih =>
    intro B hB hcop hw
    by_cases hinv : ∃ u v : Fin d, u < v ∧ B u = h * p ∧ B v = h
    · obtain ⟨u, v, huv, hBu, hBv⟩ := hinv
      let B' : Fin d → ℕ := fun i => B (Equiv.swap u v i)
      have hB' : ∀ i, B' i = h ∨ B' i = h * p := fun i => hB _
      have hcop' : ∀ i j, Nat.Coprime (A i) (B' j) := fun i j => hcop i _
      have hcard : (Finset.univ.filter (fun k : Fin d => B' k = h)).card =
          (Finset.univ.filter (fun k : Fin d => B k = h)).card := by
        apply Finset.card_bij (fun k _ => Equiv.swap u v k)
        · intro k hk; simp only [mem_filter, mem_univ, true_and] at hk ⊢; exact hk
        · intro a _ b _ hab; exact (Equiv.swap u v).injective hab
        · intro k hk; refine ⟨Equiv.swap u v k, ?_, Equiv.swap_apply_self u v k⟩
          simp only [mem_filter, mem_univ, true_and, B', Equiv.swap_apply_self] at hk ⊢; exact hk
      have hweight : (∑ k ∈ Finset.univ.filter (fun k : Fin d => B' k = h), k.val) < w := by
        rw [← hw]
        let S := Finset.univ.filter (fun k : Fin d => B k = h)
        let S' := Finset.univ.filter (fun k : Fin d => B' k = h)
        have hvS : v ∈ S := by simp [S, hBv]
        have huS : u ∉ S := by simp [S, hBu, hne.symm]
        have hS' : S' = insert u (S.erase v) := by
          ext k
          simp only [S', S, B', mem_filter, mem_univ, true_and, mem_insert, mem_erase]
          by_cases hku : k = u
          · subst hku; simp [hBv]
          · by_cases hkv : k = v
            · subst hkv; simp [hku, hBu, hne.symm]
            · simp [hku, hkv, Equiv.swap_apply_of_ne_of_ne hku hkv]
        have hu_not : u ∉ S.erase v := by simp [huS]
        change ∑ k ∈ S', k.val < ∑ k ∈ S, k.val
        rw [hS', sum_insert hu_not]
        have hS_split : ∑ k ∈ S, k.val = v.val + ∑ k ∈ S.erase v, k.val :=
          (add_sum_erase S (fun k : Fin d => k.val) hvS).symm
        rw [hS_split]
        exact Nat.add_lt_add_right huv _
      have hstep := diagEquiv_swap_two huv.ne (hA u v huv.le) (by rw [hBu, hBv]; exact dvd_mul_right h p) (hcop v u)
      have hrest := ih _ hweight B' hB' hcop' rfl
      rw [hcard] at hrest
      exact hstep.trans hrest
    · push Not at hinv
      let S := Finset.univ.filter (fun k : Fin d => B k = h)
      have hS_eq : ∀ k : Fin d, B k = h ↔ k.val < S.card := by
        -- S is downward closed, hence S = {k | k.val < S.card}
        have hdown : ∀ a b : Fin d, a < b → b ∈ S → a ∈ S := by
          intro a b hab hb
          simp only [S, mem_filter, mem_univ, true_and] at hb ⊢
          rcases hB a with ha | ha
          · exact ha
          · exact absurd hb (hinv a b hab ha)
        have hS_sub : S = Finset.univ.filter (fun k : Fin d => k.val < S.card) := by
          apply Finset.eq_of_subset_of_card_le
          · intro b hb
            simp only [mem_filter, mem_univ, true_and]
            have hsub : Finset.univ.filter (fun a : Fin d => a.val ≤ b.val) ⊆ S := by
              intro a ha
              simp only [mem_filter, mem_univ, true_and] at ha
              rcases lt_or_eq_of_le ha with hlt | heq
              · exact hdown a b hlt hb
              · exact (Fin.ext heq) ▸ hb
            have hle := Finset.card_le_card hsub
            have hcard_le : (Finset.univ.filter (fun a : Fin d => a.val ≤ b.val)).card = b.val + 1 := by
              have : Finset.univ.filter (fun a : Fin d => a.val ≤ b.val) =
                  Finset.univ.filter (fun a : Fin d => a.val < b.val + 1) := by
                ext a; simp
              rw [this, Fin.card_filter_val_lt, min_eq_right b.isLt]
            omega
          · rw [Fin.card_filter_val_lt, min_eq_right (le_trans (Finset.card_le_univ S) (by simp))]
        intro k
        have hk : k ∈ S ↔ k ∈ Finset.univ.filter (fun k : Fin d => k.val < S.card) := by
          conv_lhs => rw [hS_sub]
        simpa [S] using hk
      have hBeq : (fun i => (A i * B i : ℤ)) = (fun i => (A i * (if i.val < S.card then h else h * p) : ℤ)) := by
        ext i
        by_cases hi : i.val < S.card
        · rw [if_pos hi, (hS_eq i).mpr hi]
        · rw [if_neg hi]
          have hni : B i ≠ h := mt (hS_eq i).mp hi
          rcases hB i with h1 | h2
          · exact absurd h1 hni
          · rw [h2]
      rw [hBeq]
      exact DiagEquiv.refl _

abbrev CycRing (n : ℕ) := AdjoinRoot (cyclotomic n ℤ)

noncomputable def cycBasis (n : ℕ) : Module.Basis (Fin n.totient) ℤ (CycRing n) :=
  (AdjoinRoot.powerBasisAux' (cyclotomic.monic n ℤ)).reindex
    (finCongr (natDegree_cyclotomic n ℤ))

lemma cycBasis_apply (n : ℕ) (i : Fin n.totient) :
    cycBasis n i = AdjoinRoot.root (cyclotomic n ℤ) ^ i.val := by
  simp only [cycBasis, Module.Basis.reindex_apply, finCongr_symm, finCongr_apply]
  exact (AdjoinRoot.powerBasis' (cyclotomic.monic n ℤ)).basis_eq_pow _

lemma root_pow_eq_one (n : ℕ) : AdjoinRoot.root (cyclotomic n ℤ) ^ n = 1 := by
  have hdvd : cyclotomic n ℤ ∣ X ^ n - 1 := cyclotomic.dvd_X_pow_sub_one n ℤ
  have h0 : AdjoinRoot.mk (cyclotomic n ℤ) (X ^ n - 1) = 0 :=
    (AdjoinRoot.mk_eq_zero).mpr hdvd
  have h1 : AdjoinRoot.root (cyclotomic n ℤ) ^ n - 1 = 0 := by
    simpa [map_sub, map_pow, map_one, AdjoinRoot.mk_X] using h0
  exact sub_eq_zero.mp h1

lemma prime_root_sum {p : ℕ} (hp : p.Prime) :
    ∑ j : Fin (p - 1), AdjoinRoot.root (cyclotomic p ℤ) ^ j.val =
      -(AdjoinRoot.root (cyclotomic p ℤ) ^ (p - 1)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp1 : 1 ≤ p := hp.one_le
  have hcyc : cyclotomic p ℤ = ∑ i ∈ range p, X ^ i := cyclotomic_prime ℤ p
  have h0 : AdjoinRoot.mk (cyclotomic p ℤ) (∑ i ∈ range p, X ^ i) = 0 := by
    rw [← hcyc, AdjoinRoot.mk_self]
  rw [map_sum] at h0
  have hsplit : range p = insert (p - 1) (range (p - 1)) := by
    have : p = (p - 1) + 1 := (Nat.sub_add_cancel hp1).symm
    conv_lhs => rw [this, range_add_one]
  rw [hsplit, sum_insert (notMem_range_self)] at h0
  simp only [map_pow, AdjoinRoot.mk_X] at h0
  rw [Fin.sum_univ_eq_sum_range]
  linear_combination h0

lemma prime_deriv_eq {p : ℕ} (hp : p.Prime) :
    AdjoinRoot.mk (cyclotomic p ℤ) (cyclotomic p ℤ).derivative =
      ∑ j : Fin (p - 1), ((j.val + 1 : ℕ) : ℤ) • AdjoinRoot.root (cyclotomic p ℤ) ^ j.val := by
  have : Fact p.Prime := ⟨hp⟩
  have hp1 : 1 ≤ p := hp.one_le
  have hcyc : cyclotomic p ℤ = ∑ i ∈ range p, X ^ i := cyclotomic_prime ℤ p
  have hd : (cyclotomic p ℤ).derivative =
      ∑ i ∈ range (p - 1), C (((i + 1 : ℕ) : ℤ)) * X ^ i := by
    rw [hcyc, derivative_sum]
    have hsplit : range p = insert 0 (image Nat.succ (range (p - 1))) := by
      ext k
      simp only [mem_range, mem_insert, mem_image]
      constructor
      · intro hk
        cases k with
        | zero => left; rfl
        | succ m => right; exact ⟨m, by omega, rfl⟩
      · rintro (rfl | ⟨m, hm, rfl⟩) <;> omega
    rw [hsplit, sum_insert (by simp)]
    simp only [pow_zero, derivative_one, zero_add]
    rw [sum_image (fun a _ b _ h => Nat.succ.inj h)]
    apply sum_congr rfl
    intro i _
    rw [derivative_X_pow]
    simp [Nat.succ_eq_add_one]
  rw [hd, map_sum, Fin.sum_univ_eq_sum_range (fun i => ((i + 1 : ℕ) : ℤ) • AdjoinRoot.root (cyclotomic p ℤ) ^ i)]
  apply sum_congr rfl
  intro i _
  rw [map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, Algebra.smul_def]
  simp

lemma prime_deriv_mul_sub_one {p : ℕ} (hp : p.Prime) :
    (AdjoinRoot.root (cyclotomic p ℤ) - 1) *
        AdjoinRoot.mk (cyclotomic p ℤ) (cyclotomic p ℤ).derivative =
      (p : ℤ) • AdjoinRoot.root (cyclotomic p ℤ) ^ (p - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hcyc : cyclotomic p ℤ = ∑ i ∈ range p, X ^ i := cyclotomic_prime ℤ p
  have hmul : (X - 1 : ℤ[X]) * cyclotomic p ℤ = X ^ p - 1 := by
    rw [hcyc, mul_comm]
    simpa [one_pow] using geom_sum_mul (X : ℤ[X]) p
  have hd := congrArg derivative hmul
  rw [derivative_mul, derivative_sub, derivative_X, derivative_one, sub_zero, one_mul,
    derivative_sub, derivative_X_pow, derivative_one, sub_zero] at hd
  have hmk := congrArg (AdjoinRoot.mk (cyclotomic p ℤ)) hd
  simp only [map_add, map_mul, map_sub, map_one, map_pow, AdjoinRoot.mk_self, zero_add,
    AdjoinRoot.mk_X, AdjoinRoot.mk_C] at hmk
  rw [hmk, Algebra.smul_def]
  simp

private lemma sum_fin_split_first2 {M : Type*} [AddCommMonoid M] {m : ℕ} (hm : 2 ≤ m)
    (g : Fin m → M) :
    ∑ i : Fin m, g i =
      g ⟨0, by omega⟩ + g ⟨1, by omega⟩ + ∑ k : Fin (m - 2), g ⟨k.val + 2, by omega⟩ := by
  have hrew : ∑ i : Fin m, g i = ∑ i : Fin m, (if h : i.val < m then g ⟨i.val, h⟩ else 0) :=
    sum_congr rfl (fun i _ => by simp [i.isLt])
  rw [hrew, Fin.sum_univ_eq_sum_range (fun n => if h : n < m then g ⟨n, h⟩ else 0)]
  have hsplit : range m = insert 0 (insert 1 (image (· + 2) (range (m - 2)))) := by
    ext k
    simp only [mem_range, mem_insert, mem_image]
    constructor
    · intro hk
      by_cases h0 : k = 0
      · left; exact h0
      · by_cases h1 : k = 1
        · right; left; exact h1
        · right; right; exact ⟨k - 2, by omega, by omega⟩
    · rintro (rfl | rfl | ⟨j, hj, rfl⟩) <;> omega
  rw [hsplit, sum_insert (by simp), sum_insert (by simp)]
  rw [dif_pos (by omega), dif_pos (by omega), sum_image (fun a _ b _ h => by omega)]
  have hrew2 : ∑ k : Fin (m - 2), g ⟨k.val + 2, by omega⟩ =
      ∑ k : Fin (m - 2), (if h : k.val < m - 2 then g ⟨k.val + 2, by omega⟩ else 0) :=
    sum_congr rfl (fun k _ => by simp [k.isLt])
  rw [hrew2, Fin.sum_univ_eq_sum_range (fun k => if h : k < m - 2 then g ⟨k + 2, by omega⟩ else 0)]
  rw [add_assoc]
  congr 1
  congr 1
  apply sum_congr rfl
  intro k hk
  have hkm : k < m - 2 := mem_range.mp hk
  rw [dif_pos (by omega), dif_pos hkm]

private lemma sum_fin_split_last2 {M : Type*} [AddCommMonoid M] {m : ℕ} (hm : 2 ≤ m)
    (g : Fin m → M) :
    ∑ i : Fin m, g i =
      (∑ k : Fin (m - 2), g ⟨k.val, by omega⟩) + g ⟨m - 2, by omega⟩ + g ⟨m - 1, by omega⟩ := by
  have hrew : ∑ i : Fin m, g i = ∑ i : Fin m, (if h : i.val < m then g ⟨i.val, h⟩ else 0) :=
    sum_congr rfl (fun i _ => by simp [i.isLt])
  rw [hrew, Fin.sum_univ_eq_sum_range (fun n => if h : n < m then g ⟨n, h⟩ else 0)]
  have hsplit : range m = insert (m - 1) (insert (m - 2) (range (m - 2))) := by
    ext k
    simp only [mem_range, mem_insert]
    omega
  rw [hsplit, sum_insert (by simp; omega), sum_insert (by simp)]
  rw [dif_pos (by omega), dif_pos (by omega)]
  have hrew2 : ∑ k : Fin (m - 2), g ⟨k.val, by omega⟩ =
      ∑ k : Fin (m - 2), (if h : k.val < m - 2 then g ⟨k.val, by omega⟩ else 0) :=
    sum_congr rfl (fun k _ => by simp [k.isLt])
  rw [hrew2, Fin.sum_univ_eq_sum_range (fun k => if h : k < m - 2 then g ⟨k, by omega⟩ else 0)]
  have hcong : ∑ x ∈ range (m - 2), (if h : x < m then g ⟨x, h⟩ else 0) =
      ∑ x ∈ range (m - 2), (if h : x < m - 2 then g ⟨x, by omega⟩ else 0) := by
    apply sum_congr rfl
    intro x hx
    have hx' : x < m - 2 := mem_range.mp hx
    rw [dif_pos (by omega), dif_pos hx']
  rw [hcong]
  ac_rfl

/-- Explicit `ℤ`-bases diagonalizing multiplication by `Φ_p'(ζ_p)` on `ℤ[X]/(Φ_p)` with
diagonal `[1, p, ..., p]`. -/
theorem hasBasisDiag_prime {p : ℕ} (hp : p.Prime) :
    ∃ e₁ e₂ : Module.Basis (Fin p.totient) ℤ (CycRing p),
      ∀ i : Fin p.totient,
        AdjoinRoot.mk (cyclotomic p ℤ) (cyclotomic p ℤ).derivative * e₂ i =
          ((if i.val = 0 then 1 else p : ℕ) : ℤ) • e₁ i := by
  have htot : p.totient = p - 1 := Nat.totient_prime hp
  let y : CycRing p := AdjoinRoot.root (cyclotomic p ℤ)
  let w : CycRing p := AdjoinRoot.mk (cyclotomic p ℤ) (cyclotomic p ℤ).derivative
  let bp : Module.Basis (Fin (p - 1)) ℤ (CycRing p) := (cycBasis p).reindex (finCongr htot)
  have hbp : ∀ j : Fin (p - 1), bp j = y ^ j.val := by
    intro j
    simp only [bp, Module.Basis.reindex_apply, finCongr_symm, finCongr_apply, cycBasis_apply]
    rfl
  by_cases hp2 : p = 2
  · subst hp2
    refine ⟨cycBasis 2, cycBasis 2, fun i => ?_⟩
    have hi : i.val = 0 := by
      have := i.isLt; simp [Nat.totient_prime Nat.prime_two] at this; omega
    rw [if_pos hi]
    have hw1 : AdjoinRoot.mk (cyclotomic 2 ℤ) (cyclotomic 2 ℤ).derivative = 1 := by
      rw [cyclotomic_two, derivative_add, derivative_X, derivative_one, add_zero, map_one]
    rw [hw1, one_mul, Nat.cast_one, one_smul]
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  -- Construct basis e₂ on Fin (p - 1): e₂ 0 = 1, e₂ (k+1) = y^(k+1) - y^k
  let v₂ : Fin (p - 1) → CycRing p := fun i =>
    if i.val = 0 then 1 else y ^ i.val - y ^ (i.val - 1)
  let φ₂ : (Fin (p - 1) → ℤ) →ₗ[ℤ] CycRing p :=
    (Pi.basisFun ℤ (Fin (p - 1))).constr ℤ v₂
  let ψ₂ : CycRing p →ₗ[ℤ] (Fin (p - 1) → ℤ) :=
    bp.constr ℤ (fun j => fun i => if i.val ≤ j.val then 1 else 0)
  have hφ₂_eval : ∀ c, φ₂ c = ∑ i : Fin (p - 1), c i • v₂ i := by
    intro c
    simp [φ₂]
  have hφ₂_single : ∀ i, φ₂ (Pi.single i 1) = v₂ i := by
    intro i
    have hpi : Pi.single i (1 : ℤ) = Pi.basisFun ℤ (Fin (p - 1)) i := (Pi.basisFun_apply ℤ (Fin (p - 1)) i).symm
    rw [hpi, Module.Basis.constr_basis]
  have hψ₂_bp : ∀ j, ψ₂ (bp j) = fun i => if i.val ≤ j.val then 1 else 0 := by
    intro j; simp [ψ₂]
  have hφψ₂ : φ₂.comp ψ₂ = LinearMap.id := by
    apply bp.ext
    intro j
    rw [LinearMap.comp_apply, LinearMap.id_apply, hψ₂_bp, hφ₂_eval, hbp]
    have htel : ∀ m (hm : m < p - 1),
        (∑ i : Fin (p - 1), (if i.val ≤ m then (1 : ℤ) else 0) • v₂ i) = y ^ m := by
      intro m
      induction m with
      | zero =>
        intro hm
        rw [Finset.sum_eq_single ⟨0, hm⟩]
        · simp [v₂]
        · intro i _ hi
          have : ¬ i.val ≤ 0 := by intro h; exact hi (Fin.ext (by dsimp; omega))
          simp [this]
        · intro h; exact absurd (mem_univ _) h
      | succ m ih =>
        intro hm
        have hm' : m < p - 1 := by omega
        have hstep : ∀ i : Fin (p - 1),
            (if i.val ≤ m + 1 then (1 : ℤ) else 0) • v₂ i =
            (if i.val ≤ m then (1 : ℤ) else 0) • v₂ i +
            (if i = ⟨m + 1, hm⟩ then v₂ i else 0) := by
          intro i
          by_cases h1 : i.val ≤ m
          · have h2 : i.val ≤ m + 1 := by omega
            have h3 : i ≠ ⟨m + 1, hm⟩ := by intro h; rw [h] at h1; simp at h1
            simp [h1, h2, h3]
          · by_cases h2 : i = ⟨m + 1, hm⟩
            · subst h2; simp [h1]
            · have h3 : ¬ i.val ≤ m + 1 := by
                intro h; apply h2; apply Fin.ext; simp; omega
              simp [h1, h2, h3]
        simp_rw [hstep, sum_add_distrib, ih hm', sum_ite_eq', mem_univ, if_pos]
        simp [v₂]
    exact htel j.val j.isLt
  have hψφ₂ : ψ₂.comp φ₂ = LinearMap.id := by
    apply (Pi.basisFun ℤ (Fin (p - 1))).ext
    intro k
    rw [LinearMap.comp_apply, LinearMap.id_apply, Pi.basisFun_apply, hφ₂_single]
    dsimp only [v₂]
    by_cases hk : k.val = 0
    · rw [if_pos hk]
      have h1 : (1 : CycRing p) = bp ⟨0, by omega⟩ := by rw [hbp]; simp
      rw [h1, hψ₂_bp]
      ext i
      by_cases hi : i = k
      · subst hi; simp [hk]
      · have hi0 : ¬ i.val ≤ 0 := by intro h; exact hi (Fin.ext (by omega))
        simp [hi0, Pi.single_eq_of_ne hi]
    · rw [if_neg hk]
      have h1 : y ^ k.val = bp k := (hbp k).symm
      have h2 : y ^ (k.val - 1) = bp ⟨k.val - 1, by have := k.isLt; omega⟩ := (hbp ⟨k.val - 1, by have := k.isLt; omega⟩).symm
      rw [h1, h2, map_sub, hψ₂_bp, hψ₂_bp]
      ext i
      simp only [Pi.sub_apply]
      by_cases hi : i = k
      · rw [hi, Pi.single_eq_same, if_pos (le_refl _), if_neg (by omega)]; ring
      · rw [Pi.single_eq_of_ne hi]
        by_cases hle : i.val ≤ k.val - 1
        · have hle2 : i.val ≤ k.val := by omega
          simp [hle, hle2]
        · have hle2 : ¬ i.val ≤ k.val := by
            intro h; exact hi (Fin.ext (by omega))
          simp [hle, hle2]
  let e₂' : Module.Basis (Fin (p - 1)) ℤ (CycRing p) :=
    (Pi.basisFun ℤ (Fin (p - 1))).map (LinearEquiv.ofLinearMap φ₂ ψ₂ hφψ₂ hψφ₂)
  have he₂' : ∀ i, e₂' i = v₂ i := by
    intro i
    simp only [e₂', Module.Basis.map_apply, Pi.basisFun_apply]
    exact hφ₂_single i
  -- Construct basis e₁ on Fin (p - 1): e₁ 0 = w, e₁ 1 = y^(p-1), e₁ (k+2) = y^k
  let v₁ : Fin (p - 1) → CycRing p := fun i =>
    if i.val = 0 then w else if i.val = 1 then y ^ (p - 1) else y ^ (i.val - 2)
  let φ₁ : (Fin (p - 1) → ℤ) →ₗ[ℤ] CycRing p :=
    (Pi.basisFun ℤ (Fin (p - 1))).constr ℤ v₁
  let inv₁ : Fin (p - 1) → (Fin (p - 1) → ℤ) := fun j =>
    if hj : j.val < p - 3 then
      Pi.single ⟨j.val + 2, by omega⟩ 1
    else if j.val = p - 3 then
      fun i => if i.val = 0 then -1
               else if i.val = 1 then -((p - 1 : ℕ) : ℤ)
               else -((p - i.val : ℕ) : ℤ)
    else
      fun i => if i.val = 0 then 1
               else if i.val = 1 then ((p - 2 : ℕ) : ℤ)
               else ((p - 1 - i.val : ℕ) : ℤ)
  let ψ₁ : CycRing p →ₗ[ℤ] (Fin (p - 1) → ℤ) := bp.constr ℤ inv₁
  have hφ₁_eval : ∀ c, φ₁ c = ∑ i : Fin (p - 1), c i • v₁ i := by
    intro c; simp [φ₁]
  have hφ₁_single : ∀ i, φ₁ (Pi.single i 1) = v₁ i := by
    intro i
    have hpi : Pi.single i (1 : ℤ) = Pi.basisFun ℤ (Fin (p - 1)) i := (Pi.basisFun_apply ℤ (Fin (p - 1)) i).symm
    rw [hpi, Module.Basis.constr_basis]
  have hψ₁_bp : ∀ j, ψ₁ (bp j) = inv₁ j := by
    intro j; simp [ψ₁]
  have hw_sum : w = (∑ k : Fin (p - 1 - 2), ((k.val + 1 : ℕ) : ℤ) • y ^ k.val) +
      ((p - 2 : ℕ) : ℤ) • y ^ (p - 3) + ((p - 1 : ℕ) : ℤ) • y ^ (p - 2) := by
    have h := prime_deriv_eq hp
    rw [sum_fin_split_last2 (by omega : 2 ≤ p - 1)] at h
    have h1 : p - 1 - 2 = p - 3 := by omega
    have h2 : p - 1 - 1 = p - 2 := by omega
    have h3 : p - 3 + 1 = p - 2 := by omega
    have h4 : p - 2 + 1 = p - 1 := by omega
    dsimp only [w]
    rw [h]
    simp only [h1, h2, h3, h4]
    rfl
  have hy_sum : y ^ (p - 1) = -((∑ k : Fin (p - 1 - 2), y ^ k.val) + y ^ (p - 3) + y ^ (p - 2)) := by
    have h := prime_root_sum hp
    rw [sum_fin_split_last2 (by omega : 2 ≤ p - 1)] at h
    have h1 : p - 1 - 2 = p - 3 := by omega
    have h2 : p - 1 - 1 = p - 2 := by omega
    simp only [h1, h2] at h
    change y ^ (p - 1) = _
    have h' : (∑ k : Fin (p - 1 - 2), y ^ k.val) + y ^ (p - 3) + y ^ (p - 2) = -(y ^ (p - 1)) := h
    rw [h', neg_neg]
  have hφψ₁ : φ₁.comp ψ₁ = LinearMap.id := by
    apply bp.ext
    intro j
    rw [LinearMap.comp_apply, LinearMap.id_apply, hψ₁_bp, hφ₁_eval, hbp]
    dsimp only [inv₁]
    split_ifs with hj1 hj2
    · rw [Finset.sum_eq_single ⟨j.val + 2, by omega⟩]
      · simp [v₁]
      · intro i _ hi; simp [Pi.single_eq_of_ne hi]
      · intro h; exact absurd (mem_univ _) h
    · -- j.val = p - 3
      rw [hj2, sum_fin_split_first2 (by omega : 2 ≤ p - 1)]
      simp only [↓reduceIte, one_ne_zero, v₁, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
        show ∀ k : Fin (p - 1 - 2), k.val + 2 ≠ 1 by intro k; omega,
        Nat.add_sub_cancel]
      rw [hw_sum, hy_sum]
      simp only [smul_add, neg_smul, one_smul, Finset.smul_sum, neg_add]
      have hsum_cancel :
          -(∑ k : Fin (p - 1 - 2), ((k.val + 1 : ℕ) : ℤ) • y ^ k.val) +
          (∑ k : Fin (p - 1 - 2), ((p - 1 : ℕ) : ℤ) • y ^ k.val) +
          ∑ k : Fin (p - 1 - 2), -(((p - (k.val + 2) : ℕ) : ℤ) • y ^ k.val) = 0 := by
        rw [← sum_neg_distrib, ← sum_add_distrib, ← sum_add_distrib]
        apply sum_eq_zero
        intro k _
        rw [← neg_smul, ← neg_smul, ← add_smul, ← add_smul]
        have hcoeff : -((k.val + 1 : ℕ) : ℤ) + ((p - 1 : ℕ) : ℤ) + -((p - (k.val + 2) : ℕ) : ℤ) = 0 := by
          have hk := k.isLt; omega
        rw [hcoeff, zero_smul]
      have hcoef3 : -((p - 2 : ℕ) : ℤ) + ((p - 1 : ℕ) : ℤ) = 1 := by omega
      have hcoef2 : -((p - 1 : ℕ) : ℤ) + ((p - 1 : ℕ) : ℤ) = 0 := by omega
      have hLHS :
          (-(∑ k : Fin (p - 1 - 2), ((k.val + 1 : ℕ) : ℤ) • y ^ k.val) +
            -(((p - 2 : ℕ) : ℤ) • y ^ (p - 3)) + -(((p - 1 : ℕ) : ℤ) • y ^ (p - 2)) +
          ((∑ k : Fin (p - 1 - 2), ((p - 1 : ℕ) : ℤ) • y ^ k.val) +
            ((p - 1 : ℕ) : ℤ) • y ^ (p - 3) + ((p - 1 : ℕ) : ℤ) • y ^ (p - 2))) +
          ∑ k : Fin (p - 1 - 2), -(((p - (k.val + 2) : ℕ) : ℤ) • y ^ k.val) =
          ((-(∑ k : Fin (p - 1 - 2), ((k.val + 1 : ℕ) : ℤ) • y ^ k.val) +
            (∑ k : Fin (p - 1 - 2), ((p - 1 : ℕ) : ℤ) • y ^ k.val) +
            ∑ k : Fin (p - 1 - 2), -(((p - (k.val + 2) : ℕ) : ℤ) • y ^ k.val)) +
          (-((p - 2 : ℕ) : ℤ) + ((p - 1 : ℕ) : ℤ)) • y ^ (p - 3) +
          (-((p - 1 : ℕ) : ℤ) + ((p - 1 : ℕ) : ℤ)) • y ^ (p - 2)) := by
        simp only [add_smul, neg_smul]; abel
      rw [← sum_neg_distrib] at hLHS
      simp only [smul_neg, neg_neg, Finset.smul_sum, sum_neg_distrib] at hLHS hsum_cancel ⊢
      rw [hLHS, hsum_cancel, hcoef3, hcoef2, zero_add, one_smul, zero_smul, add_zero]
    · -- j.val = p - 2
      have hj3 : j.val = p - 2 := by have := j.isLt; omega
      rw [hj3, sum_fin_split_first2 (by omega : 2 ≤ p - 1)]
      simp only [↓reduceIte, one_ne_zero, v₁, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
        show ∀ k : Fin (p - 1 - 2), k.val + 2 ≠ 1 by intro k; omega,
        Nat.add_sub_cancel]
      rw [hw_sum, hy_sum]
      simp only [smul_add, smul_neg, one_smul, Finset.smul_sum, neg_add]
      have hsum_cancel :
          (∑ k : Fin (p - 1 - 2), ((k.val + 1 : ℕ) : ℤ) • y ^ k.val) +
          -(∑ k : Fin (p - 1 - 2), ((p - 2 : ℕ) : ℤ) • y ^ k.val) +
          ∑ k : Fin (p - 1 - 2), ((p - 1 - (k.val + 2) : ℕ) : ℤ) • y ^ k.val = 0 := by
        rw [← sum_neg_distrib, ← sum_add_distrib, ← sum_add_distrib]
        apply sum_eq_zero
        intro k _
        rw [← neg_smul, ← add_smul, ← add_smul]
        have hcoeff : ((k.val + 1 : ℕ) : ℤ) + -((p - 2 : ℕ) : ℤ) + ((p - 1 - (k.val + 2) : ℕ) : ℤ) = 0 := by
          have hk := k.isLt; omega
        rw [hcoeff, zero_smul]
      have hcoef3 : ((p - 2 : ℕ) : ℤ) + -((p - 2 : ℕ) : ℤ) = 0 := by omega
      have hcoef2 : ((p - 1 : ℕ) : ℤ) + -((p - 2 : ℕ) : ℤ) = 1 := by omega
      have hLHS :
          (((∑ k : Fin (p - 1 - 2), ((k.val + 1 : ℕ) : ℤ) • y ^ k.val) +
            ((p - 2 : ℕ) : ℤ) • y ^ (p - 3) + ((p - 1 : ℕ) : ℤ) • y ^ (p - 2)) +
          (-(∑ k : Fin (p - 1 - 2), ((p - 2 : ℕ) : ℤ) • y ^ k.val) +
            -(((p - 2 : ℕ) : ℤ) • y ^ (p - 3)) + -(((p - 2 : ℕ) : ℤ) • y ^ (p - 2)))) +
          ∑ k : Fin (p - 1 - 2), ((p - 1 - (k.val + 2) : ℕ) : ℤ) • y ^ k.val =
          (((∑ k : Fin (p - 1 - 2), ((k.val + 1 : ℕ) : ℤ) • y ^ k.val) +
            -(∑ k : Fin (p - 1 - 2), ((p - 2 : ℕ) : ℤ) • y ^ k.val) +
            ∑ k : Fin (p - 1 - 2), ((p - 1 - (k.val + 2) : ℕ) : ℤ) • y ^ k.val) +
          (((p - 2 : ℕ) : ℤ) + -((p - 2 : ℕ) : ℤ)) • y ^ (p - 3) +
          (((p - 1 : ℕ) : ℤ) + -((p - 2 : ℕ) : ℤ)) • y ^ (p - 2)) := by
        simp only [add_smul, neg_smul]; abel
      rw [hLHS, hsum_cancel, hcoef3, hcoef2, zero_add, zero_smul, zero_add, one_smul]
  have hψφ₁ : ψ₁.comp φ₁ = LinearMap.id := by
    apply (Pi.basisFun ℤ (Fin (p - 1))).ext
    intro i
    rw [LinearMap.comp_apply, LinearMap.id_apply, Pi.basisFun_apply, hφ₁_single]
    dsimp only [v₁]
    by_cases hi0 : i.val = 0
    · rw [if_pos hi0, hw_sum]
      have hbp_eq : ∀ m (hm : m < p - 1), y ^ m = bp ⟨m, hm⟩ := fun m hm => (hbp ⟨m, hm⟩).symm
      simp_rw [map_add, map_zsmul, map_sum, map_zsmul]
      have h1 : ∀ k : Fin (p - 1 - 2), ψ₁ (y ^ k.val) = inv₁ ⟨k.val, by have := k.isLt; omega⟩ := fun k => by
        rw [hbp_eq k.val (by have := k.isLt; omega), hψ₁_bp]
      have h2 : ψ₁ (y ^ (p - 3)) = inv₁ ⟨p - 3, by omega⟩ := by rw [hbp_eq (p - 3) (by omega), hψ₁_bp]
      have h3 : ψ₁ (y ^ (p - 2)) = inv₁ ⟨p - 2, by omega⟩ := by rw [hbp_eq (p - 2) (by omega), hψ₁_bp]
      simp_rw [h1, h2, h3]
      ext k
      simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      by_cases hk0 : k.val = 0
      · have hki : k = i := Fin.ext (by omega)
        subst hki
        have hsum0 : ∑ x : Fin (p - 1 - 2), ((x.val + 1 : ℕ) : ℤ) * inv₁ ⟨x.val, by have := x.isLt; omega⟩ k = 0 := by
          apply sum_eq_zero; intro x _
          have hxlt : x.val < p - 3 := by have := x.isLt; omega
          have hne : k ≠ ⟨x.val + 2, by omega⟩ := by intro h; have := congrArg Fin.val h; simp [hk0] at this
          simp [inv₁, hxlt, Pi.single_eq_of_ne hne]
        rw [hsum0, zero_add]
        simp only [inv₁, show ¬ p - 3 < p - 3 by omega, ↓reduceDIte, ↓reduceIte,
          show ¬ p - 2 < p - 3 by omega, show p - 2 ≠ p - 3 by omega, hk0, Pi.single_eq_same]
        omega
      · have hki : k ≠ i := fun h => hk0 (by rw [h]; exact hi0)
        rw [Pi.single_eq_of_ne hki]
        by_cases hk1 : k.val = 1
        · have hsum0 : ∑ x : Fin (p - 1 - 2), ((x.val + 1 : ℕ) : ℤ) * inv₁ ⟨x.val, by have := x.isLt; omega⟩ k = 0 := by
            apply sum_eq_zero; intro x _
            have hxlt : x.val < p - 3 := by have := x.isLt; omega
            have hne : k ≠ ⟨x.val + 2, by omega⟩ := by intro h; have := congrArg Fin.val h; simp [hk1] at this
            simp [inv₁, hxlt, Pi.single_eq_of_ne hne]
          rw [hsum0, zero_add]
          simp only [inv₁, show ¬ p - 3 < p - 3 by omega, ↓reduceDIte, ↓reduceIte, one_ne_zero,
            show ¬ p - 2 < p - 3 by omega, show p - 2 ≠ p - 3 by omega, hk1]
          ring
        · have hklt : k.val - 2 < p - 1 - 2 := by have := k.isLt; omega
          have hsumk : ∑ x : Fin (p - 1 - 2), ((x.val + 1 : ℕ) : ℤ) * inv₁ ⟨x.val, by have := x.isLt; omega⟩ k = ((k.val - 1 : ℕ) : ℤ) := by
            rw [Finset.sum_eq_single ⟨k.val - 2, hklt⟩]
            · simp only [inv₁, show k.val - 2 < p - 3 by have := k.isLt; omega, ↓reduceDIte]
              have heq : (⟨k.val - 2 + 2, by have := k.isLt; omega⟩ : Fin (p - 1)) = k := Fin.ext (by dsimp; omega)
              rw [heq, Pi.single_eq_same, mul_one]
              congr 1; omega
            · intro x _ hx
              have hxlt : x.val < p - 3 := by have := x.isLt; omega
              simp only [inv₁, hxlt, ↓reduceDIte]
              have hne : k ≠ ⟨x.val + 2, by omega⟩ := by
                intro h; apply hx; apply Fin.ext; have := congrArg Fin.val h; dsimp at this ⊢; omega
              rw [Pi.single_eq_of_ne hne, mul_zero]
            · intro h; exact absurd (mem_univ _) h
          rw [hsumk]
          simp only [inv₁, show ¬ p - 3 < p - 3 by omega, ↓reduceDIte, ↓reduceIte,
            show ¬ p - 2 < p - 3 by omega, show p - 2 ≠ p - 3 by omega, hk0, hk1]
          have hkl := k.isLt
          have h1' : ((k.val - 1 : ℕ) : ℤ) = (k.val : ℤ) - 1 := by omega
          have h2' : ((p - 2 : ℕ) : ℤ) = (p : ℤ) - 2 := by omega
          have h3' : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
          have h4' : ((p - k.val : ℕ) : ℤ) = (p : ℤ) - (k.val : ℤ) := by omega
          have h5' : ((p - 1 - k.val : ℕ) : ℤ) = (p : ℤ) - 1 - (k.val : ℤ) := by omega
          rw [h1', h2', h3', h4', h5']; ring
    · by_cases hi1 : i.val = 1
      · rw [if_neg hi0, if_pos hi1, hy_sum]
        have hbp_eq : ∀ m (hm : m < p - 1), y ^ m = bp ⟨m, hm⟩ := fun m hm => (hbp ⟨m, hm⟩).symm
        simp_rw [map_neg, map_add, map_sum]
        have h1 : ∀ k : Fin (p - 1 - 2), ψ₁ (y ^ k.val) = inv₁ ⟨k.val, by have := k.isLt; omega⟩ := fun k => by
          rw [hbp_eq k.val (by have := k.isLt; omega), hψ₁_bp]
        have h2 : ψ₁ (y ^ (p - 3)) = inv₁ ⟨p - 3, by omega⟩ := by rw [hbp_eq (p - 3) (by omega), hψ₁_bp]
        have h3 : ψ₁ (y ^ (p - 2)) = inv₁ ⟨p - 2, by omega⟩ := by rw [hbp_eq (p - 2) (by omega), hψ₁_bp]
        simp_rw [h1, h2, h3]
        ext k
        simp only [Pi.neg_apply, Pi.add_apply, Finset.sum_apply]
        by_cases hk0 : k.val = 0
        · have hki : k ≠ i := fun h => by rw [h] at hk0; omega
          rw [Pi.single_eq_of_ne hki]
          have hsum0 : ∑ x : Fin (p - 1 - 2), inv₁ ⟨x.val, by have := x.isLt; omega⟩ k = 0 := by
            apply sum_eq_zero; intro x _
            have hxlt : x.val < p - 3 := by have := x.isLt; omega
            have hne : k ≠ ⟨x.val + 2, by omega⟩ := by intro h; have := congrArg Fin.val h; simp [hk0] at this
            simp [inv₁, hxlt, Pi.single_eq_of_ne hne]
          rw [hsum0, zero_add]
          simp only [inv₁, show ¬ p - 3 < p - 3 by omega, ↓reduceDIte, ↓reduceIte,
            show ¬ p - 2 < p - 3 by omega, show p - 2 ≠ p - 3 by omega, hk0]
          ring
        · by_cases hk1 : k.val = 1
          · have hki : k = i := Fin.ext (by omega)
            subst hki
            have hsum0 : ∑ x : Fin (p - 1 - 2), inv₁ ⟨x.val, by have := x.isLt; omega⟩ k = 0 := by
              apply sum_eq_zero; intro x _
              have hxlt : x.val < p - 3 := by have := x.isLt; omega
              have hne : k ≠ ⟨x.val + 2, by omega⟩ := by intro h; have := congrArg Fin.val h; simp [hk1] at this
              simp [inv₁, hxlt, Pi.single_eq_of_ne hne]
            rw [hsum0, zero_add]
            simp only [inv₁, show ¬ p - 3 < p - 3 by omega, ↓reduceDIte, ↓reduceIte, one_ne_zero,
              show ¬ p - 2 < p - 3 by omega, show p - 2 ≠ p - 3 by omega, hk1, Pi.single_eq_same]
            omega
          · have hki : k ≠ i := fun h => hk1 (by rw [h]; exact hi1)
            rw [Pi.single_eq_of_ne hki]
            have hklt : k.val - 2 < p - 1 - 2 := by have := k.isLt; omega
            have hsumk : ∑ x : Fin (p - 1 - 2), inv₁ ⟨x.val, by have := x.isLt; omega⟩ k = 1 := by
              rw [Finset.sum_eq_single ⟨k.val - 2, hklt⟩]
              · simp only [inv₁, show k.val - 2 < p - 3 by have := k.isLt; omega, ↓reduceDIte]
                have heq : (⟨k.val - 2 + 2, by have := k.isLt; omega⟩ : Fin (p - 1)) = k := Fin.ext (by dsimp; omega)
                rw [heq, Pi.single_eq_same]
              · intro x _ hx
                have hxlt : x.val < p - 3 := by have := x.isLt; omega
                simp only [inv₁, hxlt, ↓reduceDIte]
                have hne : k ≠ ⟨x.val + 2, by omega⟩ := by
                  intro h; apply hx; apply Fin.ext; have := congrArg Fin.val h; dsimp at this ⊢; omega
                rw [Pi.single_eq_of_ne hne]
              · intro h; exact absurd (mem_univ _) h
            rw [hsumk]
            simp only [inv₁, show ¬ p - 3 < p - 3 by omega, ↓reduceDIte, ↓reduceIte,
              show ¬ p - 2 < p - 3 by omega, show p - 2 ≠ p - 3 by omega, hk0, hk1]
            have hkl := k.isLt; omega
      · rw [if_neg hi0, if_neg hi1]
        have hilt : i.val - 2 < p - 1 := by have := i.isLt; omega
        have hbp_i : y ^ (i.val - 2) = bp ⟨i.val - 2, hilt⟩ := (hbp ⟨i.val - 2, hilt⟩).symm
        rw [hbp_i, hψ₁_bp]
        simp only [inv₁, show i.val - 2 < p - 3 by have := i.isLt; omega, ↓reduceDIte]
        have heq : (⟨i.val - 2 + 2, by have := i.isLt; omega⟩ : Fin (p - 1)) = i := Fin.ext (by dsimp; omega)
        rw [heq]
  let e₁' : Module.Basis (Fin (p - 1)) ℤ (CycRing p) :=
    (Pi.basisFun ℤ (Fin (p - 1))).map (LinearEquiv.ofLinearMap φ₁ ψ₁ hφψ₁ hψφ₁)
  have he₁' : ∀ i, e₁' i = v₁ i := by
    intro i
    simp only [e₁', Module.Basis.map_apply, Pi.basisFun_apply]
    exact hφ₁_single i
  -- Reindex back to Fin p.totient
  refine ⟨e₁'.reindex (finCongr htot.symm), e₂'.reindex (finCongr htot.symm), fun i => ?_⟩
  simp only [Module.Basis.reindex_apply, finCongr_symm, finCongr_apply, he₁', he₂']
  let j : Fin (p - 1) := ⟨i.val, htot ▸ i.isLt⟩
  change w * v₂ j = ((if i.val = 0 then 1 else p : ℕ) : ℤ) • v₁ j
  dsimp only [v₁, v₂]
  have hjv : j.val = i.val := rfl
  rw [hjv]
  by_cases hi0 : i.val = 0
  · simp [hi0]
  · rw [if_neg hi0, if_neg hi0, if_neg hi0]
    have hwy : w * (y - 1) = (p : ℤ) • y ^ (p - 1) := by
      rw [mul_comm]; exact prime_deriv_mul_sub_one hp
    have hpow : y ^ i.val - y ^ (i.val - 1) = (y - 1) * y ^ (i.val - 1) := by
      have : y ^ i.val = y * y ^ (i.val - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      rw [this]; ring
    rw [hpow, ← mul_assoc, hwy, smul_mul_assoc]
    by_cases hi1 : i.val = 1
    · rw [if_pos hi1, hi1]; simp
    · rw [if_neg hi1]
      congr 1
      have hexp : (p - 1) + (i.val - 1) = p + (i.val - 2) := by omega
      rw [← pow_add, hexp, pow_add, root_pow_eq_one p, one_mul]

/-- Expand lemma for prime powers: `expand ℤ (p ^ a) (cyclotomic (m * p) ℤ) = cyclotomic (m * p ^ (a + 1)) ℤ`. -/
lemma cyclotomic_expand_pow {p : ℕ} (hp : p.Prime) (a m : ℕ) :
    expand ℤ (p ^ a) (cyclotomic (m * p) ℤ) = cyclotomic (m * p ^ (a + 1)) ℤ := by
  induction a with
  | zero => simp [expand_one]
  | succ a ih =>
    rw [pow_succ, mul_comm (p ^ a) p, expand_mul, ih]
    have hdvd : p ∣ m * p ^ (a + 1) :=
      dvd_mul_of_dvd_right (dvd_pow_self p (by omega : a + 1 ≠ 0)) m
    rw [cyclotomic_expand_eq_cyclotomic hp hdvd]
    simp only [pow_succ, mul_assoc]

private lemma aeval_root_eq_mk (f g : ℤ[X]) :
    aeval (AdjoinRoot.root f) g = AdjoinRoot.mk f g := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp [AdjoinRoot.mk_X]

/-- Explicit `ℤ`-bases diagonalizing multiplication by `Φ_{p^e}'(ζ_{p^e})` on `ℤ[X]/(Φ_{p^e})`. -/
theorem hasBasisDiag_prime_pow {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    let h := p ^ (e - 1)
    ∃ e₁ e₂ : Module.Basis (Fin (p ^ e).totient) ℤ (CycRing (p ^ e)),
      ∀ i : Fin (p ^ e).totient,
        AdjoinRoot.mk (cyclotomic (p ^ e) ℤ) (cyclotomic (p ^ e) ℤ).derivative * e₂ i =
          ((h * (if i.val < h then 1 else p) : ℕ) : ℤ) • e₁ i := by
  dsimp only
  let h := p ^ (e - 1)
  have hh : 0 < h := pow_pos hp.pos _
  have hpe : p ^ e = h * p := by
    dsimp [h]; rw [← pow_succ, Nat.sub_add_cancel he]
  have htot : (p ^ e).totient = p.totient * h := by
    rw [Nat.totient_prime_pow hp (by omega : 0 < e), Nat.totient_prime hp, mul_comm]
  have hdiv_lt : ∀ i : Fin (p ^ e).totient, i.val / h < p.totient := fun i => by
    have hi : i.val < p.totient * h := htot ▸ i.isLt
    exact Nat.div_lt_of_lt_mul (mul_comm p.totient h ▸ hi)
  have hexp : expand ℤ h (cyclotomic p ℤ) = cyclotomic (p ^ e) ℤ := by
    have := cyclotomic_expand_pow hp (e - 1) 1
    simpa [h, Nat.sub_add_cancel he] using this
  let z : CycRing (p ^ e) := AdjoinRoot.root (cyclotomic (p ^ e) ℤ)
  have haeval_exp : ∀ g : ℤ[X], aeval (z ^ h) g = AdjoinRoot.mk (cyclotomic (p ^ e) ℤ) (expand ℤ h g) := by
    intro g
    rw [← aeval_root_eq_mk, expand_eq_comp_X_pow, aeval_comp, aeval_X_pow]
  have hz_eval : eval₂ (Algebra.ofId ℤ (CycRing (p ^ e))) (z ^ h) (cyclotomic p ℤ) = 0 := by
    change aeval (z ^ h) (cyclotomic p ℤ) = 0
    rw [haeval_exp, hexp]
    exact AdjoinRoot.mk_self
  let ι : CycRing p →ₐ[ℤ] CycRing (p ^ e) :=
    AdjoinRoot.liftAlgHom (cyclotomic p ℤ) (Algebra.ofId ℤ _) (z ^ h) hz_eval
  have hι_root : ι (AdjoinRoot.root (cyclotomic p ℤ)) = z ^ h := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hι_mk : ∀ g : ℤ[X], ι (AdjoinRoot.mk (cyclotomic p ℤ) g) = AdjoinRoot.mk (cyclotomic (p ^ e) ℤ) (expand ℤ h g) := by
    intro g
    rw [← haeval_exp]
    exact AdjoinRoot.liftAlgHom_mk (cyclotomic p ℤ) (Algebra.ofId ℤ (CycRing (p ^ e))) (z ^ h) hz_eval g
  have hderiv : AdjoinRoot.mk (cyclotomic (p ^ e) ℤ) (cyclotomic (p ^ e) ℤ).derivative =
      (h : ℤ) • (z ^ (h - 1) * ι (AdjoinRoot.mk (cyclotomic p ℤ) (cyclotomic p ℤ).derivative)) := by
    rw [hι_mk]
    have hd : (cyclotomic (p ^ e) ℤ).derivative =
        C (h : ℤ) * (X ^ (h - 1) * expand ℤ h (cyclotomic p ℤ).derivative) := by
      rw [← hexp, derivative_expand]
      simp only [C_eq_natCast]
      ring
    rw [hd, map_mul, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, Algebra.smul_def]
    rfl
  obtain ⟨e₁p, e₂p, hdiag_p⟩ := hasBasisDiag_prime hp
  have liftBasis : ∀ (ep : Module.Basis (Fin p.totient) ℤ (CycRing p)),
      ∃ E : Module.Basis (Fin (p ^ e).totient) ℤ (CycRing (p ^ e)),
        ∀ i : Fin (p ^ e).totient,
          E i = z ^ (i.val % h) * ι (ep ⟨i.val / h, hdiv_lt i⟩) := by
    intro ep
    let P : Matrix (Fin p.totient) (Fin p.totient) ℤ := (cycBasis p).toMatrix ep
    let Q : Matrix (Fin p.totient) (Fin p.totient) ℤ := ep.toMatrix (cycBasis p)
    have hQP : Q * P = 1 := ep.toMatrix_mul_toMatrix_flip (cycBasis p)
    have hep_eq : ∀ j, ep j = ∑ k : Fin p.totient, P k j • cycBasis p k := fun j => by
      rw [← Module.Basis.sum_repr (cycBasis p) (ep j)]
      apply sum_congr rfl; intro k _; rfl
    have hbp_eq : ∀ k, cycBasis p k = ∑ j : Fin p.totient, Q j k • ep j := fun k => by
      rw [← Module.Basis.sum_repr ep (cycBasis p k)]
      apply sum_congr rfl; intro j _; rfl
    let vec : Fin (p ^ e).totient → CycRing (p ^ e) := fun i =>
      z ^ (i.val % h) * ι (ep ⟨i.val / h, hdiv_lt i⟩)
    let φ : (Fin (p ^ e).totient → ℤ) →ₗ[ℤ] CycRing (p ^ e) :=
      (Pi.basisFun ℤ (Fin (p ^ e).totient)).constr ℤ vec
    let ψ : CycRing (p ^ e) →ₗ[ℤ] (Fin (p ^ e).totient → ℤ) :=
      (cycBasis (p ^ e)).constr ℤ (fun m => fun i =>
        if i.val % h = m.val % h then Q ⟨i.val / h, hdiv_lt i⟩ ⟨m.val / h, hdiv_lt m⟩ else 0)
    have hφ_eval : ∀ c, φ c = ∑ i : Fin (p ^ e).totient, c i • vec i := fun c => by simp [φ]
    have hφ_single : ∀ i, φ (Pi.single i 1) = vec i := fun i => by
      have hpi : Pi.single i (1 : ℤ) = Pi.basisFun ℤ (Fin (p ^ e).totient) i :=
        (Pi.basisFun_apply ℤ (Fin (p ^ e).totient) i).symm
      rw [hpi, Module.Basis.constr_basis]
    have hψ_b : ∀ m, ψ (cycBasis (p ^ e) m) = fun i =>
        if i.val % h = m.val % h then Q ⟨i.val / h, hdiv_lt i⟩ ⟨m.val / h, hdiv_lt m⟩ else 0 :=
      fun m => by simp [ψ]
    have hφψ : φ.comp ψ = LinearMap.id := by
      apply (cycBasis (p ^ e)).ext
      intro m
      rw [LinearMap.comp_apply, LinearMap.id_apply, hψ_b, hφ_eval]
      let qm : Fin p.totient := ⟨m.val / h, hdiv_lt m⟩
      let rm := m.val % h
      have hrm : rm < h := Nat.mod_lt _ hh
      have hsum_eq : ∑ i : Fin (p ^ e).totient,
          (if i.val % h = rm then Q ⟨i.val / h, hdiv_lt i⟩ qm else 0) • vec i =
          ∑ j : Fin p.totient, Q j qm • (z ^ rm * ι (ep j)) := by
        simp_rw [ite_smul, zero_smul]
        rw [← Finset.sum_filter (p := fun i : Fin (p ^ e).totient => i.val % h = rm)]
        symm
        refine Finset.sum_bij (fun j _ => ⟨j.val * h + rm, by
          rw [htot]; nlinarith [j.isLt, hrm]⟩) ?_ ?_ ?_ ?_
        · intro j _
          simp only [mem_filter, mem_univ, true_and]
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrm]
        · intro a _ b _ hab
          have := congrArg Fin.val hab; simp at this
          exact Fin.ext (this.resolve_right hh.ne')
        · intro i hi
          simp only [mem_filter, mem_univ, true_and] at hi
          refine ⟨⟨i.val / h, hdiv_lt i⟩, mem_univ _, ?_⟩
          apply Fin.ext; simp only [← hi]; rw [mul_comm]; exact Nat.div_add_mod i.val h
        · intro j _
          have hdiv : (j.val * h + rm) / h = j.val := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hh, Nat.div_eq_of_lt hrm, zero_add]
          have hmod : (j.val * h + rm) % h = rm := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrm]
          have hfin : (⟨(j.val * h + rm) / h, hdiv_lt ⟨j.val * h + rm, by rw [htot]; nlinarith [j.isLt, hrm]⟩⟩ : Fin p.totient) = j :=
            Fin.ext hdiv
          dsimp only [vec]
          rw [hmod, hfin]
      rw [hsum_eq]
      have hfactor : ∑ j : Fin p.totient, Q j qm • (z ^ rm * ι (ep j)) =
          z ^ rm * ι (∑ j : Fin p.totient, Q j qm • ep j) := by
        rw [map_sum, mul_sum]
        apply sum_congr rfl; intro j _
        rw [map_zsmul, mul_smul_comm]
      rw [hfactor, ← hbp_eq qm, cycBasis_apply, map_pow, hι_root, ← pow_mul, mul_comm, ← pow_add, cycBasis_apply]
      congr 1
      dsimp only [qm, rm]
      exact Nat.div_add_mod m.val h
    have hψφ : ψ.comp φ = LinearMap.id := by
      apply (Pi.basisFun ℤ (Fin (p ^ e).totient)).ext
      intro j
      rw [LinearMap.comp_apply, LinearMap.id_apply, Pi.basisFun_apply, hφ_single]
      let qj : Fin p.totient := ⟨j.val / h, hdiv_lt j⟩
      let rj := j.val % h
      have hrj : rj < h := Nat.mod_lt _ hh
      dsimp only [vec]
      change ψ (z ^ rj * ι (ep qj)) = Pi.single j 1
      rw [hep_eq qj, map_sum, mul_sum, map_sum]
      ext i
      simp only [Finset.sum_apply]
      have hterm : ∀ k : Fin p.totient,
          ψ (z ^ rj * ι (P k qj • cycBasis p k)) i =
            P k qj * (if i.val % h = rj then Q ⟨i.val / h, hdiv_lt i⟩ k else 0) := by
        intro k
        rw [map_zsmul, mul_smul_comm, map_zsmul, Pi.smul_apply, smul_eq_mul]
        congr 1
        have hmk : z ^ rj * ι (cycBasis p k) = cycBasis (p ^ e) ⟨k.val * h + rj, by rw [htot]; nlinarith [k.isLt, hrj]⟩ := by
          rw [cycBasis_apply, cycBasis_apply, map_pow, hι_root, ← pow_mul, ← pow_add, add_comm, mul_comm]
        rw [hmk, hψ_b]
        have hmod : (k.val * h + rj) % h = rj := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrj]
        have hdiv : (k.val * h + rj) / h = k.val := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hh, Nat.div_eq_of_lt hrj, zero_add]
        have hfin : (⟨(k.val * h + rj) / h, hdiv_lt ⟨k.val * h + rj, by rw [htot]; nlinarith [k.isLt, hrj]⟩⟩ : Fin p.totient) = k :=
          Fin.ext hdiv
        rw [hmod, hfin]
      simp_rw [hterm]
      by_cases him : i.val % h = rj
      · simp only [him, ↓reduceIte]
        have hQP_ij := congrFun (congrFun hQP ⟨i.val / h, hdiv_lt i⟩) qj
        rw [Matrix.mul_apply, Matrix.one_apply] at hQP_ij
        have hsum_comm : ∑ k : Fin p.totient, P k qj * Q ⟨i.val / h, hdiv_lt i⟩ k =
            ∑ k : Fin p.totient, Q ⟨i.val / h, hdiv_lt i⟩ k * P k qj := by
          apply sum_congr rfl; intro k _; ring
        rw [hsum_comm, hQP_ij]
        by_cases hij : i = j
        · subst hij; simp [qj]
        · rw [Pi.single_eq_of_ne hij, if_neg]
          intro hq
          apply hij; apply Fin.ext
          have hq' := congrArg Fin.val hq; dsimp [qj] at hq'
          have h1 := Nat.div_add_mod i.val h
          have h2 := Nat.div_add_mod j.val h
          dsimp [rj] at him
          rw [hq', him] at h1
          linarith
      · simp only [him, ↓reduceIte, mul_zero, sum_const_zero]
        have hij : i ≠ j := fun h => him (by rw [h])
        rw [Pi.single_eq_of_ne hij]
    refine ⟨(Pi.basisFun ℤ (Fin (p ^ e).totient)).map (LinearEquiv.ofLinearMap φ ψ hφψ hψφ), fun i => ?_⟩
    simp only [Module.Basis.map_apply, Pi.basisFun_apply]
    exact hφ_single i
  obtain ⟨E₁', hE₁'⟩ := liftBasis e₁p
  obtain ⟨E₂, hE₂⟩ := liftBasis e₂p
  have hz_unit : IsUnit (z ^ (h - 1)) := by
    refine isUnit_iff_exists_inv.mpr ⟨z ^ (p ^ e - (h - 1)), ?_⟩
    have hle : h - 1 ≤ p ^ e := by
      have : h ≤ p ^ e := by rw [hpe]; exact Nat.le_mul_of_pos_right h hp.pos
      omega
    rw [← pow_add, Nat.add_sub_of_le hle, root_pow_eq_one]
  let u := hz_unit.unit
  let mulU : CycRing (p ^ e) ≃ₗ[ℤ] CycRing (p ^ e) :=
    LinearEquiv.ofLinearMap (LinearMap.mulLeft ℤ (u : CycRing (p ^ e)))
      (LinearMap.mulLeft ℤ ((u⁻¹ : (CycRing (p ^ e))ˣ) : CycRing (p ^ e)))
      (by ext x; simp [← mul_assoc])
      (by ext x; simp [← mul_assoc])
  let E₁ : Module.Basis (Fin (p ^ e).totient) ℤ (CycRing (p ^ e)) := E₁'.map mulU
  refine ⟨E₁, E₂, fun i => ?_⟩
  rw [hE₂ i, hderiv]
  change (h : ℤ) • (z ^ (h - 1) * ι (AdjoinRoot.mk (cyclotomic p ℤ) (cyclotomic p ℤ).derivative)) *
      (z ^ (i.val % h) * ι (e₂p ⟨i.val / h, hdiv_lt i⟩)) = _
  have hreorder :
      (h : ℤ) • (z ^ (h - 1) * ι (AdjoinRoot.mk (cyclotomic p ℤ) (cyclotomic p ℤ).derivative)) *
        (z ^ (i.val % h) * ι (e₂p ⟨i.val / h, hdiv_lt i⟩)) =
      (h : ℤ) • (z ^ (h - 1) * (z ^ (i.val % h) *
        ι (AdjoinRoot.mk (cyclotomic p ℤ) (cyclotomic p ℤ).derivative * e₂p ⟨i.val / h, hdiv_lt i⟩))) := by
    rw [map_mul, smul_mul_assoc]; congr 1; ring
  rw [hreorder, hdiag_p, map_zsmul, mul_smul_comm, mul_smul_comm, smul_smul]
  have hE1_i : E₁ i = z ^ (h - 1) * (z ^ (i.val % h) * ι (e₁p ⟨i.val / h, hdiv_lt i⟩)) := by
    simp [E₁, mulU, hE₁' i, u]
  rw [← hE1_i]
  congr 1
  have hdiv_zero : i.val / h = 0 ↔ i.val < h := Nat.div_eq_zero_iff.trans (by simp [hh.ne'])
  simp only [hdiv_zero, Nat.cast_mul, h]

/-- If `a` and `b` are positive, then `Φ_{a*b}(X) ∣ Φ_a(X^b)` in `ℤ[X]`. -/
theorem cyclotomic_dvd_expand_of_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    cyclotomic (a * b) ℤ ∣ expand ℤ b (cyclotomic a ℤ) := by
  have hab : 0 < a * b := Nat.mul_pos ha hb
  have hprim := Complex.isPrimitiveRoot_exp (a * b) hab.ne'
  rw [cyclotomic_eq_minpoly hprim hab]
  refine minpoly.isIntegrallyClosed_dvd (hprim.isIntegral hab) ?_
  rw [← eval_map_algebraMap, map_expand]
  have halg : algebraMap ℤ ℂ = Int.castRingHom ℂ := RingHom.ext_int _ _
  rw [halg, map_cyclotomic_int, expand_eval, ← IsRoot.def]
  have : NeZero (a : ℂ) := ⟨by exact_mod_cast ha.ne'⟩
  rw [isRoot_cyclotomic_iff (R := ℂ)]
  convert IsPrimitiveRoot.pow_of_dvd hprim hb.ne' (dvd_mul_left b a) using 1
  rw [Nat.mul_div_cancel _ hb]

/-- Algebra homomorphism `CycRing a →ₐ[ℤ] CycRing (a * b)` sending `ζ_a ↦ ζ_{ab}^b`. -/
noncomputable def cycMulLeftHom {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    CycRing a →ₐ[ℤ] CycRing (a * b) :=
  AdjoinRoot.liftAlgHom (cyclotomic a ℤ) (Algebra.ofId ℤ _)
    (AdjoinRoot.root (cyclotomic (a * b) ℤ) ^ b) (by
      change aeval (AdjoinRoot.root (cyclotomic (a * b) ℤ) ^ b) (cyclotomic a ℤ) = 0
      rw [← aeval_X_pow (R := ℤ) (n := b), ← aeval_comp,
        ← expand_eq_comp_X_pow, aeval_root_eq_mk]
      exact (AdjoinRoot.mk_eq_zero).mpr (cyclotomic_dvd_expand_of_pos ha hb))

/-- Algebra homomorphism `CycRing b →ₐ[ℤ] CycRing (a * b)` sending `ζ_b ↦ ζ_{ab}^a`. -/
noncomputable def cycMulRightHom {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    CycRing b →ₐ[ℤ] CycRing (a * b) :=
  AdjoinRoot.liftAlgHom (cyclotomic b ℤ) (Algebra.ofId ℤ _)
    (AdjoinRoot.root (cyclotomic (a * b) ℤ) ^ a) (by
      change aeval (AdjoinRoot.root (cyclotomic (a * b) ℤ) ^ a) (cyclotomic b ℤ) = 0
      rw [← aeval_X_pow (R := ℤ) (n := a), ← aeval_comp,
        ← expand_eq_comp_X_pow, aeval_root_eq_mk]
      rw [mul_comm]
      exact (AdjoinRoot.mk_eq_zero).mpr (cyclotomic_dvd_expand_of_pos hb ha))

lemma cycMulLeftHom_root {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    cycMulLeftHom ha hb (AdjoinRoot.root (cyclotomic a ℤ)) =
      AdjoinRoot.root (cyclotomic (a * b) ℤ) ^ b :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

lemma cycMulRightHom_root {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    cycMulRightHom ha hb (AdjoinRoot.root (cyclotomic b ℤ)) =
      AdjoinRoot.root (cyclotomic (a * b) ℤ) ^ a :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

lemma cycMulLeftHom_mk {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (g : ℤ[X]) :
    cycMulLeftHom ha hb (AdjoinRoot.mk (cyclotomic a ℤ) g) =
      AdjoinRoot.mk (cyclotomic (a * b) ℤ) (expand ℤ b g) := by
  have h1 : cycMulLeftHom ha hb (AdjoinRoot.mk (cyclotomic a ℤ) g) =
      aeval (AdjoinRoot.root (cyclotomic (a * b) ℤ) ^ b) g := by
    unfold cycMulLeftHom
    rw [AdjoinRoot.liftAlgHom_mk]
    rfl
  rw [h1, ← aeval_root_eq_mk, expand_eq_comp_X_pow, aeval_comp, aeval_X_pow]

lemma cycMulRightHom_mk {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (g : ℤ[X]) :
    cycMulRightHom ha hb (AdjoinRoot.mk (cyclotomic b ℤ) g) =
      AdjoinRoot.mk (cyclotomic (a * b) ℤ) (expand ℤ a g) := by
  have h1 : cycMulRightHom ha hb (AdjoinRoot.mk (cyclotomic b ℤ) g) =
      aeval (AdjoinRoot.root (cyclotomic (a * b) ℤ) ^ a) g := by
    unfold cycMulRightHom
    rw [AdjoinRoot.liftAlgHom_mk]
    rfl
  rw [h1, ← aeval_root_eq_mk, expand_eq_comp_X_pow, aeval_comp, aeval_X_pow]

/-- Tensor product isomorphism `CycRing a ⊗[ℤ] CycRing b ≃ₐ[ℤ] CycRing (a * b)` for coprime `a, b`. -/
noncomputable def cycTensorEquiv {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) :
    CycRing a ⊗[ℤ] CycRing b ≃ₐ[ℤ] CycRing (a * b) := by
  let ψ : CycRing a ⊗[ℤ] CycRing b →ₐ[ℤ] CycRing (a * b) :=
    Algebra.TensorProduct.lift (cycMulLeftHom ha hb) (cycMulRightHom ha hb) (fun _ _ => Commute.all _ _)
  have hsurj : Function.Surjective ψ := by
    let z : CycRing (a * b) := AdjoinRoot.root (cyclotomic (a * b) ℤ)
    let M : ℕ := a * b
    have hM : 0 < M := Nat.mul_pos ha hb
    have hbez : (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b = 1 := by
      have h := Nat.gcd_eq_gcd_ab a b
      rw [hcop.gcd_eq_one] at h; push_cast at h; linarith
    let v : ℕ := (Nat.gcdA a b % (M : ℤ)).toNat
    let u : ℕ := (Nat.gcdB a b % (M : ℤ)).toNat
    have hv_nonneg : 0 ≤ Nat.gcdA a b % (M : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hM.ne')
    have hu_nonneg : 0 ≤ Nat.gcdB a b % (M : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hM.ne')
    have hvZ : (v : ℤ) = Nat.gcdA a b % (M : ℤ) := Int.toNat_of_nonneg hv_nonneg
    have huZ : (u : ℤ) = Nat.gcdB a b % (M : ℤ) := Int.toNat_of_nonneg hu_nonneg
    have hmod : (M : ℤ) ∣ ((a : ℤ) * (v : ℤ) + (b : ℤ) * (u : ℤ) - 1) := by
      rw [hvZ, huZ]
      have h1 : (M : ℤ) ∣ (Nat.gcdA a b % (M : ℤ) - Nat.gcdA a b) := by
        refine ⟨-(Nat.gcdA a b / (M : ℤ)), ?_⟩
        have := Int.mul_ediv_add_emod (Nat.gcdA a b) (M : ℤ); linarith
      have h2 : (M : ℤ) ∣ (Nat.gcdB a b % (M : ℤ) - Nat.gcdB a b) := by
        refine ⟨-(Nat.gcdB a b / (M : ℤ)), ?_⟩
        have := Int.mul_ediv_add_emod (Nat.gcdB a b) (M : ℤ); linarith
      have heq : (a : ℤ) * (Nat.gcdA a b % (M : ℤ)) + (b : ℤ) * (Nat.gcdB a b % (M : ℤ)) - 1 =
          (a : ℤ) * (Nat.gcdA a b % (M : ℤ) - Nat.gcdA a b) +
          (b : ℤ) * (Nat.gcdB a b % (M : ℤ) - Nat.gcdB a b) := by linarith
      rw [heq]
      exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
    have hz_hit : ∃ t : CycRing a ⊗[ℤ] CycRing b, ψ t = z := by
      by_cases hM1 : M = 1
      · refine ⟨1 ⊗ₜ[ℤ] 1, ?_⟩
        dsimp only [ψ]
        rw [Algebra.TensorProduct.lift_tmul, map_one, map_one, mul_one]
        have h1 : z ^ 1 = 1 := by
          have := root_pow_eq_one (a * b)
          simpa [M, hM1] using this
        simpa using h1.symm
      · have hM2 : (2 : ℤ) ≤ (M : ℤ) := by exact_mod_cast (show 2 ≤ M by omega)
        obtain ⟨kZ, hkZ⟩ := hmod
        have hk_nonneg : 0 ≤ kZ := by
          by_contra hlt
          push Not at hlt
          have h1 : (M : ℤ) * kZ ≤ -(M : ℤ) := by nlinarith
          have h2 : (0 : ℤ) ≤ (a : ℤ) * (v : ℤ) + (b : ℤ) * (u : ℤ) := by positivity
          linarith
        have hnat : a * v + b * u = 1 + M * kZ.toNat := by
          have hk_eq : (kZ.toNat : ℤ) = kZ := Int.toNat_of_nonneg hk_nonneg
          have hZ : ((a * v + b * u : ℕ) : ℤ) = ((1 + M * kZ.toNat : ℕ) : ℤ) := by
            push_cast; rw [hk_eq]; linarith
          exact_mod_cast hZ
        refine ⟨(AdjoinRoot.root (cyclotomic a ℤ) ^ u) ⊗ₜ[ℤ] (AdjoinRoot.root (cyclotomic b ℤ) ^ v), ?_⟩
        dsimp only [ψ]
        rw [Algebra.TensorProduct.lift_tmul, map_pow, map_pow, cycMulLeftHom_root, cycMulRightHom_root,
          ← pow_mul, ← pow_mul, ← pow_add]
        have hexp : b * u + a * v = 1 + M * kZ.toNat := by omega
        rw [hexp, pow_add, pow_one, pow_mul, root_pow_eq_one (a * b), one_pow, mul_one]
    obtain ⟨t, ht⟩ := hz_hit
    intro y
    obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective y
    rw [← aeval_root_eq_mk]
    refine ⟨aeval t P, ?_⟩
    rw [← Polynomial.aeval_algHom_apply, ht]
  have hbij : Function.Bijective ψ := by
    refine ⟨?_, hsurj⟩
    let bT : Module.Basis (Fin a.totient × Fin b.totient) ℤ (CycRing a ⊗[ℤ] CycRing b) :=
      (cycBasis a).tensorProduct (cycBasis b)
    let eIdx : Fin a.totient × Fin b.totient ≃ Fin (a * b).totient :=
      finProdFinEquiv.trans (finCongr (Nat.totient_mul hcop).symm)
    let bT' : Module.Basis (Fin (a * b).totient) ℤ (CycRing a ⊗[ℤ] CycRing b) := bT.reindex eIdx
    let iso : CycRing (a * b) ≃ₗ[ℤ] CycRing a ⊗[ℤ] CycRing b := (cycBasis (a * b)).equiv bT' (Equiv.refl _)
    let endo : (CycRing a ⊗[ℤ] CycRing b) →ₗ[ℤ] (CycRing a ⊗[ℤ] CycRing b) := iso.toLinearMap.comp ψ.toLinearMap
    have hendo_surj : Function.Surjective endo := iso.surjective.comp hsurj
    have : Module.Finite ℤ (CycRing a ⊗[ℤ] CycRing b) := Module.Finite.of_basis bT'
    have hendo_inj : Function.Injective endo :=
      OrzechProperty.injective_of_surjective_endomorphism endo hendo_surj
    intro x y hxy
    apply hendo_inj
    change iso (ψ x) = iso (ψ y)
    rw [hxy]
  exact AlgEquiv.ofBijective ψ hbij

private lemma sum_modByMonic {R ι : Type*} [CommRing R] (s : Finset ι) (f : ι → R[X])
    (q : R[X]) :
    (∑ i ∈ s, f i) %ₘ q = ∑ i ∈ s, (f i %ₘ q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_modByMonic]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, add_modByMonic, ih]

private lemma C_mul_modByMonic_aux {R : Type*} [CommRing R] (c : R) (p q : R[X]) :
    (C c * p) %ₘ q = C c * (p %ₘ q) := by
  rw [← smul_eq_C_mul, ← smul_eq_C_mul]
  exact Polynomial.smul_modByMonic c p

private lemma cycBasis_repr_mk (n : ℕ) (P : ℤ[X]) (i : Fin n.totient) :
    (cycBasis n).repr (AdjoinRoot.mk (cyclotomic n ℤ) P) i = (P %ₘ cyclotomic n ℤ).coeff i.val := by
  have hmon : (cyclotomic n ℤ).Monic := cyclotomic.monic n ℤ
  have hmk : AdjoinRoot.mk (cyclotomic n ℤ) P = AdjoinRoot.mk (cyclotomic n ℤ) (P %ₘ cyclotomic n ℤ) := by
    symm
    exact AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub P (cyclotomic n ℤ))
  have hlt : (P %ₘ cyclotomic n ℤ).degree < (cyclotomic n ℤ).degree := degree_modByMonic_lt P hmon
  have hdeg : (P %ₘ cyclotomic n ℤ).natDegree < n.totient ∨ P %ₘ cyclotomic n ℤ = 0 := by
    by_cases h0 : P %ₘ cyclotomic n ℤ = 0
    · right; exact h0
    · left
      rw [degree_eq_natDegree h0, degree_eq_natDegree hmon.ne_zero, natDegree_cyclotomic] at hlt
      exact_mod_cast hlt
  have hexpand : P %ₘ cyclotomic n ℤ = ∑ j : Fin n.totient, C ((P %ₘ cyclotomic n ℤ).coeff j.val) * X ^ j.val := by
    ext k
    rw [finsetSum_coeff]
    by_cases hk : k < n.totient
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro j _ hj; simp [coeff_X_pow, show k ≠ j.val from fun h => hj (Fin.ext h.symm)]
      · intro h; exact absurd (mem_univ _) h
    · have hc0 : (P %ₘ cyclotomic n ℤ).coeff k = 0 := by
        rcases hdeg with hlt' | h0
        · exact coeff_eq_zero_of_natDegree_lt (by omega)
        · rw [h0, coeff_zero]
      rw [hc0]; symm
      apply sum_eq_zero; intro j _
      simp [coeff_X_pow, show k ≠ j.val by have := j.isLt; omega]
  conv_lhs => rw [hmk, hexpand, map_sum]
  have hterm : ∀ j : Fin n.totient,
      AdjoinRoot.mk (cyclotomic n ℤ) (C ((P %ₘ cyclotomic n ℤ).coeff j.val) * X ^ j.val) =
      ((P %ₘ cyclotomic n ℤ).coeff j.val) • cycBasis n j := by
    intro j
    rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, cycBasis_apply, Algebra.smul_def]
    rfl
  simp_rw [hterm, map_sum, map_zsmul, Module.Basis.repr_self]
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Finsupp.single_eq_of_ne (Ne.symm hji)]
  · intro h; exact absurd (mem_univ i) h

/-- For `a > 1`, `p` prime, `¬ p ∣ a`, `d ∣ a`, `d < a`, `AdjoinRoot.mk (Φ_{a*p}) (Φ_d)` is a unit. -/
theorem isUnit_cyclotomic_mk_of_dvd_lt {a p d : ℕ} (ha : 1 < a) (hp : p.Prime)
    (hpa : ¬ p ∣ a) (hda : d ∣ a) (hdlt : d < a) :
    IsUnit (AdjoinRoot.mk (cyclotomic (a * p) ℤ) (cyclotomic d ℤ)) := by
  classical
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hda (by omega)
  let x : CycRing (a * p) := AdjoinRoot.mk (cyclotomic (a * p) ℤ) (cyclotomic d ℤ)
  let b := cycBasis (a * p)
  let M : Matrix (Fin (a * p).totient) (Fin (a * p).totient) ℤ :=
    LinearMap.toMatrix b b (LinearMap.mulLeft ℤ x)
  have hdet_not_dvd : ∀ q : ℕ, q.Prime → ¬ (q : ℤ) ∣ M.det := by
    intro q hq hqdvd
    let : Fact q.Prime := ⟨hq⟩
    let K := AlgebraicClosure (ZMod q)
    let φ : ℤ →+* K := Int.castRingHom K
    have hMdetK : (M.map φ).det = 0 := by
      change (φ.mapMatrix M).det = 0
      rw [← RingHom.map_det]
      obtain ⟨c, hc⟩ := hqdvd
      rw [hc, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]
    have hnot_inj : ¬ Function.Injective (Matrix.mulVecLin (M.map φ)) := by
      intro hinj
      have hunit : IsUnit (M.map φ).det := by
        have hsurj := LinearMap.surjective_of_injective hinj
        let e := LinearEquiv.ofBijective (Matrix.mulVecLin (M.map φ)) ⟨hinj, hsurj⟩
        have h1 : Matrix.mulVecLin (M.map φ) ∘ₗ e.symm.toLinearMap = LinearMap.id :=
          LinearMap.ext fun v => e.apply_symm_apply v
        let N := LinearMap.toMatrix' e.symm.toLinearMap
        have hMN : M.map φ * N = 1 := by
          have htoM : LinearMap.toMatrix' (Matrix.mulVecLin (M.map φ)) = M.map φ := by
            ext i j; simp [LinearMap.toMatrix'_apply, Matrix.mulVec_single]
          have := congrArg LinearMap.toMatrix' h1
          simpa [N, LinearMap.toMatrix'_comp, htoM] using this
        exact isUnit_iff_exists_inv.mpr ⟨N.det, by rw [← Matrix.det_mul, hMN, Matrix.det_one]⟩
      rw [hMdetK] at hunit
      exact not_isUnit_zero hunit
    obtain ⟨v, hv0, hvker⟩ : ∃ v : Fin (a * p).totient → K, v ≠ 0 ∧ (M.map φ).mulVec v = 0 := by
      by_contra h
      push Not at h
      apply hnot_inj
      intro u w huw
      have hdiff : (M.map φ).mulVec (u - w) = 0 := by
        change Matrix.mulVecLin (M.map φ) (u - w) = 0
        rw [map_sub, sub_eq_zero]; exact huw
      by_contra hne
      exact h (u - w) (sub_ne_zero.mpr hne) hdiff
    let g : K[X] := ∑ j : Fin (a * p).totient, C (v j) * X ^ j.val
    have hg_ne : g ≠ 0 := by
      intro h0
      apply hv0
      ext j
      have hc := congrArg (fun P : K[X] => P.coeff j.val) h0
      rw [coeff_zero] at hc
      simp only [g, finsetSum_coeff, coeff_C_mul, coeff_X_pow] at hc
      rw [Finset.sum_eq_single j] at hc
      · simpa using hc
      · intro k _ hkj; simp [Fin.val_ne_of_ne hkj.symm]
      · intro h; exact absurd (mem_univ j) h
    have hg_deg : g.degree < (cyclotomic (a * p) K).degree := by
      have hmonK : (cyclotomic (a * p) K).Monic := cyclotomic.monic (a * p) K
      rw [degree_eq_natDegree hmonK.ne_zero, natDegree_cyclotomic]
      refine (degree_lt_iff_coeff_zero g _).mpr fun k hk => ?_
      simp only [g, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
      apply sum_eq_zero
      intro j _
      have hne : k ≠ j.val := by have := j.isLt; omega
      simp [hne]
    have hdivK : cyclotomic (a * p) K ∣ cyclotomic d K * g := by
      have hmonZ : (cyclotomic (a * p) ℤ).Monic := cyclotomic.monic (a * p) ℤ
      have hmonK : (cyclotomic (a * p) K).Monic := cyclotomic.monic (a * p) K
      rw [← modByMonic_eq_zero_iff_dvd hmonK]
      have hM_entry : ∀ i j : Fin (a * p).totient,
          M i j = ((cyclotomic d ℤ * X ^ j.val) %ₘ (cyclotomic (a * p) ℤ)).coeff i.val := by
        intro i j
        dsimp only [M]
        rw [LinearMap.toMatrix_apply, LinearMap.mulLeft_apply, cycBasis_apply]
        have h1 : x * AdjoinRoot.root (cyclotomic (a * p) ℤ) ^ j.val =
            AdjoinRoot.mk (cyclotomic (a * p) ℤ) (cyclotomic d ℤ * X ^ j.val) := by
          simp [x, map_mul, map_pow, AdjoinRoot.mk_X]
        rw [h1]
        exact cycBasis_repr_mk (a * p) (cyclotomic d ℤ * X ^ j.val) i
      have hrem : (cyclotomic d K * g) %ₘ (cyclotomic (a * p) K) =
          ∑ j : Fin (a * p).totient, C (v j) * (((cyclotomic d ℤ * X ^ j.val) %ₘ (cyclotomic (a * p) ℤ)).map φ) := by
        simp only [g, mul_sum]
        rw [sum_modByMonic]
        apply sum_congr rfl
        intro j _
        rw [← mul_assoc, mul_comm (cyclotomic d K) (C (v j)), mul_assoc, C_mul_modByMonic_aux]
        congr 1
        rw [map_modByMonic φ hmonZ, Polynomial.map_mul, map_cyclotomic_int, Polynomial.map_pow, Polynomial.map_X, map_cyclotomic_int]
      rw [hrem]
      ext k
      rw [coeff_zero, finsetSum_coeff]
      by_cases hk : k < (a * p).totient
      · let i : Fin (a * p).totient := ⟨k, hk⟩
        have hrow := congrFun hvker i
        rw [Matrix.mulVec, dotProduct] at hrow
        simp only [Matrix.map_apply] at hrow
        calc
          ∑ j : Fin (a * p).totient,
              (C (v j) * ((cyclotomic d ℤ * X ^ j.val) %ₘ (cyclotomic (a * p) ℤ)).map φ).coeff k
            = ∑ j : Fin (a * p).totient, φ (M i j) * v j := by
              apply sum_congr rfl; intro j _
              rw [coeff_C_mul, coeff_map, ← hM_entry i j, mul_comm]
          _ = 0 := hrow
      · apply sum_eq_zero; intro j _
        rw [coeff_C_mul, coeff_map]
        have hlt : ((cyclotomic d ℤ * X ^ j.val) %ₘ (cyclotomic (a * p) ℤ)).degree < (cyclotomic (a * p) ℤ).degree :=
          degree_modByMonic_lt _ hmonZ
        rw [degree_eq_natDegree hmonZ.ne_zero, natDegree_cyclotomic] at hlt
        have hc0 : ((cyclotomic d ℤ * X ^ j.val) %ₘ (cyclotomic (a * p) ℤ)).coeff k = 0 :=
          (degree_lt_iff_coeff_zero _ _).mp hlt k (by omega)
        rw [hc0, map_zero, mul_zero]
    have hcopK : IsCoprime (cyclotomic (a * p) K) (cyclotomic d K) := by
      let G := EuclideanDomain.gcd (cyclotomic (a * p) K) (cyclotomic d K)
      have hG_unit : IsUnit G := by
        by_contra hG_not_unit
        have hG0 : G ≠ 0 := by
          intro h0
          have hdvd : G ∣ cyclotomic (a * p) K := EuclideanDomain.gcd_dvd_left _ _
          rw [h0] at hdvd
          exact (cyclotomic.monic (a * p) K).ne_zero (zero_dvd_iff.mp hdvd)
        have hG_deg : 0 < G.degree := by
          have hnat : 0 < G.natDegree := by
            by_contra h0
            push Not at h0
            have hconst := eq_C_of_natDegree_eq_zero (by omega : G.natDegree = 0)
            apply hG_not_unit
            rw [hconst, isUnit_C]
            refine isUnit_iff_ne_zero.mpr (fun hc => hG0 (by rw [hconst, hc, C_0]))
          rw [degree_eq_natDegree hG0]; exact_mod_cast hnat
        obtain ⟨α, hα⟩ := IsAlgClosed.exists_root G hG_deg.ne'
        have hα1 : (cyclotomic (a * p) K).IsRoot α :=
          (dvd_iff_isRoot.mp (dvd_trans (dvd_iff_isRoot.mpr hα) (EuclideanDomain.gcd_dvd_left _ _)))
        have hα2 : (cyclotomic d K).IsRoot α :=
          (dvd_iff_isRoot.mp (dvd_trans (dvd_iff_isRoot.mpr hα) (EuclideanDomain.gcd_dvd_right _ _)))
        let strip : ℕ → ℕ := fun n => n / q ^ (n.factorization q)
        have hstrip_root : ∀ n : ℕ, 0 < n → (cyclotomic n K).IsRoot α → IsPrimitiveRoot α (strip n) := by
          intro n hn hroot
          let r := n.factorization q
          let m := strip n
          have hqm : ¬ q ∣ m := Nat.not_dvd_ordCompl hq hn.ne'
          have hn_eq : n = q ^ r * m := by
            dsimp [m, strip, r]
            exact (Nat.mul_div_cancel' (Nat.ordProj_dvd n q)).symm
          have hroot_m : (cyclotomic m K).IsRoot α := by
            rcases Nat.eq_zero_or_pos r with hr0 | hrpos
            · rw [hn_eq, hr0, pow_zero, one_mul] at hroot; exact hroot
            · rw [hn_eq, cyclotomic_mul_prime_pow_eq K hqm hrpos, IsRoot, eval_pow] at hroot
              exact eq_zero_of_pow_eq_zero hroot
          have : NeZero (m : K) := ⟨(CharP.cast_eq_zero_iff K q m).not.mpr hqm⟩
          exact (isRoot_cyclotomic_iff (R := K)).mp hroot_m
        have hprim1 := hstrip_root (a * p) (Nat.mul_pos (by omega) hp.pos) hα1
        have hprim2 := hstrip_root d hd_pos hα2
        have hstrip_eq : strip (a * p) = strip d := hprim1.unique hprim2
        obtain ⟨m, hm⟩ := hda
        have hm1 : 1 < m := by
          by_contra hle; push Not at hle
          have : m = 0 ∨ m = 1 := by omega
          rcases this with rfl | rfl <;> simp at hm <;> omega
        have hpm : ¬ p ∣ m := fun h => hpa (hm ▸ dvd_mul_of_dvd_right h d)
        have hdvd_eq : (a * p) * q ^ (d.factorization q) = d * q ^ ((a * p).factorization q) := by
          have h1 : strip (a * p) * q ^ ((a * p).factorization q) = a * p :=
            Nat.div_mul_cancel (Nat.ordProj_dvd (a * p) q)
          have h2 : strip d * q ^ (d.factorization q) = d :=
            Nat.div_mul_cancel (Nat.ordProj_dvd d q)
          calc (a * p) * q ^ (d.factorization q)
              = strip (a * p) * q ^ ((a * p).factorization q) * q ^ (d.factorization q) := by rw [h1]
            _ = strip d * q ^ (d.factorization q) * q ^ ((a * p).factorization q) := by rw [hstrip_eq]; ring
            _ = d * q ^ ((a * p).factorization q) := by rw [h2]
        have hmp_dvd : m * p ∣ q ^ ((a * p).factorization q) := by
          have hap_eq : a * p = d * (m * p) := by rw [hm]; ring
          have hdvd_eq' : d * ((m * p) * q ^ (d.factorization q)) = d * q ^ ((a * p).factorization q) := by
            rw [← mul_assoc, ← hap_eq]; exact hdvd_eq
          have hcancel : (m * p) * q ^ (d.factorization q) = q ^ ((a * p).factorization q) :=
            Nat.eq_of_mul_eq_mul_left hd_pos hdvd_eq'
          exact ⟨q ^ (d.factorization q), hcancel.symm⟩
        have hp_eq_q : p = q :=
          (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow (dvd_trans (dvd_mul_left p m) hmp_dvd))
        have hm_prime : m.minFac.Prime := Nat.minFac_prime (by omega)
        have hm_eq_q : m.minFac = q :=
          (Nat.prime_dvd_prime_iff_eq hm_prime hq).mp
            (hm_prime.dvd_of_dvd_pow (dvd_trans (dvd_mul_of_dvd_left (Nat.minFac_dvd m) p) hmp_dvd))
        exact hpm (hp_eq_q ▸ hm_eq_q ▸ Nat.minFac_dvd m)
      obtain ⟨Ginv, hGinv⟩ := isUnit_iff_exists_inv.mp hG_unit
      refine ⟨Ginv * EuclideanDomain.gcdA (cyclotomic (a * p) K) (cyclotomic d K),
              Ginv * EuclideanDomain.gcdB (cyclotomic (a * p) K) (cyclotomic d K), ?_⟩
      have h := EuclideanDomain.gcd_eq_gcd_ab (cyclotomic (a * p) K) (cyclotomic d K)
      calc
        Ginv * EuclideanDomain.gcdA (cyclotomic (a * p) K) (cyclotomic d K) * cyclotomic (a * p) K +
          Ginv * EuclideanDomain.gcdB (cyclotomic (a * p) K) (cyclotomic d K) * cyclotomic d K
            = Ginv * (cyclotomic (a * p) K * EuclideanDomain.gcdA (cyclotomic (a * p) K) (cyclotomic d K) +
                cyclotomic d K * EuclideanDomain.gcdB (cyclotomic (a * p) K) (cyclotomic d K)) := by ring
        _ = Ginv * G := by rw [← h]
        _ = 1 := by rw [mul_comm, hGinv]
    have hdvd_g : cyclotomic (a * p) K ∣ g := hcopK.dvd_of_dvd_mul_left hdivK
    have hle_deg := Polynomial.degree_le_of_dvd hdvd_g hg_ne
    exact not_lt_of_ge hle_deg hg_deg
  have hMdet_unit : IsUnit M.det := by
    rw [Int.isUnit_iff_natAbs_eq]
    by_contra hne
    by_cases h0 : M.det.natAbs = 0
    · exact hdet_not_dvd 2 Nat.prime_two (by rw [Int.natAbs_eq_zero.mp h0]; exact dvd_zero _)
    · let q := M.det.natAbs.minFac
      have hq : q.Prime := Nat.minFac_prime hne
      have hqdvd : (q : ℤ) ∣ M.det := Int.natCast_dvd.mpr (Nat.minFac_dvd _)
      exact hdet_not_dvd q hq hqdvd
  let N : Matrix (Fin (a * p).totient) (Fin (a * p).totient) ℤ := M⁻¹
  have hMN : M * N = 1 := Matrix.mul_nonsing_inv M hMdet_unit
  let L : CycRing (a * p) →ₗ[ℤ] CycRing (a * p) := Matrix.toLin b b N
  have hcomp : (LinearMap.mulLeft ℤ x).comp L = LinearMap.id := by
    apply (LinearMap.toMatrix b b).injective
    rw [LinearMap.toMatrix_comp b b b, LinearMap.toMatrix_toLin, LinearMap.toMatrix_id]
    exact hMN
  have h1 : x * L 1 = 1 := by
    have := LinearMap.congr_fun hcomp 1
    simpa [LinearMap.mulLeft_apply] using this
  exact isUnit_iff_exists_inv.mpr ⟨L 1, h1⟩


/-- Derivative factorization up to a unit for `n = a * p^e` with `1 < a`, `p.Prime`, `¬ p ∣ a`, `1 ≤ e`. -/
theorem deriv_mul_prime_pow_eq_unit_mul {a p e : ℕ} (ha : 1 < a) (hp : p.Prime)
    (hpa : ¬ p ∣ a) (he : 1 ≤ e) :
    let b := p ^ e
    ∃ u : (CycRing (a * b))ˣ,
      AdjoinRoot.mk (cyclotomic (a * b) ℤ) (cyclotomic (a * b) ℤ).derivative =
        (u : CycRing (a * b)) *
          cycMulLeftHom (by omega : 0 < a) (pow_pos hp.pos e)
            (AdjoinRoot.mk (cyclotomic a ℤ) (cyclotomic a ℤ).derivative) *
          cycMulRightHom (by omega : 0 < a) (pow_pos hp.pos e)
            (AdjoinRoot.mk (cyclotomic b ℤ) (cyclotomic b ℤ).derivative) := by
  dsimp only
  let b := p ^ e
  let h := p ^ (e - 1)
  have hb : 0 < b := pow_pos hp.pos e
  have hh : 0 < h := pow_pos hp.pos (e - 1)
  have ha0 : 0 < a := by omega
  have hpe : b = h * p := by dsimp [b, h]; rw [← pow_succ, Nat.sub_add_cancel he]
  let z : CycRing (a * b) := AdjoinRoot.root (cyclotomic (a * b) ℤ)
  let ξ : CycRing (a * b) := z ^ h
  let η : CycRing (a * b) := z ^ a
  -- Step 1: expand ℤ b (Φ_a) = Φ_{a*b} * expand ℤ h (Φ_a)
  have hexp_split : expand ℤ b (cyclotomic a ℤ) =
      cyclotomic (a * b) ℤ * expand ℤ h (cyclotomic a ℤ) := by
    conv_lhs => rw [hpe]
    rw [expand_mul, cyclotomic_expand_eq_cyclotomic_mul hp hpa, map_mul]
    congr 1
    have := cyclotomic_expand_pow hp (e - 1) a
    simpa [h, b, Nat.sub_add_cancel he] using this
  -- Step 2: Differentiate and map to CycRing (a * b)
  have hdiff1 : (b : ℤ) • (z ^ (b - 1) * cycMulLeftHom ha0 hb (AdjoinRoot.mk (cyclotomic a ℤ) (cyclotomic a ℤ).derivative)) =
      AdjoinRoot.mk (cyclotomic (a * b) ℤ) (cyclotomic (a * b) ℤ).derivative *
        AdjoinRoot.mk (cyclotomic (a * b) ℤ) (expand ℤ h (cyclotomic a ℤ)) := by
    have hd := congrArg derivative hexp_split
    rw [derivative_expand, derivative_mul] at hd
    have hmk := congrArg (AdjoinRoot.mk (cyclotomic (a * b) ℤ)) hd
    simp only [map_add, map_mul, map_pow, AdjoinRoot.mk_self, zero_mul, add_zero,
      AdjoinRoot.mk_X, map_natCast] at hmk
    rw [cycMulLeftHom_mk]
    rw [← hmk, Algebra.smul_def]
    simp only [map_natCast]
    ring
  -- Step 3: In CycRing (a * b), η * (η^h - 1) * ι₂(Φ_b'(ζ_b)) = (b : ℤ)
  have hdiff2 : η * (η ^ h - 1) *
      cycMulRightHom ha0 hb (AdjoinRoot.mk (cyclotomic b ℤ) (cyclotomic b ℤ).derivative) =
      (b : ℤ) := by
    have : Fact p.Prime := ⟨hp⟩
    have hprod_b : (X ^ h - 1 : ℤ[X]) * cyclotomic b ℤ = X ^ b - 1 := by
      have hp_eq : (X - 1 : ℤ[X]) * cyclotomic p ℤ = X ^ p - 1 := by
        rw [cyclotomic_prime ℤ p, mul_comm]
        simpa [one_pow] using geom_sum_mul (X : ℤ[X]) p
      have hexp_p : expand ℤ h (cyclotomic p ℤ) = cyclotomic b ℤ := by
        have := cyclotomic_expand_pow hp (e - 1) 1
        simpa [h, b, Nat.sub_add_cancel he] using this
      have := congrArg (expand ℤ h) hp_eq
      simp only [map_mul, map_sub, expand_X, map_one, map_pow, hexp_p] at this
      rw [← pow_mul, ← hpe] at this
      exact this
    have hd := congrArg derivative hprod_b
    rw [derivative_mul, derivative_sub, derivative_X_pow, derivative_one, sub_zero,
      derivative_sub, derivative_X_pow, derivative_one, sub_zero] at hd
    have hmk := congrArg (fun P => cycMulRightHom ha0 hb (AdjoinRoot.mk (cyclotomic b ℤ) P)) hd
    simp only [map_add, map_mul, map_sub, map_pow, map_one, AdjoinRoot.mk_self, mul_zero, zero_add,
      AdjoinRoot.mk_X, map_natCast, cycMulRightHom_root] at hmk
    have hηb : η ^ b = 1 := by
      dsimp [η]; rw [← pow_mul, root_pow_eq_one (a * b)]
    have h1 : η * ((η ^ h - 1) * cycMulRightHom ha0 hb (AdjoinRoot.mk (cyclotomic b ℤ) (cyclotomic b ℤ).derivative)) =
        η * ((b : ℤ) * η ^ (b - 1)) := congrArg (η * ·) hmk
    rw [← mul_assoc] at h1
    rw [h1]
    have h2 : η * ((b : ℤ) * η ^ (b - 1)) = (b : ℤ) * (η * η ^ (b - 1)) := by ring
    rw [h2, ← pow_succ', Nat.sub_add_cancel hb, hηb, mul_one]
  -- Step 4: η^h - 1 = Φ_a(ξ) * W where W = ∏_{d ∈ a.divisors.erase a} Φ_d(ξ) is a unit!
  let W : CycRing (a * b) := ∏ d ∈ a.divisors.erase a, AdjoinRoot.mk (cyclotomic (a * b) ℤ) (expand ℤ h (cyclotomic d ℤ))
  have hηh_factor : η ^ h - 1 = AdjoinRoot.mk (cyclotomic (a * b) ℤ) (expand ℤ h (cyclotomic a ℤ)) * W := by
    have hprod_a : X ^ a - 1 = ∏ d ∈ a.divisors, cyclotomic d ℤ := (prod_cyclotomic_eq_X_pow_sub_one ha0 ℤ).symm
    have hsplit_a : ∏ d ∈ a.divisors, cyclotomic d ℤ = cyclotomic a ℤ * ∏ d ∈ a.divisors.erase a, cyclotomic d ℤ :=
      (mul_prod_erase a.divisors (fun d => cyclotomic d ℤ) (Nat.mem_divisors_self a ha0.ne')).symm
    have hpoly : X ^ (a * h) - 1 = expand ℤ h (cyclotomic a ℤ) * ∏ d ∈ a.divisors.erase a, expand ℤ h (cyclotomic d ℤ) := by
      have := congrArg (expand ℤ h) (hprod_a.trans hsplit_a)
      simp only [map_sub, map_pow, expand_X, map_one, map_mul, map_prod] at this
      rw [← pow_mul, mul_comm h a] at this
      exact this
    have hmk := congrArg (AdjoinRoot.mk (cyclotomic (a * b) ℤ)) hpoly
    simp only [map_sub, map_pow, map_one, map_mul, map_prod, AdjoinRoot.mk_X] at hmk
    have hηh : η ^ h = z ^ (a * h) := by dsimp [η]; rw [← pow_mul]
    rw [hηh, hmk]
  -- Show W is a unit via the homomorphism CycRing (a * p) →ₐ[ℤ] CycRing (a * b) sending root (a*p) ↦ ξ = z^h!
  have hW_unit : IsUnit W := by
    have hξ_eval : eval₂ (Algebra.ofId ℤ (CycRing (a * b))) ξ (cyclotomic (a * p) ℤ) = 0 := by
      change aeval ξ (cyclotomic (a * p) ℤ) = 0
      dsimp only [ξ]
      rw [← aeval_X_pow (R := ℤ) (n := h), ← aeval_comp, ← expand_eq_comp_X_pow, aeval_root_eq_mk]
      have hexp_ap : expand ℤ h (cyclotomic (a * p) ℤ) = cyclotomic (a * b) ℤ := by
        have := cyclotomic_expand_pow hp (e - 1) a
        simpa [h, b, Nat.sub_add_cancel he] using this
      rw [hexp_ap]
      exact AdjoinRoot.mk_self
    let jHom : CycRing (a * p) →ₐ[ℤ] CycRing (a * b) :=
      AdjoinRoot.liftAlgHom (cyclotomic (a * p) ℤ) (Algebra.ofId ℤ _) ξ hξ_eval
    have hj_mk : ∀ g : ℤ[X], jHom (AdjoinRoot.mk (cyclotomic (a * p) ℤ) g) =
        AdjoinRoot.mk (cyclotomic (a * b) ℤ) (expand ℤ h g) := by
      intro g
      have h1 : jHom (AdjoinRoot.mk (cyclotomic (a * p) ℤ) g) = aeval ξ g :=
        AdjoinRoot.liftAlgHom_mk (cyclotomic (a * p) ℤ) (Algebra.ofId ℤ (CycRing (a * b))) ξ hξ_eval g
      rw [h1, ← aeval_root_eq_mk, expand_eq_comp_X_pow, aeval_comp, aeval_X_pow]
    have hprod_unit : ∀ s : Finset ℕ, (∀ d ∈ s, IsUnit (AdjoinRoot.mk (cyclotomic (a * b) ℤ) (expand ℤ h (cyclotomic d ℤ)))) →
        IsUnit (∏ d ∈ s, AdjoinRoot.mk (cyclotomic (a * b) ℤ) (expand ℤ h (cyclotomic d ℤ))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert d s hds ih =>
        intro hall
        rw [prod_insert hds]
        exact (hall d (mem_insert_self d s)).mul (ih (fun x hx => hall x (mem_insert_of_mem hx)))
    apply hprod_unit
    intro d hd
    rw [← hj_mk]
    have hda : d ∣ a := Nat.dvd_of_mem_divisors (mem_erase.mp hd).2
    have hne : d ≠ a := (mem_erase.mp hd).1
    have hdlt : d < a := lt_of_le_of_ne (Nat.le_of_dvd ha0 hda) hne
    exact (isUnit_cyclotomic_mk_of_dvd_lt ha hp hpa hda hdlt).map jHom
  -- Step 5: Combine and cancel Φ_a(ξ) ≠ 0 in the integral domain CycRing (a * b)!
  have hz_unit : IsUnit (z ^ (b - 1)) := by
    refine isUnit_iff_exists_inv.mpr ⟨z ^ (a * b - (b - 1)), ?_⟩
    have hle : b - 1 ≤ a * b := by
      have : b ≤ a * b := Nat.le_mul_of_pos_left b ha0
      omega
    rw [← pow_add, Nat.add_sub_of_le hle, root_pow_eq_one]
  have hη_unit : IsUnit η := by
    refine isUnit_iff_exists_inv.mpr ⟨η ^ (b - 1), ?_⟩
    rw [← pow_succ', Nat.sub_add_cancel hb]
    dsimp [η]; rw [← pow_mul, root_pow_eq_one]
  have hU_unit : IsUnit (z ^ (b - 1) * η * W) := (hz_unit.mul hη_unit).mul hW_unit
  refine ⟨hU_unit.unit, ?_⟩
  have hΦa_ne : AdjoinRoot.mk (cyclotomic (a * b) ℤ) (expand ℤ h (cyclotomic a ℤ)) ≠ 0 := by
    intro h0
    have hη0 : η ^ h - 1 = 0 := by rw [hηh_factor, h0, zero_mul]
    have hb0 : ((b : ℤ) : CycRing (a * b)) = 0 := by
      rw [← hdiff2, hη0, mul_zero, zero_mul]
    -- Contradicts CharZero (CycRing (a * b)) via cycBasis (a * b)!
    have htot_pos : 0 < (a * b).totient := Nat.totient_pos.mpr (Nat.mul_pos ha0 hb)
    have h1 : (b : ℤ) • cycBasis (a * b) ⟨0, htot_pos⟩ = 0 := by
      rw [Algebra.smul_def]
      change ((b : ℤ) : CycRing (a * b)) * _ = 0
      rw [hb0, zero_mul]
    have hrepr := congrArg (fun x => (cycBasis (a * b)).repr x ⟨0, htot_pos⟩) h1
    simp only [map_zsmul, map_zero, Module.Basis.repr_self, Finsupp.smul_apply,
      Finsupp.single_eq_same, smul_eq_mul, mul_one, Finsupp.zero_apply] at hrepr
    exact (by exact_mod_cast hb.ne' : (b : ℤ) ≠ 0) hrepr
  have hirr : Irreducible (cyclotomic (a * b) ℤ) := cyclotomic.irreducible (Nat.mul_pos ha0 hb)
  have hprime : Prime (cyclotomic (a * b) ℤ) := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
  have : (Ideal.span ({cyclotomic (a * b) ℤ} : Set ℤ[X])).IsPrime :=
    (Ideal.span_singleton_prime hprime.ne_zero).mpr hprime
  have : IsDomain (CycRing (a * b)) :=
    show IsDomain (ℤ[X] ⧸ Ideal.span ({cyclotomic (a * b) ℤ} : Set ℤ[X])) from Ideal.Quotient.isDomain _
  apply mul_right_cancel₀ hΦa_ne
  rw [← hdiff1, Algebra.smul_def]
  change ((b : ℤ) : CycRing (a * b)) * (z ^ (b - 1) * _) = _
  rw [← hdiff2, hηh_factor]
  simp only [IsUnit.unit_spec]
  ring

/-! ## Part 4: Strong induction for `Diagonalizes n` and main theorem -/

private lemma cycTensorEquiv_tmul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b)
    (x : CycRing a) (y : CycRing b) :
    cycTensorEquiv ha hb hcop (x ⊗ₜ[ℤ] y) = cycMulLeftHom ha hb x * cycMulRightHom ha hb y := by
  change Algebra.TensorProduct.lift (cycMulLeftHom ha hb) (cycMulRightHom ha hb)
    (fun _ _ => Commute.all _ _) (x ⊗ₜ[ℤ] y) = _
  exact Algebra.TensorProduct.lift_tmul _ _ _ x y

private lemma hasBasisDiag_of_diagEquiv {M : Type*} [AddCommGroup M] [Module ℤ M] {d : ℕ}
    (b : Module.Basis (Fin d) ℤ M) (T : M →ₗ[ℤ] M) (s : Fin d → ℕ)
    (h : DiagEquiv (LinearMap.toMatrix b b T) (Matrix.diagonal (fun i => (s i : ℤ)))) :
    ∃ e₁ e₂ : Module.Basis (Fin d) ℤ M, ∀ i, T (e₂ i) = (s i : ℤ) • e₁ i := by
  rcases h with ⟨U, V, hU, hV, hUMV⟩
  let Uinv : Matrix (Fin d) (Fin d) ℤ := U⁻¹
  let Vinv : Matrix (Fin d) (Fin d) ℤ := V⁻¹
  have hUU : U * Uinv = 1 := Matrix.mul_nonsing_inv U hU
  have hU'U : Uinv * U = 1 := Matrix.nonsing_inv_mul U hU
  have hVV : V * Vinv = 1 := Matrix.mul_nonsing_inv V hV
  have hV'V : Vinv * V = 1 := Matrix.nonsing_inv_mul V hV
  let φ₁ : M →ₗ[ℤ] M := Matrix.toLin b b Uinv
  let ψ₁ : M →ₗ[ℤ] M := Matrix.toLin b b U
  have hφψ₁ : φ₁.comp ψ₁ = LinearMap.id := by
    apply (LinearMap.toMatrix b b).injective
    rw [LinearMap.toMatrix_comp b b b, LinearMap.toMatrix_toLin, LinearMap.toMatrix_toLin,
      LinearMap.toMatrix_id, hU'U]
  have hψφ₁ : ψ₁.comp φ₁ = LinearMap.id := by
    apply (LinearMap.toMatrix b b).injective
    rw [LinearMap.toMatrix_comp b b b, LinearMap.toMatrix_toLin, LinearMap.toMatrix_toLin,
      LinearMap.toMatrix_id, hUU]
  let φ₂ : M →ₗ[ℤ] M := Matrix.toLin b b V
  let ψ₂ : M →ₗ[ℤ] M := Matrix.toLin b b Vinv
  have hφψ₂ : φ₂.comp ψ₂ = LinearMap.id := by
    apply (LinearMap.toMatrix b b).injective
    rw [LinearMap.toMatrix_comp b b b, LinearMap.toMatrix_toLin, LinearMap.toMatrix_toLin,
      LinearMap.toMatrix_id, hVV]
  have hψφ₂ : ψ₂.comp φ₂ = LinearMap.id := by
    apply (LinearMap.toMatrix b b).injective
    rw [LinearMap.toMatrix_comp b b b, LinearMap.toMatrix_toLin, LinearMap.toMatrix_toLin,
      LinearMap.toMatrix_id, hV'V]
  let e₁ : Module.Basis (Fin d) ℤ M := b.map (LinearEquiv.ofLinearMap φ₁ ψ₁ hφψ₁ hψφ₁)
  let e₂ : Module.Basis (Fin d) ℤ M := b.map (LinearEquiv.ofLinearMap φ₂ ψ₂ hφψ₂ hψφ₂)
  refine ⟨e₁, e₂, fun j => ?_⟩
  have hcomp : ψ₁.comp (T.comp φ₂) = Matrix.toLin b b (Matrix.diagonal (fun i => (s i : ℤ))) := by
    apply (LinearMap.toMatrix b b).injective
    rw [LinearMap.toMatrix_comp b b b, LinearMap.toMatrix_comp b b b,
      LinearMap.toMatrix_toLin, LinearMap.toMatrix_toLin, LinearMap.toMatrix_toLin,
      ← Matrix.mul_assoc, hUMV]
  have hstep : ψ₁ (T (φ₂ (b j))) = (s j : ℤ) • b j := by
    have h1 := LinearMap.congr_fun hcomp (b j)
    simp only [LinearMap.comp_apply] at h1
    rw [h1]
    apply b.repr.injective
    ext i
    have hrepr : b.repr (Matrix.toLin b b (Matrix.diagonal (fun k => (s k : ℤ))) (b j)) i =
        Matrix.diagonal (fun k => (s k : ℤ)) i j := by
      rw [← LinearMap.toMatrix_apply, LinearMap.toMatrix_toLin]
    rw [hrepr, map_zsmul, b.repr_self, Finsupp.smul_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp [Matrix.diagonal]
    · simp [Matrix.diagonal, hij]
  have h2 := congrArg φ₁ hstep
  have hleft : φ₁ (ψ₁ (T (φ₂ (b j)))) = T (φ₂ (b j)) := LinearMap.congr_fun hφψ₁ _
  rw [hleft, map_zsmul] at h2
  exact h2

private lemma candidate_prime_pow {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) (i : ℕ) :
    candidate (p ^ e) i = p ^ (e - 1) * (if i < p ^ (e - 1) then 1 else p) := by
  have hpf : (p ^ e).primeFactors = {p} := Nat.primeFactors_prime_pow (by omega) hp
  have hfac : (p ^ e).factorization p = e := by rw [hp.factorization_pow]; simp
  have htot : (p ^ e).totient / (p - 1) = p ^ (e - 1) := by
    rw [Nat.totient_prime_pow hp (by omega), Nat.mul_div_cancel _ (by have := hp.two_le; omega)]
  unfold candidate
  rw [hpf, prod_singleton, hfac, htot]

private lemma candidate_coprime_of_not_dvd {a p : ℕ} (hp : p.Prime) (hpa : ¬ p ∣ a) (i : ℕ) :
    Nat.Coprime (candidate a i) p := by
  unfold candidate
  apply Nat.Coprime.prod_left
  intro q hq
  have hq' := Nat.mem_primeFactors.mp hq
  have hne : q ≠ p := fun h => hpa (h ▸ hq'.2.1)
  have hcop_qp : Nat.Coprime q p := (Nat.coprime_primes hq'.1 hp).mpr hne
  apply Nat.Coprime.mul_left
  · exact hcop_qp.pow_left _
  · split_ifs
    · exact Nat.coprime_one_left p
    · exact hcop_qp

private lemma candidate_mul_prime_pow {a p e : ℕ} (ha : 1 < a) (hp : p.Prime)
    (hpa : ¬ p ∣ a) (he : 1 ≤ e) (k : ℕ) :
    let b := p ^ e
    let h := p ^ (e - 1)
    candidate (a * b) k =
      candidate a (k / b.totient) * (if k < a.totient * h then h else h * p) := by
  dsimp only
  let b := p ^ e
  let h := p ^ (e - 1)
  have ha0 : 0 < a := by omega
  have hb : 0 < b := pow_pos hp.pos e
  have hcop : Nat.Coprime a b := Nat.Coprime.pow_right e (hp.coprime_iff_not_dvd.mpr hpa).symm
  have hpf_b : b.primeFactors = {p} := Nat.primeFactors_prime_pow (by omega) hp
  have hpf : (a * b).primeFactors = insert p a.primeFactors := by
    rw [Nat.primeFactors_mul ha0.ne' hb.ne', hpf_b, union_comm, singleton_union]
  have hp_not : p ∉ a.primeFactors := fun hm => hpa (Nat.mem_primeFactors.mp hm).2.1
  have hfac_p : (a * b).factorization p = e := by
    rw [Nat.factorization_mul ha0.ne' hb.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpa, zero_add, hp.factorization_pow,
      Finsupp.single_eq_same]
  have hfac_q : ∀ q ∈ a.primeFactors, (a * b).factorization q = a.factorization q := by
    intro q hq
    have hne : q ≠ p := fun h => hpa (h ▸ (Nat.mem_primeFactors.mp hq).2.1)
    rw [Nat.factorization_mul ha0.ne' hb.ne', Finsupp.add_apply, hp.factorization_pow,
      Finsupp.single_eq_of_ne hne, add_zero]
  have htot_ab : (a * b).totient = a.totient * b.totient := Nat.totient_mul hcop
  have htot_b : b.totient = h * (p - 1) := Nat.totient_prime_pow hp (by omega)
  have htot_p : (a * b).totient / (p - 1) = a.totient * h := by
    rw [htot_ab, htot_b, ← mul_assoc, Nat.mul_div_cancel _ (by have := hp.two_le; omega)]
  have hdiv_q : ∀ q ∈ a.primeFactors,
      k / b.totient < a.totient / (q - 1) ↔ k < (a * b).totient / (q - 1) := by
    intro q hq
    have hq' := Nat.mem_primeFactors.mp hq
    have hq1 : 0 < q - 1 := by have := hq'.1.two_le; omega
    have hdvd : q - 1 ∣ a.totient := by
      simpa [Nat.totient_prime hq'.1] using Nat.totient_dvd_of_dvd hq'.2.1
    have ht_eq : (a * b).totient / (q - 1) = (a.totient / (q - 1)) * b.totient := by
      rw [htot_ab]
      have h1 : a.totient / (q - 1) * (q - 1) = a.totient := Nat.div_mul_cancel hdvd
      apply Nat.div_eq_of_eq_mul_left hq1
      calc
        a.totient * b.totient = (a.totient / (q - 1) * (q - 1)) * b.totient := by rw [h1]
        _ = (a.totient / (q - 1) * b.totient) * (q - 1) := by ring
    rw [ht_eq, Nat.div_lt_iff_lt_mul (Nat.totient_pos.mpr hb)]
  unfold candidate
  rw [hpf, prod_insert hp_not, hfac_p, htot_p, mul_comm]
  congr 1
  · apply prod_congr rfl
    intro q hq
    rw [hfac_q q hq]
    by_cases hlt : k / b.totient < a.totient / (q - 1)
    · rw [if_pos hlt, if_pos ((hdiv_q q hq).mp hlt)]
    · rw [if_neg hlt, if_neg (mt (hdiv_q q hq).mpr hlt)]
  · split_ifs <;> simp

private lemma hasBasisDiag_mul_prime_pow {a p e : ℕ} (ha : 1 < a) (hp : p.Prime)
    (hpa : ¬ p ∣ a) (he : 1 ≤ e)
    (hIH : ∃ e₁ e₂ : Module.Basis (Fin a.totient) ℤ (CycRing a),
      ∀ i : Fin a.totient,
        AdjoinRoot.mk (cyclotomic a ℤ) (cyclotomic a ℤ).derivative * e₂ i =
          (candidate a i.val : ℤ) • e₁ i) :
    let b := p ^ e
    ∃ e₁ e₂ : Module.Basis (Fin (a * b).totient) ℤ (CycRing (a * b)),
      ∀ k : Fin (a * b).totient,
        AdjoinRoot.mk (cyclotomic (a * b) ℤ) (cyclotomic (a * b) ℤ).derivative * e₂ k =
          (candidate (a * b) k.val : ℤ) • e₁ k := by
  dsimp only
  let b := p ^ e
  let h := p ^ (e - 1)
  have ha0 : 0 < a := by omega
  have hb : 0 < b := pow_pos hp.pos e
  have hh : 0 < h := pow_pos hp.pos (e - 1)
  have hcop : Nat.Coprime a b := Nat.Coprime.pow_right e (hp.coprime_iff_not_dvd.mpr hpa).symm
  have htot_ab : (a * b).totient = a.totient * b.totient := Nat.totient_mul hcop
  have htot_b_pos : 0 < b.totient := Nat.totient_pos.mpr hb
  have htot_b : b.totient = h * (p - 1) := Nat.totient_prime_pow hp (by omega)
  have hle_b : h ≤ b.totient := by rw [htot_b]; exact Nat.le_mul_of_pos_right h (by have := hp.two_le; omega)
  obtain ⟨e₁a, e₂a, hda⟩ := hIH
  obtain ⟨e₁b, e₂b, hdb⟩ := hasBasisDiag_prime_pow hp he
  obtain ⟨u, hu⟩ := deriv_mul_prime_pow_eq_unit_mul ha hp hpa he
  let iso : CycRing a ⊗[ℤ] CycRing b ≃ₐ[ℤ] CycRing (a * b) := cycTensorEquiv ha0 hb hcop
  let eIdx : Fin a.totient × Fin b.totient ≃ Fin (a * b).totient :=
    finProdFinEquiv.trans (finCongr htot_ab.symm)
  let mulU : CycRing (a * b) ≃ₗ[ℤ] CycRing (a * b) :=
    LinearEquiv.ofLinearMap (LinearMap.mulLeft ℤ (u : CycRing (a * b)))
      (LinearMap.mulLeft ℤ ((u⁻¹ : (CycRing (a * b))ˣ) : CycRing (a * b)))
      (by ext x; simp [← mul_assoc])
      (by ext x; simp [← mul_assoc])
  let E₂ : Module.Basis (Fin (a * b).totient) ℤ (CycRing (a * b)) :=
    ((e₂a.tensorProduct e₂b).map iso.toLinearEquiv).reindex eIdx
  let E₁ : Module.Basis (Fin (a * b).totient) ℤ (CycRing (a * b)) :=
    (((e₁a.tensorProduct e₁b).map iso.toLinearEquiv).reindex eIdx).map mulU
  have heIdx_val : ∀ (x : Fin a.totient) (y : Fin b.totient),
      (eIdx (x, y)).val = x.val * b.totient + y.val := fun x y => by
    simp [eIdx, finProdFinEquiv]; ring
  have heIdx_symm_fst : ∀ k : Fin (a * b).totient, (eIdx.symm k).1.val = k.val / b.totient := by
    intro k
    have hval : (eIdx (eIdx.symm k)).val = k.val := congrArg Fin.val (eIdx.apply_symm_apply k)
    rw [heIdx_val] at hval
    rw [← hval, Nat.add_comm, Nat.add_mul_div_right _ _ htot_b_pos,
      Nat.div_eq_of_lt (eIdx.symm k).2.isLt, zero_add]
  have heIdx_symm_snd : ∀ k : Fin (a * b).totient, (eIdx.symm k).2.val = k.val % b.totient := by
    intro k
    have hval : (eIdx (eIdx.symm k)).val = k.val := congrArg Fin.val (eIdx.apply_symm_apply k)
    rw [heIdx_val] at hval
    rw [← hval, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (eIdx.symm k).2.isLt]
  let A : Fin (a * b).totient → ℕ := fun k => candidate a (k.val / b.totient)
  let B : Fin (a * b).totient → ℕ := fun k => h * (if k.val % b.totient < h then 1 else p)
  have hdiag_AB : ∀ k : Fin (a * b).totient,
      LinearMap.mulLeft ℤ (AdjoinRoot.mk (cyclotomic (a * b) ℤ) (cyclotomic (a * b) ℤ).derivative) (E₂ k) =
        ((A k * B k : ℕ) : ℤ) • E₁ k := by
    intro k
    rw [LinearMap.mulLeft_apply]
    let i := (eIdx.symm k).1
    let j := (eIdx.symm k).2
    have hpair : eIdx.symm k = (i, j) := rfl
    have hE2k : E₂ k = cycMulLeftHom ha0 hb (e₂a i) * cycMulRightHom ha0 hb (e₂b j) := by
      simp only [E₂, Module.Basis.reindex_apply, Module.Basis.map_apply, AlgEquiv.coe_toLinearEquiv]
      rw [hpair, Module.Basis.tensorProduct_apply]
      exact cycTensorEquiv_tmul ha0 hb hcop (e₂a i) (e₂b j)
    have hE1k : E₁ k = (u : CycRing (a * b)) * (cycMulLeftHom ha0 hb (e₁a i) * cycMulRightHom ha0 hb (e₁b j)) := by
      simp only [E₁, Module.Basis.map_apply, Module.Basis.reindex_apply, AlgEquiv.coe_toLinearEquiv]
      rw [hpair, Module.Basis.tensorProduct_apply]
      change (u : CycRing (a * b)) * iso (e₁a i ⊗ₜ[ℤ] e₁b j) = _
      rw [cycTensorEquiv_tmul ha0 hb hcop (e₁a i) (e₁b j)]
    rw [hE2k, hE1k, hu]
    have hreord :
        (u : CycRing (a * b)) *
          cycMulLeftHom ha0 hb (AdjoinRoot.mk (cyclotomic a ℤ) (cyclotomic a ℤ).derivative) *
          cycMulRightHom ha0 hb (AdjoinRoot.mk (cyclotomic b ℤ) (cyclotomic b ℤ).derivative) *
          (cycMulLeftHom ha0 hb (e₂a i) * cycMulRightHom ha0 hb (e₂b j)) =
        (u : CycRing (a * b)) *
          (cycMulLeftHom ha0 hb (AdjoinRoot.mk (cyclotomic a ℤ) (cyclotomic a ℤ).derivative * e₂a i) *
            cycMulRightHom ha0 hb (AdjoinRoot.mk (cyclotomic b ℤ) (cyclotomic b ℤ).derivative * e₂b j)) := by
      rw [map_mul, map_mul]; ring
    rw [hreord, hda i, hdb j, map_zsmul, map_zsmul, smul_mul_assoc, mul_smul_comm,
      mul_smul_comm, mul_smul_comm, smul_smul]
    congr 1
  have hDE1 : DiagEquiv
      (LinearMap.toMatrix (cycBasis (a * b)) (cycBasis (a * b))
        (LinearMap.mulLeft ℤ (AdjoinRoot.mk (cyclotomic (a * b) ℤ) (cyclotomic (a * b) ℤ).derivative)))
      (Matrix.diagonal (fun k => ((A k : ℤ) * (B k : ℤ)))) := by
    have := DiagEquiv.of_basis (cycBasis (a * b)) E₁ E₂
      (LinearMap.mulLeft ℤ (AdjoinRoot.mk (cyclotomic (a * b) ℤ) (cyclotomic (a * b) ℤ).derivative))
      (fun k => A k * B k) hdiag_AB
    simpa only [Nat.cast_mul] using this
  have hA_mono : ∀ k₁ k₂ : Fin (a * b).totient, k₁ ≤ k₂ → A k₁ ∣ A k₂ := fun k₁ k₂ hle =>
    candidate_dvd a (Nat.div_le_div_right hle)
  have hB_two : ∀ k : Fin (a * b).totient, B k = h ∨ B k = h * p := by
    intro k; dsimp only [B]; split_ifs <;> simp
  have hcop_AB : ∀ k₁ k₂ : Fin (a * b).totient, Nat.Coprime (A k₁) (B k₂) := by
    intro k₁ k₂
    have hcp : Nat.Coprime (A k₁) p := candidate_coprime_of_not_dvd hp hpa _
    rcases hB_two k₂ with h1 | h2
    · rw [h1]; exact hcp.pow_right (e - 1)
    · rw [h2]; exact (hcp.pow_right (e - 1)).mul_right hcp
  have hDE2 := diagEquiv_coprime_sort_two hh hp.one_lt hA_mono hB_two hcop_AB
  have hcard : (Finset.univ.filter (fun k : Fin (a * b).totient => B k = h)).card = a.totient * h := by
    have hne : h ≠ h * p := by have := hp.two_le; nlinarith
    have hiff : ∀ k : Fin (a * b).totient, B k = h ↔ k.val % b.totient < h := by
      intro k; dsimp only [B]
      by_cases hk : k.val % b.totient < h
      · simp [hk]
      · simp [hk, hne.symm]
    symm
    have hcard_prod : (Finset.univ : Finset (Fin a.totient × Fin h)).card = a.totient * h := by
      simp
    rw [← hcard_prod]
    refine Finset.card_bij (fun (x : Fin a.totient × Fin h) _ =>
      eIdx (x.1, ⟨x.2.val, lt_of_lt_of_le x.2.isLt hle_b⟩)) ?_ ?_ ?_
    · intro x _
      simp only [mem_filter, mem_univ, true_and, hiff, heIdx_val]
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (lt_of_lt_of_le x.2.isLt hle_b)]
      exact x.2.isLt
    · intro x _ y _ hxy
      have h1 := eIdx.injective hxy
      have h2 := congrArg Prod.fst h1
      have h3 := congrArg (fun z => z.2.val) h1
      exact Prod.ext h2 (Fin.ext h3)
    · intro k hk
      simp only [mem_filter, mem_univ, true_and, hiff] at hk
      have hlt : (eIdx.symm k).2.val < h := by rw [heIdx_symm_snd]; exact hk
      refine ⟨((eIdx.symm k).1, ⟨(eIdx.symm k).2.val, hlt⟩), mem_univ _, ?_⟩
      apply eIdx.symm.injective
      rw [Equiv.symm_apply_apply]
  rw [hcard] at hDE2
  have hDE : DiagEquiv
      (LinearMap.toMatrix (cycBasis (a * b)) (cycBasis (a * b))
        (LinearMap.mulLeft ℤ (AdjoinRoot.mk (cyclotomic (a * b) ℤ) (cyclotomic (a * b) ℤ).derivative)))
      (Matrix.diagonal (fun k : Fin (a * b).totient => (candidate (a * b) k.val : ℤ))) := by
    have htrans := hDE1.trans hDE2
    have hfun : (fun k : Fin (a * b).totient =>
        (A k : ℤ) * (if k.val < a.totient * h then (h : ℤ) else (h : ℤ) * (p : ℤ))) =
        (fun k : Fin (a * b).totient => (candidate (a * b) k.val : ℤ)) := by
      ext k
      rw [candidate_mul_prime_pow ha hp hpa he k.val]
      dsimp only [A, b, h]
      split_ifs <;> push_cast <;> rfl
    have htrans' : DiagEquiv
        (LinearMap.toMatrix (cycBasis (a * b)) (cycBasis (a * b))
          (LinearMap.mulLeft ℤ (AdjoinRoot.mk (cyclotomic (a * b) ℤ) (cyclotomic (a * b) ℤ).derivative)))
        (Matrix.diagonal (fun k : Fin (a * b).totient =>
          (A k : ℤ) * (if k.val < a.totient * h then (h : ℤ) else (h : ℤ) * (p : ℤ)))) := by
      convert htrans using 2
      ext k; split_ifs <;> push_cast <;> rfl
    rwa [hfun] at htrans'
  exact hasBasisDiag_of_diagEquiv (cycBasis (a * b)) _ _ hDE

private theorem hasBasisDiag_candidate (n : ℕ) (hn : 1 ≤ n) :
    ∃ e₁ e₂ : Module.Basis (Fin n.totient) ℤ (CycRing n),
      ∀ i : Fin n.totient,
        AdjoinRoot.mk (cyclotomic n ℤ) (cyclotomic n ℤ).derivative * e₂ i =
          (candidate n i.val : ℤ) • e₁ i := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn1 : n = 1
    · subst hn1
      refine ⟨cycBasis 1, cycBasis 1, fun i => ?_⟩
      have hd1 : (cyclotomic 1 ℤ).derivative = 1 := by
        rw [cyclotomic_one, derivative_sub, derivative_X, derivative_one, sub_zero]
      have hc1 : candidate 1 i.val = 1 := by simp [candidate]
      rw [hd1, map_one, one_mul, hc1, Nat.cast_one, one_smul]
    · have hn2 : 2 ≤ n := by omega
      let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpn : p ∣ n := Nat.minFac_dvd n
      let e := n.factorization p
      have he : 1 ≤ e := (hp.dvd_iff_one_le_factorization (by omega)).mp hpn
      let b := p ^ e
      let a := n / b
      have hbn : b ∣ n := Nat.ordProj_dvd n p
      have hab : a * b = n := Nat.div_mul_cancel hbn
      have hpa : ¬ p ∣ a := Nat.not_dvd_ordCompl hp (by omega)
      have hb2 : 2 ≤ b := by
        calc 2 ≤ p := hp.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
      have ha1 : 1 ≤ a := Nat.div_pos (Nat.le_of_dvd (by omega) hbn) (by omega)
      by_cases ha_eq : a = 1
      · have hnb : n = p ^ e := by rw [← hab, ha_eq, one_mul]
        rw [hnb]
        obtain ⟨e₁, e₂, hdiag⟩ := hasBasisDiag_prime_pow hp he
        refine ⟨e₁, e₂, fun i => ?_⟩
        rw [hdiag i, candidate_prime_pow hp he i.val]
      · have ha_gt : 1 < a := by omega
        have ha_lt : a < n := by rw [← hab]; nlinarith
        have hIH := ih a ha_lt ha1
        have hres := hasBasisDiag_mul_prime_pow ha_gt hp hpa he hIH
        rw [← hab]
        exact hres

private theorem derivativeMatrix_eq_leftMul {f : ℤ[X]} (monic : f.Monic) :
    derivativeMatrix f =
      LinearMap.toMatrix (AdjoinRoot.powerBasisAux' monic) (AdjoinRoot.powerBasisAux' monic)
        (LinearMap.mulLeft ℤ (AdjoinRoot.mk f f.derivative)) := by
  ext i j
  rw [LinearMap.toMatrix_apply, derivativeMatrix]
  have basis : AdjoinRoot.powerBasisAux' monic j = AdjoinRoot.mk f (X ^ j.val) := by
    calc
      _ = AdjoinRoot.root f ^ j.val := (AdjoinRoot.powerBasis' monic).basis_eq_pow j
      _ = _ := by rw [map_pow, AdjoinRoot.mk_X]
  rw [basis, LinearMap.mulLeft_apply, ← map_mul, mul_comm f.derivative,
    AdjoinRoot.powerBasisAux'_repr_apply_to_fun, AdjoinRoot.modByMonicHom_mk]

theorem diagonalizes_all (n : ℕ) (hn : 1 ≤ n) : Diagonalizes n := by
  obtain ⟨e₁, e₂, hdiag⟩ := hasBasisDiag_candidate n hn
  let f := cyclotomic n ℤ
  have hdeg : f.natDegree = n.totient := natDegree_cyclotomic n ℤ
  let e₁' := e₁.reindex (finCongr hdeg.symm)
  let e₂' := e₂.reindex (finCongr hdeg.symm)
  have hT : ∀ i : Fin f.natDegree,
      LinearMap.mulLeft ℤ (AdjoinRoot.mk f f.derivative) (e₂' i) =
        (candidate n i.val : ℤ) • e₁' i := by
    intro i
    rw [LinearMap.mulLeft_apply]
    simp only [e₁', e₂', Module.Basis.reindex_apply, finCongr_symm, finCongr_apply]
    exact hdiag ⟨i.val, hdeg ▸ i.isLt⟩
  have hDE := DiagEquiv.of_basis (AdjoinRoot.powerBasisAux' (cyclotomic.monic n ℤ))
    e₁' e₂' (LinearMap.mulLeft ℤ (AdjoinRoot.mk f f.derivative)) (fun i => candidate n i.val) hT
  rw [← derivativeMatrix_eq_leftMul (cyclotomic.monic n ℤ)] at hDE
  exact hDE

end OEISA375745Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a375745.main := by
  intro n hn
  have hdiag := OEISA375745Proof.diagonalizes_all n hn
  have h : OMA.S_oeis_a375745.isSmithVector (OMA.S_oeis_a375745.derivativeMatrix (cyclotomic n ℤ))
      (fun i => OEISA375745Proof.candidate n i.val) :=
    ⟨fun i => OEISA375745Proof.candidate_pos n i.val,
     fun _ _ hij => OEISA375745Proof.candidate_dvd n hij,
     hdiag⟩
  have hs := OEISA375745Proof.candidate_sum (show 0 < n by omega)
  have he : (cyclotomic n ℤ).natDegree = n.totient := natDegree_cyclotomic _ _
  refine ⟨fun i => OEISA375745Proof.candidate n i.val, h, ?_, fun hn₂ => ?_⟩
  · simpa only [Fin.sum_univ_eq_sum_range, he] using hs.1
  · rw [OEISA375745Proof.largestPrime_lt_cyclotomic_support hn₂]
    simpa only [Fin.sum_univ_eq_sum_range, he] using hs.2
