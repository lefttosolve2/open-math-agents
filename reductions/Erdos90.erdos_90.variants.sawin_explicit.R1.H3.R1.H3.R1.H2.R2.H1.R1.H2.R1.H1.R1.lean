import OMAReductions.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R2_H1_R1_H2_R1
import Mathlib

-- Reduction Erdos90.erdos_90.variants.sawin_explicit.R1.H3.R1.H3.R1.H2.R2.H1.R1.H2.R1.H1.R1 of the factorization zeta_K = zeta_F L(chi) for a CM field to local counts.
-- Credit: @edwardlee23
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# zeta_K = zeta_F L(chi) from the local behaviour of primes

Let K be a CM field, F its maximal real subfield, N the relative ideal norm from K to F, and
chi(P) the number of primes of K over a prime P of F with N(Q) = P, minus one; chi extends to
ideals of F multiplicatively through their prime factorization.

* H1: chi(P) is at most 1 (at most two primes over P have relative norm P).
* H2: the number of ideals I of K with N(I) = P^e is 1 + chi(P) + ... + chi(P)^e.

Proof of main: c(J), the number of ideals of K with N(I) = J, is multiplicative on coprime J:
an ideal of norm x y splits uniquely by the prime factors of K lying over divisors of x and of
y. The twisted divisor sum of chi over pairs (A, D) with A D = J is multiplicative as well, and
both agree on prime powers by H2, so c(J) = sum over A D = J of chi(D) for every J ≠ 0. Grouping
the ideals of K by their relative norm and using N_K(I) = N_F(N(I)), the n-th coefficient of
zeta_K is the Dirichlet convolution of the ideal counts of F with b(n) = sum over N(D) = n of
chi(D), and |b(n)| is at most the number of ideals of norm n because |chi| ≤ 1 by H1.

Source: the standard factorization of the Dedekind zeta function of a quadratic extension,
for example J. Neukirch, Algebraic Number Theory, Springer 1999, Chapter VII, Section 5
(zeta_K = zeta_F L(chi) for the quadratic character chi of K/F).
-/

open NumberField Filter

namespace OMA.HeckeChar
open UniqueFactorizationMonoid

section generic
variable {M : Type*} [CommMonoidWithZero M] [IsCancelMulZero M] [Subsingleton Mˣ]

lemma eq_of_mul_eq {a b x y : M} (h : a * b = x * y) (hxy : x * y ≠ 0) (ha : a ∣ x)
    (hb : b ∣ y) : a = x ∧ b = y := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  have hab : a * b ≠ 0 := by rw [h]; exact hxy
  have e : a * b * (u * v) = a * b * 1 := by
    calc a * b * (u * v) = a * u * (b * v) := by ac_rfl
      _ = a * b := h.symm
      _ = a * b * 1 := (mul_one _).symm
  have huv := mul_left_cancel₀ hab e
  have hu : u = 1 := isUnit_iff_eq_one.mp (isUnit_iff_exists_inv.mpr ⟨v, huv⟩)
  have hv : v = 1 := isUnit_iff_eq_one.mp (isUnit_iff_exists_inv.mpr ⟨u, by rw [mul_comm]; exact huv⟩)
  subst hu hv
  simp

lemma rel_of_dvd {a b x y : M} (h : IsRelPrime x y) (ha : a ∣ x) (hb : b ∣ y) : IsRelPrime a b :=
  (h.of_dvd_left ha).of_dvd_right hb

variable [DecompositionMonoid M]

lemma bij_pairs {x y : M} (hxy : IsRelPrime x y) (h0 : x * y ≠ 0) :
    Set.BijOn (fun q : (M × M) × (M × M) => (q.1.1 * q.2.1, q.1.2 * q.2.2))
      ({p : M × M | p.1 * p.2 = x} ×ˢ {p : M × M | p.1 * p.2 = y})
      {p : M × M | p.1 * p.2 = x * y} := by
  have hx0 : x ≠ 0 := left_ne_zero_of_mul h0
  have hy0 : y ≠ 0 := right_ne_zero_of_mul h0
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ ⟨h1, h2⟩
    simp only [Set.mem_setOf_eq] at h1 h2 ⊢
    rw [← h1, ← h2]; ac_rfl
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ ⟨h1, h2⟩ ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ ⟨h1', h2'⟩ he
    simp only [Set.mem_setOf_eq] at h1 h2 h1' h2'
    simp only [Prod.mk.injEq] at he
    obtain ⟨e1, e2⟩ := he
    have da : a ∣ x := ⟨b, h1.symm⟩
    have db : b ∣ x := ⟨a, by rw [← h1] <;> ac_rfl⟩
    have dc : c ∣ y := ⟨d, h2.symm⟩
    have dd : d ∣ y := ⟨c, by rw [← h2] <;> ac_rfl⟩
    have da' : a' ∣ x := ⟨b', h1'.symm⟩
    have db' : b' ∣ x := ⟨a', by rw [← h1'] <;> ac_rfl⟩
    have dc' : c' ∣ y := ⟨d', h2'.symm⟩
    have dd' : d' ∣ y := ⟨c', by rw [← h2'] <;> ac_rfl⟩
    have ha : a = a' := by
      refine associated_iff_eq.mp (associated_of_dvd_dvd ?_ ?_)
      · exact (rel_of_dvd hxy da dc').dvd_of_dvd_mul_right ⟨c, by rw [e1] <;> ac_rfl⟩
      · exact (rel_of_dvd hxy da' dc).dvd_of_dvd_mul_right ⟨c', by rw [← e1] <;> ac_rfl⟩
    have hb : b = b' := by
      refine associated_iff_eq.mp (associated_of_dvd_dvd ?_ ?_)
      · exact (rel_of_dvd hxy db dd').dvd_of_dvd_mul_right ⟨d, by rw [e2] <;> ac_rfl⟩
      · exact (rel_of_dvd hxy db' dd).dvd_of_dvd_mul_right ⟨d', by rw [← e2] <;> ac_rfl⟩
    have a0 : a ≠ 0 := by rintro rfl; apply hx0; rw [← h1]; simp
    have b0 : b ≠ 0 := by rintro rfl; apply hx0; rw [← h1]; simp
    subst ha hb
    rw [mul_left_cancel₀ a0 e1, mul_left_cancel₀ b0 e2]
  · rintro ⟨e, g⟩ he
    simp only [Set.mem_setOf_eq] at he
    obtain ⟨e1, e2, de1, de2, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul (⟨g, he.symm⟩ : e ∣ x * y)
    obtain ⟨g1, g2, dg1, dg2, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul
      (⟨e1 * e2, by rw [← he] <;> ac_rfl⟩ : g ∣ x * y)
    have r1 : IsRelPrime (e1 * g1) y := ((hxy.of_dvd_left de1).mul_left (hxy.of_dvd_left dg1))
    have r2 : IsRelPrime (e2 * g2) x :=
      ((hxy.symm.of_dvd_left de2).mul_left (hxy.symm.of_dvd_left dg2))
    have prod : (e1 * g1) * (e2 * g2) = x * y := by rw [← he] <;> ac_rfl
    have d1 : e1 * g1 ∣ x := r1.dvd_of_dvd_mul_right ⟨e2 * g2, prod.symm⟩
    have d2 : e2 * g2 ∣ y := r2.dvd_of_dvd_mul_left ⟨e1 * g1, by rw [← prod] <;> ac_rfl⟩
    obtain ⟨q1, q2⟩ := eq_of_mul_eq prod h0 d1 d2
    exact ⟨((e1, g1), (e2, g2)), ⟨q1, q2⟩, by simp⟩

lemma pairs_prime_pow {p : M} (hp : Prime p) (i : ℕ) :
    {q : M × M | q.1 * q.2 = p ^ i} =
      (fun k => (p ^ (i - k), p ^ k)) '' (Finset.range (i + 1) : Set ℕ) := by
  ext ⟨a, b⟩
  simp only [Set.mem_setOf_eq, Set.mem_image, Finset.coe_range, Set.mem_Iio, Prod.mk.injEq]
  constructor
  · intro h
    obtain ⟨k, hk, hb⟩ := (dvd_prime_pow hp i (q := b)).mp ⟨a, by rw [← h, mul_comm]⟩
    rw [associated_iff_eq] at hb
    subst hb
    refine ⟨k, by omega, ?_, rfl⟩
    have hpk : p ^ k ≠ 0 := pow_ne_zero _ hp.ne_zero
    apply mul_right_cancel₀ hpk
    rw [h, ← pow_add, Nat.sub_add_cancel hk]
  · rintro ⟨k, hk, rfl, rfl⟩
    rw [← pow_add, Nat.sub_add_cancel (by omega)]

lemma pow_inj {p : M} (hp : Prime p) : Function.Injective (fun k : ℕ => p ^ k) :=
  pow_injective_of_not_isUnit hp.not_unit hp.ne_zero

lemma finsum_prod_mul {α β : Type*} {s : Set α} {t : Set β} (hs : s.Finite) (ht : t.Finite)
    (f : α → ℤ) (g : β → ℤ) :
    ∑ᶠ q ∈ s ×ˢ t, f q.1 * g q.2 = (∑ᶠ a ∈ s, f a) * ∑ᶠ b ∈ t, g b := by
  rw [finsum_mem_eq_finite_toFinset_sum _ (hs.prod ht), finsum_mem_eq_finite_toFinset_sum _ hs,
    finsum_mem_eq_finite_toFinset_sum _ ht,
    show (hs.prod ht).toFinset = hs.toFinset ×ˢ ht.toFinset by ext; simp, Finset.sum_product,
    Finset.sum_mul_sum]

/-- The local-global principle: a function multiplicative on coprime arguments with the right
values on prime powers is the twisted divisor sum. -/
theorem core (c χ : M → ℤ) (hfin : ∀ J : M, J ≠ 0 → {q : M × M | q.1 * q.2 = J}.Finite)
    (hχ : ∀ a b : M, a ≠ 0 → b ≠ 0 → χ (a * b) = χ a * χ b) (hχ1 : χ 1 = 1)
    (hc1 : c 1 = 1)
    (hcp : ∀ p : M, Prime p → ∀ i : ℕ, c (p ^ i) = ∑ k ∈ Finset.range (i + 1), χ p ^ k)
    (hcm : ∀ x y : M, IsRelPrime x y → x * y ≠ 0 → c (x * y) = c x * c y)
    [UniqueFactorizationMonoid M] (J : M) (hJ : J ≠ 0) :
    c J = ∑ᶠ q ∈ {q : M × M | q.1 * q.2 = J}, χ q.2 := by
  have χpow : ∀ p : M, p ≠ 0 → ∀ k : ℕ, χ (p ^ k) = χ p ^ k := by
    intro p hp k
    induction k with
    | zero => simp [hχ1]
    | succ k ih => rw [pow_succ, hχ _ _ (pow_ne_zero _ hp) hp, ih, pow_succ]
  induction J using UniqueFactorizationMonoid.induction_on_coprime with
  | h0 => exact absurd rfl hJ
  | h1 hu =>
      rename_i x
      have hx : x = 1 := isUnit_iff_eq_one.mp hu
      subst hx
      have : {q : M × M | q.1 * q.2 = 1} = {(1, 1)} := by
        ext ⟨a, b⟩
        simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, Prod.mk.injEq]
        constructor
        · intro h
          exact ⟨isUnit_iff_eq_one.mp (isUnit_iff_exists_inv.mpr ⟨b, h⟩),
            isUnit_iff_eq_one.mp (isUnit_iff_exists_inv.mpr ⟨a, by rw [mul_comm]; exact h⟩)⟩
        · rintro ⟨rfl, rfl⟩; simp
      rw [this, finsum_mem_singleton, hc1, hχ1]
  | hpr i hp =>
      rename_i p
      rw [pairs_prime_pow hp i, finsum_mem_image, finsum_mem_coe_finset, hcp p hp i]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [χpow p hp.ne_zero k]
      · intro k _ k' _ h
        exact pow_inj hp (congrArg Prod.snd h)
  | hcp hxy ihx ihy =>
      rename_i x y
      have hx0 : x ≠ 0 := left_ne_zero_of_mul hJ
      have hy0 : y ≠ 0 := right_ne_zero_of_mul hJ
      rw [hcm x y hxy hJ, ihx hx0, ihy hy0,
        ← finsum_prod_mul (hfin x hx0) (hfin y hy0)]
      refine finsum_mem_eq_of_bijOn _ (bij_pairs hxy hJ) ?_
      rintro ⟨⟨a, b⟩, ⟨c', d⟩⟩ ⟨h1, h2⟩
      simp only [Set.mem_setOf_eq] at h1 h2
      have b0 : b ≠ 0 := by rintro rfl; apply hx0; rw [← h1]; simp
      have d0 : d ≠ 0 := by rintro rfl; apply hy0; rw [← h2]; simp
      simp only
      rw [hχ b d b0 d0]

end generic

section ideals
open Ideal
variable {R S : Type*} [CommRing R] [CommRing S] [IsDedekindDomain R] [IsDedekindDomain S]
  [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S] [Module.Free ℤ R] [Module.Free ℤ S]
  [Module.Finite ℤ R] [Module.Finite ℤ S] [CharZero R] [CharZero S]
  [PerfectField (FractionRing R)]

lemma relNorm_eq_top_iff' {I : Ideal S} : relNorm R I = ⊤ ↔ I = ⊤ := by
  constructor
  · intro h
    rw [← Ideal.absNorm_eq_one_iff, ← Ideal.absNorm_relNorm R S I, h, Ideal.absNorm_top]
  · rintro rfl
    exact Ideal.relNorm_top R

lemma fiber_finite (J : Ideal R) : {I : Ideal S | relNorm R I = J}.Finite :=
  (Ideal.finite_setOfPred_absNorm_eq (absNorm J)).subset fun I hI => by
    simp only [Set.mem_setOf_eq] at hI ⊢
    rw [← Ideal.absNorm_relNorm R S I, hI]

omit [Module.Finite R S] [Module.IsTorsionFree R S] [Module.Free ℤ S] [Module.Finite ℤ S]
  [CharZero S] [PerfectField (FractionRing R)] in
lemma pairs_finite (J : Ideal R) (hJ : J ≠ ⊥) :
    {q : Ideal R × Ideal R | q.1 * q.2 = J}.Finite := by
  have hn : absNorm J ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
  refine ((Ideal.finite_setOfPred_absNorm_le (absNorm J)).prod
    (Ideal.finite_setOfPred_absNorm_le (absNorm J))).subset ?_
  rintro ⟨A, B⟩ h
  simp only [Set.mem_setOf_eq, Set.mem_prod] at h ⊢
  constructor
  · exact Nat.le_of_dvd (Nat.pos_of_ne_zero hn) ⟨absNorm B, by rw [← h, map_mul]⟩
  · exact Nat.le_of_dvd (Nat.pos_of_ne_zero hn) ⟨absNorm A, by rw [← h, map_mul, mul_comm]⟩

lemma relNorm_prime (Q : Ideal S) (hQ : Q.IsPrime) (h0 : Q ≠ ⊥) :
    ∃ f : ℕ, relNorm R Q = (Q.under R) ^ f ∧ Prime (Q.under R) := by
  haveI := hQ
  haveI : Q.IsMaximal := hQ.isMaximal h0
  have hu : (Q.under R).IsPrime := Ideal.IsPrime.under R Q
  have hu0 : Q.under R ≠ ⊥ := Ideal.under_ne_bot R h0
  haveI : (Q.under R).IsMaximal := hu.isMaximal hu0
  exact ⟨_, Ideal.relNorm_eq_pow_of_isMaximal Q (Q.under R), Ideal.prime_of_isPrime hu0 hu⟩

omit [IsDedekindDomain R] [Module.Free ℤ R] [Module.Finite ℤ R] [CharZero R] in
lemma relprime_prod {M : Type*} [CommMonoid M] [DecompositionMonoid M] (m : Multiset M) (z : M)
    (h : ∀ a ∈ m, IsRelPrime a z) : IsRelPrime m.prod z := by
  induction m using Multiset.induction_on with
  | empty => simp [isRelPrime_one_left]
  | cons a m ih =>
      rw [Multiset.prod_cons]
      exact (h a (Multiset.mem_cons_self a m)).mul_left
        (ih fun b hb => h b (Multiset.mem_cons_of_mem hb))

lemma card_one : Nat.card {I : Ideal S // relNorm R I = 1} = 1 := by
  refine Nat.card_eq_one_iff_exists.mpr ⟨⟨⊤, by rw [Ideal.one_eq_top]; exact Ideal.relNorm_top R⟩, ?_⟩
  rintro ⟨I, h⟩
  rw [Ideal.one_eq_top] at h
  exact Subtype.ext (relNorm_eq_top_iff'.mp h)

lemma card_mul (x y : Ideal R) (hxy : IsRelPrime x y) (h0 : x * y ≠ ⊥) :
    Nat.card {I : Ideal S // relNorm R I = x * y} =
      Nat.card {I : Ideal S // relNorm R I = x} * Nat.card {I : Ideal S // relNorm R I = y} := by
  classical
  rw [← Nat.card_prod]
  symm
  have hx0 : x ≠ ⊥ := left_ne_zero_of_mul h0
  have hy0 : y ≠ ⊥ := right_ne_zero_of_mul h0
  have cop : ∀ A B : Ideal S, relNorm R A = x → relNorm R B = y → IsRelPrime A B := by
    intro A B hA hB d hdA hdB
    have u : IsUnit (relNorm R d) := hxy (hA ▸ map_dvd _ hdA) (hB ▸ map_dvd _ hdB)
    rw [Ideal.isUnit_iff] at u ⊢
    exact relNorm_eq_top_iff'.mp u
  refine Nat.card_congr (Equiv.ofBijective
    (fun q => ⟨q.1.1 * q.2.1, by rw [map_mul, q.1.2, q.2.2]⟩) ⟨?_, ?_⟩)
  · rintro ⟨⟨I1, h1⟩, ⟨I2, h2⟩⟩ ⟨⟨I1', h1'⟩, ⟨I2', h2'⟩⟩ he
    simp only [Subtype.mk.injEq] at he
    have I10 : I1 ≠ ⊥ := by
      intro h; apply hx0; rw [← h1, h, Ideal.relNorm_bot]
    have e1 : I1 = I1' := by
      refine associated_iff_eq.mp (associated_of_dvd_dvd ?_ ?_)
      · exact (cop I1 I2' h1 h2').dvd_of_dvd_mul_right ⟨I2, he.symm⟩
      · exact (cop I1' I2 h1' h2).dvd_of_dvd_mul_right ⟨I2', he⟩
    subst e1
    have e2 : I2 = I2' := mul_left_cancel₀ I10 he
    subst e2
    rfl
  · rintro ⟨I, hI⟩
    have I0 : I ≠ ⊥ := by
      intro h; apply h0; rw [← hI, h, Ideal.relNorm_bot]
    set fs := UniqueFactorizationMonoid.normalizedFactors I
    have key : ∀ Q ∈ fs, ∃ f : ℕ, relNorm R Q = (Q.under R) ^ f ∧ Prime (Q.under R) :=
      fun Q hQ => relNorm_prime Q
        (Ideal.isPrime_of_prime (UniqueFactorizationMonoid.prime_of_normalized_factor Q hQ))
        (UniqueFactorizationMonoid.prime_of_normalized_factor Q hQ).ne_zero
    let p : Ideal S → Prop := fun Q => Q.under R ∣ x
    have r1 : IsRelPrime (relNorm R (fs.filter p).prod) y := by
      rw [map_multiset_prod]
      apply relprime_prod
      intro a ha
      obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.mp ha
      obtain ⟨hQfs, hpQ⟩ := Multiset.mem_filter.mp hQ
      obtain ⟨f, hf, -⟩ := key Q hQfs
      rw [hf]
      exact (hxy.of_dvd_left hpQ).pow_left
    have r2 : IsRelPrime (relNorm R (fs.filter (fun Q => ¬ p Q)).prod) x := by
      rw [map_multiset_prod]
      apply relprime_prod
      intro a ha
      obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.mp ha
      obtain ⟨hQfs, hpQ⟩ := Multiset.mem_filter.mp hQ
      obtain ⟨f, hf, hpr⟩ := key Q hQfs
      rw [hf]
      exact ((hpr.irreducible.isRelPrime_iff_not_dvd).mpr hpQ).pow_left
    have hprod : (fs.filter p).prod * (fs.filter (fun Q => ¬ p Q)).prod = I := by
      rw [Multiset.prod_filter_mul_prod_filter_not, Ideal.prod_normalizedFactors_eq_self I0]
    have hN : relNorm R (fs.filter p).prod * relNorm R (fs.filter (fun Q => ¬ p Q)).prod =
        x * y := by
      rw [← map_mul, hprod, hI]
    have d1 : relNorm R (fs.filter p).prod ∣ x := r1.dvd_of_dvd_mul_right ⟨_, hN.symm⟩
    have d2 : relNorm R (fs.filter (fun Q => ¬ p Q)).prod ∣ y :=
      r2.dvd_of_dvd_mul_left ⟨_, by rw [← hN, mul_comm]⟩
    obtain ⟨e1, e2⟩ := eq_of_mul_eq hN h0 d1 d2
    exact ⟨(⟨_, e1⟩, ⟨_, e2⟩), Subtype.ext hprod⟩

end ideals

section global
open Ideal
variable {R S : Type*} [CommRing R] [CommRing S] [IsDedekindDomain R] [IsDedekindDomain S]
  [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S] [Module.Free ℤ R] [Module.Free ℤ S]
  [Module.Finite ℤ R] [Module.Finite ℤ S] [CharZero R] [CharZero S]
  [PerfectField (FractionRing R)]

omit [IsDedekindDomain R] [Module.Free ℤ R] [Module.Finite ℤ R] [CharZero R] in
lemma card_eq_finsum {α : Type*} {s : Set α} (hs : s.Finite) :
    (Nat.card s : ℤ) = ∑ᶠ i ∈ s, (1:ℤ) := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hs, Finset.sum_const, Nat.card_eq_card_finite_toFinset hs]
  simp

lemma global (χ : Ideal R → ℤ)
    (hcore : ∀ J : Ideal R, J ≠ ⊥ → (Nat.card {I : Ideal S // relNorm R I = J} : ℤ) =
      ∑ᶠ q ∈ {q : Ideal R × Ideal R | q.1 * q.2 = J}, χ q.2) (n : ℕ) (hn : n ≠ 0) :
    (Nat.card {I : Ideal S // absNorm I = n} : ℤ) =
      ∑ p ∈ n.divisorsAntidiagonal, (Nat.card {J : Ideal R // absNorm J = p.1} : ℤ) *
        ∑ᶠ D ∈ {D : Ideal R | absNorm D = p.2}, χ D := by
  have hT : {J : Ideal R | absNorm J = n}.Finite := Ideal.finite_setOfPred_absNorm_eq n
  have fin : ∀ d : ℕ, {J : Ideal R | absNorm J = d}.Finite :=
    fun d => Ideal.finite_setOfPred_absNorm_eq d
  have ne : ∀ J ∈ {J : Ideal R | absNorm J = n}, J ≠ ⊥ := by
    intro J hJ h
    simp only [Set.mem_setOf_eq] at hJ
    rw [h, Ideal.absNorm_bot] at hJ
    exact hn hJ.symm
  have h1 : {I : Ideal S | absNorm I = n} =
      ⋃ J ∈ {J : Ideal R | absNorm J = n}, {I : Ideal S | relNorm R I = J} := by
    ext I
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, exists_prop]
    constructor
    · intro h
      exact ⟨relNorm R I, by rw [Ideal.absNorm_relNorm R S I, h], rfl⟩
    · rintro ⟨J, hJ, rfl⟩
      rw [← Ideal.absNorm_relNorm R S I, hJ]
  have hdisj : ({J : Ideal R | absNorm J = n}).PairwiseDisjoint
      (fun J => {I : Ideal S | relNorm R I = J}) := by
    intro J _ J' _ hne
    exact Set.disjoint_left.mpr fun I h h' => hne (h.symm.trans h')
  have lhs : (Nat.card {I : Ideal S // absNorm I = n} : ℤ) =
      ∑ᶠ J ∈ {J : Ideal R | absNorm J = n},
        ∑ᶠ q ∈ {q : Ideal R × Ideal R | q.1 * q.2 = J}, χ q.2 := by
    have e := card_eq_finsum (Ideal.finite_setOfPred_absNorm_eq (S := S) n)
    rw [show (Nat.card {I : Ideal S // absNorm I = n} : ℤ) =
      (Nat.card ({I : Ideal S | absNorm I = n} : Set (Ideal S)) : ℤ) from rfl, e, h1,
      finsum_mem_biUnion hdisj hT (fun J _ => fiber_finite J)]
    refine finsum_mem_congr rfl fun J hJ => ?_
    rw [← card_eq_finsum (fiber_finite J)]
    exact hcore J (ne J hJ)
  have h2 : {q : Ideal R × Ideal R | absNorm q.1 * absNorm q.2 = n} =
      ⋃ J ∈ {J : Ideal R | absNorm J = n}, {q : Ideal R × Ideal R | q.1 * q.2 = J} := by
    ext q
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, exists_prop]
    constructor
    · intro h
      exact ⟨q.1 * q.2, by rw [map_mul, h], rfl⟩
    · rintro ⟨J, hJ, rfl⟩
      rw [← map_mul, hJ]
  have hdisj2 : ({J : Ideal R | absNorm J = n}).PairwiseDisjoint
      (fun J => {q : Ideal R × Ideal R | q.1 * q.2 = J}) := by
    intro J _ J' _ hne
    exact Set.disjoint_left.mpr fun q h h' => hne (h.symm.trans h')
  have mid : ∑ᶠ J ∈ {J : Ideal R | absNorm J = n},
        ∑ᶠ q ∈ {q : Ideal R × Ideal R | q.1 * q.2 = J}, χ q.2 =
      ∑ᶠ q ∈ {q : Ideal R × Ideal R | absNorm q.1 * absNorm q.2 = n}, χ q.2 := by
    rw [h2, finsum_mem_biUnion hdisj2 hT (fun J hJ => pairs_finite J (ne J hJ))]
  have h3 : {q : Ideal R × Ideal R | absNorm q.1 * absNorm q.2 = n} =
      ⋃ p ∈ (n.divisorsAntidiagonal : Set (ℕ × ℕ)),
        {J : Ideal R | absNorm J = p.1} ×ˢ {J : Ideal R | absNorm J = p.2} := by
    ext ⟨J1, D⟩
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_prod, Finset.mem_coe,
      Nat.mem_divisorsAntidiagonal, exists_prop, Prod.exists]
    constructor
    · intro h
      exact ⟨_, _, ⟨h, hn⟩, rfl, rfl⟩
    · rintro ⟨a, b, ⟨h, -⟩, rfl, rfl⟩
      exact h
  have hdisj3 : ((n.divisorsAntidiagonal : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).PairwiseDisjoint
      (fun p => {J : Ideal R | absNorm J = p.1} ×ˢ {J : Ideal R | absNorm J = p.2}) := by
    intro p _ p' _ hne
    refine Set.disjoint_left.mpr fun q h h' => hne ?_
    simp only [Set.mem_prod, Set.mem_setOf_eq] at h h'
    exact Prod.ext (h.1.symm.trans h'.1) (h.2.symm.trans h'.2)
  rw [lhs, mid, h3, finsum_mem_biUnion hdisj3 (Finset.finite_toSet _)
    (fun p _ => (fin p.1).prod (fin p.2)), finsum_mem_coe_finset]
  refine Finset.sum_congr rfl fun p _ => ?_
  have e := finsum_prod_mul (fin p.1) (fin p.2) (fun _ => (1:ℤ)) χ
  simp only [one_mul] at e
  rw [e, ← card_eq_finsum (fin p.1)]
  rfl

end global

lemma abs_prod_le_one (m : Multiset ℤ) (h : ∀ a ∈ m, |a| ≤ 1) : |m.prod| ≤ 1 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
      rw [Multiset.prod_cons, abs_mul]
      exact mul_le_one₀ (h a (Multiset.mem_cons_self a m)) (abs_nonneg _)
        (ih fun b hb => h b (Multiset.mem_cons_of_mem hb))

lemma abs_finsum_le {α : Type*} {s : Set α} (hs : s.Finite) (f : α → ℤ)
    (h : ∀ a ∈ s, |f a| ≤ 1) : |∑ᶠ a ∈ s, f a| ≤ Nat.card s := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hs, Nat.card_eq_card_finite_toFinset hs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ a ∈ hs.toFinset, |f a| ≤ ∑ a ∈ hs.toFinset, (1:ℤ) :=
        Finset.sum_le_sum fun a ha => h a (hs.mem_toFinset.mp ha)
    _ = _ := by simp

lemma summable_of_le {f g : ℕ → ℂ} {s : ℂ} (hg : LSeriesSummable g s)
    (h : ∀ n, ‖f n‖ ≤ ‖g n‖) : LSeriesSummable f s := by
  refine Summable.of_norm_bounded hg.norm (fun n => ?_)
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
  split_ifs
  · rfl
  · exact div_le_div_of_nonneg_right (h n) (by positivity)
lemma summable_ideals (F : Type*) [Field F] [NumberField F] {t : ℝ} (ht : 0 < t) :
    LSeriesSummable (fun n => ((Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = n} : ℝ) : ℂ))
      ((1 + t : ℝ) : ℂ) := by
  have hlim : Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n,
      (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = k} : ℝ)) / (n : ℝ)) atTop
      (nhds (dedekindZeta_residue F)) := by
    refine ((Ideal.tendsto_norm_le_div_atTop₀ F).comp tendsto_natCast_atTop_atTop).congr fun n => ?_
    simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum]
    congr
    rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
      show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
      show 1 = Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = 0} by
        simp [Ideal.absNorm_eq_zero_iff],
      Finset.sum_Ioc_add_eq_sum_Icc (n.zero_le),
      ← Finset.card_preimage_eq_sum_card_image_eq
        (fun k _ => Ideal.finite_setOfPred_absNorm_eq k)]
    simp [Set.coe_eq_subtype]
  refine LSeriesSummable_of_sum_norm_bigO_and_nonneg ?_ (fun n => Nat.cast_nonneg _) zero_le_one
    (by rw [Complex.ofReal_re]; linarith)
  exact Asymptotics.isBigO_atTop_natCast_rpow_of_tendsto_div_rpow (by simpa using hlim)


lemma summable_counts (F : Type*) [Field F] [NumberField F] {s : ℝ} (hs : 1 < s) :
    LSeriesSummable (fun n => (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = n} : ℂ)) s := by
  have h := summable_ideals F (t := s - 1) (by linarith)
  rw [show (1 + (s - 1) : ℝ) = s by ring] at h
  simpa using h

end OMA.HeckeChar

namespace OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1
open NumberField
open scoped NumberField

/-- At most two primes of a CM field K lie over a given nonzero prime P of its maximal real
subfield F with relative norm P (K/F has degree 2). -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsCMField K],
    let F := maximalRealSubfield K
    ∀ P : Ideal (𝓞 F), P.IsPrime → P ≠ ⊥ → Nat.card {Q : Ideal (𝓞 K) // Q ∈ P.primesOver (𝓞 K) ∧ Ideal.relNorm (𝓞 F) Q = P} ≤ 2

/-- The number of ideals of K with relative norm P^e, for a nonzero prime P of F, is
1 + χ + ... + χ^e, where χ is the number of primes of K over P with relative norm P, minus one
(e + 1 ideals if P splits, 1 or 0 by the parity of e if P is inert, 1 if P ramifies). -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsCMField K],
    let F := maximalRealSubfield K
    ∀ P : Ideal (𝓞 F), P.IsPrime → P ≠ ⊥ → ∀ e : ℕ,
      (Nat.card {I : Ideal (𝓞 K) // Ideal.relNorm (𝓞 F) I = P ^ e} : ℤ) =
        ∑ k ∈ Finset.range (e + 1), ((Nat.card {Q : Ideal (𝓞 K) // Q ∈ P.primesOver (𝓞 K) ∧ Ideal.relNorm (𝓞 F) Q = P} : ℤ) - 1) ^ k

open OMA.HeckeChar UniqueFactorizationMonoid in
theorem main : H1 → H2 → OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R2_H1_R1_H2_R1.H1 := by
  intro hc hl K _ _ _
  intro F b
  set χP : Ideal (𝓞 F) → ℤ := fun P => (Nat.card {Q : Ideal (𝓞 K) // Q ∈ P.primesOver (𝓞 K) ∧ Ideal.relNorm (𝓞 F) Q = P} : ℤ) - 1 with hχP
  set χ : Ideal (𝓞 F) → ℤ := fun J => ((normalizedFactors J).map χP).prod with hχ
  have χmul : ∀ a c : Ideal (𝓞 F), a ≠ 0 → c ≠ 0 → χ (a * c) = χ a * χ c := by
    intro a c ha hc0
    simp only [hχ, normalizedFactors_mul ha hc0, Multiset.map_add, Multiset.prod_add]
  have χone : χ 1 = 1 := by
    show ((normalizedFactors (1 : Ideal (𝓞 F))).map χP).prod = 1
    rw [normalizedFactors_one]
    rfl
  have χprime : ∀ p : Ideal (𝓞 F), Prime p → χ p = χP p := by
    intro p hp
    simp [hχ, normalizedFactors_irreducible hp.irreducible, normalize_eq]
  have hcore : ∀ J : Ideal (𝓞 F), J ≠ ⊥ →
      (Nat.card {I : Ideal (𝓞 K) // Ideal.relNorm (𝓞 F) I = J} : ℤ) =
        ∑ᶠ q ∈ {q : Ideal (𝓞 F) × Ideal (𝓞 F) | q.1 * q.2 = J}, χ q.2 := by
    intro J hJ
    refine core (fun J => (Nat.card {I : Ideal (𝓞 K) // Ideal.relNorm (𝓞 F) I = J} : ℤ)) χ
      (fun J hJ => pairs_finite J hJ) χmul χone ?_ ?_ ?_ J hJ
    · simp only [card_one, Nat.cast_one]
    · intro p hp i
      rw [χprime p hp]
      exact hl K p (Ideal.isPrime_of_prime hp) hp.ne_zero i
    · intro x y hxy h0
      rw [card_mul x y hxy h0, Nat.cast_mul]
  have χbound : ∀ D : Ideal (𝓞 F), |χ D| ≤ 1 := by
    intro D
    refine abs_prod_le_one _ fun a ha => ?_
    obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.mp ha
    have hp := prime_of_normalized_factor P hP
    have h2 : (Nat.card {Q : Ideal (𝓞 K) // Q ∈ P.primesOver (𝓞 K) ∧ Ideal.relNorm (𝓞 F) Q = P} : ℤ) ≤ 2 := by
      exact_mod_cast hc K P (Ideal.isPrime_of_prime hp) hp.ne_zero
    have h0 : (0:ℤ) ≤ (Nat.card {Q : Ideal (𝓞 K) // Q ∈ P.primesOver (𝓞 K) ∧ Ideal.relNorm (𝓞 F) Q = P} : ℤ) := Nat.cast_nonneg _
    simp only [hχP]
    rw [abs_le]
    constructor <;> linarith
  constructor
  · intro n
    have e := abs_finsum_le (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 F) n) χ
      (fun D _ => χbound D)
    have e' : ((|∑ᶠ D ∈ {I : Ideal (𝓞 F) | Ideal.absNorm I = n}, χ D| : ℤ) : ℝ) ≤
        ((Nat.card ({I : Ideal (𝓞 F) | Ideal.absNorm I = n} : Set _) : ℤ) : ℝ) := by
      exact_mod_cast e
    simp only [Int.cast_abs, Int.cast_natCast] at e'
    exact e'
  · intro s hs
    have sa := summable_counts F hs
    have sb : LSeriesSummable (fun n => (b n : ℂ)) s := by
      refine summable_of_le sa fun n => ?_
      have hb : |b n| ≤ (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = n} : ℝ) := by
        have e := abs_finsum_le (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 F) n) χ
          (fun D _ => χbound D)
        have e' : ((|∑ᶠ D ∈ {I : Ideal (𝓞 F) | Ideal.absNorm I = n}, χ D| : ℤ) : ℝ) ≤
            ((Nat.card ({I : Ideal (𝓞 F) | Ideal.absNorm I = n} : Set _) : ℤ) : ℝ) := by
          exact_mod_cast e
        simp only [Int.cast_abs, Int.cast_natCast] at e'
        exact e'
      rw [Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs]
      exact hb
    rw [show dedekindZeta F s = LSeries (fun n =>
        (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = n} : ℂ)) s from rfl,
      ← LSeries_convolution' sa sb]
    show LSeries _ s = _
    refine LSeries_congr (fun {n} hn => ?_) s
    rw [LSeries.convolution_def]
    have g := global (S := 𝓞 K) χ hcore n hn
    have g' := congrArg (fun z : ℤ => (z : ℂ)) g
    simp only [Int.cast_natCast, Int.cast_sum, Int.cast_mul] at g'
    rw [g']
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [b, Complex.ofReal_intCast]
    rfl

end OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1
