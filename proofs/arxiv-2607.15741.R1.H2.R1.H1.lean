import OMAReductions.R_arxiv_2607_15741_R1_H2_R1
import Mathlib

/-!
# Proof of arxiv-2607.15741.R1.H2.R1.H1

For `p ∈ {2, 3}` dividing `N` (with `6 ∣ N` and `N = p^k * m`, `p ∤ m`), we bound
`(Nat.card (RingAt N)).factorization p ≤ (k + 2) * N` by passing to the finite local
unramified extension `S = (ZMod (p^M))[Y] / (h(Y))` whose residue field `F = S / p S`
splits `X^m - 1`. Teichmüller lifting produces exact `m`-th roots of unity `ω ∈ S`
and splits `X^N - 1` into factors `X^(p^k) - ω^(p^k)` and then into cyclotomic layers
`Φ_{p^r}(T)` via the elementary divisibility lemma
`Nat.card (A ⧸ I) ∣ Nat.card (A ⧸ (I ⊔ (P))) * Nat.card (A ⧸ (I ⊔ (Q)))`.
On each layer, mod-`p^2` (at `p = 3`) and mod-`8` (at `p = 2`) expansions yield an
explicit upper bound summing to `< (k + 2) * N`.
-/

namespace OMA.P_arxiv_2607_15741_R1_H2_R1_H1

open Polynomial
open OMA.S_arxiv_2607_15741 OMA.R_arxiv_2607_15741_R1

/- ### Part 1: Elementary quotient cardinality and ring-splitting lemmas -/

/-- If `P * Q ∈ I` in a commutative ring `A`, and the two strengthened quotients are finite,
then `A ⧸ I` is finite and its cardinality divides the product of their cardinalities. -/
private lemma card_quotient_dvd_mul {A : Type*} [CommRing A] (I : Ideal A) (P Q : A)
    (hPQ : P * Q ∈ I)
    [Finite (A ⧸ (I ⊔ Ideal.span {P}))] [Finite (A ⧸ (I ⊔ Ideal.span {Q}))] :
    Finite (A ⧸ I) ∧
      Nat.card (A ⧸ I) ∣
        Nat.card (A ⧸ (I ⊔ Ideal.span {P})) * Nat.card (A ⧸ (I ⊔ Ideal.span {Q})) := by
  let R := A ⧸ I
  let mk : A →+* R := Ideal.Quotient.mk I
  let J : Ideal R := Ideal.span {mk P}
  -- First quotient: R ⧸ J ≃+* A ⧸ (I ⊔ span {P})
  have hkerP : ∀ a ∈ I ⊔ Ideal.span {P}, Ideal.Quotient.mk J (mk a) = 0 := by
    intro a ha
    rw [Submodule.mem_sup] at ha
    rcases ha with ⟨x, hx, y, hy, rfl⟩
    rw [map_add, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero, zero_add]
    rw [Ideal.mem_span_singleton] at hy
    rcases hy with ⟨c, rfl⟩
    rw [map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  let eP_to : A ⧸ (I ⊔ Ideal.span {P}) →+* R ⧸ J :=
    Ideal.Quotient.lift (I ⊔ Ideal.span {P}) ((Ideal.Quotient.mk J).comp mk) hkerP
  have hsurjP : Function.Surjective eP_to := by
    intro z
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact ⟨Ideal.Quotient.mk _ a, rfl⟩
  have hfin_quot : Finite (R ⧸ J) := Finite.of_surjective eP_to hsurjP
  have hdvd_quot : Nat.card (R ⧸ J) ∣ Nat.card (A ⧸ (I ⊔ Ideal.span {P})) :=
    AddSubgroup.card_dvd_of_surjective eP_to.toAddMonoidHom hsurjP
  -- Second quotient: A ⧸ (I ⊔ span {Q}) surjects onto J via a ↦ mk (P * a)
  let φ : A →+ J :=
    { toFun := fun a =>
        ⟨mk (P * a), by
          rw [map_mul, mul_comm]
          exact Ideal.mul_mem_left J (mk a) (Ideal.subset_span rfl)⟩
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp [mul_add] }
  have hφ_ker : ∀ a ∈ I ⊔ Ideal.span {Q}, φ a = 0 := by
    intro a ha
    ext
    change mk (P * a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    rw [Submodule.mem_sup] at ha
    rcases ha with ⟨x, hx, y, hy, rfl⟩
    rw [mul_add]
    refine Ideal.add_mem I (Ideal.mul_mem_left I P hx) ?_
    rw [Ideal.mem_span_singleton] at hy
    rcases hy with ⟨c, rfl⟩
    have heq : P * (Q * c) = (P * Q) * c := by ring
    rw [heq]
    exact Ideal.mul_mem_right c I hPQ
  let ψ : A ⧸ (I ⊔ Ideal.span {Q}) →+ J :=
    QuotientAddGroup.lift (I ⊔ Ideal.span {Q}).toAddSubgroup φ hφ_ker
  have hsurjJ : Function.Surjective ψ := by
    rintro ⟨r, hr⟩
    rw [Ideal.mem_span_singleton] at hr
    rcases hr with ⟨c, rfl⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
    refine ⟨Ideal.Quotient.mk _ a, ?_⟩
    ext
    change mk (P * a) = mk P * mk a
    rw [map_mul]
  have hfin_J : Finite J := Finite.of_surjective ψ hsurjJ
  have hdvd_J : Nat.card J ∣ Nat.card (A ⧸ (I ⊔ Ideal.span {Q})) :=
    AddSubgroup.card_dvd_of_surjective ψ hsurjJ
  have hfin_R : Finite R := by
    have : Finite (R ⧸ J) := hfin_quot
    have : Finite J := hfin_J
    have hsurj_prod : Function.Surjective (fun p : (R ⧸ J) × J => Quotient.out p.1 + p.2.1) := by
      intro r
      have hmem : r - Quotient.out (Ideal.Quotient.mk J r) ∈ J := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
        exact (Quotient.out_eq (Ideal.Quotient.mk J r)).symm
      exact ⟨(Ideal.Quotient.mk J r, ⟨r - Quotient.out (Ideal.Quotient.mk J r), hmem⟩),
        add_sub_cancel _ _⟩
    exact Finite.of_surjective _ hsurj_prod
  refine ⟨hfin_R, ?_⟩
  have hcard : Nat.card J * Nat.card (R ⧸ J) = Nat.card R := by
    have h := AddSubgroup.card_mul_index J.toAddSubgroup
    have hidx : J.toAddSubgroup.index = Nat.card (R ⧸ J) := by
      rw [AddSubgroup.index_eq_card]
      rfl
    simpa [hidx] using h
  rw [← hcard, mul_comm]
  exact mul_dvd_mul hdvd_quot hdvd_J

/-- List version of `card_quotient_dvd_mul`: if `L.prod ∈ I` and each factor quotient is finite,
then `Nat.card (A ⧸ I)` divides the product of the factor quotient cardinalities. -/
private lemma card_quotient_dvd_list_prod {A : Type*} [CommRing A] (I : Ideal A) :
    ∀ (L : List A), L.prod ∈ I →
      (∀ P ∈ L, Finite (A ⧸ (I ⊔ Ideal.span {P}))) →
      Finite (A ⧸ I) ∧
        Nat.card (A ⧸ I) ∣ (L.map (fun P => Nat.card (A ⧸ (I ⊔ Ideal.span {P})))).prod
  | [], hmem, _ => by
    simp only [List.prod_nil] at hmem ⊢
    have htop : I = ⊤ := (Ideal.eq_top_iff_one I).mpr hmem
    have : Subsingleton (A ⧸ I) := Ideal.Quotient.subsingleton_iff.mpr htop
    exact ⟨Finite.of_subsingleton, by simp⟩
  | P :: rest, hmem, hfin => by
    simp only [List.prod_cons] at hmem
    have hfinP : Finite (A ⧸ (I ⊔ Ideal.span {P})) := hfin P (List.mem_cons_self ..)
    have hrest_mem : rest.prod ∈ I ⊔ Ideal.span {rest.prod} :=
      Ideal.mem_sup_right (Ideal.subset_span rfl)
    have hrest_fin : ∀ Q ∈ rest, Finite (A ⧸ ((I ⊔ Ideal.span {rest.prod}) ⊔ Ideal.span {Q})) := by
      intro Q hQ
      have := hfin Q (List.mem_cons_of_mem P hQ)
      have hle : I ⊔ Ideal.span {Q} ≤ (I ⊔ Ideal.span {rest.prod}) ⊔ Ideal.span {Q} :=
        sup_le_sup_right le_sup_left _
      exact Finite.of_surjective (Ideal.Quotient.factor hle) (Ideal.Quotient.factor_surjective hle)
    have ⟨hfin_rest, hdvd_rest⟩ :=
      card_quotient_dvd_list_prod (I ⊔ Ideal.span {rest.prod}) rest hrest_mem hrest_fin
    have : Finite (A ⧸ (I ⊔ Ideal.span {rest.prod})) := hfin_rest
    have ⟨hfin_I, hdvd_I⟩ := card_quotient_dvd_mul I P rest.prod hmem
    refine ⟨hfin_I, ?_⟩
    simp only [List.map_cons, List.prod_cons]
    refine hdvd_I.trans (mul_dvd_mul_left _ (hdvd_rest.trans ?_))
    have hlist_dvd : ∀ (K : Ideal A) (M : List A), I ≤ K →
        (M.map (fun Q => Nat.card (A ⧸ (K ⊔ Ideal.span {Q})))).prod ∣
        (M.map (fun Q => Nat.card (A ⧸ (I ⊔ Ideal.span {Q})))).prod := by
      intro K M hIK
      induction M with
      | nil => simp
      | cons x xs ihM =>
        simp only [List.map_cons, List.prod_cons]
        have hx : I ⊔ Ideal.span {x} ≤ K ⊔ Ideal.span {x} := sup_le_sup_right hIK _
        exact mul_dvd_mul
          (AddSubgroup.card_dvd_of_surjective (Ideal.Quotient.factor hx).toAddMonoidHom
            (Ideal.Quotient.factor_surjective hx))
          ihM
    exact hlist_dvd (I ⊔ Ideal.span {rest.prod}) rest le_sup_left

/-- For a monic polynomial `P ∈ S[X]` over a finite commutative ring `S`, `S[X] ⧸ span {P}` is
finite of cardinality `(Nat.card S) ^ P.natDegree`. -/
private lemma card_adjoinRoot_monic {S : Type*} [CommRing S] [Finite S]
    {P : S[X]} (hP : P.Monic) :
    Finite (S[X] ⧸ Ideal.span {P}) ∧
      Nat.card (S[X] ⧸ Ideal.span {P}) = (Nat.card S) ^ P.natDegree := by
  let pb := AdjoinRoot.powerBasis' hP
  have heq : (S[X] ⧸ Ideal.span {P}) ≃ₗ[S] (Fin pb.dim → S) := pb.basis.equivFun
  have : Finite (Fin pb.dim → S) := Pi.finite
  have hfin : Finite (S[X] ⧸ Ideal.span {P}) := Finite.of_equiv _ heq.toEquiv.symm
  refine ⟨hfin, ?_⟩
  rw [Nat.card_congr heq.toEquiv, Nat.card_fun, Nat.card_fin]
  simp [pb, AdjoinRoot.powerBasis'_dim]

/-- If `I` is an ideal of `S[X]` containing a monic polynomial `P`, then `S[X] ⧸ I` is finite
and its cardinality divides `(Nat.card S) ^ P.natDegree`. -/
private lemma card_quotient_dvd_of_monic_mem {S : Type*} [CommRing S] [Finite S]
    {I : Ideal S[X]} {P : S[X]} (hP : P.Monic) (hmem : P ∈ I) :
    Finite (S[X] ⧸ I) ∧ Nat.card (S[X] ⧸ I) ∣ (Nat.card S) ^ P.natDegree := by
  have hle : Ideal.span {P} ≤ I := (Ideal.span_singleton_le_iff_mem I).mpr hmem
  have ⟨hfinP, hcardP⟩ := card_adjoinRoot_monic hP
  have : Finite (S[X] ⧸ Ideal.span {P}) := hfinP
  have hsurj := Ideal.Quotient.factor_surjective hle
  refine ⟨Finite.of_surjective _ hsurj, ?_⟩
  rw [← hcardP]
  exact AddSubgroup.card_dvd_of_surjective (Ideal.Quotient.factor hle).toAddMonoidHom hsurj

/-- In a ring `A` where `p ^ M = 0`, if `1 - a` is divisible by `p`, then `a` is a unit. -/
private lemma isUnit_of_one_sub_dvd {A : Type*} [CommRing A] {p M : ℕ}
    (hpM : (p : A) ^ M = 0) {a : A} (h : (p : A) ∣ 1 - a) : IsUnit a := by
  rcases h with ⟨z, hz⟩
  have ha : a = 1 - (p : A) * z := by linear_combination -hz
  have hnil : ((p : A) * z) ^ M = 0 := by rw [mul_pow, hpM, zero_mul]
  have hgeom : (1 - (p : A) * z) * (∑ i ∈ Finset.range M, ((p : A) * z) ^ i) = 1 := by
    have h1 := geom_sum_mul ((p : A) * z) M
    rw [hnil] at h1
    linear_combination -h1
  rw [← ha] at hgeom
  exact isUnit_iff_exists_inv.mpr ⟨_, hgeom⟩

/-- In any commutative ring, `p ∣ a` implies `p ^ (n + 1) ∣ (1 + a) ^ (p ^ n) - 1`. -/
private lemma pow_prime_pow_sub_one_dvd {A : Type*} [CommRing A] {p : ℕ} (hp : p.Prime) :
    ∀ (n : ℕ) {a : A}, (p : A) ∣ a → (p : A) ^ (n + 1) ∣ (1 + a) ^ (p ^ n) - 1
  | 0, a, ha => by simpa using ha
  | n + 1, a, ha => by
    have ih := pow_prime_pow_sub_one_dvd hp n ha
    rcases ih with ⟨b, hb⟩
    have h1 : (1 + a) ^ (p ^ n) = 1 + (p : A) ^ (n + 1) * b := by linear_combination hb
    rw [pow_succ p n, pow_mul, h1, add_comm 1, add_pow, Finset.sum_range_succ']
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one]
    rw [add_sub_cancel_right]
    refine Finset.dvd_sum fun j hj => ?_
    rw [Finset.mem_range] at hj
    by_cases hjp : j + 1 = p
    · rw [hjp, mul_pow, ← pow_mul]
      have hexp : n + 2 ≤ (n + 1) * p := by
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow (p : A) hexp) _) _
    · have hlt : j + 1 < p := lt_of_le_of_ne (Nat.succ_le_of_lt hj) hjp
      have hch : p ∣ Nat.choose p (j + 1) := hp.dvd_choose_self (by omega) hlt
      rcases hch with ⟨c, hc⟩
      have hchA : (Nat.choose p (j + 1) : A) = (p : A) * (c : A) := by rw [hc, Nat.cast_mul]
      rw [mul_pow, ← pow_mul, hchA]
      have hexp : n + 1 ≤ (n + 1) * (j + 1) := Nat.le_mul_of_pos_right _ (by omega)
      have hpow : (p : A) ^ (n + 1) ∣ (p : A) ^ ((n + 1) * (j + 1)) := pow_dvd_pow _ hexp
      rcases hpow with ⟨d, hd⟩
      rw [hd]
      refine ⟨d * b ^ (j + 1) * 1 ^ (p - (j + 1)) * (c : A), ?_⟩
      ring

/-- For `p` prime, `p ^ (n + 1)` divides `a ^ (p ^ n) - b ^ (p ^ n)` when `p ∣ a - b`. -/
private lemma pow_prime_pow_sub_pow_dvd {A : Type*} [CommRing A] {p : ℕ} (hp : p.Prime)
    (n : ℕ) {a b : A} (hab : (p : A) ∣ a - b) :
    (p : A) ^ (n + 1) ∣ a ^ (p ^ n) - b ^ (p ^ n) := by
  induction n generalizing a b with
  | zero => simpa using hab
  | succ n ih =>
    have h1 := ih hab
    rcases h1 with ⟨c, hc⟩
    have ha : a ^ (p ^ n) = b ^ (p ^ n) + (p : A) ^ (n + 1) * c := by linear_combination hc
    rw [pow_succ p n, pow_mul, pow_mul, ha, add_comm (b ^ p ^ n), add_pow, Finset.sum_range_succ']
    simp only [pow_zero, mul_one, one_mul, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero]
    rw [add_sub_cancel_right]
    refine Finset.dvd_sum fun j hj => ?_
    rw [Finset.mem_range] at hj
    by_cases hjp : j + 1 = p
    · rw [hjp, mul_pow, ← pow_mul]
      have hexp : n + 2 ≤ (n + 1) * p := by
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      exact dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow (p : A) hexp) _) _) _
    · have hlt : j + 1 < p := lt_of_le_of_ne (Nat.succ_le_of_lt hj) hjp
      rcases hp.dvd_choose_self (by omega) hlt with ⟨d, hd⟩
      have hdA : (Nat.choose p (j + 1) : A) = (p : A) * (d : A) := by rw [hd, Nat.cast_mul]
      rw [mul_pow, ← pow_mul, hdA]
      have hexp : n + 1 ≤ (n + 1) * (j + 1) := Nat.le_mul_of_pos_right _ (by omega)
      rcases pow_dvd_pow (p : A) hexp with ⟨e, he⟩
      rw [he]
      refine ⟨e * c ^ (j + 1) * (b ^ p ^ n) ^ (p - (j + 1)) * (d : A), ?_⟩
      ring

/-- `(a + b) ^ (p ^ n) ≡ a ^ (p ^ n) + b ^ (p ^ n) (mod p)` in any commutative ring. -/
private lemma add_pow_prime_pow_mod_p {A : Type*} [CommRing A] {p : ℕ} (hp : p.Prime) :
    ∀ (n : ℕ) (a b : A), (p : A) ∣ (a + b) ^ (p ^ n) - (a ^ (p ^ n) + b ^ (p ^ n))
  | 0, a, b => by simp
  | n + 1, a, b => by
    rcases add_pow_prime_pow_mod_p hp n a b with ⟨c, hc⟩
    have h1 : (a + b) ^ (p ^ n) = (a ^ (p ^ n) + b ^ (p ^ n)) + (p : A) * c := by
      linear_combination hc
    rw [pow_succ, pow_mul, pow_mul, pow_mul, h1]
    have hstep1 : (p : A) ∣
        ((a ^ p ^ n + b ^ p ^ n) + (p : A) * c) ^ p - (a ^ p ^ n + b ^ p ^ n) ^ p := by
      have h := pow_prime_pow_sub_pow_dvd hp 1 (a := (a ^ p ^ n + b ^ p ^ n) + (p : A) * c)
        (b := a ^ p ^ n + b ^ p ^ n) (by simp)
      rw [pow_one] at h
      exact (dvd_pow_self (p : A) (by norm_num : 1 + 1 ≠ 0)).trans h
    have hstep2 : (p : A) ∣ (a ^ p ^ n + b ^ p ^ n) ^ p - ((a ^ p ^ n) ^ p + (b ^ p ^ n) ^ p) := by
      have hrange : ∀ (x y : A),
          (∑ k ∈ Finset.range p, x ^ k * y ^ (p - k) * (Nat.choose p k : A)) =
          y ^ p + ∑ k ∈ Finset.range (p - 1),
            x ^ (k + 1) * y ^ (p - (k + 1)) * (Nat.choose p (k + 1) : A) := by
        intro x y
        have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.one_le).symm
        conv_lhs => rw [hp1, Finset.sum_range_succ']
        simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero]
        rw [add_comm, ← hp1]
      have hsum : (a ^ p ^ n + b ^ p ^ n) ^ p =
          (a ^ p ^ n) ^ p + (b ^ p ^ n) ^ p +
          ∑ k ∈ Finset.range (p - 1), (a ^ p ^ n) ^ (k + 1) * (b ^ p ^ n) ^ (p - (k + 1)) *
            (Nat.choose p (k + 1) : A) := by
        rw [add_pow, Finset.sum_range_succ]
        simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
        rw [hrange (a ^ p ^ n) (b ^ p ^ n)]
        ring
      rw [hsum, add_sub_cancel_left]
      refine Finset.dvd_sum fun k hk => ?_
      rw [Finset.mem_range] at hk
      have hp1 := hp.one_lt
      rcases hp.dvd_choose_self (Nat.succ_ne_zero k) (by omega) with ⟨d, hd⟩
      have hdA : (Nat.choose p (k + 1) : A) = (p : A) * (d : A) := by rw [hd, Nat.cast_mul]
      rw [hdA]
      exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    have htot := dvd_add hstep1 hstep2
    simpa only [sub_add_sub_cancel] using htot

/- ### Part 2: Reduction from `RingAt N` to `ZMod (p ^ M)` and unramified base extension `S` -/

/-- For a finite additive group `G`, a prime `p`, and `M ≥ (Nat.card G).factorization p`,
the `p`-adic valuation of `Nat.card G` equals the `p`-adic valuation of `Nat.card (G ⧸ p^M • G)`. -/
private lemma factorization_eq_of_quotient_p_pow {G : Type*} [AddCommGroup G] [Finite G]
    {p M : ℕ} (hp : p.Prime) (hM : (Nat.card G).factorization p ≤ M) :
    (Nat.card G).factorization p ≤
      (Nat.card (G ⧸ (AddMonoidHom.range (nsmulAddMonoidHom (p ^ M) : G →+ G)))).factorization p := by
  let v := (Nat.card G).factorization p
  have hGpos : 0 < Nat.card G := Nat.card_pos
  have hpv_dvd : p ^ v ∣ Nat.card G := Nat.ordProj_dvd (Nat.card G) p
  let H := AddMonoidHom.range (nsmulAddMonoidHom (p ^ M) : G →+ G)
  have hcard_mul : Nat.card H * Nat.card (G ⧸ H) = Nat.card G := by
    have h := AddSubgroup.card_mul_index H
    rwa [AddSubgroup.index_eq_card] at h
  -- Every element of H has order coprime to p!
  have hH_cop : Nat.Coprime (Nat.card H) p := by
    rw [Nat.coprime_comm]
    refine hp.coprime_iff_not_dvd.mpr fun hpdvd => ?_
    have : Fact p.Prime := ⟨hp⟩
    let _ : Fintype H := Fintype.ofFinite H
    have hpdvd' : p ∣ Fintype.card H := by rwa [← Nat.card_eq_fintype_card]
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card p hpdvd'
    -- x ∈ H, so x = p^M • g for some g ∈ G
    rcases x.2 with ⟨g, hg⟩
    -- Order of g divides Nat.card G = p^v * q with p ∤ q
    have hq_cop : Nat.Coprime (Nat.card G / p ^ v) p :=
      (Nat.coprime_ordCompl hp hGpos.ne').symm
    have hGeq : Nat.card G = p ^ v * (Nat.card G / p ^ v) := (Nat.mul_div_cancel' hpv_dvd).symm
    have hkill : (Nat.card G / p ^ v) • x.1 = 0 := by
      have hg' : (p ^ M) • g = x.1 := hg
      rw [← hg', ← mul_nsmul]
      have hdiv : p ^ v ∣ p ^ M := pow_dvd_pow p hM
      rcases hdiv with ⟨t, ht⟩
      let _ : Fintype G := Fintype.ofFinite G
      rw [ht, mul_comm (p ^ v) t, mul_assoc, ← hGeq, mul_nsmul, Nat.card_eq_fintype_card,
        card_nsmul_eq_zero]
    have hkillH : (Nat.card G / p ^ v) • x = 0 := Subtype.ext hkill
    have hordx_dvd : addOrderOf x ∣ Nat.card G / p ^ v := addOrderOf_dvd_of_nsmul_eq_zero hkillH
    rw [hx] at hordx_dvd
    have hgcd := Nat.dvd_gcd hordx_dvd dvd_rfl
    rw [hq_cop.gcd_eq_one] at hgcd
    exact hp.ne_one (Nat.dvd_one.mp hgcd)
  have hH_fac : (Nat.card H).factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hH_cop.symm)
  have hQpos : 0 < Nat.card (G ⧸ H) := Nat.card_pos
  have hHpos : 0 < Nat.card H := Nat.card_pos
  have hfac := congrArg (fun n => n.factorization p) hcard_mul
  rw [Nat.factorization_mul hHpos.ne' hQpos.ne', Finsupp.add_apply, hH_fac, zero_add] at hfac
  exact le_of_eq hfac.symm

/-- `RingAt N ⧸ p^M • RingAt N` is isomorphic as an additive group to
`(ZMod (p^M))[X] ⧸ (X^N - 1, (X+1)^N - 1, (X-1)^N - 1)`. -/
private lemma card_ringAt_quot_p_pow_eq (N p M : ℕ) :
    Nat.card (RingAt N ⧸ (AddMonoidHom.range (nsmulAddMonoidHom (p ^ M) : RingAt N →+ RingAt N))) =
      Nat.card ((ZMod (p ^ M))[X] ⧸
        Ideal.span ({X ^ N - 1, (X + 1) ^ N - 1, (X - 1) ^ N - 1} : Set (ZMod (p ^ M))[X])) := by
  let I_Z := powerRelations N
  let I_M : Ideal (ZMod (p ^ M))[X] :=
    Ideal.span ({X ^ N - 1, (X + 1) ^ N - 1, (X - 1) ^ N - 1} : Set (ZMod (p ^ M))[X])
  let H := AddMonoidHom.range (nsmulAddMonoidHom (p ^ M) : RingAt N →+ RingAt N)
  let castPoly : ℤ[X] →+* (ZMod (p ^ M))[X] := Polynomial.mapRingHom (Int.castRingHom (ZMod (p ^ M)))
  have hcast_surj : Function.Surjective castPoly :=
    Polynomial.map_surjective _ ZMod.intCast_surjective
  let f1 : ℤ[X] →+* (ZMod (p ^ M))[X] ⧸ I_M := (Ideal.Quotient.mk I_M).comp castPoly
  have hker1 : ∀ g ∈ I_Z, f1 g = 0 := by
    intro g hg
    change Ideal.Quotient.mk I_M (castPoly g) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have hmap : I_Z.map castPoly ≤ I_M := by
      dsimp [I_Z, powerRelations]
      rw [Ideal.map_span]
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨q, hq, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl <;>
        exact Ideal.subset_span (by simp [castPoly])
    exact hmap (Ideal.mem_map_of_mem castPoly hg)
  let f2 : RingAt N →+* (ZMod (p ^ M))[X] ⧸ I_M := Ideal.Quotient.lift I_Z f1 hker1
  have hker2 : ∀ x ∈ H, f2.toAddMonoidHom x = 0 := by
    rintro _ ⟨y, rfl⟩
    change f2 ((p ^ M) • y) = 0
    rw [map_nsmul]
    have hchar : ∀ z : (ZMod (p ^ M))[X] ⧸ I_M, (p ^ M) • z = 0 := by
      intro z
      have h1 : ((p ^ M : ℕ) : (ZMod (p ^ M))[X] ⧸ I_M) = 0 := by
        rw [← map_natCast (Ideal.Quotient.mk I_M), ← Polynomial.C_eq_natCast,
          ZMod.natCast_self, map_zero, map_zero]
      rw [nsmul_eq_mul, h1, zero_mul]
    exact hchar (f2 y)
  let toFun : RingAt N ⧸ H →+ (ZMod (p ^ M))[X] ⧸ I_M :=
    QuotientAddGroup.lift H f2.toAddMonoidHom hker2
  have hsurj : Function.Surjective toFun := by
    intro z
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨g, rfl⟩ := hcast_surj q
    exact ⟨QuotientAddGroup.mk (Ideal.Quotient.mk I_Z g), rfl⟩
  have hinj : Function.Injective toFun := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
    change Ideal.Quotient.mk I_M (castPoly g) = 0 at hx
    rw [Ideal.Quotient.eq_zero_iff_mem] at hx
    unfold I_M at hx
    obtain ⟨a, b, c, habc⟩ := Submodule.mem_span_triple.mp hx
    simp only [smul_eq_mul] at habc
    obtain ⟨a', ha'⟩ := hcast_surj a
    obtain ⟨b', hb'⟩ := hcast_surj b
    obtain ⟨c', hc'⟩ := hcast_surj c
    let r : ℤ[X] := g - (a' * (X ^ N - 1) + b' * ((X + 1) ^ N - 1) + c' * ((X - 1) ^ N - 1))
    have hrcast : castPoly r = 0 := by
      have hg_eq : castPoly g = a * (X ^ N - 1) + b * ((X + 1) ^ N - 1) + c * ((X - 1) ^ N - 1) :=
        habc.symm
      dsimp [r]
      rw [map_sub, map_add, map_add, map_mul, map_mul, map_mul, ha', hb', hc', hg_eq]
      have h1 : castPoly (X ^ N - 1) = X ^ N - 1 := by simp [castPoly]
      have h2 : castPoly ((X + 1) ^ N - 1) = (X + 1) ^ N - 1 := by simp [castPoly]
      have h3 : castPoly ((X - 1) ^ N - 1) = (X - 1) ^ N - 1 := by simp [castPoly]
      rw [h1, h2, h3]
      ring
    have hr_div : ∃ q : ℤ[X], r = (p ^ M : ℤ) • q := by
      have hcoeff : ∀ i : ℕ, ((p ^ M : ℕ) : ℤ) ∣ r.coeff i := by
        intro i
        have hi : (castPoly r).coeff i = 0 := by rw [hrcast]; simp
        simp only [castPoly, Polynomial.coe_mapRingHom, Polynomial.coeff_map,
          eq_intCast] at hi
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd (r.coeff i) (p ^ M)).mp hi
      choose d hd using hcoeff
      refine ⟨∑ i ∈ r.support, Polynomial.monomial i (d i), ?_⟩
      ext i
      rw [Polynomial.coeff_smul, smul_eq_mul, Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Polynomial.mem_support_iff]
      by_cases hi : r.coeff i = 0
      · rw [if_neg (not_not.mpr hi), hi, mul_zero]
      · rw [if_pos hi]
        have := hd i
        push_cast at this ⊢
        exact this
    rcases hr_div with ⟨q, hq⟩
    rw [QuotientAddGroup.eq_zero_iff]
    refine ⟨Ideal.Quotient.mk I_Z q, ?_⟩
    change (p ^ M) • Ideal.Quotient.mk I_Z q = Ideal.Quotient.mk I_Z g
    rw [← map_nsmul, Ideal.Quotient.eq]
    have hdiff : (p ^ M) • q - g =
        -(a' * (X ^ N - 1) + b' * ((X + 1) ^ N - 1) + c' * ((X - 1) ^ N - 1)) := by
      have hq' : (p ^ M) • q = r := by
        rw [hq]
        ext i
        simp [nsmul_eq_mul, zsmul_eq_mul]
      rw [hq']
      dsimp [r]
      ring
    rw [hdiff]
    exact neg_mem (Ideal.add_mem _ (Ideal.add_mem _
      (Ideal.mul_mem_left _ _ (mem_one N))
      (Ideal.mul_mem_left _ _ (mem_two N)))
      (Ideal.mul_mem_left _ _ (mem_three N)))
  exact Nat.card_congr (Equiv.ofBijective toFun ⟨hinj, hsurj⟩)

/-- Base change from `R₀ = ZMod (p^M)` to `S = AdjoinRoot h` (where `h ∈ R₀[Y]` is monic of degree `f`)
raises the cardinality of `R₀[X] ⧸ (f₁, f₂, f₃)` to the `f`-th power. -/
private lemma card_base_change_adjoinRoot {R₀ : Type*} [CommRing R₀]
    {h : R₀[X]} (hh : h.Monic) (N : ℕ) :
    let S := AdjoinRoot h
    let I₀ : Ideal R₀[X] := Ideal.span ({X ^ N - 1, (X + 1) ^ N - 1, (X - 1) ^ N - 1} : Set R₀[X])
    let I_S : Ideal S[X] := Ideal.span ({X ^ N - 1, (X + 1) ^ N - 1, (X - 1) ^ N - 1} : Set S[X])
    Nat.card (S[X] ⧸ I_S) = (Nat.card (R₀[X] ⧸ I₀)) ^ h.natDegree := by
  intro S I₀ I_S
  let pb := AdjoinRoot.powerBasis' hh
  have hdim : pb.dim = h.natDegree := AdjoinRoot.powerBasis'_dim hh
  -- Coordinatewise additive equivalence S[X] ≃+ (Fin pb.dim → R₀[X])
  let coordS : S →ₗ[R₀] (Fin pb.dim → R₀) := pb.basis.equivFun.toLinearMap
  let toCoord : S[X] →+ (Fin pb.dim → R₀[X]) :=
    { toFun := fun P i =>
        ∑ k ∈ P.support, Polynomial.monomial k (coordS (P.coeff k) i)
      map_zero' := by ext i k; simp
      map_add' := fun P Q => by
        ext i k
        simp only [Pi.add_apply, Polynomial.coeff_add, Polynomial.finsetSum_coeff,
          Polynomial.coeff_monomial, Finset.sum_ite_eq', Polynomial.mem_support_iff]
        have hite : ∀ x : S, (if x ≠ 0 then coordS x i else 0) = coordS x i := fun x => by
          by_cases hx : x = 0 <;> simp [hx]
        rw [hite, hite, hite, map_add, Pi.add_apply] }
  have htoCoord_coeff : ∀ (P : S[X]) (i : Fin pb.dim) (k : ℕ),
      (toCoord P i).coeff k = coordS (P.coeff k) i := by
    intro P i k
    simp only [toCoord, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Polynomial.finsetSum_coeff,
      Polynomial.coeff_monomial, Finset.sum_ite_eq', Polynomial.mem_support_iff]
    by_cases hk : P.coeff k = 0
    · simp [hk]
    · simp [hk]
  -- Multiplication by a polynomial from R₀[X] commutes with toCoord!
  have htoCoord_mul : ∀ (P : S[X]) (Q : R₀[X]) (i : Fin pb.dim),
      toCoord (P * Q.map (AdjoinRoot.of h)) i = toCoord P i * Q := by
    intro P Q i
    ext k
    rw [htoCoord_coeff, Polynomial.coeff_mul, Polynomial.coeff_mul, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Polynomial.coeff_map, htoCoord_coeff]
    have hsmul : P.coeff x.1 * AdjoinRoot.of h (Q.coeff x.2) =
        Q.coeff x.2 • P.coeff x.1 := by
      rw [Algebra.smul_def, mul_comm]
      rfl
    rw [hsmul, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  -- Inverse map from (Fin pb.dim → R₀[X]) to S[X]
  let fromCoord : (Fin pb.dim → R₀[X]) →+ S[X] :=
    { toFun := fun v => ∑ i : Fin pb.dim, Polynomial.C (pb.basis i) * (v i).map (AdjoinRoot.of h)
      map_zero' := by simp
      map_add' := fun u v => by
        simp only [Pi.add_apply, Polynomial.map_add, mul_add, Finset.sum_add_distrib] }
  have hleft : ∀ P : S[X], fromCoord (toCoord P) = P := by
    intro P
    ext k
    simp only [fromCoord, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul, Polynomial.coeff_map, htoCoord_coeff]
    have h1 : ∀ i : Fin pb.dim, pb.basis i * AdjoinRoot.of h (coordS (P.coeff k) i) =
        coordS (P.coeff k) i • pb.basis i := fun i => by
      rw [Algebra.smul_def, mul_comm]
      rfl
    simp_rw [h1]
    exact pb.basis.sum_equivFun (P.coeff k)
  have hright : ∀ v : Fin pb.dim → R₀[X], toCoord (fromCoord v) = v := by
    intro v
    ext i k
    rw [htoCoord_coeff]
    simp only [fromCoord, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul, Polynomial.coeff_map]
    have h1 : ∀ j : Fin pb.dim, pb.basis j * AdjoinRoot.of h ((v j).coeff k) =
        (v j).coeff k • pb.basis j := fun j => by
      rw [Algebra.smul_def, mul_comm]
      rfl
    simp_rw [h1, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hbasis : ∀ j : Fin pb.dim, coordS (pb.basis j) i = if j = i then 1 else 0 := fun j => by
      change (pb.basis.equivFun (pb.basis j)) i = if j = i then 1 else 0
      rw [pb.basis.equivFun_self]
    simp_rw [hbasis]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  -- Check that P ∈ I_S ↔ ∀ i, toCoord P i ∈ I₀
  have hmem_iff : ∀ P : S[X], P ∈ I_S ↔ ∀ i : Fin pb.dim, toCoord P i ∈ I₀ := by
    intro P
    constructor
    · intro hP
      unfold I_S at hP
      obtain ⟨a, b, c, habc⟩ := Submodule.mem_span_triple.mp hP
      simp only [smul_eq_mul] at habc
      intro i
      rw [← habc, map_add, map_add]
      have h1 : (X ^ N - 1 : S[X]) = (X ^ N - 1 : R₀[X]).map (AdjoinRoot.of h) := by simp
      have h2 : ((X + 1) ^ N - 1 : S[X]) = ((X + 1) ^ N - 1 : R₀[X]).map (AdjoinRoot.of h) := by simp
      have h3 : ((X - 1) ^ N - 1 : S[X]) = ((X - 1) ^ N - 1 : R₀[X]).map (AdjoinRoot.of h) := by simp
      rw [h1, h2, h3, Pi.add_apply, Pi.add_apply, htoCoord_mul, htoCoord_mul, htoCoord_mul]
      exact Ideal.add_mem _ (Ideal.add_mem _
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    · intro hv
      rw [← hleft P]
      dsimp [fromCoord]
      refine Ideal.sum_mem I_S fun i _ => ?_
      refine Ideal.mul_mem_left I_S _ ?_
      have hi := hv i
      unfold I₀ at hi
      obtain ⟨a, b, c, habc⟩ := Submodule.mem_span_triple.mp hi
      simp only [smul_eq_mul] at habc
      rw [← habc, Polynomial.map_add, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
        Polynomial.map_mul]
      simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X,
        Polynomial.map_one]
      exact Ideal.add_mem _ (Ideal.add_mem _
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  -- Induce additive equivalence S[X] ⧸ I_S ≃+ (Fin pb.dim → R₀[X] ⧸ I₀)
  let qTo : S[X] ⧸ I_S →+ (Fin pb.dim → R₀[X] ⧸ I₀) :=
    QuotientAddGroup.lift I_S.toAddSubgroup
      (AddMonoidHom.comp (AddMonoidHom.pi fun i =>
        (Ideal.Quotient.mk I₀).toAddMonoidHom.comp (Pi.evalAddMonoidHom _ i)) toCoord)
      (fun P hP => by
        funext i
        change Ideal.Quotient.mk I₀ (toCoord P i) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr ((hmem_iff P).mp hP i))
  have hqTo_surj : Function.Surjective qTo := by
    intro w
    choose v hv using fun i => Ideal.Quotient.mk_surjective (w i)
    refine ⟨Ideal.Quotient.mk I_S (fromCoord v), ?_⟩
    funext i
    change Ideal.Quotient.mk I₀ (toCoord (fromCoord v) i) = w i
    rw [hright v, hv i]
  have hqTo_inj : Function.Injective qTo := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.eq_zero_iff_mem, hmem_iff]
    intro i
    have hi : qTo (Ideal.Quotient.mk I_S P) i = 0 := congrFun hx i
    exact Ideal.Quotient.eq_zero_iff_mem.mp hi
  rw [Nat.card_congr (Equiv.ofBijective qTo ⟨hqTo_inj, hqTo_surj⟩), Nat.card_fun, Nat.card_fin, hdim]

/- ### Part 3: Unramified local ring `S`, Teichmüller lifts, and Frobenius `σ` -/

/-- Lift a polynomial from `ZMod p` to `ZMod (p ^ M)` preserving monicity and degree. -/
private noncomputable def liftMonicPoly (p M : ℕ) (h₀ : (ZMod p)[X]) : (ZMod (p ^ M))[X] :=
  ∑ i ∈ Finset.range h₀.natDegree, Polynomial.monomial i ((h₀.coeff i).val : ZMod (p ^ M)) +
    Polynomial.X ^ h₀.natDegree

private lemma liftMonicPoly_monic {p M : ℕ} (hp : p.Prime) (hM : 1 ≤ M) {h₀ : (ZMod p)[X]} :
    (liftMonicPoly p M h₀).Monic := by
  have : NeZero (p ^ M) := ⟨pow_ne_zero M hp.ne_zero⟩
  have : Nontrivial (ZMod (p ^ M)) := ZMod.nontrivial_iff.mpr (by
    have h1 : 1 < p := hp.one_lt
    have h2 : p ≤ p ^ M := Nat.le_self_pow (by omega) p
    omega)
  have hlt : (∑ i ∈ Finset.range h₀.natDegree,
      Polynomial.monomial i ((h₀.coeff i).val : ZMod (p ^ M))).degree <
      (Polynomial.X ^ h₀.natDegree : (ZMod (p ^ M))[X]).degree := by
    rw [degree_X_pow]
    refine (degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro i hi
    rw [Finset.mem_range] at hi
    exact (degree_monomial_le _ _).trans_lt (WithBot.coe_lt_coe.mpr hi)
  exact (monic_X_pow h₀.natDegree).add_of_right hlt

private lemma liftMonicPoly_natDegree {p M : ℕ} (hp : p.Prime) (hM : 1 ≤ M)
    {h₀ : (ZMod p)[X]} :
    (liftMonicPoly p M h₀).natDegree = h₀.natDegree := by
  have : NeZero (p ^ M) := ⟨pow_ne_zero M hp.ne_zero⟩
  have : Nontrivial (ZMod (p ^ M)) := ZMod.nontrivial_iff.mpr (by
    have h1 : 1 < p := hp.one_lt
    have h2 : p ≤ p ^ M := Nat.le_self_pow (by omega) p
    omega)
  have hlt : (∑ i ∈ Finset.range h₀.natDegree,
      Polynomial.monomial i ((h₀.coeff i).val : ZMod (p ^ M))).degree <
      (Polynomial.X ^ h₀.natDegree : (ZMod (p ^ M))[X]).degree := by
    rw [degree_X_pow]
    refine (degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro i hi
    rw [Finset.mem_range] at hi
    exact (degree_monomial_le _ _).trans_lt (WithBot.coe_lt_coe.mpr hi)
  rw [liftMonicPoly, natDegree_add_eq_right_of_degree_lt hlt, natDegree_X_pow]

private lemma liftMonicPoly_map {p M : ℕ} (hp : p.Prime) (hM : 1 ≤ M)
    {h₀ : (ZMod p)[X]} (hh₀ : h₀.Monic) :
    (liftMonicPoly p M h₀).map (ZMod.castHom (dvd_pow_self p (by omega : M ≠ 0)) (ZMod p)) = h₀ := by
  have : Fact p.Prime := ⟨hp⟩
  ext i
  rw [Polynomial.coeff_map, liftMonicPoly, Polynomial.coeff_add, Polynomial.finsetSum_coeff,
    Polynomial.coeff_X_pow]
  simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  by_cases hi : i < h₀.natDegree
  · have hne : i ≠ h₀.natDegree := ne_of_lt hi
    simp only [hi, ↓reduceIte, hne, add_zero, map_natCast, ZMod.natCast_zmod_val]
  · by_cases heq : i = h₀.natDegree
    · subst heq
      simp [hh₀.leadingCoeff, map_one]
    · have hgt : h₀.natDegree < i := lt_of_le_of_ne (not_lt.mp hi) (Ne.symm heq)
      simp [hi, heq, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]

/-- Polynomial Taylor expansion of order 1: `h(x + δ) = h(x) + h'(x) * δ + δ ^ 2 * q`. -/
private lemma aeval_add_taylor {A : Type*} [CommRing A] (h : A[X]) (x δ : A) :
    ∃ q : A, h.eval (x + δ) = h.eval x + h.derivative.eval x * δ + δ ^ 2 * q := by
  induction h using Polynomial.induction_on' with
  | add f g ihf ihg =>
    rcases ihf with ⟨qf, hqf⟩
    rcases ihg with ⟨qg, hqg⟩
    refine ⟨qf + qg, ?_⟩
    simp only [Polynomial.eval_add, Polynomial.derivative_add]
    linear_combination hqf + hqg
  | monomial n a =>
    cases n with
    | zero =>
      refine ⟨0, ?_⟩
      simp only [Polynomial.eval_monomial, pow_zero, mul_one, Polynomial.derivative_monomial,
        Nat.cast_zero]
      ring
    | succ n =>
      have hbin : ∃ r : A,
          (x + δ) ^ (n + 1) = x ^ (n + 1) + ((n + 1 : ℕ) : A) * x ^ n * δ + δ ^ 2 * r := by
        rw [add_comm x δ, add_pow, Finset.sum_range_succ']
        simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero]
        rw [Finset.sum_range_succ']
        simp only [Nat.add_sub_cancel]
        have hch1 : Nat.choose (n + 1) 1 = n + 1 := Nat.choose_one_right (n + 1)
        rw [show Nat.choose (n + 1) (0 + 1) = n + 1 from hch1]
        refine ⟨∑ k ∈ Finset.range n,
            δ ^ k * x ^ (n + 1 - (k + 2)) * (Nat.choose (n + 1) (k + 2) : A), ?_⟩
        rw [Finset.mul_sum]
        have hrew : ∑ k ∈ Finset.range n,
            δ ^ (k + 1 + 1) * x ^ (n + 1 - (k + 1 + 1)) * (Nat.choose (n + 1) (k + 1 + 1) : A) =
            ∑ k ∈ Finset.range n,
              δ ^ 2 * (δ ^ k * x ^ (n + 1 - (k + 2)) * (Nat.choose (n + 1) (k + 2) : A)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have hpow : δ ^ (k + 1 + 1) = δ ^ 2 * δ ^ k := by ring
          rw [hpow]; ring
        rw [hrew]; ring
      rcases hbin with ⟨r, hr⟩
      refine ⟨a * r, ?_⟩
      simp only [Polynomial.eval_monomial, Polynomial.derivative_monomial, Nat.add_sub_cancel]
      rw [hr]
      push_cast
      ring

/- ### Part 3: Unramified local extension `S`, Teichmüller lifts, and Frobenius `σ` -/

/-- Package of the finite unramified local extension `S = AdjoinRoot h` over `ZMod (p ^ M)`
with residue field `F`, Frobenius `σ`, and `m` distinct `m`-th roots of unity. -/
private structure UnramifiedData (p M m : ℕ) (F : Type) [Field F] [Finite F] [CharP F p] where
  f : ℕ
  hf_pos : 0 < f
  hcardF : Nat.card F = p ^ f
  h : (ZMod (p ^ M))[X]
  hh_monic : h.Monic
  hh_deg : h.natDegree = f
  π : AdjoinRoot h →+* F
  hπ_surj : Function.Surjective π
  hπ_ker : ∀ x : AdjoinRoot h, π x = 0 ↔ (p : AdjoinRoot h) ∣ x
  hpM_zero : (p : AdjoinRoot h) ^ M = 0
  σ : AdjoinRoot h →+* AdjoinRoot h
  hσ_mod : ∀ x : AdjoinRoot h, π (σ x) = (π x) ^ p
  roots : List (AdjoinRoot h)
  hroots_len : roots.length = m
  hroots_mem : ∀ ω ∈ roots, ω ^ m = 1 ∧ σ ω = ω ^ p
  hroots_prod : (roots.map (fun ω => X - C ω)).prod = X ^ m - 1

private lemma isUnit_of_map_ne_zero {S F : Type*} [CommRing S] [Field F]
    {p M : ℕ} (hpM : (p : S) ^ M = 0) {π : S →+* F}
    (hker : ∀ x : S, π x = 0 ↔ (p : S) ∣ x) (hsurj : Function.Surjective π)
    {x : S} (hx : π x ≠ 0) : IsUnit x := by
  obtain ⟨y, hy⟩ := hsurj (π x)⁻¹
  have h1 : π (1 - x * y) = 0 := by
    rw [map_sub, map_one, map_mul, hy, mul_inv_cancel₀ hx, sub_self]
  have hdvd : (p : S) ∣ 1 - x * y := (hker _).mp h1
  have hu : IsUnit (x * y) := isUnit_of_one_sub_dvd hpM hdvd
  exact isUnit_of_mul_isUnit_left hu

/-- Newton/Hensel lifting of a simple root modulo `p` to an exact root in `S`. -/
private lemma exists_hensel_root {S F : Type*} [CommRing S] [Field F]
    {p M : ℕ} (hpM : (p : S) ^ M = 0) {π : S →+* F}
    (hker : ∀ x : S, π x = 0 ↔ (p : S) ∣ x) (hsurj : Function.Surjective π)
    (P : S[X]) (x₀ : S) (h0 : π (P.eval x₀) = 0) (h0' : π (P.derivative.eval x₀) ≠ 0) :
    ∃ x : S, P.eval x = 0 ∧ π x = π x₀ := by
  have hstep : ∀ n : ℕ, ∃ x : S, (p : S) ^ (n + 1) ∣ P.eval x ∧ π x = π x₀ := by
    intro n
    induction n with
    | zero =>
      exact ⟨x₀, by rw [pow_one]; exact (hker _).mp h0, rfl⟩
    | succ n ih =>
      rcases ih with ⟨x, hpx, hπx⟩
      have hderiv_ne : π (P.derivative.eval x) ≠ 0 := by
        have heq : π (P.derivative.eval x) = π (P.derivative.eval x₀) := by
          rw [← Polynomial.eval₂_id, ← Polynomial.eval₂_id, Polynomial.hom_eval₂,
            Polynomial.hom_eval₂, hπx]
        rw [heq]
        exact h0'
      have hu : IsUnit (P.derivative.eval x) := isUnit_of_map_ne_zero hpM hker hsurj hderiv_ne
      rcases hu.exists_right_inv with ⟨u, hu_inv⟩
      let δ : S := -(u * P.eval x)
      rcases aeval_add_taylor P x δ with ⟨q, hq⟩
      refine ⟨x + δ, ?_, ?_⟩
      · rw [hq]
        have hlin : P.eval x + P.derivative.eval x * δ = 0 := by
          dsimp [δ]
          have h1 : P.derivative.eval x * -(u * P.eval x) =
              -(P.derivative.eval x * u) * P.eval x := by ring
          rw [h1, hu_inv]
          ring
        rw [hlin, zero_add]
        rcases hpx with ⟨c, hc⟩
        have hδ : δ = (p : S) ^ (n + 1) * (-(u * c)) := by
          dsimp [δ]; rw [hc]; ring
        rw [hδ, mul_pow, ← pow_mul]
        have hexp : n + 2 ≤ (n + 1) * 2 := by omega
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow (p : S) hexp) _) _
      · rw [map_add, hπx]
        have hπev : π (P.eval x) = 0 := by
          rw [hker]
          exact (dvd_pow_self (p : S) (Nat.succ_ne_zero n)).trans hpx
        simp [δ, hπev]
  rcases hstep M with ⟨x, hpx, hπx⟩
  refine ⟨x, ?_, hπx⟩
  rcases hpx with ⟨c, hc⟩
  rw [hc, pow_succ, hpM, zero_mul, zero_mul]

/-- If `L : List S` consists of roots of `P : S[X]` whose pairwise differences are units,
then `∏_{ω ∈ L} (X - C ω)` divides `P`. -/
private lemma list_prod_X_sub_C_dvd {S : Type*} [CommRing S] (P : S[X]) :
    ∀ (L : List S), (∀ ω ∈ L, P.eval ω = 0) →
      L.Pairwise (fun a b => IsUnit (a - b)) →
      (L.map (fun ω => X - C ω)).prod ∣ P
  | [], _, _ => by simp
  | a :: rest, hroots, hpair => by
    rw [List.pairwise_cons] at hpair
    have hrest_dvd : (rest.map (fun ω => X - C ω)).prod ∣ P :=
      list_prod_X_sub_C_dvd P rest (fun ω hω => hroots ω (List.mem_cons_of_mem a hω)) hpair.2
    rcases hrest_dvd with ⟨Q, hQ⟩
    have hPa : P.eval a = 0 := hroots a (List.mem_cons_self ..)
    rw [hQ, Polynomial.eval_mul] at hPa
    have hprod_unit : IsUnit ((rest.map (fun ω => X - C ω)).prod.eval a) := by
      rw [Polynomial.eval_list_prod]
      have hmap : (rest.map (fun ω => X - C ω)).map (Polynomial.eval a) =
          rest.map (fun ω => a - ω) := by
        rw [List.map_map]
        refine List.map_congr_left fun ω _ => ?_
        simp
      rw [hmap]
      have hprod_aux : ∀ L : List S, (∀ ω ∈ L, IsUnit (a - ω)) →
          IsUnit (L.map (fun ω => a - ω)).prod := by
        intro L hL
        induction L with
        | nil => simp
        | cons c cs ih =>
          simp only [List.map_cons, List.prod_cons]
          exact (hL c (List.mem_cons_self ..)).mul
            (ih (fun ω hω => hL ω (List.mem_cons_of_mem c hω)))
      exact hprod_aux rest hpair.1
    have hQa : Q.eval a = 0 := by
      rcases hprod_unit.exists_left_inv with ⟨u, hu⟩
      have h1 := congrArg (fun z => u * z) hPa
      rw [mul_zero, ← mul_assoc, hu, one_mul] at h1
      exact h1
    have hdvdQ : X - C a ∣ Q := Polynomial.dvd_iff_isRoot.mpr hQa
    rcases hdvdQ with ⟨R, hR⟩
    refine ⟨R, ?_⟩
    simp only [List.map_cons, List.prod_cons]
    rw [hQ, hR]
    ring

/-- Construction of `UnramifiedData p M m` for any prime `p`, `1 ≤ M`, `0 < m`, `p ∤ m`. -/
private lemma exists_unramifiedData {p M m : ℕ} (hp : p.Prime) (hM : 1 ≤ M)
    (hm : 0 < m) (hpm : ¬ p ∣ m) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F) (_ : CharP F p), Nonempty (UnramifiedData p M m F) := by
  have : Fact p.Prime := ⟨hp⟩
  let F := (X ^ m - 1 : (ZMod p)[X]).SplittingField
  have : Finite F := Module.finite_of_finite (ZMod p)
  have hf_pos : 0 < Module.finrank (ZMod p) F := Module.finrank_pos
  let f := Module.finrank (ZMod p) F
  have hcardF : Nat.card F = p ^ f := by
    let b := Module.finBasis (ZMod p) F
    rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  obtain ⟨α, hα⟩ := Field.exists_primitive_element (ZMod p) F
  let h₀ : (ZMod p)[X] := minpoly (ZMod p) α
  have hh₀_monic : h₀.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral α)
  have hh₀_irred : Irreducible h₀ := minpoly.irreducible (Algebra.IsIntegral.isIntegral α)
  have hh₀_deg : h₀.natDegree = f := by
    have h1 := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := ZMod p) α)
    rw [hα, IntermediateField.finrank_top'] at h1
    exact h1.symm
  let h : (ZMod (p ^ M))[X] := liftMonicPoly p M h₀
  have hh_monic : h.Monic := liftMonicPoly_monic hp hM
  have hh_deg : h.natDegree = f := (liftMonicPoly_natDegree hp hM).trans hh₀_deg
  let castMod : ZMod (p ^ M) →+* ZMod p :=
    ZMod.castHom (dvd_pow_self p (by omega : M ≠ 0)) (ZMod p)
  have hh_map : h.map castMod = h₀ := liftMonicPoly_map hp hM hh₀_monic
  let baseToF : ZMod (p ^ M) →+* F := (algebraMap (ZMod p) F).comp castMod
  have hα_root : Polynomial.eval₂ baseToF α h = 0 := by
    change Polynomial.eval₂ ((algebraMap (ZMod p) F).comp castMod) α h = 0
    rw [← Polynomial.eval₂_map, hh_map, ← Polynomial.aeval_def]
    exact minpoly.aeval (ZMod p) α
  let S := AdjoinRoot h
  let π : S →+* F := AdjoinRoot.lift baseToF α hα_root
  have hπ_of : ∀ c : ZMod (p ^ M), π (AdjoinRoot.of h c) = baseToF c := fun c =>
    AdjoinRoot.lift_of hα_root
  have hπ_root : π (AdjoinRoot.root h) = α := AdjoinRoot.lift_root hα_root
  -- PowerBasis of F over ZMod p given by α
  let pbF : PowerBasis (ZMod p) F :=
    (IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := ZMod p) α)).map
      (IntermediateField.topEquiv.symm.trans (IntermediateField.equivOfEq hα.symm)).symm
  have hpbF_gen : pbF.gen = α := rfl
  have hpbF_dim : pbF.dim = f := by
    rw [← hh₀_deg]
    exact IntermediateField.adjoin.powerBasis_dim (Algebra.IsIntegral.isIntegral (R := ZMod p) α)
  -- PowerBasis of S over ZMod (p ^ M)
  let pbS := AdjoinRoot.powerBasis' hh_monic
  have hpbS_dim : pbS.dim = f := (AdjoinRoot.powerBasis'_dim hh_monic).trans hh_deg
  have hπ_surj : Function.Surjective π := by
    intro z
    let v := pbF.basis.equivFun z
    let s : S := ∑ i : Fin pbF.dim, AdjoinRoot.of h ((v i).val : ZMod (p ^ M)) *
      (AdjoinRoot.root h) ^ (i : ℕ)
    refine ⟨s, ?_⟩
    dsimp [s]
    rw [map_sum]
    have hterm : ∀ i : Fin pbF.dim,
        π (AdjoinRoot.of h ((v i).val : ZMod (p ^ M)) * (AdjoinRoot.root h) ^ (i : ℕ)) =
        v i • pbF.basis i := by
      intro i
      rw [map_mul, map_pow, hπ_of, hπ_root]
      have hcast : castMod ((v i).val : ZMod (p ^ M)) = v i := by
        rw [map_natCast, ZMod.natCast_zmod_val]
      change algebraMap (ZMod p) F (castMod ((v i).val : ZMod (p ^ M))) * α ^ (i : ℕ) =
        v i • pbF.basis i
      rw [hcast, Algebra.smul_def, pbF.basis_eq_pow, hpbF_gen]
    simp_rw [hterm]
    exact pbF.basis.sum_equivFun z
  have hπ_ker : ∀ x : S, π x = 0 ↔ (p : S) ∣ x := by
    intro x
    constructor
    · intro hx
      let w := pbS.basis.equivFun x
      have hx_sum : ∑ i : Fin pbS.dim, w i • pbS.basis i = x := pbS.basis.sum_equivFun x
      have hπ_sum : ∑ i : Fin pbS.dim, castMod (w i) • α ^ (i : ℕ) = 0 := by
        rw [← hx, ← hx_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pbS.basis_eq_pow]
        have hsmul : w i • pbS.gen ^ (i : ℕ) = AdjoinRoot.of h (w i) * (AdjoinRoot.root h) ^ (i : ℕ) := by
          rw [Algebra.smul_def]; rfl
        rw [hsmul, map_mul, map_pow, hπ_of, hπ_root, Algebra.smul_def]
        rfl
      -- Transfer via Fin.cast from pbS.dim to pbF.dim
      let eDim : Fin pbS.dim ≃ Fin pbF.dim := finCongr (hpbS_dim.trans hpbF_dim.symm)
      have hlin : ∑ j : Fin pbF.dim, castMod (w (eDim.symm j)) • pbF.basis j = 0 := by
        rw [← eDim.sum_comp]
        convert hπ_sum using 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [eDim.symm_apply_apply, pbF.basis_eq_pow, hpbF_gen]
        rfl
      have hall0 : ∀ i : Fin pbS.dim, castMod (w i) = 0 := by
        intro i
        have hli := linearIndependent_iff'.mp pbF.basis.linearIndependent Finset.univ
          (fun j => castMod (w (eDim.symm j))) hlin (eDim i) (Finset.mem_univ _)
        rwa [eDim.symm_apply_apply] at hli
      rw [← hx_sum]
      refine Finset.dvd_sum fun i _ => ?_
      have hdvd_val : p ∣ (w i).val := by
        have h0 := hall0 i
        have h1 : ((w i).val : ZMod p) = 0 := by
          have : castMod ((w i).val : ZMod (p ^ M)) = castMod (w i) := by
            rw [ZMod.natCast_zmod_val]
          rw [← this, map_natCast] at h0
          exact h0
        exact (ZMod.natCast_eq_zero_iff (w i).val p).mp h1
      rcases hdvd_val with ⟨c, hc⟩
      have hwi : w i = (p : ZMod (p ^ M)) * (c : ZMod (p ^ M)) := by
        have h1 : ((w i).val : ZMod (p ^ M)) = w i := ZMod.natCast_zmod_val (w i)
        rw [← h1, hc, Nat.cast_mul]
      rw [hwi, mul_smul]
      have hps : ((p : ZMod (p ^ M)) • ((c : ZMod (p ^ M)) • pbS.basis i)) =
          (p : S) * ((c : ZMod (p ^ M)) • pbS.basis i) := by
        rw [Algebra.smul_def, map_natCast]
      rw [hps]
      exact dvd_mul_right _ _
    · rintro ⟨c, rfl⟩
      rw [map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]
  have hpM_zero : (p : S) ^ M = 0 := by
    have h1 : ((p ^ M : ℕ) : ZMod (p ^ M)) = 0 := ZMod.natCast_self (p ^ M)
    have h2 := congrArg (AdjoinRoot.of h) h1
    rw [map_natCast, map_zero, Nat.cast_pow] at h2
    exact h2
  -- Frobenius lift σ : S →+* S
  let hS : S[X] := h.map (AdjoinRoot.of h)
  have hS_eval_π : ∀ x : S, π (hS.eval x) = h₀.aeval (π x) := by
    intro x
    change π (Polynomial.eval x (h.map (AdjoinRoot.of h))) = Polynomial.aeval (π x) h₀
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, Polynomial.aeval_def]
    have hcomp : π.comp (AdjoinRoot.of h) = baseToF := by
      ext c; exact hπ_of c
    rw [hcomp, ← hh_map, Polynomial.eval₂_map]
  have hS_deriv_π : ∀ x : S, π (hS.derivative.eval x) = h₀.derivative.aeval (π x) := by
    intro x
    have hd : hS.derivative = h.derivative.map (AdjoinRoot.of h) := Polynomial.derivative_map h _
    rw [hd, Polynomial.eval_map, Polynomial.hom_eval₂, Polynomial.aeval_def]
    have hcomp : π.comp (AdjoinRoot.of h) = baseToF := by
      ext c; exact hπ_of c
    rw [hcomp, ← hh_map, Polynomial.derivative_map, Polynomial.eval₂_map]
  have hαp_root : π (hS.eval ((AdjoinRoot.root h) ^ p)) = 0 := by
    rw [hS_eval_π, map_pow, hπ_root]
    have h1 : h₀.aeval (α ^ p) = (h₀.aeval α) ^ p := by
      have hcomp : (frobenius F p).comp (algebraMap (ZMod p) F) = algebraMap (ZMod p) F := by
        ext c
        rw [RingHom.comp_apply, frobenius_def, ← map_pow, ZMod.pow_card c]
      rw [Polynomial.aeval_def, Polynomial.aeval_def]
      symm
      rw [← frobenius_def (R := F) (p := p), Polynomial.hom_eval₂, hcomp, frobenius_def]
    rw [h1, minpoly.aeval, zero_pow hp.ne_zero]
  have hαp_deriv : π (hS.derivative.eval ((AdjoinRoot.root h) ^ p)) ≠ 0 := by
    rw [hS_deriv_π, map_pow, hπ_root]
    have h1 : h₀.derivative.aeval (α ^ p) = (h₀.derivative.aeval α) ^ p := by
      have hcomp : (frobenius F p).comp (algebraMap (ZMod p) F) = algebraMap (ZMod p) F := by
        ext c
        rw [RingHom.comp_apply, frobenius_def, ← map_pow, ZMod.pow_card c]
      rw [Polynomial.aeval_def, Polynomial.aeval_def]
      symm
      rw [← frobenius_def (R := F) (p := p), Polynomial.hom_eval₂, hcomp, frobenius_def]
    rw [h1]
    have hsep : h₀.Separable := PerfectField.separable_of_irreducible hh₀_irred
    have hne : h₀.derivative.aeval α ≠ 0 := by
      intro h0
      have hcop : IsCoprime h₀ h₀.derivative := hsep
      rcases hcop with ⟨a, b, hab⟩
      have hev := congrArg (Polynomial.aeval α) hab
      rw [map_add, map_mul, map_mul, minpoly.aeval, h0, mul_zero, mul_zero, add_zero, map_one] at hev
      exact zero_ne_one hev
    exact pow_ne_zero p hne
  obtain ⟨γ₁, hγ₁_root, hγ₁_π⟩ :=
    exists_hensel_root hpM_zero hπ_ker hπ_surj hS ((AdjoinRoot.root h) ^ p) hαp_root hαp_deriv
  have hγ₁_eval2 : Polynomial.eval₂ (AdjoinRoot.of h) γ₁ h = 0 := by
    rwa [← Polynomial.eval_map]
  let σ : S →+* S := AdjoinRoot.lift (AdjoinRoot.of h) γ₁ hγ₁_eval2
  have hσ_mod : ∀ x : S, π (σ x) = (π x) ^ p := by
    intro x
    induction x using AdjoinRoot.induction_on with
    | ih q =>
      have h1 : σ (AdjoinRoot.mk h q) = Polynomial.eval₂ (AdjoinRoot.of h) γ₁ q :=
        AdjoinRoot.lift_mk hγ₁_eval2 q
      have h2 : π (AdjoinRoot.mk h q) = Polynomial.eval₂ baseToF α q :=
        AdjoinRoot.lift_mk hα_root q
      rw [h1, h2, Polynomial.hom_eval₂, hγ₁_π, map_pow, hπ_root]
      have hcomp1 : π.comp (AdjoinRoot.of h) = baseToF := by ext c; exact hπ_of c
      have hcomp2 : (frobenius F p).comp baseToF = baseToF := by
        ext c
        change (algebraMap (ZMod p) F (castMod c)) ^ p = algebraMap (ZMod p) F (castMod c)
        rw [← map_pow, ZMod.pow_card]
      rw [hcomp1]
      symm
      rw [← frobenius_def (R := F) (p := p), Polynomial.hom_eval₂, hcomp2, frobenius_def]
  -- Teichmüller roots of X ^ m - 1 in S
  let P_F : F[X] := X ^ m - 1
  have hPF_eq : P_F = (X ^ m - 1 : (ZMod p)[X]).map (algebraMap (ZMod p) F) := by
    simp [P_F]
  have hPF_splits : P_F.Splits := by
    rw [hPF_eq]
    exact Polynomial.SplittingField.splits (X ^ m - 1 : (ZMod p)[X])
  have hPF_sep : P_F.Separable := by
    have hmF : (m : F) ≠ 0 := by
      intro h0
      exact hpm ((CharP.cast_eq_zero_iff F p m).mp h0)
    have hd : P_F.derivative = C (m : F) * X ^ (m - 1) := by
      dsimp [P_F]
      rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_one,
        sub_zero]
    rw [Polynomial.Separable]
    refine ⟨-1, C (m : F)⁻¹ * X, ?_⟩
    rw [hd]
    have hXm : X * X ^ (m - 1) = (X ^ m : F[X]) := by
      rw [← pow_succ', Nat.sub_add_cancel hm]
    calc
      -1 * (X ^ m - 1) + C (m : F)⁻¹ * X * (C (m : F) * X ^ (m - 1))
          = -X ^ m + 1 + C ((m : F)⁻¹ * (m : F)) * (X * X ^ (m - 1)) := by
            rw [map_mul]; ring
      _ = 1 := by rw [inv_mul_cancel₀ hmF, map_one, hXm]; ring
  have hPF_nodup : P_F.roots.Nodup := Polynomial.nodup_roots hPF_sep
  have hPF_card : P_F.roots.card = m := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hPF_splits]
    simpa [P_F] using Polynomial.natDegree_X_pow_sub_C (n := m) (r := (1 : F))
  obtain ⟨L₀, hL₀⟩ := Quotient.exists_rep P_F.roots
  have hL₀_coe : (L₀ : Multiset F) = P_F.roots := hL₀
  have hL₀_nodup : L₀.Nodup := by
    rw [← Multiset.coe_nodup, hL₀_coe]
    exact hPF_nodup
  have hL₀_len : L₀.length = m := by
    rw [← Multiset.coe_card, hL₀_coe]
    exact hPF_card
  have hL₀_root : ∀ a ∈ L₀, a ^ m = 1 := by
    intro a ha
    have ha' : a ∈ P_F.roots := by rw [← hL₀_coe]; exact ha
    have his : P_F.IsRoot a := Polynomial.isRoot_of_mem_roots ha'
    simpa [P_F, sub_eq_zero] using his
  -- Teichmüller lift τ : F → S
  have hpowF : ∀ a : F, a ^ (p ^ f) = a := by
    intro a
    by_cases ha : a = 0
    · rw [ha, zero_pow (pow_ne_zero f hp.ne_zero)]
    · have h1 : a ^ (Nat.card F - 1) = 1 := by
        let _ : Fintype F := Fintype.ofFinite F
        rw [Nat.card_eq_fintype_card]
        exact FiniteField.pow_card_sub_one_eq_one a ha
      have hpos : 1 ≤ p ^ f := Nat.one_le_pow f p hp.pos
      have h2 : a ^ (p ^ f) = a ^ (p ^ f - 1) * a := by
        rw [← pow_succ, Nat.sub_add_cancel hpos]
      rw [h2, ← hcardF, h1, one_mul]
  have hpowF_mul : ∀ (n : ℕ) (a : F), a ^ (p ^ (f * n)) = a := by
    intro n a
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, pow_add, pow_mul, ih, hpowF]
  have hπ_surj' := hπ_surj
  choose lift hlift using hπ_surj'
  let τ : F → S := fun a => (lift a) ^ (p ^ (f * M))
  have hτ_π : ∀ a : F, π (τ a) = a := by
    intro a
    dsimp [τ]
    rw [map_pow, hlift, hpowF_mul M a]
  have hτ_pow_m : ∀ a : F, a ^ m = 1 → (τ a) ^ m = 1 := by
    intro a ha
    dsimp [τ]
    rw [← pow_mul, mul_comm (p ^ (f * M)) m, pow_mul]
    have h1 : π ((lift a) ^ m - 1) = 0 := by
      rw [map_sub, map_pow, hlift, map_one, ha, sub_self]
    have hdvd : (p : S) ∣ (lift a) ^ m - 1 := (hπ_ker _).mp h1
    have h2 : (p : S) ^ (f * M + 1) ∣ (1 + ((lift a) ^ m - 1)) ^ (p ^ (f * M)) - 1 :=
      pow_prime_pow_sub_one_dvd hp (f * M) hdvd
    rw [add_sub_cancel] at h2
    have hle : M ≤ f * M + 1 := by
      have : M ≤ f * M := Nat.le_mul_of_pos_left M hf_pos
      omega
    have hzero : (p : S) ^ (f * M + 1) = 0 := by
      rcases pow_dvd_pow (p : S) hle with ⟨t, ht⟩
      rw [ht, hpM_zero, zero_mul]
    rw [hzero, zero_dvd_iff, sub_eq_zero] at h2
    exact h2
  have hτ_σ : ∀ a : F, σ (τ a) = (τ a) ^ p := by
    intro a
    dsimp [τ]
    rw [map_pow, ← pow_mul, mul_comm (p ^ (f * M)) p]
    have h1 : π (σ (lift a) - (lift a) ^ p) = 0 := by
      rw [map_sub, hσ_mod, map_pow, sub_self]
    have hdvd : (p : S) ∣ σ (lift a) - (lift a) ^ p := (hπ_ker _).mp h1
    have h2 := pow_prime_pow_sub_pow_dvd hp (f * M) hdvd
    have hle : M ≤ f * M + 1 := by
      have : M ≤ f * M := Nat.le_mul_of_pos_left M hf_pos
      omega
    have hzero : (p : S) ^ (f * M + 1) = 0 := by
      rcases pow_dvd_pow (p : S) hle with ⟨t, ht⟩
      rw [ht, hpM_zero, zero_mul]
    rw [hzero, zero_dvd_iff, sub_eq_zero, ← pow_mul] at h2
    exact h2
  let roots : List S := L₀.map τ
  have hroots_pair : roots.Pairwise (fun x y => IsUnit (x - y)) := by
    dsimp [roots]
    rw [List.pairwise_map]
    refine hL₀_nodup.imp fun {a b} hab => ?_
    apply isUnit_of_map_ne_zero hpM_zero hπ_ker hπ_surj
    rw [map_sub, hτ_π, hτ_π]
    exact sub_ne_zero.mpr hab
  have hroots_dvd : (roots.map (fun ω => X - C ω)).prod ∣ (X ^ m - 1 : S[X]) := by
    refine list_prod_X_sub_C_dvd (X ^ m - 1) roots (fun ω hω => ?_) hroots_pair
    rcases List.mem_map.mp hω with ⟨a, ha, rfl⟩
    simp [hτ_pow_m a (hL₀_root a ha)]
  have hNontrivS : Nontrivial S := by
    refine ⟨⟨0, 1, fun h01 => ?_⟩⟩
    have h := congrArg π h01
    rw [map_zero, map_one] at h
    exact zero_ne_one h
  have hprod_monic_deg : ∀ L : List S,
      (L.map (fun ω => X - C ω)).prod.Monic ∧ (L.map (fun ω => X - C ω)).prod.natDegree = L.length := by
    intro L
    induction L with
    | nil => simp [Polynomial.monic_one]
    | cons ω rest ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      have h1 : (X - C ω).Monic := Polynomial.monic_X_sub_C ω
      refine ⟨h1.mul ih.1, ?_⟩
      rw [h1.natDegree_mul' ih.1.ne_zero, Polynomial.natDegree_X_sub_C, ih.2, add_comm]
  have hprod_monic : (roots.map (fun ω => X - C ω)).prod.Monic := (hprod_monic_deg roots).1
  have hprod_deg : (roots.map (fun ω => X - C ω)).prod.natDegree = m := by
    rw [(hprod_monic_deg roots).2]
    simp [roots, hL₀_len]
  have hroots_prod : (roots.map (fun ω => X - C ω)).prod = X ^ m - 1 := by
    rcases hroots_dvd with ⟨Q, hQ⟩
    have hXm_monic : (X ^ m - 1 : S[X]).Monic := by
      simpa using Polynomial.monic_X_pow_sub_C (1 : S) hm.ne'
    have hQne : Q ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hQ
      exact hXm_monic.ne_zero hQ
    have hQ_monic : Q.Monic := by
      have hlc := congrArg Polynomial.leadingCoeff hQ
      have hmul_lc : ((roots.map (fun ω => X - C ω)).prod * Q).leadingCoeff = Q.leadingCoeff := by
        rw [Polynomial.leadingCoeff_mul', hprod_monic.leadingCoeff, one_mul]
        rw [hprod_monic.leadingCoeff, one_mul]
        exact Polynomial.leadingCoeff_ne_zero.mpr hQne
      rw [hXm_monic.leadingCoeff, hmul_lc] at hlc
      exact hlc.symm
    have hdeg_eq : (X ^ m - 1 : S[X]).natDegree = m := by
      simpa using Polynomial.natDegree_X_pow_sub_C (n := m) (r := (1 : S))
    have hQ_deg : Q.natDegree = 0 := by
      have hd := congrArg Polynomial.natDegree hQ
      rw [hdeg_eq, hprod_monic.natDegree_mul' hQ_monic.ne_zero, hprod_deg] at hd
      omega
    have hQ_one : Q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hQ_monic hQ_deg
    rw [hQ, hQ_one, mul_one]
  exact ⟨F, inferInstance, inferInstance, inferInstance, ⟨{
    f := f
    hf_pos := hf_pos
    hcardF := hcardF
    h := h
    hh_monic := hh_monic
    hh_deg := hh_deg
    π := π
    hπ_surj := hπ_surj
    hπ_ker := hπ_ker
    hpM_zero := hpM_zero
    σ := σ
    hσ_mod := hσ_mod
    roots := roots
    hroots_len := by simp [roots, hL₀_len]
    hroots_mem := fun ω hω => by
      rcases List.mem_map.mp hω with ⟨a, ha, rfl⟩
      exact ⟨hτ_pow_m a (hL₀_root a ha), hτ_σ a⟩
    hroots_prod := hroots_prod
  }⟩⟩

/- ### Part 4: Local quotient cardinality bounds at `p = 2` and `p = 3` -/

private lemma card_S_quot_p_pow {p M m : ℕ} {F : Type} [Field F] [Finite F] [CharP F p]
    (D : UnramifiedData p M m F) (e : ℕ) :
    let S := AdjoinRoot D.h
    Finite (S ⧸ Ideal.span {(p : S) ^ e}) ∧
      Nat.card (S ⧸ Ideal.span {(p : S) ^ e}) ∣ p ^ (D.f * e) := by
  intro S
  induction e with
  | zero =>
    have htop : Ideal.span ({(p : S) ^ 0} : Set S) = ⊤ := by
      rw [pow_zero]; exact Ideal.span_singleton_one
    have : Subsingleton (S ⧸ Ideal.span ({(p : S) ^ 0} : Set S)) :=
      Ideal.Quotient.subsingleton_iff.mpr htop
    exact ⟨Finite.of_subsingleton, by simp⟩
  | succ e ih =>
    have hfin1 : Finite (S ⧸ Ideal.span {(p : S)}) := by
      let eF : S ⧸ Ideal.span {(p : S)} →+* F :=
        Ideal.Quotient.lift _ D.π (fun x hx => by
          rw [Ideal.mem_span_singleton] at hx
          exact (D.hπ_ker x).mpr hx)
      have hinj : Function.Injective eF := by
        rw [injective_iff_map_eq_zero]
        intro z hz
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
        change D.π x = 0 at hz
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        exact (D.hπ_ker x).mp hz
      exact Finite.of_injective eF hinj
    have hcard1 : Nat.card (S ⧸ Ideal.span {(p : S)}) = p ^ D.f := by
      let eF : S ⧸ Ideal.span {(p : S)} →+* F :=
        Ideal.Quotient.lift _ D.π (fun x hx => by
          rw [Ideal.mem_span_singleton] at hx
          exact (D.hπ_ker x).mpr hx)
      have hsurj : Function.Surjective eF := fun y => by
        obtain ⟨x, rfl⟩ := D.hπ_surj y
        exact ⟨Ideal.Quotient.mk _ x, rfl⟩
      have hinj : Function.Injective eF := by
        rw [injective_iff_map_eq_zero]
        intro z hz
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
        change D.π x = 0 at hz
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        exact (D.hπ_ker x).mp hz
      rw [Nat.card_congr (Equiv.ofBijective eF ⟨hinj, hsurj⟩), D.hcardF]
    have hsup1 : Ideal.span {(p : S) ^ (e + 1)} ⊔ Ideal.span {(p : S) ^ e} =
        Ideal.span {(p : S) ^ e} := by
      refine sup_eq_right.mpr ?_
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      exact pow_dvd_pow (p : S) (Nat.le_succ e)
    have hsup2 : Ideal.span {(p : S) ^ (e + 1)} ⊔ Ideal.span {(p : S)} =
        Ideal.span {(p : S)} := by
      refine sup_eq_right.mpr ?_
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      exact dvd_pow_self (p : S) (Nat.succ_ne_zero e)
    have : Finite (S ⧸ (Ideal.span {(p : S) ^ (e + 1)} ⊔ Ideal.span {(p : S) ^ e})) := by
      rw [hsup1]; exact ih.1
    have : Finite (S ⧸ (Ideal.span {(p : S) ^ (e + 1)} ⊔ Ideal.span {(p : S)})) := by
      rw [hsup2]; exact hfin1
    have hmem : (p : S) ^ e * (p : S) ∈ Ideal.span {(p : S) ^ (e + 1)} := by
      rw [← pow_succ]; exact Ideal.subset_span rfl
    have ⟨hfin, hdvd⟩ := card_quotient_dvd_mul (Ideal.span {(p : S) ^ (e + 1)})
      ((p : S) ^ e) (p : S) hmem
    rw [hsup1, hsup2, hcard1] at hdvd
    refine ⟨hfin, hdvd.trans ?_⟩
    rw [Nat.mul_succ, pow_add]
    exact mul_dvd_mul_right ih.2 (p ^ D.f)

/-- `Nat.card (S[X] ⧸ (I ⊔ span {C (p ^ e)}))` divides `p ^ (f * e * Φ.natDegree)` when monic `Φ ∈ I`. -/
private lemma card_poly_quot_monic_p_pow {p M m : ℕ} {F : Type} [Field F] [Finite F] [CharP F p]
    (D : UnramifiedData p M m F)
    {I : Ideal (AdjoinRoot D.h)[X]} {Φ : (AdjoinRoot D.h)[X]} (hΦ : Φ.Monic) (hΦI : Φ ∈ I)
    (e : ℕ) (hpe : C ((p : AdjoinRoot D.h) ^ e) ∈ I) :
    Finite ((AdjoinRoot D.h)[X] ⧸ I) ∧
      Nat.card ((AdjoinRoot D.h)[X] ⧸ I) ∣ p ^ (D.f * e * Φ.natDegree) := by
  let S := AdjoinRoot D.h
  have ⟨hfinSe, hdvdSe⟩ := card_S_quot_p_pow D e
  let S_e := S ⧸ Ideal.span {(p : S) ^ e}
  have : Finite S_e := hfinSe
  let mkSe : S →+* S_e := Ideal.Quotient.mk _
  let Φe : S_e[X] := Φ.map mkSe
  have hΦe_monic : Φe.Monic := hΦ.map mkSe
  have hΦe_deg : Φe.natDegree ≤ Φ.natDegree := Polynomial.natDegree_map_le
  -- Build surjective ring hom S_e[X] ⧸ span {Φe} →+* S[X] ⧸ I
  let baseToQ : S_e →+* S[X] ⧸ I :=
    Ideal.Quotient.lift _ ((Ideal.Quotient.mk I).comp Polynomial.C) (fun x hx => by
      rw [Ideal.mem_span_singleton] at hx
      rcases hx with ⟨c, rfl⟩
      change Ideal.Quotient.mk I (C ((p : S) ^ e * c)) = 0
      rw [map_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right _ I hpe)
  let polyToQ : S_e[X] →+* S[X] ⧸ I :=
    Polynomial.eval₂RingHom baseToQ (Ideal.Quotient.mk I X)
  have hpolyToQ_map : ∀ g : S[X], polyToQ (g.map mkSe) = Ideal.Quotient.mk I g := by
    intro g
    dsimp [polyToQ]
    rw [Polynomial.eval₂_map]
    have hcomp : baseToQ.comp mkSe = (Ideal.Quotient.mk I).comp Polynomial.C :=
      RingHom.ext fun _ => rfl
    rw [hcomp]
    induction g using Polynomial.induction_on' with
    | add a b iha ihb => rw [Polynomial.eval₂_add, map_add, iha, ihb]
    | monomial n a =>
      rw [Polynomial.eval₂_monomial, RingHom.comp_apply, ← map_pow, ← map_mul,
        ← Polynomial.C_mul_X_pow_eq_monomial]
  have hkerΦ : ∀ g ∈ Ideal.span ({Φe} : Set S_e[X]), polyToQ g = 0 := by
    intro g hg
    rw [Ideal.mem_span_singleton] at hg
    rcases hg with ⟨q, rfl⟩
    rw [map_mul, hpolyToQ_map Φ, Ideal.Quotient.eq_zero_iff_mem.mpr hΦI, zero_mul]
  let surjMap : S_e[X] ⧸ Ideal.span {Φe} →+* S[X] ⧸ I :=
    Ideal.Quotient.lift _ polyToQ hkerΦ
  have hsurj : Function.Surjective surjMap := by
    intro z
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective z
    refine ⟨Ideal.Quotient.mk _ (g.map mkSe), ?_⟩
    exact hpolyToQ_map g
  have ⟨hfinDom, hcardDom⟩ := card_adjoinRoot_monic hΦe_monic
  have : Finite (S_e[X] ⧸ Ideal.span {Φe}) := hfinDom
  refine ⟨Finite.of_surjective surjMap hsurj, ?_⟩
  have hdvd1 := AddSubgroup.card_dvd_of_surjective surjMap.toAddMonoidHom hsurj
  rw [hcardDom] at hdvd1
  refine hdvd1.trans ?_
  have hdvd2 : (Nat.card S_e) ^ Φe.natDegree ∣ (p ^ (D.f * e)) ^ Φe.natDegree :=
    pow_dvd_pow_of_dvd hdvdSe _
  rw [← pow_mul] at hdvd2
  exact hdvd2.trans (pow_dvd_pow p (Nat.mul_le_mul_left (D.f * e) hΦe_deg))

/-- If `C p ∈ I` and `Q ∈ I` satisfies `Q.map D.π = C u * ψ` with `u ≠ 0` and `ψ` monic in `F[X]`,
then `Nat.card (S[X] ⧸ I) ∣ p ^ (D.f * ψ.natDegree)`. -/
private lemma card_poly_quot_mod_p_of_monic {p M m : ℕ} {F : Type} [Field F] [Finite F] [CharP F p]
    (D : UnramifiedData p M m F)
    {I : Ideal (AdjoinRoot D.h)[X]} (hpI : C (p : AdjoinRoot D.h) ∈ I)
    {Q : (AdjoinRoot D.h)[X]} (hQI : Q ∈ I) {u : F} (hu : u ≠ 0)
    {ψ : F[X]} (hψ : ψ.Monic) (hmap : Q.map D.π = C u * ψ) :
    Finite ((AdjoinRoot D.h)[X] ⧸ I) ∧
      Nat.card ((AdjoinRoot D.h)[X] ⧸ I) ∣ p ^ (D.f * ψ.natDegree) := by
  let S := AdjoinRoot D.h
  let eF : S ⧸ Ideal.span {(p : S)} →+* F :=
    Ideal.Quotient.lift _ D.π (fun x hx => by
      rw [Ideal.mem_span_singleton] at hx
      exact (D.hπ_ker x).mpr hx)
  have heF_bij : Function.Bijective eF := by
    refine ⟨?_, fun y => by obtain ⟨x, rfl⟩ := D.hπ_surj y; exact ⟨Ideal.Quotient.mk _ x, rfl⟩⟩
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    change D.π x = 0 at hz
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact (D.hπ_ker x).mp hz
  let invF : F →+* S ⧸ Ideal.span {(p : S)} := (RingEquiv.ofBijective eF heF_bij).symm.toRingHom
  let toQ_base : S ⧸ Ideal.span {(p : S)} →+* S[X] ⧸ I :=
    Ideal.Quotient.lift _ ((Ideal.Quotient.mk I).comp Polynomial.C) (fun x hx => by
      rw [Ideal.mem_span_singleton] at hx
      rcases hx with ⟨c, rfl⟩
      change Ideal.Quotient.mk I (C ((p : S) * c)) = 0
      rw [map_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right _ I hpI)
  let baseF : F →+* S[X] ⧸ I := toQ_base.comp invF
  have hbaseF_π : ∀ x : S, baseF (D.π x) = Ideal.Quotient.mk I (C x) := by
    intro x
    change toQ_base (invF (eF (Ideal.Quotient.mk _ x))) = Ideal.Quotient.mk I (C x)
    have hinv : invF (eF (Ideal.Quotient.mk _ x)) = Ideal.Quotient.mk _ x := by
      let eqF := RingEquiv.ofBijective eF heF_bij
      change eqF.symm (eqF (Ideal.Quotient.mk _ x)) = Ideal.Quotient.mk _ x
      exact eqF.symm_apply_apply _
    rw [hinv]
    rfl
  let polyF : F[X] →+* S[X] ⧸ I := Polynomial.eval₂RingHom baseF (Ideal.Quotient.mk I X)
  have hpolyF_map : ∀ g : S[X], polyF (g.map D.π) = Ideal.Quotient.mk I g := by
    intro g
    dsimp [polyF]
    rw [Polynomial.eval₂_map]
    have hcomp : baseF.comp D.π = (Ideal.Quotient.mk I).comp Polynomial.C :=
      RingHom.ext fun c => hbaseF_π c
    rw [hcomp]
    induction g using Polynomial.induction_on' with
    | add a b iha ihb => rw [Polynomial.eval₂_add, map_add, iha, ihb]
    | monomial n a =>
      rw [Polynomial.eval₂_monomial, RingHom.comp_apply, ← map_pow, ← map_mul,
        ← Polynomial.C_mul_X_pow_eq_monomial]
  have hpolyF_ψ : polyF ψ = 0 := by
    have h1 : polyF (C u * ψ) = 0 := by
      rw [← hmap, hpolyF_map Q, Ideal.Quotient.eq_zero_iff_mem.mpr hQI]
    have h2 : polyF (C u⁻¹ * (C u * ψ)) = 0 := by rw [map_mul, h1, mul_zero]
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hu, map_one, one_mul] at h2
    exact h2
  let surjMap : F[X] ⧸ Ideal.span {ψ} →+* S[X] ⧸ I :=
    Ideal.Quotient.lift _ polyF (fun g hg => by
      rw [Ideal.mem_span_singleton] at hg
      rcases hg with ⟨q, rfl⟩
      rw [map_mul, hpolyF_ψ, zero_mul])
  have hsurj : Function.Surjective surjMap := by
    intro z
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨Ideal.Quotient.mk _ (g.map D.π), hpolyF_map g⟩
  have ⟨hfinDom, hcardDom⟩ := card_adjoinRoot_monic hψ
  have : Finite (F[X] ⧸ Ideal.span {ψ}) := hfinDom
  refine ⟨Finite.of_surjective surjMap hsurj, ?_⟩
  have hdvd1 := AddSubgroup.card_dvd_of_surjective surjMap.toAddMonoidHom hsurj
  rw [hcardDom, D.hcardF, ← pow_mul] at hdvd1
  exact hdvd1

/-- If `z ∈ I` is a unit in `A`, then `A ⧸ I` has cardinality `1`. -/
private lemma card_quot_eq_one_of_isUnit_mem {A : Type*} [CommRing A] {I : Ideal A}
    {z : A} (hz : z ∈ I) (hu : IsUnit z) :
    Finite (A ⧸ I) ∧ Nat.card (A ⧸ I) = 1 := by
  have htop : I = ⊤ := Ideal.eq_top_of_isUnit_mem I hz hu
  have : Subsingleton (A ⧸ I) := Ideal.Quotient.subsingleton_iff.mpr htop
  exact ⟨Finite.of_subsingleton, Nat.card_unique⟩

/-- In a ring where `2 ^ M = 0`, if `4 ∣ z`, then `(1 + z) ^ (2 ^ j) - 1 = 2 ^ j * u * z` for a unit `u`. -/
private lemma lift_two_pow {A : Type*} [CommRing A] {M : ℕ} (h2M : (2 : A) ^ M = 0) :
    ∀ (j : ℕ) {z : A}, (4 : A) ∣ z → ∃ u : A, IsUnit u ∧ (1 + z) ^ (2 ^ j) - 1 = 2 ^ j * u * z
  | 0, z, _ => ⟨1, isUnit_one, by ring⟩
  | j + 1, z, hz => by
    obtain ⟨u, hu, heq⟩ := lift_two_pow h2M j hz
    let w : A := (1 + z) ^ (2 ^ j) - 1
    have hw : (1 + z) ^ (2 ^ j) = 1 + w := by dsimp [w]; ring
    have hw4 : (4 : A) ∣ w := by
      rw [show w = 2 ^ j * u * z from heq]
      exact dvd_mul_of_dvd_right hz _
    rcases hw4 with ⟨c, hc⟩
    have hunit : IsUnit (1 + 2 * c) :=
      isUnit_of_one_sub_dvd (p := 2) h2M ⟨-c, by ring⟩
    refine ⟨(1 + 2 * c) * u, hunit.mul hu, ?_⟩
    rw [pow_succ 2 j, pow_mul, hw]
    have hexp : (1 + w) ^ 2 - 1 = (2 + w) * w := by ring
    rw [hexp, show 2 + w = 2 * (1 + 2 * c) by rw [hc]; ring, show w = 2 ^ j * u * z from heq]
    ring

/-- In a ring where `3 ^ M = 0`, if `3 ∣ z`, then `(1 + z) ^ (3 ^ j) - 1 = 3 ^ j * u * z` for a unit `u`. -/
private lemma lift_three_pow {A : Type*} [CommRing A] {M : ℕ} (h3M : (3 : A) ^ M = 0) :
    ∀ (j : ℕ) {z : A}, (3 : A) ∣ z → ∃ u : A, IsUnit u ∧ (1 + z) ^ (3 ^ j) - 1 = 3 ^ j * u * z
  | 0, z, _ => ⟨1, isUnit_one, by ring⟩
  | j + 1, z, hz => by
    obtain ⟨u, hu, heq⟩ := lift_three_pow h3M j hz
    let w : A := (1 + z) ^ (3 ^ j) - 1
    have hw : (1 + z) ^ (3 ^ j) = 1 + w := by dsimp [w]; ring
    have hw3 : (3 : A) ∣ w := by
      rw [show w = 3 ^ j * u * z from heq]
      exact dvd_mul_of_dvd_right hz _
    rcases hw3 with ⟨c, hc⟩
    have hunit : IsUnit (1 + 3 * c + 3 * c ^ 2) :=
      isUnit_of_one_sub_dvd (p := 3) h3M ⟨-(c + c ^ 2), by ring⟩
    refine ⟨(1 + 3 * c + 3 * c ^ 2) * u, hunit.mul hu, ?_⟩
    rw [pow_succ 3 j, pow_mul, hw]
    have hexp : (1 + w) ^ 3 - 1 = (3 + 3 * w + w ^ 2) * w := by ring
    rw [hexp, show 3 + 3 * w + w ^ 2 = 3 * (1 + 3 * c + 3 * c ^ 2) by rw [hc]; ring,
      show w = 3 ^ j * u * z from heq]
    ring

/-- Auxiliary: if `a ^ m = 1`, `m` odd, `2 ∣ x - a`, then `(x + 2 c) ^ m ≡ x ^ m (mod ...)`
Actually: general binomial linear expansion `(a + d * b) ^ m = a ^ m + m * a ^ (m - 1) * d * b + d ^ 2 * q`. -/
private lemma add_mul_pow_expand {A : Type*} [CommRing A] (a d b : A) :
    ∀ m : ℕ, 1 ≤ m →
      ∃ q : A, (a + d * b) ^ m = a ^ m + (m : A) * a ^ (m - 1) * d * b + d ^ 2 * q := by
  intro m hm
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rcases aeval_add_taylor (X ^ (n + 1) : A[X]) a (d * b) with ⟨q, hq⟩
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.derivative_X_pow,
    Polynomial.eval_mul, Polynomial.eval_C, Nat.add_sub_cancel] at hq
  refine ⟨b ^ 2 * q, ?_⟩
  rw [hq]
  push_cast
  ring

/-- Helper: in `AdjoinRoot D.h` with `M ≥ 3`, `p ^ (a + 1) ∣ p ^ a * c` (for `a + 1 < M`) implies `p ∣ c`. -/
private lemma dvd_of_pow_mul_dvd {p M m : ℕ} {F : Type} [Field F] [Finite F] [CharP F p]
    (hp : p.Prime) (D : UnramifiedData p M m F)
    {a : ℕ} (ha : a + 1 < M) {c : AdjoinRoot D.h}
    (h : (p : AdjoinRoot D.h) ^ (a + 1) ∣ (p : AdjoinRoot D.h) ^ a * c) :
    (p : AdjoinRoot D.h) ∣ c := by
  let S := AdjoinRoot D.h
  have : NeZero (p ^ M) := ⟨pow_ne_zero M hp.ne_zero⟩
  rcases h with ⟨d, hd⟩
  have hzero : (p : S) ^ a * (c - (p : S) * d) = 0 := by
    linear_combination hd
  -- Use pbS basis of S over ZMod (p ^ M)
  let pb := AdjoinRoot.powerBasis' D.hh_monic
  have hcoord : ∀ i : Fin pb.dim, (p : ZMod (p ^ M)) ^ a * pb.basis.equivFun (c - (p : S) * d) i = 0 := by
    intro i
    have hsmul : ((p : ZMod (p ^ M)) ^ a) • (c - (p : S) * d) = 0 := by
      rw [Algebra.smul_def, map_pow, map_natCast]
      exact hzero
    have hmap := congrArg (fun x => pb.basis.equivFun x i) hsmul
    rw [map_smul, map_zero, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hmap
    exact hmap
  -- In ZMod (p ^ M), p ^ a * z = 0 implies p ^ (M - a) ∣ z.val, hence p ∣ z.val since M - a ≥ 2!
  have hp_dvd_diff : (p : S) ∣ c - (p : S) * d := by
    rw [← pb.basis.sum_equivFun (c - (p : S) * d)]
    refine Finset.dvd_sum fun i _ => ?_
    let z : ZMod (p ^ M) := pb.basis.equivFun (c - (p : S) * d) i
    have hz : (p : ZMod (p ^ M)) ^ a * z = 0 := hcoord i
    have hz_val : p ^ M ∣ p ^ a * z.val := by
      have h1 : ((p ^ a * z.val : ℕ) : ZMod (p ^ M)) = 0 := by
        rw [Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val]
        exact hz
      exact (ZMod.natCast_eq_zero_iff _ _).mp h1
    have hpowM : p ^ M = p ^ a * p ^ (M - a) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    have hppos : 0 < p ^ a := pow_pos hp.pos a
    have hz_val' : p ^ a * p ^ (M - a) ∣ p ^ a * z.val :=
      (dvd_of_eq hpowM.symm).trans hz_val
    have hdiv : p ^ (M - a) ∣ z.val := (Nat.mul_dvd_mul_iff_left hppos).mp hz_val'
    have hp_dvd_z : p ∣ z.val := (dvd_pow_self p (by omega : M - a ≠ 0)).trans hdiv
    rcases hp_dvd_z with ⟨t, ht⟩
    have hz_eq : z = (p : ZMod (p ^ M)) * (t : ZMod (p ^ M)) := by
      have h1 : (z.val : ZMod (p ^ M)) = z := ZMod.natCast_zmod_val z
      rw [← h1, ht, Nat.cast_mul]
    rw [show z • pb.basis i = (p : S) * ((t : ZMod (p ^ M)) • pb.basis i) by
      rw [hz_eq, mul_smul, Algebra.smul_def, map_natCast]]
    exact dvd_mul_right _ _
  rcases hp_dvd_diff with ⟨e, he⟩
  refine ⟨d + e, ?_⟩
  linear_combination he

/-- Linear layer (`X - C s`, `s^2 = 1`) bound at `p = 2`. -/
private lemma bound_p2_linear {M m k : ℕ} {F : Type} [Field F] [Finite F] [CharP F 2]
    (hm : 0 < m) (h2m : ¬ 2 ∣ m) (hk : 1 ≤ k)
    (D : UnramifiedData 2 M m F) {ω s : AdjoinRoot D.h} (hωm : ω ^ m = 1) (hs2 : s ^ 2 = 1) :
    let S := AdjoinRoot D.h
    let N := 2 ^ k * m
    let I_ω : Ideal S[X] :=
      Ideal.span {X ^ (2 ^ k) - 1, (C ω * X + 1) ^ N - 1, (C ω * X - 1) ^ N - 1}
    Finite (S[X] ⧸ (I_ω ⊔ Ideal.span {X - C s})) ∧
      Nat.card (S[X] ⧸ (I_ω ⊔ Ideal.span {X - C s})) ∣ 2 ^ (D.f * (k + 1)) := by
  intro S N I_ω
  have : Nontrivial S := ⟨⟨(0 : S), (1 : S), fun h => zero_ne_one (by
    have h' := congrArg D.π h; rwa [map_zero, map_one] at h')⟩⟩
  have h2F : (2 : F) = 0 := by simpa using CharP.cast_eq_zero F 2
  have hker2 : ∀ x : S, D.π x = 0 ↔ (2 : S) ∣ x := fun x => by simpa using D.hπ_ker x
  have h2M : (2 : S) ^ M = 0 := by simpa using D.hpM_zero
  let J := I_ω ⊔ Ideal.span {X - C s}
  have hX_sub : X - C s ∈ J := Ideal.mem_sup_right (Ideal.subset_span rfl)
  have hmon : (X - C s).Monic := Polynomial.monic_X_sub_C s
  have hdeg : (X - C s).natDegree = 1 := Polynomial.natDegree_X_sub_C s
  have heval_mem : ∀ P ∈ I_ω, C (P.eval s) ∈ J := by
    intro P hP
    have hdvd : X - C s ∣ P - C (P.eval s) := by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_C, sub_self]
    rcases hdvd with ⟨q, hq⟩
    have h1 : C (P.eval s) = P - (X - C s) * q := by linear_combination -hq
    rw [h1]
    exact Ideal.sub_mem J (Ideal.mem_sup_left hP) (Ideal.mul_mem_right q J hX_sub)
  have hp_mem : C ((ω * s + 1) ^ N - 1) ∈ J := by
    have h := heval_mem ((C ω * X + 1) ^ N - 1)
      (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    simpa using h
  have hm_mem : C ((ω * s - 1) ^ N - 1) ∈ J := by
    have h := heval_mem ((C ω * X - 1) ^ N - 1)
      (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    simpa using h
  have hπs : D.π s = 1 := by
    have h1 : (D.π s - 1) ^ 2 = 0 := by
      rw [sub_sq, ← map_pow, hs2, map_one]
      linear_combination (1 - D.π s) * h2F
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h1)
  have hπ_pm : D.π (ω * s + 1) = D.π ω + 1 := by rw [map_add, map_mul, hπs, mul_one, map_one]
  by_cases hunit_case : (D.π ω + 1) ^ m ≠ 1
  · have hne : D.π ((ω * s + 1) ^ N - 1) ≠ 0 := by
      rw [map_sub, map_pow, map_one, hπ_pm, sub_ne_zero]
      dsimp [N]
      rw [mul_comm, pow_mul]
      intro h1
      have h2 : ((D.π ω + 1) ^ m - 1) ^ (2 ^ k) = 0 := by
        have hadd : (2 : F) ∣ ((D.π ω + 1) ^ m + (-1)) ^ (2 ^ k) -
            (((D.π ω + 1) ^ m) ^ (2 ^ k) + (-1) ^ (2 ^ k)) := by
          simpa using add_pow_prime_pow_mod_p (p := 2) Nat.prime_two k ((D.π ω + 1) ^ m) (-1)
        rw [h2F, zero_dvd_iff, sub_eq_zero] at hadd
        have hneg : (-1 : F) ^ (2 ^ k) = 1 :=
          (Even.pow_of_ne_zero even_two (by omega)).neg_one_pow
        rw [show (D.π ω + 1) ^ m - 1 = (D.π ω + 1) ^ m + (-1) by ring, hadd, h1, hneg]
        linear_combination h2F
      exact hunit_case (sub_eq_zero.mp (eq_zero_of_pow_eq_zero h2))
    have hu : IsUnit (C ((ω * s + 1) ^ N - 1) : S[X]) :=
      (isUnit_of_map_ne_zero D.hpM_zero D.hπ_ker D.hπ_surj hne).map C
    have ⟨hfin, hcard⟩ := card_quot_eq_one_of_isUnit_mem hp_mem hu
    exact ⟨hfin, by rw [hcard]; exact one_dvd _⟩
  · push Not at hunit_case
    have hpowF : ∀ a : F, a ^ (2 ^ D.f) = a := by
      intro a
      by_cases ha : a = 0
      · rw [ha, zero_pow (pow_ne_zero D.f (by norm_num))]
      · have h1 : a ^ (Nat.card F - 1) = 1 := by
          let _ : Fintype F := Fintype.ofFinite F
          rw [Nat.card_eq_fintype_card]
          exact FiniteField.pow_card_sub_one_eq_one a ha
        have hpos : 1 ≤ 2 ^ D.f := Nat.one_le_pow D.f 2 (by norm_num)
        rw [show a ^ (2 ^ D.f) = a ^ (2 ^ D.f - 1) * a by rw [← pow_succ, Nat.sub_add_cancel hpos],
          ← D.hcardF, h1, one_mul]
    have hpowF_mul : ∀ (n : ℕ) (a : F), a ^ (2 ^ (D.f * n)) = a := by
      intro n a
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hpowF]
    let η : S := (ω * s + 1) ^ (2 ^ (D.f * M))
    have hη_π : D.π η = D.π ω + 1 := by
      dsimp [η]; rw [map_pow, hπ_pm, hpowF_mul M]
    have hη_m : η ^ m = 1 := by
      dsimp [η]
      rw [← pow_mul, mul_comm (2 ^ (D.f * M)) m, pow_mul]
      have hdvd : ((2 : ℕ) : S) ∣ (ω * s + 1) ^ m - 1 := by
        rw [← D.hπ_ker, map_sub, map_pow, map_one, hπ_pm, hunit_case, sub_self]
      have h2 := pow_prime_pow_sub_one_dvd Nat.prime_two (D.f * M) hdvd
      rw [add_sub_cancel] at h2
      have hle : M ≤ D.f * M + 1 := by
        have : M ≤ D.f * M := Nat.le_mul_of_pos_left M D.hf_pos
        omega
      have hzero : ((2 : ℕ) : S) ^ (D.f * M + 1) = 0 := by
        rcases pow_dvd_pow ((2 : ℕ) : S) hle with ⟨t, ht⟩
        rw [ht, D.hpM_zero, zero_mul]
      rw [hzero, zero_dvd_iff, sub_eq_zero] at h2
      exact h2
    have h2c : (2 : S) ∣ (ω * s + 1) - η := by
      rw [← hker2, map_sub, hπ_pm, hη_π, sub_self]
    rcases h2c with ⟨c, hc⟩
    have hplus : ω * s + 1 = η + 2 * c := by linear_combination hc
    have hminus : ω * s - 1 = η + 2 * (c - 1) := by linear_combination hc
    have hsq_p : (ω * s + 1) ^ 2 = η ^ 2 + 4 * (c * (η + c)) := by rw [hplus]; ring
    have hsq_m : (ω * s - 1) ^ 2 = η ^ 2 + 4 * ((c - 1) * (η + c - 1)) := by rw [hminus]; ring
    have hor : D.π (c * (η + c)) ≠ 0 ∨ D.π ((c - 1) * (η + c - 1)) ≠ 0 := by
      by_contra hboth
      push Not at hboth
      rcases hboth with ⟨h1, h2⟩
      simp only [map_mul, map_add, map_sub, map_one, mul_eq_zero] at h1 h2
      have hη1 : D.π η ≠ 1 := by
        rw [hη_π]
        intro h1eq
        have hω0 : D.π ω = 0 := by linear_combination h1eq
        have := congrArg D.π hωm
        rw [map_pow, hω0, zero_pow hm.ne', map_one] at this
        exact zero_ne_one this
      rcases h1 with hc0 | hce <;> rcases h2 with hc1 | hce1
      · rw [hc0] at hc1; exact one_ne_zero (by linear_combination -hc1)
      · rw [hc0] at hce1; exact hη1 (by linear_combination hce1)
      · exact hη1 (by linear_combination hce - hc1 - h2F)
      · exact one_ne_zero (by linear_combination hce - hce1)
    have hstep : ∀ (x y : S), x ^ 2 = η ^ 2 + 4 * y → D.π y ≠ 0 → C (x ^ N - 1) ∈ J →
        Finite (S[X] ⧸ J) ∧ Nat.card (S[X] ⧸ J) ∣ 2 ^ (D.f * (k + 1)) := by
      intro x y hxy hy hmemx
      rcases add_mul_pow_expand (η ^ 2) 4 y m hm with ⟨q, hq⟩
      have hpow2m : x ^ (2 * m) - 1 = 4 * ((m : S) * (η ^ 2) ^ (m - 1) * y + 4 * q) := by
        rw [pow_mul, hxy, hq]
        have hη2m : (η ^ 2) ^ m = 1 := by rw [← pow_mul, mul_comm, pow_mul, hη_m, one_pow]
        rw [hη2m]
        ring
      have hunit_inner : IsUnit ((m : S) * (η ^ 2) ^ (m - 1) * y + 4 * q) := by
        apply isUnit_of_map_ne_zero D.hpM_zero D.hπ_ker D.hπ_surj
        have h4F : D.π 4 = 0 := by
          rw [show (4 : S) = (2 : S) * 2 by norm_num, map_mul, map_ofNat, h2F, zero_mul]
        simp only [map_add, map_mul, map_pow, h4F, zero_mul, add_zero]
        have hmF : D.π (m : S) ≠ 0 := by
          rw [map_natCast]
          intro h0
          exact h2m ((CharP.cast_eq_zero_iff F 2 m).mp h0)
        have hη0 : D.π η ≠ 0 := by
          intro hz
          have := congrArg D.π hη_m
          rw [map_pow, hz, zero_pow hm.ne', map_one] at this
          exact zero_ne_one this
        exact mul_ne_zero (mul_ne_zero hmF (pow_ne_zero _ (pow_ne_zero _ hη0))) hy
      have h4dvd : (4 : S) ∣ x ^ (2 * m) - 1 := ⟨_, hpow2m⟩
      obtain ⟨u, hu, hlift⟩ := lift_two_pow h2M (k - 1) h4dvd
      have hN_eq : N = 2 * m * 2 ^ (k - 1) := by
        dsimp [N]
        have hk2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
        rw [hk2]; ring
      have hxN : x ^ N - 1 = 2 ^ (k + 1) * (u * ((m : S) * (η ^ 2) ^ (m - 1) * y + 4 * q)) := by
        rw [hN_eq, pow_mul, show x ^ (2 * m) = 1 + (x ^ (2 * m) - 1) by ring, hlift, hpow2m]
        have hpow : (2 : S) ^ (k - 1) * 4 = 2 ^ (k + 1) := by
          have : (4 : S) = 2 ^ 2 := by norm_num
          rw [this, ← pow_add, show k - 1 + 2 = k + 1 by omega]
        linear_combination (u * ((m : S) * (η ^ 2) ^ (m - 1) * y + 4 * q)) * hpow
      have hu_tot : IsUnit (u * ((m : S) * (η ^ 2) ^ (m - 1) * y + 4 * q)) :=
        hu.mul hunit_inner
      rcases hu_tot.exists_right_inv with ⟨v, hv⟩
      have h2k1_mem : C (((2 : ℕ) : S) ^ (k + 1)) ∈ J := by
        have hmul : C (x ^ N - 1) * C v = C (((2 : ℕ) : S) ^ (k + 1)) := by
          rw [← map_mul, hxN, mul_assoc, hv, mul_one]; simp
        rw [← hmul]
        exact Ideal.mul_mem_right _ J hmemx
      have ⟨hfin, hdvd⟩ := card_poly_quot_monic_p_pow D hmon hX_sub (k + 1) h2k1_mem
      rw [hdeg, mul_one] at hdvd
      exact ⟨hfin, hdvd⟩
    rcases hor with hy | hy
    · exact hstep (ω * s + 1) (c * (η + c)) hsq_p hy hp_mem
    · exact hstep (ω * s - 1) ((c - 1) * (η + c - 1)) hsq_m hy hm_mem

/-- Case 1 of `bound_p2_high`: `(D.π ω + 1) ^ m ≠ 1` forces `J = ⊤`. -/
private lemma bound_p2_high_unit {M m k r : ℕ} {F : Type} [Field F] [Finite F] [CharP F 2]
    (hm : 0 < m) (hr2 : 2 ≤ r) (hrk : r ≤ k)
    (D : UnramifiedData 2 M m F) {ω : AdjoinRoot D.h} (hunit_case : (D.π ω + 1) ^ m ≠ 1) :
    let S := AdjoinRoot D.h
    let N := 2 ^ k * m
    let I_ω : Ideal S[X] :=
      Ideal.span {X ^ (2 ^ k) - 1, (C ω * X + 1) ^ N - 1, (C ω * X - 1) ^ N - 1}
    let Φ : S[X] := X ^ (2 ^ (r - 1)) + 1
    Finite (S[X] ⧸ (I_ω ⊔ Ideal.span {Φ})) ∧ Nat.card (S[X] ⧸ (I_ω ⊔ Ideal.span {Φ})) = 1 := by
  intro S N I_ω Φ
  have h2F : (2 : F) = 0 := by simpa using CharP.cast_eq_zero F 2
  let J := I_ω ⊔ Ideal.span {Φ}
  let R := S[X] ⧸ Ideal.span {Φ}
  let mkR : S[X] →+* R := Ideal.Quotient.mk _
  let fR : S →+* R := mkR.comp C
  have h2M_R : (2 : R) ^ M = 0 := by
    have h1 : (2 : R) = fR ((2 : ℕ) : S) := by rw [map_natCast]; norm_cast
    rw [h1, ← map_pow, D.hpM_zero, map_zero]
  let t : R := mkR X
  have hpow_mod2 : (2 : R) ∣ (fR ω * t + 1) ^ (2 ^ k) - (fR (ω ^ (2 ^ k)) * t ^ (2 ^ k) + 1) := by
    have h1 : (2 : R) ∣ (fR ω * t + 1) ^ (2 ^ k) - ((fR ω * t) ^ (2 ^ k) + 1 ^ (2 ^ k)) := by
      simpa using add_pow_prime_pow_mod_p (p := 2) Nat.prime_two k (fR ω * t) 1
    rw [one_pow, mul_pow, ← map_pow] at h1
    exact h1
  have ht2k : t ^ (2 ^ k) = 1 := by
    have heq : 2 ^ k = 2 ^ (r - 1) * 2 ^ (k - r + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [heq, pow_mul]
    have ht_r1 : t ^ (2 ^ (r - 1)) = -1 := by
      have h0 : mkR Φ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      simp only [Φ, map_add, map_pow, map_one] at h0
      linear_combination h0
    rw [ht_r1]
    have heven : Even (2 ^ (k - r + 1)) := Even.pow_of_ne_zero even_two (by omega)
    exact Even.neg_one_pow (α := R) heven
  rw [ht2k, mul_one] at hpow_mod2
  rcases hpow_mod2 with ⟨b, hb⟩
  have hstep1 : (fR ω * t + 1) ^ (2 ^ k) = fR (ω ^ (2 ^ k) + 1) + 2 * b := by
    rw [map_add, map_one]; linear_combination hb
  have hpow_m : (2 : R) ∣ (fR ω * t + 1) ^ N - fR ((ω ^ (2 ^ k) + 1) ^ m) := by
    dsimp [N]
    rw [pow_mul, hstep1]
    rcases add_mul_pow_expand (fR (ω ^ (2 ^ k) + 1)) 2 b m hm with ⟨q, hq⟩
    rw [hq, map_pow]
    refine ⟨(m : R) * (fR (ω ^ (2 ^ k) + 1)) ^ (m - 1) * b + 2 * q, ?_⟩
    ring
  have hu_const : IsUnit ((ω ^ (2 ^ k) + 1) ^ m - 1) := by
    apply isUnit_of_map_ne_zero D.hpM_zero D.hπ_ker D.hπ_surj
    simp only [map_sub, map_pow, map_add, map_one, sub_ne_zero]
    have hadd : (2 : F) ∣ (D.π ω + 1) ^ (2 ^ k) - ((D.π ω) ^ (2 ^ k) + 1 ^ (2 ^ k)) := by
      simpa using add_pow_prime_pow_mod_p (p := 2) Nat.prime_two k (D.π ω) 1
    rw [h2F, zero_dvd_iff, sub_eq_zero, one_pow] at hadd
    rw [← hadd, ← pow_mul, mul_comm, pow_mul]
    intro h1
    have h2 : ((D.π ω + 1) ^ m - 1) ^ (2 ^ k) = 0 := by
      have hadd2 : (2 : F) ∣ ((D.π ω + 1) ^ m + (-1)) ^ (2 ^ k) -
          (((D.π ω + 1) ^ m) ^ (2 ^ k) + (-1) ^ (2 ^ k)) := by
        simpa using add_pow_prime_pow_mod_p (p := 2) Nat.prime_two k ((D.π ω + 1) ^ m) (-1)
      rw [h2F, zero_dvd_iff, sub_eq_zero] at hadd2
      have hneg : (-1 : F) ^ (2 ^ k) = 1 :=
        (Even.pow_of_ne_zero even_two (by omega)).neg_one_pow
      rw [show (D.π ω + 1) ^ m - 1 = (D.π ω + 1) ^ m + (-1) by ring, hadd2, h1, hneg]
      linear_combination h2F
    exact hunit_case (sub_eq_zero.mp (eq_zero_of_pow_eq_zero h2))
  rcases hu_const.exists_right_inv with ⟨uinv, huinv⟩
  have hu_R : IsUnit ((fR ω * t + 1) ^ N - 1) := by
    have h1 : (2 : R) ∣ 1 - ((fR ω * t + 1) ^ N - 1) * fR uinv := by
      rcases hpow_m with ⟨d, hd⟩
      refine ⟨-d * fR uinv, ?_⟩
      have h2 : fR ((ω ^ (2 ^ k) + 1) ^ m - 1) * fR uinv = 1 := by
        rw [← map_mul, huinv, map_one]
      rw [map_sub, map_one] at h2
      linear_combination -h2 - fR uinv * hd
    exact isUnit_of_mul_isUnit_left (isUnit_of_one_sub_dvd (p := 2) (by simpa using h2M_R) (by simpa using h1))
  rcases hu_R.exists_right_inv with ⟨v_R, hv_R⟩
  obtain ⟨v_P, rfl⟩ := Ideal.Quotient.mk_surjective v_R
  have h1_mem : (1 : S[X]) ∈ J := by
    have hdiff : ((C ω * X + 1) ^ N - 1) * v_P - 1 ∈ Ideal.span {Φ} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      simp only [map_sub, map_mul, map_pow, map_add, map_one]
      change ((fR ω * t + 1) ^ N - 1) * mkR v_P - 1 = 0
      rw [hv_R, sub_self]
    have hgp : (C ω * X + 1) ^ N - 1 ∈ J :=
      Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    have h1 : (1 : S[X]) = ((C ω * X + 1) ^ N - 1) * v_P - (((C ω * X + 1) ^ N - 1) * v_P - 1) := by
      ring
    rw [h1]
    exact Ideal.sub_mem J (Ideal.mul_mem_right _ J hgp) (Ideal.mem_sup_right hdiff)
  exact card_quot_eq_one_of_isUnit_mem h1_mem isUnit_one

/-- `Q_P`-factor bound in `bound_p2_high`. -/
private lemma bound_p2_high_qfac {M m r : ℕ} {F : Type} [Field F] [Finite F] [CharP F 2]
    (hr2 : 2 ≤ r) (D : UnramifiedData 2 M m F)
    {J : Ideal (AdjoinRoot D.h)[X]}
    (hΦJ : (X ^ (2 ^ (r - 1)) + 1 : (AdjoinRoot D.h)[X]) ∈ J)
    {u' v : AdjoinRoot D.h} (hv_ne : D.π v ≠ 0)
    {C3 : (AdjoinRoot D.h)[X] ⧸ Ideal.span {(X ^ (2 ^ (r - 1)) + 1 : (AdjoinRoot D.h)[X])}}
    {Q_P : (AdjoinRoot D.h)[X]}
    (hQ_P : Ideal.Quotient.mk (Ideal.span {(X ^ (2 ^ (r - 1)) + 1 : (AdjoinRoot D.h)[X])}) Q_P =
      Ideal.Quotient.mk _ (C u') + Ideal.Quotient.mk _ (C v) *
        (Ideal.Quotient.mk _ X) ^ (2 ^ (r - 2)) + 2 * C3) :
    let S := AdjoinRoot D.h
    Finite (S[X] ⧸ (J ⊔ Ideal.span {Q_P})) ∧
      Nat.card (S[X] ⧸ (J ⊔ Ideal.span {Q_P})) ∣ 2 ^ (D.f * 2 ^ (r - 2)) := by
  intro S
  have h2F : (2 : F) = 0 := by simpa using CharP.cast_eq_zero F 2
  have hker2 : ∀ x : S, D.π x = 0 ↔ (2 : S) ∣ x := fun x => by simpa using D.hπ_ker x
  let Φ : S[X] := X ^ (2 ^ (r - 1)) + 1
  let R := S[X] ⧸ Ideal.span {Φ}
  let mkR : S[X] →+* R := Ideal.Quotient.mk _
  let fR : S →+* R := mkR.comp C
  have h2M_R : (2 : R) ^ M = 0 := by
    have h1 : (2 : R) = fR ((2 : ℕ) : S) := by rw [map_natCast]; norm_cast
    rw [h1, ← map_pow, D.hpM_zero, map_zero]
  let t : R := mkR X
  let i_R : R := t ^ (2 ^ (r - 2))
  have hi_sq : i_R ^ 2 = -1 := by
    dsimp [i_R, t]
    rw [← pow_mul, ← pow_succ, show r - 2 + 1 = r - 1 by omega]
    have h0 : mkR Φ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    simp only [Φ, map_add, map_pow, map_one] at h0
    linear_combination h0
  let q_R : R := fR u' + fR v * i_R + 2 * C3
  have hQ_P' : mkR Q_P = q_R := hQ_P
  let K := J ⊔ Ideal.span {Q_P}
  have hΦK : Ideal.span {Φ} ≤ K :=
    (Ideal.span_singleton_le_iff_mem K).mpr (Ideal.mem_sup_left hΦJ)
  by_cases huv : D.π (u' + v) ≠ 0
  · have hu'v_unit : IsUnit (u' ^ 2 - v ^ 2) := by
      apply isUnit_of_map_ne_zero D.hpM_zero D.hπ_ker D.hπ_surj
      rw [map_sub, map_pow, map_pow]
      have heq : (D.π u') ^ 2 - (D.π v) ^ 2 = (D.π (u' + v)) ^ 2 := by
        rw [map_add]; linear_combination -(D.π u' * D.π v + (D.π v) ^ 2) * h2F
      rw [heq]
      exact pow_ne_zero 2 huv
    rcases hu'v_unit.exists_right_inv with ⟨winv, hwinv⟩
    have hqsq_unit : IsUnit (q_R ^ 2) := by
      have h1 : (2 : R) ∣ 1 - q_R ^ 2 * fR winv := by
        have hq2 : q_R ^ 2 = fR (u' ^ 2 - v ^ 2) +
            2 * (fR u' * fR v * i_R + 2 * (fR u' + fR v * i_R) * C3 + 2 * C3 ^ 2) := by
          dsimp [q_R]
          rw [map_sub, map_pow, map_pow]
          linear_combination (fR v) ^ 2 * hi_sq
        refine ⟨-(fR u' * fR v * i_R + 2 * (fR u' + fR v * i_R) * C3 + 2 * C3 ^ 2) * fR winv, ?_⟩
        have h2 : fR (u' ^ 2 - v ^ 2) * fR winv = 1 := by rw [← map_mul, hwinv, map_one]
        rw [hq2]
        linear_combination -h2
      exact isUnit_of_mul_isUnit_left (isUnit_of_one_sub_dvd (p := 2) (by simpa using h2M_R) (by simpa using h1))
    have hq_unit : IsUnit q_R := by
      rw [pow_two] at hqsq_unit
      exact isUnit_of_mul_isUnit_left hqsq_unit
    rcases hq_unit.exists_right_inv with ⟨qinv, hqinv⟩
    obtain ⟨V_P, hV_P⟩ := Ideal.Quotient.mk_surjective qinv
    have h1K : (1 : S[X]) ∈ K := by
      have hdiff : Q_P * V_P - 1 ∈ Ideal.span {Φ} := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, hQ_P', hV_P, hqinv,
          sub_self]
      have h1 : (1 : S[X]) = Q_P * V_P - (Q_P * V_P - 1) := by ring
      rw [h1]
      exact Ideal.sub_mem K (Ideal.mul_mem_right _ K (Ideal.mem_sup_right (Ideal.subset_span rfl)))
        (hΦK hdiff)
    have ⟨hfin, hcard⟩ := card_quot_eq_one_of_isUnit_mem h1K isUnit_one
    exact ⟨hfin, by rw [hcard]; exact one_dvd _⟩
  · push Not at huv
    have h2uv : (2 : S) ∣ u' - v := by
      rw [← hker2, map_sub]
      rw [map_add] at huv
      linear_combination huv - D.π v * h2F
    rcases h2uv with ⟨u'', hu''⟩
    have hu'_eq : u' = v + 2 * u'' := by linear_combination hu''
    have hqsq : q_R ^ 2 = 2 * (fR (v ^ 2) * i_R +
        2 * (fR v * (1 + i_R) * (fR u'' + C3) + (fR u'' + C3) ^ 2)) := by
      dsimp [q_R]
      rw [hu'_eq, map_add, map_mul, map_ofNat, map_pow]
      linear_combination (fR v) ^ 2 * hi_sq
    have hv2_unit : IsUnit (v ^ 2) :=
      (isUnit_of_map_ne_zero D.hpM_zero D.hπ_ker D.hπ_surj hv_ne).pow 2
    rcases hv2_unit.exists_right_inv with ⟨v2inv, hv2inv⟩
    have hinner_unit : IsUnit (fR (v ^ 2) * i_R +
        2 * (fR v * (1 + i_R) * (fR u'' + C3) + (fR u'' + C3) ^ 2)) := by
      have h1 : (2 : R) ∣ 1 - (fR (v ^ 2) * i_R +
          2 * (fR v * (1 + i_R) * (fR u'' + C3) + (fR u'' + C3) ^ 2)) * (-fR v2inv * i_R) := by
        refine ⟨-(fR v * (1 + i_R) * (fR u'' + C3) + (fR u'' + C3) ^ 2) * (-fR v2inv * i_R), ?_⟩
        have hvv : fR (v ^ 2) * fR v2inv = 1 := by rw [← map_mul, hv2inv, map_one]
        linear_combination -hvv + (fR (v ^ 2) * fR v2inv) * hi_sq
      exact isUnit_of_mul_isUnit_left (isUnit_of_one_sub_dvd (p := 2) (by simpa using h2M_R) (by simpa using h1))
    rcases hinner_unit.exists_right_inv with ⟨winv, hwinv⟩
    obtain ⟨W_P, hW_P⟩ := Ideal.Quotient.mk_surjective winv
    have h2K : C ((2 : ℕ) : S) ∈ K := by
      have hdiff : Q_P ^ 2 * W_P - C ((2 : ℕ) : S) ∈ Ideal.span {Φ} := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_pow, hQ_P', hW_P, hqsq]
        have h2c : mkR (C ((2 : ℕ) : S)) = 2 := by change fR ((2 : ℕ) : S) = 2; rw [map_natCast]; norm_cast
        rw [h2c, mul_assoc, hwinv, mul_one, sub_self]
      have h1 : C ((2 : ℕ) : S) = Q_P ^ 2 * W_P - (Q_P ^ 2 * W_P - C ((2 : ℕ) : S)) := by ring
      rw [h1]
      have hQK : Q_P ∈ K := Ideal.mem_sup_right (Ideal.subset_span rfl)
      have hQ2K : Q_P ^ 2 ∈ K := by rw [pow_two]; exact Ideal.mul_mem_right _ K hQK
      exact Ideal.sub_mem K (Ideal.mul_mem_right _ K hQ2K) (hΦK hdiff)
    obtain ⟨C3_P, hC3_P⟩ := Ideal.Quotient.mk_surjective C3
    let Q' : S[X] := C v * (X ^ (2 ^ (r - 2)) + 1) + C 2 * (C u'' + C3_P)
    have hQ'K : Q' ∈ K := by
      have hdiff : Q_P - Q' ∈ Ideal.span {Φ} := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hQ_P']
        dsimp [q_R, Q', i_R]
        rw [hu'_eq]
        simp only [map_add, map_mul, map_pow, map_one, map_ofNat]
        change fR v + 2 * fR u'' + fR v * t ^ (2 ^ (r - 2)) + 2 * C3 -
            (fR v * (t ^ (2 ^ (r - 2)) + 1) + 2 * (fR u'' + mkR C3_P)) = 0
        rw [hC3_P]
        ring
      have h1 : Q' = Q_P - (Q_P - Q') := by ring
      rw [h1]
      exact Ideal.sub_mem K (Ideal.mem_sup_right (Ideal.subset_span rfl)) (hΦK hdiff)
    let ψ : F[X] := X ^ (2 ^ (r - 2)) + 1
    have hψ_deg_lt : (1 : F[X]).degree < (X ^ (2 ^ (r - 2)) : F[X]).degree := by
      have hpos : 0 < 2 ^ (r - 2) := pow_pos (by norm_num) _
      rw [degree_one, degree_X_pow]
      exact WithBot.coe_lt_coe.mpr hpos
    have hψ_monic : ψ.Monic := (monic_X_pow _).add_of_left hψ_deg_lt
    have hψ_deg : ψ.natDegree = 2 ^ (r - 2) := by
      dsimp [ψ]
      rw [natDegree_add_eq_left_of_degree_lt hψ_deg_lt, natDegree_X_pow]
    have hQ'_map : Q'.map D.π = C (D.π v) * ψ := by
      dsimp [Q', ψ]
      have hmap2 : (C (2 : S) : S[X]).map D.π = 0 := by rw [Polynomial.map_C, map_ofNat, h2F, map_zero]
      simp only [Polynomial.map_add, Polynomial.map_mul, hmap2, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_one, zero_mul, add_zero]
    have hres := card_poly_quot_mod_p_of_monic D h2K hQ'K hv_ne hψ_monic hQ'_map
    rw [hψ_deg] at hres
    exact hres

/-- Higher layer (`r ≥ 2`, `Φ = X ^ (2 ^ (r - 1)) + 1`) bound at `p = 2`. -/
private lemma bound_p2_high {M m k r : ℕ} {F : Type} [Field F] [Finite F] [CharP F 2]
    (hm : 0 < m) (h2m : ¬ 2 ∣ m) (hr2 : 2 ≤ r) (hrk : r ≤ k)
    (D : UnramifiedData 2 M m F) {ω : AdjoinRoot D.h} (hωm : ω ^ m = 1) :
    let S := AdjoinRoot D.h
    let N := 2 ^ k * m
    let I_ω : Ideal S[X] :=
      Ideal.span {X ^ (2 ^ k) - 1, (C ω * X + 1) ^ N - 1, (C ω * X - 1) ^ N - 1}
    let Φ : S[X] := X ^ (2 ^ (r - 1)) + 1
    Finite (S[X] ⧸ (I_ω ⊔ Ideal.span {Φ})) ∧
      Nat.card (S[X] ⧸ (I_ω ⊔ Ideal.span {Φ})) ∣
        2 ^ (D.f * ((k - r + 2) * 2 ^ (r - 1) + 2 ^ (r - 2))) := by
  intro S N I_ω Φ
  by_cases hunit_case : (D.π ω + 1) ^ m ≠ 1
  · have ⟨hfin, hcard⟩ := bound_p2_high_unit hm hr2 hrk D hunit_case
    exact ⟨hfin, by rw [hcard]; exact one_dvd _⟩
  push Not at hunit_case
  have : Nontrivial S := ⟨⟨(0 : S), (1 : S), fun h => zero_ne_one (by
    have h' := congrArg D.π h; rwa [map_zero, map_one] at h')⟩⟩
  have h2F : (2 : F) = 0 := by simpa using CharP.cast_eq_zero F 2
  have hker2 : ∀ x : S, D.π x = 0 ↔ (2 : S) ∣ x := fun x => by simpa using D.hπ_ker x
  let J := I_ω ⊔ Ideal.span {Φ}
  have hΦJ : Φ ∈ J := Ideal.mem_sup_right (Ideal.subset_span rfl)
  have hΦ_deg_lt : (1 : S[X]).degree < (X ^ (2 ^ (r - 1)) : S[X]).degree := by
    have hpos : 0 < 2 ^ (r - 1) := pow_pos (by norm_num) _
    rw [degree_one, degree_X_pow]
    exact WithBot.coe_lt_coe.mpr hpos
  have hΦ_monic : Φ.Monic := (monic_X_pow _).add_of_left hΦ_deg_lt
  have hΦ_deg : Φ.natDegree = 2 ^ (r - 1) := by
    dsimp [Φ]
    rw [natDegree_add_eq_left_of_degree_lt hΦ_deg_lt, natDegree_X_pow]
  let R := S[X] ⧸ Ideal.span {Φ}
  let mkR : S[X] →+* R := Ideal.Quotient.mk _
  let fR : S →+* R := mkR.comp C
  have h2M_R : (2 : R) ^ M = 0 := by
    have h1 : (2 : R) = fR ((2 : ℕ) : S) := by rw [map_natCast]; norm_cast
    rw [h1, ← map_pow, D.hpM_zero, map_zero]
  let t : R := mkR X
  let i_R : R := t ^ (2 ^ (r - 2))
  have hi_sq : i_R ^ 2 = -1 := by
    dsimp [i_R, t]
    rw [← pow_mul, ← pow_succ, show r - 2 + 1 = r - 1 by omega]
    have h0 : mkR Φ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    simp only [Φ, map_add, map_pow, map_one] at h0
    linear_combination h0
  let α : S := ω ^ (2 ^ (r - 2))
  have hα_step : (2 : R) ∣ (fR ω * t + 1) ^ (2 ^ (r - 2)) - (fR α * i_R + 1) := by
    have h1 : (2 : R) ∣ (fR ω * t + 1) ^ (2 ^ (r - 2)) -
        ((fR ω * t) ^ (2 ^ (r - 2)) + 1 ^ (2 ^ (r - 2))) := by
      simpa using add_pow_prime_pow_mod_p (p := 2) Nat.prime_two (r - 2) (fR ω * t) 1
    rw [one_pow, mul_pow, ← map_pow] at h1
    exact h1
  rcases hα_step with ⟨B, hB⟩
  have hpow_r2 : (fR ω * t + 1) ^ (2 ^ (r - 2)) = fR α * i_R + 1 + 2 * B := by
    linear_combination hB
  have hpow_r1 : ∃ C1 : R, (fR ω * t + 1) ^ (2 ^ (r - 1)) =
      fR (1 - α ^ 2) + 2 * fR α * i_R + 4 * C1 := by
    rw [show r - 1 = (r - 2) + 1 by omega, pow_succ, pow_mul, hpow_r2]
    refine ⟨B * (fR α * i_R + 1) + B ^ 2, ?_⟩
    rw [map_sub, map_one, map_pow fR α 2]
    linear_combination (fR α) ^ 2 * hi_sq
  rcases hpow_r1 with ⟨C1, hC1⟩
  have hpow_r : ∃ C2 : R, (fR ω * t + 1) ^ (2 ^ r) =
      fR ((α ^ 2 + 1) ^ 2) + 4 * fR (α * (1 - α ^ 2)) * i_R + 8 * C2 := by
    rw [show r = (r - 1) + 1 by omega, pow_succ, pow_mul, hC1]
    refine ⟨-(fR α) ^ 2 + C1 * (fR (1 - α ^ 2) + 2 * fR α * i_R) + 2 * C1 ^ 2, ?_⟩
    simp only [map_add, map_sub, map_mul, map_pow, map_one]
    linear_combination 4 * (fR α) ^ 2 * hi_sq
  rcases hpow_r with ⟨C2, hC2⟩
  let a : S := (α ^ 2 + 1) ^ 2
  have hpow_rm : ∃ C3 : R, (fR ω * t + 1) ^ (2 ^ r * m) =
      fR (a ^ m) + 4 * fR ((m : S) * a ^ (m - 1) * α * (1 - α ^ 2)) * i_R + 8 * C3 := by
    rw [pow_mul, hC2]
    have hrew : fR a + 4 * fR (α * (1 - α ^ 2)) * i_R + 8 * C2 =
        fR a + 4 * (fR (α * (1 - α ^ 2)) * i_R + 2 * C2) := by ring
    rw [hrew]
    rcases add_mul_pow_expand (fR a) 4 (fR (α * (1 - α ^ 2)) * i_R + 2 * C2) m hm with ⟨q, hq⟩
    refine ⟨(m : R) * (fR a) ^ (m - 1) * C2 + 2 * q, ?_⟩
    rw [hq]
    have hmR : fR (m : S) = (m : R) := map_natCast fR m
    simp only [map_mul, map_pow, hmR]
    ring
  rcases hpow_rm with ⟨C3, hC3⟩
  have hpowF : ∀ x : F, x ^ (2 ^ D.f) = x := by
    intro x
    by_cases hx : x = 0
    · rw [hx, zero_pow (pow_ne_zero D.f (by norm_num))]
    · have h1 : x ^ (Nat.card F - 1) = 1 := by
        let _ : Fintype F := Fintype.ofFinite F
        rw [Nat.card_eq_fintype_card]
        exact FiniteField.pow_card_sub_one_eq_one x hx
      have hpos : 1 ≤ 2 ^ D.f := Nat.one_le_pow D.f 2 (by norm_num)
      rw [show x ^ (2 ^ D.f) = x ^ (2 ^ D.f - 1) * x by rw [← pow_succ, Nat.sub_add_cancel hpos],
        ← D.hcardF, h1, one_mul]
  have hpowF_mul : ∀ (n : ℕ) (x : F), x ^ (2 ^ (D.f * n)) = x := by
    intro n x
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hpowF]
  have hπα2_m : (D.π (α ^ 2 + 1)) ^ m = 1 := by
    rw [map_add, map_pow, map_one]
    have hadd : (2 : F) ∣ (D.π ω + 1) ^ (2 ^ (r - 1)) - ((D.π ω) ^ (2 ^ (r - 1)) + 1 ^ (2 ^ (r - 1))) := by
      simpa using add_pow_prime_pow_mod_p (p := 2) Nat.prime_two (r - 1) (D.π ω) 1
    rw [h2F, zero_dvd_iff, sub_eq_zero, one_pow] at hadd
    have hα2 : (D.π α) ^ 2 = (D.π ω) ^ (2 ^ (r - 1)) := by
      dsimp [α]; rw [map_pow, ← pow_mul, ← pow_succ, show r - 2 + 1 = r - 1 by omega]
    rw [hα2, ← hadd, ← pow_mul, mul_comm, pow_mul, hunit_case, one_pow]
  let η₂ : S := (α ^ 2 + 1) ^ (2 ^ (D.f * M))
  have hη₂_π : D.π η₂ = D.π (α ^ 2 + 1) := by dsimp [η₂]; rw [map_pow, hpowF_mul M]
  have hη₂_m : η₂ ^ m = 1 := by
    dsimp [η₂]
    rw [← pow_mul, mul_comm (2 ^ (D.f * M)) m, pow_mul]
    have hdvd : ((2 : ℕ) : S) ∣ (α ^ 2 + 1) ^ m - 1 := by
      rw [← D.hπ_ker, map_sub, map_pow, map_one, hπα2_m, sub_self]
    have h2 := pow_prime_pow_sub_one_dvd Nat.prime_two (D.f * M) hdvd
    rw [add_sub_cancel] at h2
    have hle : M ≤ D.f * M + 1 := by
      have : M ≤ D.f * M := Nat.le_mul_of_pos_left M D.hf_pos
      omega
    have hzero : ((2 : ℕ) : S) ^ (D.f * M + 1) = 0 := by
      rcases pow_dvd_pow ((2 : ℕ) : S) hle with ⟨t, ht⟩
      rw [ht, D.hpM_zero, zero_mul]
    rw [hzero, zero_dvd_iff, sub_eq_zero] at h2
    exact h2
  have h4_am : (4 : S) ∣ a ^ m - 1 := by
    have h2c : (2 : S) ∣ (α ^ 2 + 1) - η₂ := by
      rw [← hker2, map_sub, hη₂_π, sub_self]
    rcases h2c with ⟨c, hc⟩
    have ha_eq : a = η₂ ^ 2 + 4 * (c * (η₂ + c)) := by
      dsimp [a]; rw [show α ^ 2 + 1 = η₂ + 2 * c by linear_combination hc]; ring
    rcases add_mul_pow_expand (η₂ ^ 2) 4 (c * (η₂ + c)) m hm with ⟨q, hq⟩
    rw [ha_eq, hq]
    have hη2m : (η₂ ^ 2) ^ m = 1 := by rw [← pow_mul, mul_comm, pow_mul, hη₂_m, one_pow]
    rw [hη2m]
    refine ⟨(m : S) * (η₂ ^ 2) ^ (m - 1) * (c * (η₂ + c)) + 4 * q, ?_⟩
    ring
  rcases h4_am with ⟨u', hu'⟩
  let v : S := (m : S) * a ^ (m - 1) * α * (1 - α ^ 2)
  let q_R : R := fR u' + fR v * i_R + 2 * C3
  have hz0_eq : (fR ω * t + 1) ^ (2 ^ r * m) - 1 = 4 * q_R := by
    rw [hC3]
    have ham : fR (a ^ m) - 1 = 4 * fR u' := by
      have h1 := congrArg fR hu'
      rw [map_sub, map_one, map_mul, map_ofNat] at h1
      exact h1
    dsimp [q_R, v]
    linear_combination ham
  obtain ⟨u_lift, hu_lift, hlift⟩ := lift_two_pow h2M_R (k - r) ⟨q_R, hz0_eq⟩
  have hN_eq : N = 2 ^ r * m * 2 ^ (k - r) := by
    dsimp [N]
    have : 2 ^ k = 2 ^ r * 2 ^ (k - r) := by rw [← pow_add, Nat.add_sub_cancel' hrk]
    rw [this]; ring
  have hgN_R : (fR ω * t + 1) ^ N - 1 = 2 ^ (k - r + 2) * (u_lift * q_R) := by
    rw [hN_eq, pow_mul, show (fR ω * t + 1) ^ (2 ^ r * m) =
        1 + ((fR ω * t + 1) ^ (2 ^ r * m) - 1) by ring, hlift, hz0_eq]
    have hpow : (2 : R) ^ (k - r) * 4 = 2 ^ (k - r + 2) := by
      rw [show (4 : R) = 2 ^ 2 by norm_num, ← pow_add]
    linear_combination (u_lift * q_R) * hpow
  obtain ⟨Q_P, hQ_P⟩ := Ideal.Quotient.mk_surjective q_R
  have hprod_mem : C (((2 : ℕ) : S) ^ (k - r + 2)) * Q_P ∈ J := by
    rcases hu_lift.exists_right_inv with ⟨u_inv, hu_inv⟩
    obtain ⟨U_P, hU_P⟩ := Ideal.Quotient.mk_surjective u_inv
    have hdiff : ((C ω * X + 1) ^ N - 1) * U_P - C (((2 : ℕ) : S) ^ (k - r + 2)) * Q_P ∈ Ideal.span {Φ} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change ((fR ω * t + 1) ^ N - 1) * mkR U_P - fR (((2 : ℕ) : S) ^ (k - r + 2)) * mkR Q_P = 0
      rw [hgN_R, hU_P, hQ_P, map_pow, map_natCast]
      have h1 : (2 : R) ^ (k - r + 2) * (u_lift * q_R) * u_inv =
          (2 : R) ^ (k - r + 2) * ((u_lift * u_inv) * q_R) := by ring
      rw [h1, hu_inv, one_mul]
      norm_cast
      exact sub_self _
    have hgp : (C ω * X + 1) ^ N - 1 ∈ J :=
      Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    have h1 : C (((2 : ℕ) : S) ^ (k - r + 2)) * Q_P =
        ((C ω * X + 1) ^ N - 1) * U_P - (((C ω * X + 1) ^ N - 1) * U_P - C (((2 : ℕ) : S) ^ (k - r + 2)) * Q_P) := by
      ring
    rw [h1]
    exact Ideal.sub_mem J (Ideal.mul_mem_right _ J hgp) (Ideal.mem_sup_right hdiff)
  have hfac1 := card_poly_quot_monic_p_pow D
    (I := J ⊔ Ideal.span ({C (((2 : ℕ) : S) ^ (k - r + 2))} : Set S[X])) hΦ_monic
    (Ideal.mem_sup_left hΦJ) (k - r + 2) (Ideal.mem_sup_right (Ideal.subset_span rfl))
  rw [hΦ_deg] at hfac1
  have hv_ne : D.π v ≠ 0 := by
    dsimp [v, a]
    have hmF : D.π (m : S) ≠ 0 := by
      rw [map_natCast]
      intro h0; exact h2m ((CharP.cast_eq_zero_iff F 2 m).mp h0)
    have hω0 : D.π ω ≠ 0 := by
      intro h0
      have := congrArg D.π hωm
      rw [map_pow, h0, zero_pow hm.ne', map_one] at this
      exact zero_ne_one this
    have hα0 : D.π α ≠ 0 := by dsimp [α]; rw [map_pow]; exact pow_ne_zero _ hω0
    have hα1 : D.π α ≠ 1 := by
      intro h1
      have h2 : (D.π ω + 1) ^ (2 ^ (r - 2)) = 0 := by
        have hadd : (2 : F) ∣ (D.π ω + 1) ^ (2 ^ (r - 2)) - ((D.π ω) ^ (2 ^ (r - 2)) + 1 ^ (2 ^ (r - 2))) := by
          simpa using add_pow_prime_pow_mod_p (p := 2) Nat.prime_two (r - 2) (D.π ω) 1
        rw [h2F, zero_dvd_iff, sub_eq_zero, one_pow] at hadd
        rw [hadd, ← map_pow]
        change D.π α + 1 = 0
        rw [h1]; linear_combination h2F
      have hωp1 : D.π ω + 1 = 0 := eq_zero_of_pow_eq_zero h2
      rw [hωp1, zero_pow hm.ne'] at hunit_case
      exact zero_ne_one hunit_case
    have h1α2 : D.π (1 - α ^ 2) ≠ 0 := by
      rw [map_sub, map_one, map_pow]
      intro h0
      have hsq : (D.π α - 1) ^ 2 = 0 := by linear_combination -h0 + (1 - D.π α) * h2F
      exact hα1 (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsq))
    have hα2p1 : D.π (α ^ 2 + 1) ≠ 0 := by
      rw [map_add, map_pow, map_one]
      intro h0
      have hsq : (D.π α - 1) ^ 2 = 0 := by linear_combination h0 - D.π α * h2F
      exact hα1 (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsq))
    simp only [map_mul, map_pow]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hmF (pow_ne_zero _ (pow_ne_zero _ hα2p1))) hα0) h1α2
  have hfac2 := bound_p2_high_qfac hr2 D hΦJ hv_ne hQ_P
  have : Finite (S[X] ⧸ (J ⊔ Ideal.span {C (((2 : ℕ) : S) ^ (k - r + 2))})) := hfac1.1
  have : Finite (S[X] ⧸ (J ⊔ Ideal.span {Q_P})) := hfac2.1
  have ⟨hfinJ, hdvdJ⟩ := card_quotient_dvd_mul J (C (((2 : ℕ) : S) ^ (k - r + 2))) Q_P hprod_mem
  refine ⟨hfinJ, hdvdJ.trans ?_⟩
  have hmul := mul_dvd_mul hfac1.2 hfac2.2
  rw [← pow_add, mul_assoc D.f, ← mul_add] at hmul
  exact hmul

/-- Local bound at `p = 2` on a single `ω`-factor `X ^ (2 ^ k) - 1`. -/
private lemma bound_p2_root {M m k : ℕ} {F : Type} [Field F] [Finite F] [CharP F 2]
    (hm : 0 < m) (h2m : ¬ 2 ∣ m) (hk : 1 ≤ k)
    (D : UnramifiedData 2 M m F) {ω : AdjoinRoot D.h} (hωm : ω ^ m = 1) :
    let S := AdjoinRoot D.h
    let N := 2 ^ k * m
    let I_ω : Ideal S[X] :=
      Ideal.span {X ^ (2 ^ k) - 1, (C ω * X + 1) ^ N - 1, (C ω * X - 1) ^ N - 1}
    Finite (S[X] ⧸ I_ω) ∧ Nat.card (S[X] ⧸ I_ω) ∣ 2 ^ (D.f * ((k + 2) * 2 ^ k)) := by
  intro S N I_ω
  -- Assemble the factorization X ^ (2 ^ k) - 1 = (X - 1) * (X + 1) * ∏_{r=2..k} (X^(2^(r-1)) + 1)
  let factors : List S[X] :=
    (X - 1) :: (X + 1) :: (List.range (k - 1)).map (fun i => X ^ (2 ^ (i + 1)) + 1)
  have hprod_eq : factors.prod = X ^ (2 ^ k) - 1 := by
    have hstep : ∀ n : ℕ, 1 ≤ n →
        ((X - 1 : S[X]) :: (X + 1) :: (List.range (n - 1)).map (fun i => X ^ (2 ^ (i + 1)) + 1)).prod =
        X ^ (2 ^ n) - 1 := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
        cases n with
        | zero =>
          simp only [Nat.sub_self, List.range_zero, List.map_nil, List.prod_cons, List.prod_nil,
            mul_one]
          ring
        | succ n =>
          have h1 : n + 1 + 1 - 1 = (n + 1 - 1) + 1 := by omega
          rw [h1, List.range_succ, List.map_append, List.map_singleton, List.prod_cons,
            List.prod_cons, List.prod_append, List.prod_singleton]
          have ih' := ih (by omega)
          simp only [List.prod_cons] at ih'
          have hrew : (X - 1 : S[X]) * ((X + 1) * ((List.map (fun i => X ^ 2 ^ (i + 1) + 1)
              (List.range (n + 1 - 1))).prod * (X ^ 2 ^ (n + 1 - 1 + 1) + 1))) =
              ((X - 1) * ((X + 1) * (List.map (fun i => X ^ 2 ^ (i + 1) + 1)
                (List.range (n + 1 - 1))).prod)) * (X ^ 2 ^ (n + 1) + 1) := by
            have : n + 1 - 1 + 1 = n + 1 := by omega
            rw [this]; ring
          rw [hrew, ih']
          have hpow : (X ^ (2 ^ (n + 1)) : S[X]) ^ 2 = X ^ (2 ^ (n + 2)) := by
            rw [← pow_mul, ← pow_succ]
          linear_combination -hpow
    exact hstep k hk
  have hprod_mem : factors.prod ∈ I_ω := by
    rw [hprod_eq]; exact Ideal.subset_span (Set.mem_insert _ _)
  have hfin_all : ∀ P ∈ factors, Finite (S[X] ⧸ (I_ω ⊔ Ideal.span {P})) := by
    intro P hP
    dsimp [factors] at hP
    rcases List.mem_cons.mp hP with rfl | hP
    · simpa using (bound_p2_linear hm h2m hk D hωm (s := 1) (by norm_num)).1
    · rcases List.mem_cons.mp hP with rfl | hP
      · have h1 : (X + 1 : S[X]) = X - C (-1) := by simp
        rw [h1]; exact (bound_p2_linear hm h2m hk D hωm (s := -1) (by norm_num)).1
      · rcases List.mem_map.mp hP with ⟨i, hi, rfl⟩
        rw [List.mem_range] at hi
        have := (bound_p2_high (k := k) (r := i + 2) hm h2m (by omega) (by omega) D hωm).1
        simpa using this
  have ⟨hfin_tot, hdvd_tot⟩ := card_quotient_dvd_list_prod I_ω factors hprod_mem hfin_all
  refine ⟨hfin_tot, hdvd_tot.trans ?_⟩
  have hbound_list :
      (factors.map (fun P => Nat.card (S[X] ⧸ (I_ω ⊔ Ideal.span {P})))).prod ∣
      2 ^ (D.f * ((k + 1) + (k + 1) +
        ((List.range (k - 1)).map (fun i => (k - (i + 2) + 2) * 2 ^ (i + 1) + 2 ^ i)).sum)) := by
    dsimp [factors]
    simp only [List.map_cons, List.prod_cons, List.map_map]
    have hd1 : Nat.card (S[X] ⧸ (I_ω ⊔ Ideal.span {X - 1})) ∣ 2 ^ (D.f * (k + 1)) := by
      simpa using (bound_p2_linear hm h2m hk D hωm (s := 1) (by norm_num)).2
    have hd2 : Nat.card (S[X] ⧸ (I_ω ⊔ Ideal.span {X + 1})) ∣ 2 ^ (D.f * (k + 1)) := by
      have h1 : (X + 1 : S[X]) = X - C (-1) := by simp
      rw [h1]; exact (bound_p2_linear hm h2m hk D hωm (s := -1) (by norm_num)).2
    have hd3 : ∀ L : List ℕ, (∀ i ∈ L, i < k - 1) →
        (L.map ((fun P => Nat.card (S[X] ⧸ (I_ω ⊔ Ideal.span {P}))) ∘
          fun i => X ^ (2 ^ (i + 1)) + 1)).prod ∣
        2 ^ (D.f * (L.map (fun i => (k - (i + 2) + 2) * 2 ^ (i + 1) + 2 ^ i)).sum) := by
      intro L hL
      induction L with
      | nil => simp
      | cons i rest ih =>
        simp only [List.map_cons, List.prod_cons, List.sum_cons, Function.comp_apply,
          mul_add, pow_add]
        have hi : i < k - 1 := hL i (List.mem_cons_self ..)
        have hstep := (bound_p2_high (k := k) (r := i + 2) hm h2m (by omega) (by omega) D hωm).2
        exact mul_dvd_mul (by simpa [mul_add, pow_add] using hstep)
          (ih (fun j hj => hL j (List.mem_cons_of_mem i hj)))
    have hd3' := hd3 (List.range (k - 1)) (fun i hi => List.mem_range.mp hi)
    rw [mul_add, mul_add, pow_add, pow_add, mul_assoc]
    exact mul_dvd_mul hd1 (mul_dvd_mul hd2 hd3')
  refine hbound_list.trans (pow_dvd_pow 2 (Nat.mul_le_mul_left D.f ?_))
  have hgeom : ∀ n : ℕ, ((List.range n).map (fun i => 2 ^ (i + 1))).sum + 2 = 2 ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
      have : 2 ^ (n + 2) = 2 ^ (n + 1) + 2 ^ (n + 1) := by ring
      omega
  have hineq : ∀ n : ℕ, 1 ≤ n →
      (n + 1) + (n + 1) +
        ((List.range (n - 1)).map (fun i => (n - (i + 2) + 2) * 2 ^ (i + 1) + 2 ^ i)).sum ≤
      (n + 2) * 2 ^ n := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      cases n with
      | zero => simp
      | succ n =>
        have ih' := ih (by omega)
        have hsub1 : n + 1 + 1 - 1 = n + 1 := by omega
        have hsub0 : n + 1 - 1 = n := by omega
        rw [hsub0] at ih'
        rw [hsub1, List.range_succ, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton]
        have hshift :
            ((List.range n).map (fun i => (n + 1 + 1 - (i + 2) + 2) * 2 ^ (i + 1) + 2 ^ i)).sum =
            ((List.range n).map (fun i => (n + 1 - (i + 2) + 2) * 2 ^ (i + 1) + 2 ^ i)).sum +
            ((List.range n).map (fun i => 2 ^ (i + 1))).sum := by
          have haux : ∀ L : List ℕ, (∀ i ∈ L, i < n) →
              (L.map (fun i => (n + 1 + 1 - (i + 2) + 2) * 2 ^ (i + 1) + 2 ^ i)).sum =
              (L.map (fun i => (n + 1 - (i + 2) + 2) * 2 ^ (i + 1) + 2 ^ i)).sum +
              (L.map (fun i => 2 ^ (i + 1))).sum := by
            intro L hL
            induction L with
            | nil => simp
            | cons a as iha =>
              have ha := hL a (List.mem_cons_self ..)
              simp only [List.map_cons, List.sum_cons]
              have hsub : n + 1 + 1 - (a + 2) + 2 = (n + 1 - (a + 2) + 2) + 1 := by omega
              rw [hsub, add_mul, one_mul, iha (fun b hb => hL b (List.mem_cons_of_mem a hb))]
              ring
          exact haux (List.range n) (fun i hi => List.mem_range.mp hi)
        have hg := hgeom n
        have htail : (n + 1 + 1 - (n + 2) + 2) * 2 ^ (n + 1) + 2 ^ n = 2 * 2 ^ (n + 1) + 2 ^ n := by
          have : n + 1 + 1 - (n + 2) = 0 := by omega
          rw [this]
        have hpow1 : 2 ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by ring
        have hpow2 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
        rw [hshift, htail, hpow1]
        have h2ge : 2 ^ n ≤ 2 ^ (n + 1) := by omega
        have hmul_step : (n + 1 + 2) * 2 ^ (n + 1) + 3 * 2 ^ (n + 1) + 2 ^ n ≤
            (n + 1 + 1 + 2) * (2 * 2 ^ (n + 1)) := by
          have h1 : (n + 1 + 1 + 2) * (2 * 2 ^ (n + 1)) =
              (n + 1 + 2) * 2 ^ (n + 1) + 3 * 2 ^ (n + 1) + 2 ^ (n + 1) + (n + 1) * 2 ^ (n + 1) := by
            ring
          omega
        omega
  exact hineq k hk

/-- Layer `r = 0` (`X - 1`) bound at `p = 3`. -/
private lemma bound_p3_zero {M m k : ℕ} {F : Type} [Field F] [Finite F] [CharP F 3]
    (hM : 3 ≤ M) (hm : 0 < m) (h3m : ¬ 3 ∣ m)
    (D : UnramifiedData 3 M m F) {ω : AdjoinRoot D.h}
    (hωm : ω ^ m = 1) (hωσ : D.σ ω = ω ^ 3) :
    let S := AdjoinRoot D.h
    let N := 3 ^ k * m
    let I_ω : Ideal S[X] :=
      Ideal.span {X ^ (3 ^ k) - 1, (C ω * X + 1) ^ N - 1, (C ω * X - 1) ^ N - 1}
    Finite (S[X] ⧸ (I_ω ⊔ Ideal.span {X - 1})) ∧
      Nat.card (S[X] ⧸ (I_ω ⊔ Ideal.span {X - 1})) ∣ 3 ^ (D.f * (k + 1)) := by
  intro S N I_ω
  have : Nontrivial S := ⟨⟨(0 : S), (1 : S), fun h => zero_ne_one (by
    have h' := congrArg D.π h; rwa [map_zero, map_one] at h')⟩⟩
  have h3F : (3 : F) = 0 := by simpa using CharP.cast_eq_zero F 3
  have hker3 : ∀ x : S, D.π x = 0 ↔ (3 : S) ∣ x := fun x => by simpa using D.hπ_ker x
  have h3M : (3 : S) ^ M = 0 := by simpa using D.hpM_zero
  have hpowF : ∀ x : F, x ^ (3 ^ D.f) = x := by
    intro x
    by_cases hx : x = 0
    · rw [hx, zero_pow (pow_ne_zero D.f (by norm_num))]
    · have h1 : x ^ (Nat.card F - 1) = 1 := by
        let _ : Fintype F := Fintype.ofFinite F
        rw [Nat.card_eq_fintype_card]
        exact FiniteField.pow_card_sub_one_eq_one x hx
      have hpos : 1 ≤ 3 ^ D.f := Nat.one_le_pow D.f 3 (by norm_num)
      rw [show x ^ (3 ^ D.f) = x ^ (3 ^ D.f - 1) * x by rw [← pow_succ, Nat.sub_add_cancel hpos],
        ← D.hcardF, h1, one_mul]
  have hpowF_mul : ∀ (n : ℕ) (x : F), x ^ (3 ^ (D.f * n)) = x := by
    intro n x
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hpowF]
  let J := I_ω ⊔ Ideal.span {X - 1}
  have hX1 : (X - 1 : S[X]) ∈ J := Ideal.mem_sup_right (Ideal.subset_span rfl)
  have hmon : (X - 1 : S[X]).Monic := by simpa using Polynomial.monic_X_sub_C (1 : S)
  have hdeg : (X - 1 : S[X]).natDegree = 1 := by simpa using Polynomial.natDegree_X_sub_C (1 : S)
  have hp_mem : C ((ω + 1) ^ N - 1) ∈ J := by
    have hdvd : (X - 1 : S[X]) ∣ ((C ω * X + 1) ^ N - 1) - C ((ω + 1) ^ N - 1) := by
      rw [show (X - 1 : S[X]) = X - C 1 by simp, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
      simp
    rcases hdvd with ⟨q, hq⟩
    have h1 : C ((ω + 1) ^ N - 1) = ((C ω * X + 1) ^ N - 1) - (X - 1) * q := by
      linear_combination -hq
    rw [h1]
    exact Ideal.sub_mem J
      (Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
      (Ideal.mul_mem_right q J hX1)
  by_cases hunit_case : (D.π ω + 1) ^ m ≠ 1
  · have hne : D.π ((ω + 1) ^ N - 1) ≠ 0 := by
      simp only [map_sub, map_pow, map_add, map_one, sub_ne_zero]
      dsimp [N]
      rw [mul_comm, pow_mul]
      intro h1
      have h2 : ((D.π ω + 1) ^ m - 1) ^ (3 ^ k) = 0 := by
        have hadd : (3 : F) ∣ ((D.π ω + 1) ^ m + (-1)) ^ (3 ^ k) -
            (((D.π ω + 1) ^ m) ^ (3 ^ k) + (-1) ^ (3 ^ k)) := by
          simpa using add_pow_prime_pow_mod_p (p := 3) Nat.prime_three k ((D.π ω + 1) ^ m) (-1)
        rw [h3F, zero_dvd_iff, sub_eq_zero] at hadd
        have hneg : (-1 : F) ^ (3 ^ k) = -1 := (Odd.pow (by decide : Odd 3)).neg_one_pow
        rw [show (D.π ω + 1) ^ m - 1 = (D.π ω + 1) ^ m + (-1) by ring, hadd, h1, hneg]
        ring
      exact hunit_case (sub_eq_zero.mp (eq_zero_of_pow_eq_zero h2))
    have hu : IsUnit (C ((ω + 1) ^ N - 1) : S[X]) :=
      (isUnit_of_map_ne_zero D.hpM_zero D.hπ_ker D.hπ_surj hne).map C
    have ⟨hfin, hcard⟩ := card_quot_eq_one_of_isUnit_mem hp_mem hu
    exact ⟨hfin, by rw [hcard]; exact one_dvd _⟩
  · push Not at hunit_case
    have h3dvd : (3 : S) ∣ (ω + 1) ^ m - 1 := by
      rw [← hker3]
      simp only [map_sub, map_pow, map_add, map_one, hunit_case, sub_self]
    rcases h3dvd with ⟨t, ht⟩
    have ht_ne : D.π t ≠ 0 := by
      intro ht0
      have h3t : (3 : S) ∣ t := (hker3 t).mp ht0
      rcases h3t with ⟨t', ht'⟩
      have h9_pow : (9 : S) ∣ (ω + 1) ^ m - 1 := ⟨t', by rw [ht, ht']; ring⟩
      let η : S := (ω + 1) ^ (3 ^ (D.f * M))
      have hη_π : D.π η = D.π ω + 1 := by
        dsimp [η]; rw [map_pow, map_add, map_one, hpowF_mul M]
      have hη_m : η ^ m = 1 := by
        dsimp [η]
        rw [← pow_mul, mul_comm (3 ^ (D.f * M)) m, pow_mul]
        have hdvd3 : ((3 : ℕ) : S) ∣ (ω + 1) ^ m - 1 := ⟨t, by simpa using ht⟩
        have h2 := pow_prime_pow_sub_one_dvd Nat.prime_three (D.f * M) hdvd3
        rw [add_sub_cancel] at h2
        have hle : M ≤ D.f * M + 1 := by
          have : M ≤ D.f * M := Nat.le_mul_of_pos_left M D.hf_pos
          omega
        have hzero : ((3 : ℕ) : S) ^ (D.f * M + 1) = 0 := by
          rcases pow_dvd_pow ((3 : ℕ) : S) hle with ⟨w, hw⟩
          rw [hw, D.hpM_zero, zero_mul]
        rw [hzero, zero_dvd_iff, sub_eq_zero] at h2
        exact h2
      have hη_σ : D.σ η = η ^ 3 := by
        dsimp [η]
        rw [map_pow, ← pow_mul, mul_comm (3 ^ (D.f * M)) 3]
        have hd : ((3 : ℕ) : S) ∣ D.σ (ω + 1) - (ω + 1) ^ 3 := by
          rw [← D.hπ_ker, map_sub, D.hσ_mod, map_pow, sub_self]
        have h2 := pow_prime_pow_sub_pow_dvd Nat.prime_three (D.f * M) hd
        have hle : M ≤ D.f * M + 1 := by
          have : M ≤ D.f * M := Nat.le_mul_of_pos_left M D.hf_pos
          omega
        have hzero : ((3 : ℕ) : S) ^ (D.f * M + 1) = 0 := by
          rcases pow_dvd_pow ((3 : ℕ) : S) hle with ⟨w, hw⟩
          rw [hw, D.hpM_zero, zero_mul]
        rw [hzero, zero_dvd_iff, sub_eq_zero, ← pow_mul] at h2
        exact h2
      have h3c : (3 : S) ∣ (ω + 1) - η := by
        rw [← hker3, map_sub, map_add, map_one, hη_π, sub_self]
      rcases h3c with ⟨c, hc⟩
      rcases add_mul_pow_expand η 3 c m hm with ⟨q, hq⟩
      have h9c : ((3 : ℕ) : S) ^ 2 ∣ ((3 : ℕ) : S) ^ 1 * ((m : S) * η ^ (m - 1) * c) := by
        have h1 : (ω + 1) ^ m - 1 = 3 * ((m : S) * η ^ (m - 1) * c) + 9 * q := by
          rw [show ω + 1 = η + 3 * c by linear_combination hc, hq, hη_m]; ring
        rcases h9_pow with ⟨r9, hr9⟩
        refine ⟨r9 - q, ?_⟩
        push_cast
        linear_combination hr9 - h1
      have h3mc : ((3 : ℕ) : S) ∣ (m : S) * η ^ (m - 1) * c :=
        dvd_of_pow_mul_dvd Nat.prime_three D (a := 1) (by omega) h9c
      have h3c' : (3 : S) ∣ c := by
        rw [← hker3]
        have h0 := (D.hπ_ker _).mpr h3mc
        rw [map_mul, map_mul, map_natCast, map_pow] at h0
        have hmF : (m : F) ≠ 0 := fun hz => h3m ((CharP.cast_eq_zero_iff F 3 m).mp hz)
        have hη0 : D.π η ≠ 0 := by
          intro hz
          have := congrArg D.π hη_m
          rw [map_pow, hz, zero_pow hm.ne', map_one] at this
          exact zero_ne_one this
        rcases mul_eq_zero.mp h0 with h1 | h2
        · rcases mul_eq_zero.mp h1 with h3 | h4
          · exact absurd h3 hmF
          · exact absurd h4 (pow_ne_zero _ hη0)
        · exact h2
      rcases h3c' with ⟨c', hc'⟩
      have hω9 : ω + 1 = η + 9 * c' := by rw [hc'] at hc; linear_combination hc
      have hσ_eq : ω ^ 3 + 1 = η ^ 3 + 9 * D.σ c' := by
        have h1 := congrArg D.σ hω9
        rw [map_add, map_add, map_one, map_mul, map_ofNat, hωσ, hη_σ] at h1
        exact h1
      have hcube : (ω + 1) ^ 3 = η ^ 3 + 9 * (3 * η ^ 2 * c' + 27 * η * c' ^ 2 + 81 * c' ^ 3) := by
        rw [hω9]; ring
      have h9_3 : ((3 : ℕ) : S) ^ 2 ∣ ((3 : ℕ) : S) ^ 1 * (ω * (ω + 1)) := by
        refine ⟨3 * η ^ 2 * c' + 27 * η * c' ^ 2 + 81 * c' ^ 3 - D.σ c', ?_⟩
        push_cast
        linear_combination hcube - hσ_eq
      have h3ω : ((3 : ℕ) : S) ∣ ω * (ω + 1) :=
        dvd_of_pow_mul_dvd Nat.prime_three D (a := 1) (by omega) h9_3
      have h0 := (D.hπ_ker _).mpr h3ω
      rw [map_mul, map_add, map_one] at h0
      have hω0 : D.π ω ≠ 0 := by
        intro hz
        have := congrArg D.π hωm
        rw [map_pow, hz, zero_pow hm.ne', map_one] at this
        exact zero_ne_one this
      have hω1 : D.π ω + 1 ≠ 0 := by
        intro hz
        rw [hz, zero_pow hm.ne'] at hunit_case
        exact zero_ne_one hunit_case
      exact mul_ne_zero hω0 hω1 h0
    have ht_unit : IsUnit t := isUnit_of_map_ne_zero D.hpM_zero D.hπ_ker D.hπ_surj ht_ne
    obtain ⟨u, hu, hlift⟩ := lift_three_pow h3M k ⟨t, ht⟩
    have hN_eq : N = m * 3 ^ k := mul_comm _ _
    have hωN : (ω + 1) ^ N - 1 = 3 ^ (k + 1) * (u * t) := by
      rw [hN_eq, pow_mul, show (ω + 1) ^ m = 1 + ((ω + 1) ^ m - 1) by ring, hlift, ht, pow_succ]
      ring
    have hu_tot : IsUnit (u * t) := hu.mul ht_unit
    rcases hu_tot.exists_right_inv with ⟨v, hv⟩
    have h3k1_mem : C (((3 : ℕ) : S) ^ (k + 1)) ∈ J := by
      have hmul : C ((ω + 1) ^ N - 1) * C v = C (((3 : ℕ) : S) ^ (k + 1)) := by
        rw [← map_mul, hωN, mul_assoc, hv, mul_one]; simp
      rw [← hmul]
      exact Ideal.mul_mem_right _ J hp_mem
    have ⟨hfin, hdvd⟩ := card_poly_quot_monic_p_pow D hmon hX1 (k + 1) h3k1_mem
    rw [hdeg, mul_one] at hdvd
    exact ⟨hfin, hdvd⟩

/-- Unit-case helper for `bound_p3_high`: if `(D.π ω + D.π sgn) ^ m ≠ 1`, then `J = ⊤`. -/
private lemma bound_p3_high_unit {M m k r : ℕ} {F : Type} [Field F] [Finite F] [CharP F 3]
    (hm : 0 < m) (hr1 : 1 ≤ r) (hrk : r ≤ k)
    (D : UnramifiedData 3 M m F) {ω sgn : AdjoinRoot D.h}
    (hne_m : (D.π ω + D.π sgn) ^ m ≠ 1)
    (hmem_set : C ω * X + C sgn ∈ ({C ω * X + 1, C ω * X - 1} : Set (AdjoinRoot D.h)[X])) :
    let S := AdjoinRoot D.h
    let N := 3 ^ k * m
    let I_ω : Ideal S[X] :=
      Ideal.span {X ^ (3 ^ k) - 1, (C ω * X + 1) ^ N - 1, (C ω * X - 1) ^ N - 1}
    let Φ : S[X] := X ^ (2 * 3 ^ (r - 1)) + X ^ (3 ^ (r - 1)) + 1
    Finite (S[X] ⧸ (I_ω ⊔ Ideal.span {Φ})) ∧ Nat.card (S[X] ⧸ (I_ω ⊔ Ideal.span {Φ})) = 1 := by
  intro S N I_ω Φ
  have h3F : (3 : F) = 0 := by simpa using CharP.cast_eq_zero F 3
  let J := I_ω ⊔ Ideal.span {Φ}
  let R := S[X] ⧸ Ideal.span {Φ}
  let mkR : S[X] →+* R := Ideal.Quotient.mk _
  let fR : S →+* R := mkR.comp C
  have h3M_R : (3 : R) ^ M = 0 := by
    have h1 : (3 : R) = fR ((3 : ℕ) : S) := by rw [map_natCast]; norm_cast
    rw [h1, ← map_pow, D.hpM_zero, map_zero]
  let t : R := mkR X
  let U : R := t ^ (3 ^ (r - 1))
  have hU_rel : U ^ 2 + U + 1 = 0 := by
    have h0 : mkR Φ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    simp only [Φ, map_add, map_pow, map_one] at h0
    have hsq : t ^ (2 * 3 ^ (r - 1)) = U ^ 2 := by dsimp [U]; rw [← pow_mul, mul_comm]
    rw [hsq] at h0
    exact h0
  have hU3 : U ^ 3 = 1 := by linear_combination (U - 1) * hU_rel
  have ht3k : t ^ (3 ^ k) = 1 := by
    have heq : 3 ^ k = 3 ^ r * 3 ^ (k - r) := by rw [← pow_add, Nat.add_sub_cancel' hrk]
    have ht_r : t ^ (3 ^ r) = 1 := by
      rw [show r = (r - 1) + 1 by omega, pow_succ, pow_mul]
      exact hU3
    rw [heq, pow_mul, ht_r, one_pow]
  have hpow_mod3 : (3 : R) ∣ (fR ω * t + fR sgn) ^ (3 ^ k) - fR (ω ^ (3 ^ k) + sgn ^ (3 ^ k)) := by
    have h1 : (3 : R) ∣ (fR ω * t + fR sgn) ^ (3 ^ k) -
        ((fR ω * t) ^ (3 ^ k) + (fR sgn) ^ (3 ^ k)) := by
      simpa using add_pow_prime_pow_mod_p (p := 3) Nat.prime_three k (fR ω * t) (fR sgn)
    rw [mul_pow, ht3k, mul_one, ← map_pow, ← map_pow, ← map_add] at h1
    exact h1
  rcases hpow_mod3 with ⟨b, hb⟩
  have hstep1 : (fR ω * t + fR sgn) ^ (3 ^ k) = fR (ω ^ (3 ^ k) + sgn ^ (3 ^ k)) + 3 * b := by
    linear_combination hb
  have hpow_m : (3 : R) ∣ (fR ω * t + fR sgn) ^ N - fR ((ω ^ (3 ^ k) + sgn ^ (3 ^ k)) ^ m) := by
    dsimp [N]
    rw [pow_mul, hstep1]
    rcases add_mul_pow_expand (fR (ω ^ (3 ^ k) + sgn ^ (3 ^ k))) 3 b m hm with ⟨q, hq⟩
    rw [hq, map_pow]
    refine ⟨(m : R) * (fR (ω ^ (3 ^ k) + sgn ^ (3 ^ k))) ^ (m - 1) * b + 3 * q, ?_⟩
    ring
  have hu_const : IsUnit ((ω ^ (3 ^ k) + sgn ^ (3 ^ k)) ^ m - 1) := by
    apply isUnit_of_map_ne_zero D.hpM_zero D.hπ_ker D.hπ_surj
    simp only [map_sub, map_pow, map_add, map_one, sub_ne_zero]
    have hadd : (3 : F) ∣ (D.π ω + D.π sgn) ^ (3 ^ k) -
        ((D.π ω) ^ (3 ^ k) + (D.π sgn) ^ (3 ^ k)) := by
      simpa using add_pow_prime_pow_mod_p (p := 3) Nat.prime_three k (D.π ω) (D.π sgn)
    rw [h3F, zero_dvd_iff, sub_eq_zero] at hadd
    rw [← hadd, ← pow_mul, mul_comm, pow_mul]
    intro h1
    have h2 : ((D.π ω + D.π sgn) ^ m - 1) ^ (3 ^ k) = 0 := by
      have hadd2 : (3 : F) ∣ ((D.π ω + D.π sgn) ^ m + (-1)) ^ (3 ^ k) -
          (((D.π ω + D.π sgn) ^ m) ^ (3 ^ k) + (-1) ^ (3 ^ k)) := by
        simpa using add_pow_prime_pow_mod_p (p := 3) Nat.prime_three k ((D.π ω + D.π sgn) ^ m) (-1)
      rw [h3F, zero_dvd_iff, sub_eq_zero] at hadd2
      have hneg : (-1 : F) ^ (3 ^ k) = -1 := (Odd.pow (by decide : Odd 3)).neg_one_pow
      rw [show (D.π ω + D.π sgn) ^ m - 1 = (D.π ω + D.π sgn) ^ m + (-1) by ring,
        hadd2, h1, hneg]
      ring
    exact hne_m (sub_eq_zero.mp (eq_zero_of_pow_eq_zero h2))
  rcases hu_const.exists_right_inv with ⟨uinv, huinv⟩
  have hu_R : IsUnit ((fR ω * t + fR sgn) ^ N - 1) := by
    have h1 : (3 : R) ∣ 1 - ((fR ω * t + fR sgn) ^ N - 1) * fR uinv := by
      rcases hpow_m with ⟨d, hd⟩
      refine ⟨-d * fR uinv, ?_⟩
      have h2 : fR ((ω ^ (3 ^ k) + sgn ^ (3 ^ k)) ^ m - 1) * fR uinv = 1 := by
        rw [← map_mul, huinv, map_one]
      rw [map_sub, map_one] at h2
      linear_combination -h2 - fR uinv * hd
    exact isUnit_of_mul_isUnit_left (isUnit_of_one_sub_dvd (p := 3) (by simpa using h3M_R) (by simpa using h1))
  rcases hu_R.exists_right_inv with ⟨v_R, hv_R⟩
  obtain ⟨v_P, rfl⟩ := Ideal.Quotient.mk_surjective v_R
  have hgen_J : (C ω * X + C sgn) ^ N - 1 ∈ J := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem_set
    rcases hmem_set with h1 | h2
    · rw [h1]; exact Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    · rw [h2]; exact Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  have h1_mem : (1 : S[X]) ∈ J := by
    have hdiff : ((C ω * X + C sgn) ^ N - 1) * v_P - 1 ∈ Ideal.span {Φ} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      simp only [map_sub, map_mul, map_pow, map_add, map_one]
      change ((fR ω * t + fR sgn) ^ N - 1) * mkR v_P - 1 = 0
      rw [hv_R, sub_self]
    have h1 : (1 : S[X]) = ((C ω * X + C sgn) ^ N - 1) * v_P -
        (((C ω * X + C sgn) ^ N - 1) * v_P - 1) := by ring
    rw [h1]
    exact Ideal.sub_mem J (Ideal.mul_mem_right _ J hgen_J) (Ideal.mem_sup_right hdiff)
  exact card_quot_eq_one_of_isUnit_mem h1_mem isUnit_one

/-- `Q_P`-factor bound in `bound_p3_high`. -/
private lemma bound_p3_high_qfac {M m r : ℕ} {F : Type} [Field F] [Finite F] [CharP F 3]
    (D : UnramifiedData 3 M m F)
    {J : Ideal (AdjoinRoot D.h)[X]}
    (hΦJ : (X ^ (2 * 3 ^ (r - 1)) + X ^ (3 ^ (r - 1)) + 1 : (AdjoinRoot D.h)[X]) ∈ J)
    {u_S : AdjoinRoot D.h} (huS_ne : D.π u_S ≠ 0)
    {C3 : (AdjoinRoot D.h)[X] ⧸
      Ideal.span {(X ^ (2 * 3 ^ (r - 1)) + X ^ (3 ^ (r - 1)) + 1 : (AdjoinRoot D.h)[X])}}
    {Q_P : (AdjoinRoot D.h)[X]}
    (hQ_P : Ideal.Quotient.mk
        (Ideal.span {(X ^ (2 * 3 ^ (r - 1)) + X ^ (3 ^ (r - 1)) + 1 : (AdjoinRoot D.h)[X])}) Q_P =
      Ideal.Quotient.mk _ (C u_S) * ((Ideal.Quotient.mk _ X) ^ (3 ^ (r - 1)) - 1) + 3 * C3) :
    let S := AdjoinRoot D.h
    Finite (S[X] ⧸ (J ⊔ Ideal.span {Q_P})) ∧
      Nat.card (S[X] ⧸ (J ⊔ Ideal.span {Q_P})) ∣ 3 ^ (D.f * 3 ^ (r - 1)) := by
  intro S
  have h3F : (3 : F) = 0 := by simpa using CharP.cast_eq_zero F 3
  let Φ : S[X] := X ^ (2 * 3 ^ (r - 1)) + X ^ (3 ^ (r - 1)) + 1
  let R := S[X] ⧸ Ideal.span {Φ}
  let mkR : S[X] →+* R := Ideal.Quotient.mk _
  let fR : S →+* R := mkR.comp C
  have h3M_R : (3 : R) ^ M = 0 := by
    have h1 : (3 : R) = fR ((3 : ℕ) : S) := by rw [map_natCast]; norm_cast
    rw [h1, ← map_pow, D.hpM_zero, map_zero]
  let t : R := mkR X
  let U : R := t ^ (3 ^ (r - 1))
  have hU_rel : U ^ 2 + U + 1 = 0 := by
    have h0 : mkR Φ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    simp only [Φ, map_add, map_pow, map_one] at h0
    have hsq : t ^ (2 * 3 ^ (r - 1)) = U ^ 2 := by dsimp [U]; rw [← pow_mul, mul_comm]
    rw [hsq] at h0
    exact h0
  have hU3 : U ^ 3 = 1 := by linear_combination (U - 1) * hU_rel
  have hU_sq : (U - 1) ^ 2 = -3 * U := by linear_combination hU_rel
  let q_R : R := fR u_S * (U - 1) + 3 * C3
  have hQ_P' : mkR Q_P = q_R := hQ_P
  let K := J ⊔ Ideal.span {Q_P}
  have hΦK : Ideal.span {Φ} ≤ K :=
    (Ideal.span_singleton_le_iff_mem K).mpr (Ideal.mem_sup_left hΦJ)
  have hqsq : q_R ^ 2 = 3 * (-(fR u_S) ^ 2 * U + 2 * fR u_S * (U - 1) * C3 + 3 * C3 ^ 2) := by
    dsimp [q_R]
    linear_combination (fR u_S) ^ 2 * hU_sq
  have huS2_unit : IsUnit (u_S ^ 2) :=
    (isUnit_of_map_ne_zero D.hpM_zero D.hπ_ker D.hπ_surj huS_ne).pow 2
  rcases huS2_unit.exists_right_inv with ⟨u2inv, hu2inv⟩
  let y : R := -(fR u_S) ^ 2 * U + 2 * fR u_S * (U - 1) * C3 + 3 * C3 ^ 2
  let mult : R := -fR u2inv * U ^ 2
  have hprod_y : y * mult = 1 + (U - 1) * (2 * fR u_S * C3 * mult) + 3 * (C3 ^ 2 * mult) := by
    dsimp [y, mult]
    have huu : (fR u_S) ^ 2 * fR u2inv = 1 := by rw [← map_pow, ← map_mul, hu2inv, map_one]
    linear_combination huu + (fR u_S) ^ 2 * fR u2inv * hU3
  let z_nil : R := 2 * fR u_S * C3 * mult
  have hy_unit : IsUnit y := by
    have h1 : (3 : R) ∣ 1 - (y * mult) * (1 - (U - 1) * z_nil) := by
      rw [hprod_y]
      refine ⟨-(U * z_nil ^ 2 + C3 ^ 2 * mult * (1 - (U - 1) * z_nil)), ?_⟩
      linear_combination z_nil ^ 2 * hU_sq
    exact isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left
      (isUnit_of_one_sub_dvd (p := 3) (by simpa using h3M_R) (by simpa using h1)))
  rcases hy_unit.exists_right_inv with ⟨yinv, hyinv⟩
  obtain ⟨W_P, hW_P⟩ := Ideal.Quotient.mk_surjective yinv
  have h3K : C ((3 : ℕ) : S) ∈ K := by
    have hdiff : Q_P ^ 2 * W_P - C ((3 : ℕ) : S) ∈ Ideal.span {Φ} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_pow, hQ_P', hW_P, hqsq]
      have h3c : mkR (C ((3 : ℕ) : S)) = 3 := by change fR ((3 : ℕ) : S) = 3; rw [map_natCast]; norm_cast
      rw [h3c, mul_assoc]
      change 3 * (y * yinv) - 3 = 0
      rw [hyinv, mul_one, sub_self]
    have h1 : C ((3 : ℕ) : S) = Q_P ^ 2 * W_P - (Q_P ^ 2 * W_P - C ((3 : ℕ) : S)) := by ring
    rw [h1]
    have hQK : Q_P ∈ K := Ideal.mem_sup_right (Ideal.subset_span rfl)
    have hQ2K : Q_P ^ 2 ∈ K := by rw [pow_two]; exact Ideal.mul_mem_right _ K hQK
    exact Ideal.sub_mem K (Ideal.mul_mem_right _ K hQ2K) (hΦK hdiff)
  obtain ⟨C3_P, hC3_P⟩ := Ideal.Quotient.mk_surjective C3
  let Q' : S[X] := C u_S * (X ^ (3 ^ (r - 1)) - 1) + C 3 * C3_P
  have hQ'K : Q' ∈ K := by
    have hdiff : Q_P - Q' ∈ Ideal.span {Φ} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hQ_P']
      dsimp [q_R, Q', U]
      simp only [map_add, map_mul, map_sub, map_pow, map_one, map_ofNat]
      change fR u_S * (t ^ (3 ^ (r - 1)) - 1) + 3 * C3 -
          (fR u_S * (t ^ (3 ^ (r - 1)) - 1) + 3 * mkR C3_P) = 0
      rw [hC3_P]
      ring
    have h1 : Q' = Q_P - (Q_P - Q') := by ring
    rw [h1]
    exact Ideal.sub_mem K (Ideal.mem_sup_right (Ideal.subset_span rfl)) (hΦK hdiff)
  let ψ : F[X] := X ^ (3 ^ (r - 1)) - 1
  have hψ_monic : ψ.Monic := by
    have hpos : 0 < 3 ^ (r - 1) := pow_pos (by norm_num) _
    simpa [ψ] using Polynomial.monic_X_pow_sub_C (1 : F) hpos.ne'
  have hψ_deg : ψ.natDegree = 3 ^ (r - 1) := by
    simpa [ψ] using Polynomial.natDegree_X_pow_sub_C (n := 3 ^ (r - 1)) (r := (1 : F))
  have hQ'_map : Q'.map D.π = C (D.π u_S) * ψ := by
    dsimp [Q', ψ]
    have hmap3 : (C (3 : S) : S[X]).map D.π = 0 := by rw [Polynomial.map_C, map_ofNat, h3F, map_zero]
    simp only [Polynomial.map_add, Polynomial.map_mul, hmap3, Polynomial.map_C, Polynomial.map_sub,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one, zero_mul, add_zero]
  have hres := card_poly_quot_mod_p_of_monic D h3K hQ'K huS_ne hψ_monic hQ'_map
  rw [hψ_deg] at hres
  exact hres

/-- Higher layer (`r ≥ 1`, `Φ = X ^ (2 * 3 ^ (r - 1)) + X ^ (3 ^ (r - 1)) + 1`) bound at `p = 3`. -/
private lemma bound_p3_high {M m k r : ℕ} {F : Type} [Field F] [Finite F] [CharP F 3]
    (hm : 0 < m) (h3m : ¬ 3 ∣ m) (hr1 : 1 ≤ r) (hrk : r ≤ k)
    (D : UnramifiedData 3 M m F) {ω : AdjoinRoot D.h} (hωm : ω ^ m = 1) :
    let S := AdjoinRoot D.h
    let N := 3 ^ k * m
    let I_ω : Ideal S[X] :=
      Ideal.span {X ^ (3 ^ k) - 1, (C ω * X + 1) ^ N - 1, (C ω * X - 1) ^ N - 1}
    let Φ : S[X] := X ^ (2 * 3 ^ (r - 1)) + X ^ (3 ^ (r - 1)) + 1
    Finite (S[X] ⧸ (I_ω ⊔ Ideal.span {Φ})) ∧
      Nat.card (S[X] ⧸ (I_ω ⊔ Ideal.span {Φ})) ∣
        3 ^ (D.f * ((k - r + 1) * (2 * 3 ^ (r - 1)) + 3 ^ (r - 1))) := by
  intro S N I_ω Φ
  by_cases hplus_ne : (D.π ω + 1) ^ m ≠ 1
  · have ⟨hfin, hcard⟩ := bound_p3_high_unit hm hr1 hrk D (ω := ω) (sgn := 1)
      (by simpa using hplus_ne) (by simp)
    exact ⟨hfin, by rw [hcard]; exact one_dvd _⟩
  by_cases hminus_ne : (D.π ω + D.π (-1)) ^ m ≠ 1
  · have ⟨hfin, hcard⟩ := bound_p3_high_unit hm hr1 hrk D (ω := ω) (sgn := -1)
      hminus_ne (by simp [sub_eq_add_neg])
    exact ⟨hfin, by rw [hcard]; exact one_dvd _⟩
  push Not at hplus_ne hminus_ne
  have : Nontrivial S := ⟨⟨(0 : S), (1 : S), fun h => zero_ne_one (by
    have h' := congrArg D.π h; rwa [map_zero, map_one] at h')⟩⟩
  have h3F : (3 : F) = 0 := by simpa using CharP.cast_eq_zero F 3
  let J := I_ω ⊔ Ideal.span {Φ}
  have hΦJ : Φ ∈ J := Ideal.mem_sup_right (Ideal.subset_span rfl)
  have hΦ_deg_lt : (X ^ (3 ^ (r - 1)) + 1 : S[X]).degree < (X ^ (2 * 3 ^ (r - 1)) : S[X]).degree := by
    have hpos : 0 < 3 ^ (r - 1) := pow_pos (by norm_num) _
    rw [degree_X_pow]
    refine (degree_add_le _ _).trans_lt ?_
    rw [max_lt_iff, degree_X_pow, degree_one]
    exact ⟨Nat.cast_lt.mpr (by omega), Nat.cast_pos.mpr (by omega)⟩
  have hΦ_monic : Φ.Monic := by
    have hrew : Φ = X ^ (2 * 3 ^ (r - 1)) + (X ^ (3 ^ (r - 1)) + 1) := by dsimp [Φ]; ring
    rw [hrew]
    exact (monic_X_pow _).add_of_left hΦ_deg_lt
  have hΦ_deg : Φ.natDegree = 2 * 3 ^ (r - 1) := by
    have hrew : Φ = X ^ (2 * 3 ^ (r - 1)) + (X ^ (3 ^ (r - 1)) + 1) := by dsimp [Φ]; ring
    rw [hrew, natDegree_add_eq_left_of_degree_lt hΦ_deg_lt, natDegree_X_pow]
  let R := S[X] ⧸ Ideal.span {Φ}
  let mkR : S[X] →+* R := Ideal.Quotient.mk _
  let fR : S →+* R := mkR.comp C
  have h3M_R : (3 : R) ^ M = 0 := by
    have h1 : (3 : R) = fR ((3 : ℕ) : S) := by rw [map_natCast]; norm_cast
    rw [h1, ← map_pow, D.hpM_zero, map_zero]
  let t : R := mkR X
  let U : R := t ^ (3 ^ (r - 1))
  have hU_rel : U ^ 2 + U + 1 = 0 := by
    have h0 : mkR Φ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    simp only [Φ, map_add, map_pow, map_one] at h0
    have hsq : t ^ (2 * 3 ^ (r - 1)) = U ^ 2 := by dsimp [U]; rw [← pow_mul, mul_comm]
    rw [hsq] at h0
    exact h0
  have hU3 : U ^ 3 = 1 := by linear_combination (U - 1) * hU_rel
  have hω0 : D.π ω ≠ 0 := by
    intro hz
    have := congrArg D.π hωm
    rw [map_pow, hz, zero_pow hm.ne', map_one] at this
    exact zero_ne_one this
  have hω1 : D.π ω ≠ 1 := by
    intro h1
    rw [h1, map_neg, map_one, add_neg_cancel, zero_pow hm.ne'] at hminus_ne
    exact zero_ne_one hminus_ne
  have hωp1 : D.π ω + 1 ≠ 0 := by
    intro hz
    rw [hz, zero_pow hm.ne'] at hplus_ne
    exact zero_ne_one hplus_ne
  let α : S := ω ^ (3 ^ (r - 1))
  have hα_step : (3 : R) ∣ (fR ω * t + 1) ^ (3 ^ (r - 1)) - (fR α * U + 1) := by
    have h1 : (3 : R) ∣ (fR ω * t + 1) ^ (3 ^ (r - 1)) -
        ((fR ω * t) ^ (3 ^ (r - 1)) + 1 ^ (3 ^ (r - 1))) := by
      simpa using add_pow_prime_pow_mod_p (p := 3) Nat.prime_three (r - 1) (fR ω * t) 1
    rw [one_pow, mul_pow, ← map_pow] at h1
    exact h1
  rcases hα_step with ⟨B, hB⟩
  have hpow_r1 : (fR ω * t + 1) ^ (3 ^ (r - 1)) = fR α * U + 1 + 3 * B := by
    linear_combination hB
  have hpow_r : ∃ C1 : R, (fR ω * t + 1) ^ (3 ^ r) =
      fR (α ^ 3 + 1) + 3 * (fR α * U + fR (α ^ 2) * U ^ 2) + 9 * C1 := by
    rw [show r = (r - 1) + 1 by omega, pow_succ, pow_mul, hpow_r1]
    refine ⟨B * (fR α * U + 1) ^ 2 + 3 * B ^ 2 * (fR α * U + 1) + 3 * B ^ 3, ?_⟩
    simp only [map_add, map_pow, map_one]
    linear_combination (fR α) ^ 3 * hU3
  rcases hpow_r with ⟨C1, hC1⟩
  let c : S := α ^ 3 + 1
  let W : R := fR α * U + fR (α ^ 2) * U ^ 2
  have hpow_rm : ∃ C2 : R, (fR ω * t + 1) ^ (3 ^ r * m) =
      fR (c ^ m) + 3 * fR ((m : S) * c ^ (m - 1)) * W + 9 * C2 := by
    rw [pow_mul, hC1]
    have hrew : fR c + 3 * W + 9 * C1 = fR c + 3 * (W + 3 * C1) := by ring
    rw [hrew]
    rcases add_mul_pow_expand (fR c) 3 (W + 3 * C1) m hm with ⟨q, hq⟩
    refine ⟨(m : R) * (fR c) ^ (m - 1) * C1 + q, ?_⟩
    rw [hq]
    have hmR : fR (m : S) = (m : R) := map_natCast fR m
    simp only [map_mul, map_pow, hmR]
    ring
  rcases hpow_rm with ⟨C2, hC2⟩
  have h3_αp1m : ((3 : ℕ) : S) ∣ (α + 1) ^ m - 1 := by
    rw [← D.hπ_ker]
    simp only [map_sub, map_pow, map_add, map_one]
    have hadd : (3 : F) ∣ (D.π ω + 1) ^ (3 ^ (r - 1)) - ((D.π ω) ^ (3 ^ (r - 1)) + 1 ^ (3 ^ (r - 1))) := by
      simpa using add_pow_prime_pow_mod_p (p := 3) Nat.prime_three (r - 1) (D.π ω) 1
    rw [h3F, zero_dvd_iff, sub_eq_zero, one_pow] at hadd
    dsimp [α]
    rw [map_pow, ← hadd, ← pow_mul, mul_comm, pow_mul, hplus_ne, one_pow, sub_self]
  have h9_αp13m : (9 : S) ∣ (α + 1) ^ (3 * m) - 1 := by
    rw [mul_comm 3 m, pow_mul]
    have h := pow_prime_pow_sub_one_dvd Nat.prime_three 1 h3_αp1m
    rw [pow_one, add_sub_cancel] at h
    simpa only [show ((3 : ℕ) : S) ^ (1 + 1) = 9 by norm_num] using h
  have h9_cm : (9 : S) ∣ (c ^ m - 1) + 3 * ((m : S) * c ^ (m - 1) * (α + α ^ 2)) := by
    have hcube : (α + 1) ^ 3 = c + 3 * (α + α ^ 2) := by dsimp [c]; ring
    rcases add_mul_pow_expand c 3 (α + α ^ 2) m hm with ⟨q, hq⟩
    have heq : (α + 1) ^ (3 * m) - 1 = (c ^ m - 1) + 3 * ((m : S) * c ^ (m - 1) * (α + α ^ 2)) + 9 * q := by
      rw [pow_mul, hcube, hq]; ring
    rcases h9_αp13m with ⟨d, hd⟩
    refine ⟨d - q, ?_⟩
    linear_combination hd - heq
  rcases h9_cm with ⟨d9, hd9⟩
  let u_S : S := (m : S) * c ^ (m - 1) * α * (1 + 2 * α)
  let C3 : R := fR d9 + C2 - fR ((m : S) * c ^ (m - 1) * α ^ 2) * U
  let q_R : R := fR u_S * (U - 1) + 3 * C3
  have hz0_eq : (fR ω * t + 1) ^ (3 ^ r * m) - 1 = 3 * q_R := by
    rw [hC2]
    have hcm_R : fR (c ^ m) - 1 = -3 * fR ((m : S) * c ^ (m - 1) * (α + α ^ 2)) + 9 * fR d9 := by
      have h1 := congrArg fR hd9
      simp only [map_add, map_sub, map_one] at h1
      rw [map_mul fR 3, map_mul fR 9, map_ofNat, map_ofNat] at h1
      linear_combination h1
    have hU_sq : (U - 1) ^ 2 = -3 * U := by linear_combination hU_rel
    have hmR : fR (m : S) = (m : R) := map_natCast fR m
    have h2R : fR 2 = 2 := map_ofNat fR 2
    dsimp [q_R, C3, u_S, W]
    simp only [map_add, map_mul, map_pow, map_one, hmR, h2R] at hcm_R ⊢
    linear_combination hcm_R + 3 * (m : R) * (fR c) ^ (m - 1) * (fR α) ^ 2 * hU_sq
  obtain ⟨u_lift, hu_lift, hlift⟩ := lift_three_pow h3M_R (k - r) ⟨q_R, hz0_eq⟩
  have hN_eq : N = 3 ^ r * m * 3 ^ (k - r) := by
    dsimp [N]
    have : 3 ^ k = 3 ^ r * 3 ^ (k - r) := by rw [← pow_add, Nat.add_sub_cancel' hrk]
    rw [this]; ring
  have hgN_R : (fR ω * t + 1) ^ N - 1 = 3 ^ (k - r + 1) * (u_lift * q_R) := by
    rw [hN_eq, pow_mul, show (fR ω * t + 1) ^ (3 ^ r * m) =
        1 + ((fR ω * t + 1) ^ (3 ^ r * m) - 1) by ring, hlift, hz0_eq]
    rw [pow_succ]
    ring
  obtain ⟨Q_P, hQ_P⟩ := Ideal.Quotient.mk_surjective q_R
  have hprod_mem : C (((3 : ℕ) : S) ^ (k - r + 1)) * Q_P ∈ J := by
    rcases hu_lift.exists_right_inv with ⟨u_inv, hu_inv⟩
    obtain ⟨U_P, hU_P⟩ := Ideal.Quotient.mk_surjective u_inv
    have hdiff : ((C ω * X + 1) ^ N - 1) * U_P - C (((3 : ℕ) : S) ^ (k - r + 1)) * Q_P ∈ Ideal.span {Φ} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change ((fR ω * t + 1) ^ N - 1) * mkR U_P - fR (((3 : ℕ) : S) ^ (k - r + 1)) * mkR Q_P = 0
      rw [hgN_R, hU_P, hQ_P, map_pow, map_natCast]
      have h1 : (3 : R) ^ (k - r + 1) * (u_lift * q_R) * u_inv =
          (3 : R) ^ (k - r + 1) * ((u_lift * u_inv) * q_R) := by ring
      rw [h1, hu_inv, one_mul]
      norm_cast
      exact sub_self _
    have hgp : (C ω * X + 1) ^ N - 1 ∈ J :=
      Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    have h1 : C (((3 : ℕ) : S) ^ (k - r + 1)) * Q_P =
        ((C ω * X + 1) ^ N - 1) * U_P -
          (((C ω * X + 1) ^ N - 1) * U_P - C (((3 : ℕ) : S) ^ (k - r + 1)) * Q_P) := by ring
    rw [h1]
    exact Ideal.sub_mem J (Ideal.mul_mem_right _ J hgp) (Ideal.mem_sup_right hdiff)
  have hfac1 := card_poly_quot_monic_p_pow D
    (I := J ⊔ Ideal.span ({C (((3 : ℕ) : S) ^ (k - r + 1))} : Set S[X])) hΦ_monic
    (Ideal.mem_sup_left hΦJ) (k - r + 1) (Ideal.mem_sup_right (Ideal.subset_span rfl))
  rw [hΦ_deg] at hfac1
  have huS_ne : D.π u_S ≠ 0 := by
    dsimp [u_S, c]
    have hmF : D.π (m : S) ≠ 0 := by
      rw [map_natCast]; intro h0; exact h3m ((CharP.cast_eq_zero_iff F 3 m).mp h0)
    have hα0 : D.π α ≠ 0 := by dsimp [α]; rw [map_pow]; exact pow_ne_zero _ hω0
    have hα1 : D.π α ≠ 1 := by
      intro h1
      have h2 : (D.π ω - 1) ^ (3 ^ (r - 1)) = 0 := by
        have hadd : (3 : F) ∣ (D.π ω + (-1)) ^ (3 ^ (r - 1)) -
            ((D.π ω) ^ (3 ^ (r - 1)) + (-1) ^ (3 ^ (r - 1))) := by
          simpa using add_pow_prime_pow_mod_p (p := 3) Nat.prime_three (r - 1) (D.π ω) (-1)
        rw [h3F, zero_dvd_iff, sub_eq_zero] at hadd
        have hneg : (-1 : F) ^ (3 ^ (r - 1)) = -1 := (Odd.pow (by decide : Odd 3)).neg_one_pow
        rw [show D.π ω - 1 = D.π ω + (-1) by ring, hadd, hneg, ← map_pow]
        change D.π α + (-1) = 0
        rw [h1]; ring
      exact hω1 (sub_eq_zero.mp (eq_zero_of_pow_eq_zero h2))
    have h12α : D.π (1 + 2 * α) ≠ 0 := by
      rw [map_add, map_one, map_mul, map_ofNat]
      intro h0
      exact hα1 (by linear_combination -h0 + D.π α * h3F)
    have hα3p1 : D.π (α ^ 3 + 1) ≠ 0 := by
      rw [map_add, map_pow, map_one]
      intro h0
      have hadd : (3 : F) ∣ (D.π α + 1) ^ (3 ^ 1) - ((D.π α) ^ (3 ^ 1) + 1 ^ (3 ^ 1)) := by
        simpa using add_pow_prime_pow_mod_p (p := 3) Nat.prime_three 1 (D.π α) 1
      rw [pow_one, one_pow, h3F, zero_dvd_iff, sub_eq_zero] at hadd
      have hαm1 : D.π α + 1 = 0 := eq_zero_of_pow_eq_zero (by rw [hadd]; exact h0)
      have hadd2 : (3 : F) ∣ (D.π ω + 1) ^ (3 ^ (r - 1)) - ((D.π ω) ^ (3 ^ (r - 1)) + 1 ^ (3 ^ (r - 1))) := by
        simpa using add_pow_prime_pow_mod_p (p := 3) Nat.prime_three (r - 1) (D.π ω) 1
      rw [h3F, zero_dvd_iff, sub_eq_zero, one_pow] at hadd2
      have hωp1_0 : (D.π ω + 1) ^ (3 ^ (r - 1)) = 0 := by
        rw [hadd2, ← map_pow]; exact hαm1
      exact hωp1 (eq_zero_of_pow_eq_zero hωp1_0)
    simp only [map_mul, map_pow]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hmF (pow_ne_zero _ hα3p1)) hα0) h12α
  have hfac2 := bound_p3_high_qfac D hΦJ huS_ne hQ_P
  have : Finite (S[X] ⧸ (J ⊔ Ideal.span {C (((3 : ℕ) : S) ^ (k - r + 1))})) := hfac1.1
  have : Finite (S[X] ⧸ (J ⊔ Ideal.span {Q_P})) := hfac2.1
  have ⟨hfinJ, hdvdJ⟩ := card_quotient_dvd_mul J (C (((3 : ℕ) : S) ^ (k - r + 1))) Q_P hprod_mem
  refine ⟨hfinJ, hdvdJ.trans ?_⟩
  have hmul := mul_dvd_mul hfac1.2 hfac2.2
  rw [← pow_add, mul_assoc D.f, ← mul_add] at hmul
  exact hmul

/-- Local bound at `p = 3` on a single `ω`-factor `X ^ (3 ^ k) - 1`. -/
private lemma bound_p3_root {M m k : ℕ} {F : Type} [Field F] [Finite F] [CharP F 3]
    (hM : 3 ≤ M) (hm : 0 < m) (h3m : ¬ 3 ∣ m)
    (D : UnramifiedData 3 M m F) {ω : AdjoinRoot D.h}
    (hωm : ω ^ m = 1) (hωσ : D.σ ω = ω ^ 3) :
    let S := AdjoinRoot D.h
    let N := 3 ^ k * m
    let I_ω : Ideal S[X] :=
      Ideal.span {X ^ (3 ^ k) - 1, (C ω * X + 1) ^ N - 1, (C ω * X - 1) ^ N - 1}
    Finite (S[X] ⧸ I_ω) ∧ Nat.card (S[X] ⧸ I_ω) ∣ 3 ^ (D.f * ((k + 2) * 3 ^ k)) := by
  intro S N I_ω
  let factors : List S[X] :=
    (X - 1) :: (List.range k).map (fun i => X ^ (2 * 3 ^ i) + X ^ (3 ^ i) + 1)
  have hprod_eq : factors.prod = X ^ (3 ^ k) - 1 := by
    have hstep : ∀ n : ℕ,
        ((X - 1 : S[X]) :: (List.range n).map (fun i => X ^ (2 * 3 ^ i) + X ^ (3 ^ i) + 1)).prod =
        X ^ (3 ^ n) - 1 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.prod_cons,
          List.prod_append, List.prod_singleton]
        simp only [List.prod_cons] at ih
        rw [← mul_assoc, ih]
        have h2 : (X ^ (3 ^ n) : S[X]) ^ 2 = X ^ (2 * 3 ^ n) := by rw [← pow_mul, mul_comm]
        have h3 : (X ^ (3 ^ n) : S[X]) ^ 3 = X ^ (3 ^ (n + 1)) := by rw [← pow_mul, ← pow_succ]
        linear_combination (X ^ (3 ^ n) - 1) * h2 - h3
    exact hstep k
  have hprod_mem : factors.prod ∈ I_ω := by
    rw [hprod_eq]; exact Ideal.subset_span (Set.mem_insert _ _)
  have hfin_all : ∀ P ∈ factors, Finite (S[X] ⧸ (I_ω ⊔ Ideal.span {P})) := by
    intro P hP
    dsimp [factors] at hP
    rcases List.mem_cons.mp hP with rfl | hP
    · exact (bound_p3_zero hM hm h3m D hωm hωσ).1
    · rcases List.mem_map.mp hP with ⟨i, hi, rfl⟩
      rw [List.mem_range] at hi
      have := (bound_p3_high (k := k) (r := i + 1) hm h3m (by omega) (by omega) D hωm).1
      simpa using this
  have ⟨hfin_tot, hdvd_tot⟩ := card_quotient_dvd_list_prod I_ω factors hprod_mem hfin_all
  refine ⟨hfin_tot, hdvd_tot.trans ?_⟩
  have hbound_list :
      (factors.map (fun P => Nat.card (S[X] ⧸ (I_ω ⊔ Ideal.span {P})))).prod ∣
      3 ^ (D.f * ((k + 1) +
        ((List.range k).map (fun i => (k - (i + 1) + 1) * (2 * 3 ^ i) + 3 ^ i)).sum)) := by
    dsimp [factors]
    simp only [List.map_cons, List.prod_cons, List.map_map]
    have hd1 := (bound_p3_zero (k := k) hM hm h3m D hωm hωσ).2
    have hd2 : ∀ L : List ℕ, (∀ i ∈ L, i < k) →
        (L.map ((fun P => Nat.card (S[X] ⧸ (I_ω ⊔ Ideal.span {P}))) ∘
          fun i => X ^ (2 * 3 ^ i) + X ^ (3 ^ i) + 1)).prod ∣
        3 ^ (D.f * (L.map (fun i => (k - (i + 1) + 1) * (2 * 3 ^ i) + 3 ^ i)).sum) := by
      intro L hL
      induction L with
      | nil => simp
      | cons i rest ih =>
        simp only [List.map_cons, List.prod_cons, List.sum_cons, Function.comp_apply,
          mul_add, pow_add]
        have hi : i < k := hL i (List.mem_cons_self ..)
        have hstep := (bound_p3_high (k := k) (r := i + 1) hm h3m (by omega) (by omega) D hωm).2
        exact mul_dvd_mul (by simpa [mul_add, pow_add] using hstep)
          (ih (fun j hj => hL j (List.mem_cons_of_mem i hj)))
    have hd2' := hd2 (List.range k) (fun i hi => List.mem_range.mp hi)
    rw [mul_add, pow_add]
    exact mul_dvd_mul hd1 hd2'
  refine hbound_list.trans (pow_dvd_pow 3 (Nat.mul_le_mul_left D.f ?_))
  clear hbound_list hdvd_tot hfin_tot hfin_all hprod_mem hprod_eq factors
  have hgeom : ∀ n : ℕ, ((List.range n).map (fun i => 2 * 3 ^ i)).sum + 1 = 3 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
      have : 3 ^ (n + 1) = 3 ^ n + 2 * 3 ^ n := by ring
      omega
  have hexact : ∀ n : ℕ,
      (n + 1) + ((List.range n).map (fun i => (n - (i + 1) + 1) * (2 * 3 ^ i) + 3 ^ i)).sum + 1 =
      2 * 3 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
      have hshift :
          ((List.range n).map (fun i => (n + 1 - (i + 1) + 1) * (2 * 3 ^ i) + 3 ^ i)).sum =
          ((List.range n).map (fun i => (n - (i + 1) + 1) * (2 * 3 ^ i) + 3 ^ i)).sum +
          ((List.range n).map (fun i => 2 * 3 ^ i)).sum := by
        have haux : ∀ L : List ℕ, (∀ i ∈ L, i < n) →
            (L.map (fun i => (n + 1 - (i + 1) + 1) * (2 * 3 ^ i) + 3 ^ i)).sum =
            (L.map (fun i => (n - (i + 1) + 1) * (2 * 3 ^ i) + 3 ^ i)).sum +
            (L.map (fun i => 2 * 3 ^ i)).sum := by
          intro L hL
          induction L with
          | nil => simp
          | cons a as iha =>
            have ha := hL a (List.mem_cons_self ..)
            simp only [List.map_cons, List.sum_cons]
            have hsub : n + 1 - (a + 1) + 1 = (n - (a + 1) + 1) + 1 := by omega
            rw [hsub, add_mul, one_mul, iha (fun b hb => hL b (List.mem_cons_of_mem a hb))]
            ring
        exact haux (List.range n) (fun i hi => List.mem_range.mp hi)
      have hg := hgeom n
      have htail : (n + 1 - (n + 1) + 1) * (2 * 3 ^ n) + 3 ^ n = 3 * 3 ^ n := by simp; ring
      have hpow : 3 ^ (n + 1) = 3 * 3 ^ n := by ring
      rw [hshift, htail]
      linarith
  have h1 := hexact k
  have h2 : 2 * 3 ^ k ≤ (k + 2) * 3 ^ k := Nat.mul_le_mul_right _ (by omega)
  omega

/-- Variable change `X ↦ C ω * X` turns `X ^ (p ^ k) - C (ω ^ (p ^ k))` into `X ^ (p ^ k) - 1`. -/
private lemma card_change_var_omega {S : Type*} [CommRing S] {ω : S} (hω : IsUnit ω)
    (pk N : ℕ) :
    let I₁ : Ideal S[X] :=
      Ideal.span {X ^ pk - C (ω ^ pk), (X + 1) ^ N - 1, (X - 1) ^ N - 1}
    let I₂ : Ideal S[X] :=
      Ideal.span {X ^ pk - 1, (C ω * X + 1) ^ N - 1, (C ω * X - 1) ^ N - 1}
    (Finite (S[X] ⧸ I₂) → Finite (S[X] ⧸ I₁)) ∧
      Nat.card (S[X] ⧸ I₁) = Nat.card (S[X] ⧸ I₂) := by
  intro I₁ I₂
  rcases hω.exists_right_inv with ⟨ω', hω'⟩
  have hω'_left : ω' * ω = 1 := by rw [mul_comm]; exact hω'
  let fwd : S[X] →+* S[X] := Polynomial.eval₂RingHom C (C ω * X)
  let bwd : S[X] →+* S[X] := Polynomial.eval₂RingHom C (C ω' * X)
  have hfb : ∀ g : S[X], fwd (bwd g) = g := by
    intro g
    induction g using Polynomial.induction_on' with
    | add a b iha ihb => rw [map_add, map_add, iha, ihb]
    | monomial n a =>
      dsimp [fwd, bwd]
      rw [Polynomial.eval₂_monomial, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
        Polynomial.eval₂_C, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X]
      rw [← mul_assoc, ← map_mul, hω'_left, map_one, one_mul, Polynomial.C_mul_X_pow_eq_monomial]
  have hbf : ∀ g : S[X], bwd (fwd g) = g := by
    intro g
    induction g using Polynomial.induction_on' with
    | add a b iha ihb => rw [map_add, map_add, iha, ihb]
    | monomial n a =>
      dsimp [fwd, bwd]
      rw [Polynomial.eval₂_monomial, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
        Polynomial.eval₂_C, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X]
      rw [← mul_assoc, ← map_mul, hω', map_one, one_mul, Polynomial.C_mul_X_pow_eq_monomial]
  have hfwd_mem : ∀ g ∈ I₁, fwd g ∈ I₂ := by
    have hle : I₁.map fwd ≤ I₂ := by
      dsimp [I₁]
      rw [Ideal.map_span]
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨q, hq, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl
      · have h1 : fwd (X ^ pk - C (ω ^ pk)) = C (ω ^ pk) * (X ^ pk - 1) := by
          dsimp [fwd]
          rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
            mul_pow, ← map_pow]
          ring
        rw [h1]
        exact Ideal.mul_mem_left I₂ _ (Ideal.subset_span (Set.mem_insert _ _))
      · have h1 : fwd ((X + 1) ^ N - 1) = (C ω * X + 1) ^ N - 1 := by
          dsimp [fwd]
          simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_add,
            Polynomial.eval₂_one, Polynomial.eval₂_X]
        rw [h1]
        exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      · have h1 : fwd ((X - 1) ^ N - 1) = (C ω * X - 1) ^ N - 1 := by
          dsimp [fwd]
          simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_one,
            Polynomial.eval₂_X]
        rw [h1]
        exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    exact fun g hg => hle (Ideal.mem_map_of_mem fwd hg)
  have hbwd_mem : ∀ g ∈ I₂, bwd g ∈ I₁ := by
    have hle : I₂.map bwd ≤ I₁ := by
      dsimp [I₂]
      rw [Ideal.map_span]
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨q, hq, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl
      · have h1 : bwd (X ^ pk - 1) = C (ω' ^ pk) * (X ^ pk - C (ω ^ pk)) := by
          dsimp [bwd]
          rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one,
            mul_pow, ← map_pow]
          have hinv : C (ω' ^ pk) * C (ω ^ pk) = (1 : S[X]) := by
            rw [← map_mul, ← mul_pow, hω'_left, one_pow, map_one]
          linear_combination hinv
        rw [h1]
        exact Ideal.mul_mem_left I₁ _ (Ideal.subset_span (Set.mem_insert _ _))
      · have h1 : bwd ((C ω * X + 1) ^ N - 1) = (X + 1) ^ N - 1 := by
          dsimp [bwd]
          simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_add,
            Polynomial.eval₂_mul, Polynomial.eval₂_one, Polynomial.eval₂_C, Polynomial.eval₂_X]
          rw [← mul_assoc, ← map_mul, hω', map_one, one_mul]
        rw [h1]
        exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      · have h1 : bwd ((C ω * X - 1) ^ N - 1) = (X - 1) ^ N - 1 := by
          dsimp [bwd]
          simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_mul,
            Polynomial.eval₂_one, Polynomial.eval₂_C, Polynomial.eval₂_X]
          rw [← mul_assoc, ← map_mul, hω', map_one, one_mul]
        rw [h1]
        exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    exact fun g hg => hle (Ideal.mem_map_of_mem bwd hg)
  let qFwd : S[X] ⧸ I₁ →+* S[X] ⧸ I₂ :=
    Ideal.Quotient.lift I₁ ((Ideal.Quotient.mk I₂).comp fwd) (fun g hg =>
      Ideal.Quotient.eq_zero_iff_mem.mpr (hfwd_mem g hg))
  let qBwd : S[X] ⧸ I₂ →+* S[X] ⧸ I₁ :=
    Ideal.Quotient.lift I₂ ((Ideal.Quotient.mk I₁).comp bwd) (fun g hg =>
      Ideal.Quotient.eq_zero_iff_mem.mpr (hbwd_mem g hg))
  let eqv : (S[X] ⧸ I₁) ≃ (S[X] ⧸ I₂) :=
    { toFun := qFwd
      invFun := qBwd
      left_inv := fun z => by
        obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective z
        change Ideal.Quotient.mk I₁ (bwd (fwd g)) = Ideal.Quotient.mk I₁ g
        rw [hbf g]
      right_inv := fun z => by
        obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective z
        change Ideal.Quotient.mk I₂ (fwd (bwd g)) = Ideal.Quotient.mk I₂ g
        rw [hfb g] }
  exact ⟨fun _ => Finite.of_equiv _ eqv.symm, Nat.card_congr eqv⟩

end OMA.P_arxiv_2607_15741_R1_H2_R1_H1

open Polynomial OMA.S_arxiv_2607_15741 OMA.R_arxiv_2607_15741_R1
  OMA.P_arxiv_2607_15741_R1_H2_R1_H1

theorem OMA.solution : OMA.R_arxiv_2607_15741_R1_H2_R1.H1 := by
  intro N hN h6 p hp hp5 hpN
  have hp23 : p = 2 ∨ p = 3 := by
    have h2 := hp.two_le
    have hne4 : p ≠ 4 := fun h4 => by rw [h4] at hp; exact absurd hp (by decide)
    omega
  let k : ℕ := N.factorization p
  have hk : 1 ≤ k := hp.factorization_pos_of_dvd hN.ne' hpN
  let m : ℕ := N / p ^ k
  have hpk_dvd : p ^ k ∣ N := Nat.ordProj_dvd N p
  have hN_eq : N = p ^ k * m := (Nat.mul_div_cancel' hpk_dvd).symm
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
    rw [hm0, mul_zero] at hN_eq
    omega
  have hpm : ¬ p ∣ m := by
    have hcop : Nat.Coprime p m := Nat.coprime_ordCompl hp hN.ne'
    exact hp.coprime_iff_not_dvd.mp hcop
  have : Finite (RingAt N) := finite_ringAt hN
  let v : ℕ := (Nat.card (RingAt N)).factorization p
  let M : ℕ := v + 3
  have hM3 : 3 ≤ M := by omega
  have hv_le_Q0 : v ≤
      (Nat.card ((ZMod (p ^ M))[X] ⧸
        Ideal.span ({X ^ N - 1, (X + 1) ^ N - 1, (X - 1) ^ N - 1} : Set (ZMod (p ^ M))[X]))).factorization p := by
    rw [← card_ringAt_quot_p_pow_eq N p M]
    exact factorization_eq_of_quotient_p_pow hp (by omega : v ≤ M)
  obtain ⟨F, _, _, _, ⟨D⟩⟩ := exists_unramifiedData hp (by omega : 1 ≤ M) hm_pos hpm
  let S := AdjoinRoot D.h
  let I_S : Ideal S[X] := Ideal.span {X ^ N - 1, (X + 1) ^ N - 1, (X - 1) ^ N - 1}
  let Q0 := (ZMod (p ^ M))[X] ⧸
    Ideal.span ({X ^ N - 1, (X + 1) ^ N - 1, (X - 1) ^ N - 1} : Set (ZMod (p ^ M))[X])
  have hcard_base : Nat.card (S[X] ⧸ I_S) = (Nat.card Q0) ^ D.f := by
    simpa [S, I_S, Q0, D.hh_deg] using card_base_change_adjoinRoot D.hh_monic N
  -- Find b with p^k * b ≡ 1 [MOD m]
  have hcop_pk_m : Nat.Coprime (p ^ k) m :=
    (hp.coprime_iff_not_dvd.mpr hpm).pow_left k
  obtain ⟨b, hb⟩ : ∃ b : ℕ, (p ^ k * b) % m = 1 % m := by
    by_cases hm1 : m = 1
    · exact ⟨1, by rw [hm1]; simp [Nat.mod_one]⟩
    · have : NeZero m := ⟨hm_pos.ne'⟩
      have : Fact (1 < m) := ⟨by omega⟩
      let u : (ZMod m)ˣ := ZMod.unitOfCoprime (p ^ k) hcop_pk_m
      refine ⟨(u⁻¹ : (ZMod m)ˣ).val.val, ?_⟩
      have h1 : ((p ^ k * (u⁻¹ : (ZMod m)ˣ).val.val : ℕ) : ZMod m) = (1 : ZMod m) := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val]
        exact u.mul_inv
      have h2 := congrArg ZMod.val h1
      rw [ZMod.val_natCast, ZMod.val_one] at h2
      rw [h2, Nat.mod_eq_of_lt (by omega)]
  have hpow_b : ∀ ω ∈ D.roots, (ω ^ b) ^ (p ^ k) = ω ∧ (ω ^ b) ^ m = 1 ∧ D.σ (ω ^ b) = (ω ^ b) ^ p := by
    intro ω hω
    have ⟨hωm, hωσ⟩ := D.hroots_mem ω hω
    refine ⟨?_, ?_, ?_⟩
    · rw [← pow_mul, mul_comm b (p ^ k)]
      by_cases hm1 : m = 1
      · have hω1 : ω = 1 := by
          calc ω = ω ^ 1 := (pow_one ω).symm
            _ = ω ^ m := congrArg (ω ^ ·) hm1.symm
            _ = 1 := hωm
        rw [hω1, one_pow]
      · have hmod1 : 1 % m = 1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod1] at hb
        have heq : p ^ k * b = m * ((p ^ k * b) / m) + 1 := by
          rw [← hb]; exact (Nat.div_add_mod (p ^ k * b) m).symm
        calc ω ^ (p ^ k * b) = ω ^ (m * ((p ^ k * b) / m) + 1) := congrArg (ω ^ ·) heq
          _ = ω ^ (m * ((p ^ k * b) / m)) * ω := pow_succ ω _
          _ = (ω ^ m) ^ ((p ^ k * b) / m) * ω := by rw [pow_mul]
          _ = ω := by rw [hωm, one_pow, one_mul]
    · rw [← pow_mul, mul_comm b m, pow_mul, hωm, one_pow]
    · rw [map_pow, hωσ, ← pow_mul, mul_comm p b, pow_mul]
  -- Split X^N - 1 = ∏_{ω ∈ D.roots} (X^(p^k) - C ((ω^b)^(p^k)))
  let polyList : List S[X] := D.roots.map (fun ω => X ^ (p ^ k) - C ((ω ^ b) ^ (p ^ k)))
  have hpolyList_prod : polyList.prod = X ^ N - 1 := by
    have hcomp := congrArg (Polynomial.eval₂RingHom C (X ^ (p ^ k))) D.hroots_prod
    have hL : Polynomial.eval₂RingHom C (X ^ (p ^ k)) ((D.roots.map (fun ω => X - C ω)).prod) =
        polyList.prod := by
      rw [map_list_prod, List.map_map]
      dsimp [polyList]
      congr 1
      refine List.map_congr_left fun ω hω => ?_
      change Polynomial.eval₂ C (X ^ (p ^ k)) (X - C ω) = X ^ (p ^ k) - C ((ω ^ b) ^ (p ^ k))
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, (hpow_b ω hω).1]
    have hR : Polynomial.eval₂RingHom C (X ^ (p ^ k)) (X ^ m - 1 : S[X]) = X ^ N - 1 := by
      rw [map_sub, map_pow, map_one, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
        ← pow_mul, ← hN_eq]
    rw [hL, hR] at hcomp
    exact hcomp
  have hpolyList_mem : polyList.prod ∈ I_S := by
    rw [hpolyList_prod]; exact Ideal.subset_span (Set.mem_insert _ _)
  -- Bound each factor in polyList!
  have hfactor_bound : ∀ ω ∈ D.roots,
      Finite (S[X] ⧸ (I_S ⊔ Ideal.span {X ^ (p ^ k) - C ((ω ^ b) ^ (p ^ k))})) ∧
      Nat.card (S[X] ⧸ (I_S ⊔ Ideal.span {X ^ (p ^ k) - C ((ω ^ b) ^ (p ^ k))})) ∣
        p ^ (D.f * ((k + 2) * p ^ k)) := by
    intro ω hω
    let ω' := ω ^ b
    have ⟨_, hω'm, hω'σ⟩ := hpow_b ω hω
    have hω'_unit : IsUnit ω' :=
      isUnit_iff_exists_inv.mpr ⟨ω' ^ (m - 1), by rw [← pow_succ', Nat.sub_add_cancel hm_pos, hω'm]⟩
    have hsup_eq : I_S ⊔ Ideal.span {X ^ (p ^ k) - C (ω' ^ (p ^ k))} =
        Ideal.span {X ^ (p ^ k) - C (ω' ^ (p ^ k)), (X + 1) ^ N - 1, (X - 1) ^ N - 1} := by
      apply le_antisymm
      · refine sup_le ?_ (Ideal.span_mono (by intro x hx; simp at hx; subst hx; simp))
        refine Ideal.span_le.mpr ?_
        rintro f (rfl | rfl | rfl)
        · have h1 : (X ^ (p ^ k) - C (ω' ^ (p ^ k)) : S[X]) ∣
              (X ^ (p ^ k)) ^ m - (C (ω' ^ (p ^ k))) ^ m := sub_dvd_pow_sub_pow _ _ m
          have hpow1 : (X ^ (p ^ k) : S[X]) ^ m = X ^ N := by rw [← pow_mul, ← hN_eq]
          have hpow2 : (C (ω' ^ (p ^ k)) : S[X]) ^ m = 1 := by
            rw [← map_pow, ← pow_mul, mul_comm (p ^ k) m, pow_mul, hω'm, one_pow, map_one]
          rw [hpow1, hpow2] at h1
          rcases h1 with ⟨q, hq⟩
          rw [hq]
          exact Ideal.mul_mem_right q _ (Ideal.subset_span (Set.mem_insert _ _))
        · exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
        · exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      · refine Ideal.span_le.mpr ?_
        rintro f (rfl | rfl | rfl)
        · exact Ideal.mem_sup_right (Ideal.subset_span rfl)
        · exact Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
        · exact Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    rw [hsup_eq]
    have ⟨hfin_tr, hcard_tr⟩ := card_change_var_omega hω'_unit (p ^ k) N
    rw [hcard_tr]
    rcases hp23 with rfl | rfl
    · have hb2 := bound_p2_root hm_pos hpm hk D hω'm
      rw [← hN_eq] at hb2
      exact ⟨hfin_tr hb2.1, hb2.2⟩
    · have hb3 := bound_p3_root (k := k) hM3 hm_pos hpm D hω'm hω'σ
      rw [← hN_eq] at hb3
      exact ⟨hfin_tr hb3.1, hb3.2⟩
  have hfin_all : ∀ P ∈ polyList, Finite (S[X] ⧸ (I_S ⊔ Ideal.span {P})) := by
    intro P hP
    rcases List.mem_map.mp hP with ⟨ω, hω, rfl⟩
    exact (hfactor_bound ω hω).1
  have ⟨hfin_IS, hdvd_IS⟩ := card_quotient_dvd_list_prod I_S polyList hpolyList_mem hfin_all
  have hprod_bound :
      (polyList.map (fun P => Nat.card (S[X] ⧸ (I_S ⊔ Ideal.span {P})))).prod ∣
      p ^ (D.f * ((k + 2) * p ^ k) * m) := by
    have haux : ∀ L : List S, (∀ ω ∈ L, ω ∈ D.roots) →
        (L.map (fun ω => Nat.card (S[X] ⧸ (I_S ⊔ Ideal.span {X ^ (p ^ k) - C ((ω ^ b) ^ (p ^ k))})))).prod ∣
        p ^ (D.f * ((k + 2) * p ^ k) * L.length) := by
      intro L hL
      induction L with
      | nil => simp
      | cons ω rest ih =>
        simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.mul_succ, pow_add]
        rw [mul_comm (p ^ (D.f * ((k + 2) * p ^ k) * rest.length))]
        exact mul_dvd_mul (hfactor_bound ω (hL ω (List.mem_cons_self ..))).2
          (ih (fun x hx => hL x (List.mem_cons_of_mem ω hx)))
    dsimp [polyList]
    rw [List.map_map]
    have hres := haux D.roots (fun _ h => h)
    rw [D.hroots_len] at hres
    exact hres
  have hdvd_final : (Nat.card Q0) ^ D.f ∣ p ^ (D.f * ((k + 2) * N)) := by
    rw [← hcard_base]
    have h1 := hdvd_IS.trans hprod_bound
    have hexp : D.f * ((k + 2) * p ^ k) * m = D.f * ((k + 2) * N) := by
      rw [hN_eq]; ring
    rwa [hexp] at h1
  have hQ0_pos : 0 < Nat.card Q0 := by
    have : 0 < Nat.card (S[X] ⧸ I_S) := Nat.card_pos
    rw [hcard_base] at this
    exact Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_pow D.hf_pos.ne'] at this; omega
  have hfac_le : ((Nat.card Q0) ^ D.f).factorization p ≤ (p ^ (D.f * ((k + 2) * N))).factorization p :=
    (Nat.factorization_le_iff_dvd (pow_ne_zero _ hQ0_pos.ne')
      (pow_ne_zero _ hp.ne_zero)).mpr hdvd_final p
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    hp.factorization_pow, Finsupp.single_eq_same] at hfac_le
  have hQ0_fac : (Nat.card Q0).factorization p ≤ (k + 2) * N :=
    Nat.le_of_mul_le_mul_left hfac_le D.hf_pos
  exact hv_le_Q0.trans hQ0_fac
