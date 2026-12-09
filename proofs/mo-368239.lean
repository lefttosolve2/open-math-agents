import OMAStatements.S_mo_368239
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Disproof of MathOverflow 368239

Over the `3`-adic local field `K = ℚ_[3]` with ring of integers `𝒪 = ℤ_[3]`, uniformizer `π = 3`,
and finite residue field `k ≅ 𝔽₃` of characteristic `p = 3`, consider the degree-`3` morphism
`Φ : ℙ¹_{ℤ_[3]} → ℙ¹_{ℤ_[3]}` defined in homogeneous coordinates by

`Φ([X₀ : X₁]) = [X₀³ + 6 X₀ X₁² : 3 X₀² X₁ + X₁³]`,

so `φ(t) = (t³ + 6 t) / (3 t² + 1)` on the generic fiber `ℙ¹_{ℚ_[3]}`.
* Basepoint-freeness over `ℤ_[3]` and `ℚ_[3]`: the homogeneous identities
  `17 X₀⁵ = (17 X₀² + 6 X₁²) F₀ - 36 X₀ X₁ F₁` and
  `17 X₁⁵ = (3 X₀² + 17 X₁²) F₁ - 9 X₀ X₁ F₀`, together with invertibility of `17` in `ℤ_[3]`,
  put `X₀` and `X₁` in `√(F₀, F₁)`.
* Separability of `φ`: `ℚ_[3](t)` is algebraic over `ℚ_[3](φ(t))` in characteristic `0`, hence
  separable.
* Tame ramification of `φ`: for every `[a : b] ∈ ℙ¹(ℚ̄₃)` with `(a, b) ≠ (0, 0)`, `b X₀ - a X₁`
  divides the fiber form `H_{a,b}`, while `(b X₀ - a X₁)³` never divides `H_{a,b}` (at `[1 : 0]`
  the multiplicity is `1`; at `[x : 1]` vanishing of the degree-`1` and degree-`2` Taylor
  coefficients yields `x⁴ - 5 x² + 2 = 0` and `x (2 x² - 5) = 0`, contradicting `-17 ≠ 0` in
  characteristic `0`). Thus every geometric ramification index lies in `{1, 2}` and is coprime to
  `3`.
* Inseparability of the reduction: modulo `3`, `Φ` reduces to the Frobenius morphism
  `φ̄([X₀ : X₁]) = [X₀³ : X₁³]`, i.e., `φ̄(t) = t³`, which is non-constant (finite of degree `3`)
  while `k(t) / k(t³)` is purely inseparable in characteristic `3`.
-/

namespace Mo368239

open OMA.S_mo_368239

private instance factPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- The numerator `F₀(X₀, X₁) = X₀³ + 6 X₀ X₁²` over any commutative ring `R`. -/
private noncomputable def numForm (R : Type*) [CommRing R] : MvPolynomial (Fin 2) R :=
  MvPolynomial.X 0 ^ 3 + 6 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2

/-- The denominator `F₁(X₀, X₁) = 3 X₀² X₁ + X₁³` over any commutative ring `R`. -/
private noncomputable def denForm (R : Type*) [CommRing R] : MvPolynomial (Fin 2) R :=
  3 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 + MvPolynomial.X 1 ^ 3

/-- The indeterminate `t ∈ L(t)` as the image of `Polynomial.X`. -/
private noncomputable def rfX (L : Type*) [Field L] : RatFunc L :=
  algebraMap (Polynomial L) (RatFunc L) Polynomial.X

private lemma rfX_ne_zero (L : Type*) [Field L] : rfX L ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial L) (RatFunc L))).2
    Polynomial.X_ne_zero

private lemma algebraMap_C_ratFunc {L : Type*} [Field L] (c : L) :
    algebraMap (Polynomial L) (RatFunc L) (Polynomial.C c) = algebraMap L (RatFunc L) c :=
  rfl

private lemma charZero_domain {A B : Type*} [Ring A] [Ring B] [CharZero B] (f : A →+* B) :
    CharZero A :=
  ⟨fun m n h => Nat.cast_injective (R := B) (by simpa only [map_natCast] using congr_arg f h)⟩

private lemma charZero_codomain {A B : Type*} [Ring A] [Ring B] [CharZero A]
    (f : A →+* B) (hf : Function.Injective f) : CharZero B :=
  ⟨fun m n h => Nat.cast_injective (R := A) (hf (by simpa only [map_natCast] using h))⟩

private lemma map_numForm {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    MvPolynomial.map f (numForm R) = numForm S := by
  simp [numForm]

private lemma map_denForm {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    MvPolynomial.map f (denForm R) = denForm S := by
  simp [denForm]

private lemma numForm_isHomogeneous (R : Type*) [CommRing R] :
    (numForm R).IsHomogeneous 3 := by
  have h0 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) R).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X R 0
  have h1 : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) R).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X R 1
  have h6 : (MvPolynomial.C (6 : R) : MvPolynomial (Fin 2) R).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C (Fin 2) (6 : R)
  have ha : (MvPolynomial.X (0 : Fin 2) ^ 3 : MvPolynomial (Fin 2) R).IsHomogeneous 3 := by
    simpa using h0.pow 3
  have hb : (6 * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 ^ 2 :
      MvPolynomial (Fin 2) R).IsHomogeneous 3 := by
    rw [← map_ofNat MvPolynomial.C 6]
    simpa using (h6.mul h0).mul (h1.pow 2)
  exact ha.add hb

private lemma denForm_isHomogeneous (R : Type*) [CommRing R] :
    (denForm R).IsHomogeneous 3 := by
  have h0 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) R).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X R 0
  have h1 : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) R).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X R 1
  have h3 : (MvPolynomial.C (3 : R) : MvPolynomial (Fin 2) R).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C (Fin 2) (3 : R)
  have ha : (3 * MvPolynomial.X (0 : Fin 2) ^ 2 * MvPolynomial.X 1 :
      MvPolynomial (Fin 2) R).IsHomogeneous 3 := by
    rw [← map_ofNat MvPolynomial.C 3]
    simpa using (h3.mul (h0.pow 2)).mul h1
  have hb : (MvPolynomial.X (1 : Fin 2) ^ 3 : MvPolynomial (Fin 2) R).IsHomogeneous 3 := by
    simpa using h1.pow 3
  exact ha.add hb

/-- Whenever `17` is invertible in `R`, `(numForm R, denForm R)` defines a basepoint-free degree-`3`
endomorphism of `ℙ¹_R`. -/
private lemma isProj1Morphism_forms {R : Type*} [CommRing R] (h17 : IsUnit (17 : R)) :
    IsProj1Morphism 3 (numForm R) (denForm R) := by
  refine ⟨numForm_isHomogeneous R, denForm_isHomogeneous R, ?_⟩
  rcases h17 with ⟨u, hu⟩
  have hinv : (↑u⁻¹ : R) * 17 = 1 := by
    rw [← hu]
    exact u.inv_val
  have hinvC : MvPolynomial.C (↑u⁻¹ : R) * (17 : MvPolynomial (Fin 2) R) = 1 := by
    rw [← map_ofNat MvPolynomial.C 17, ← map_mul, hinv, map_one]
  let I : Ideal (MvPolynomial (Fin 2) R) := Ideal.span {numForm R, denForm R}
  have hF0 : numForm R ∈ I := Ideal.subset_span (by simp)
  have hF1 : denForm R ∈ I := Ideal.subset_span (by simp)
  have hX0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ∈ I.radical := by
    refine ⟨5, ?_⟩
    have hid : (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ^ 5 =
        MvPolynomial.C (↑u⁻¹ : R) * (17 * MvPolynomial.X 0 ^ 2 + 6 * MvPolynomial.X 1 ^ 2) *
          numForm R -
        MvPolynomial.C (↑u⁻¹ : R) * (36 * MvPolynomial.X 0 * MvPolynomial.X 1) * denForm R := by
      calc
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ^ 5
            = (MvPolynomial.C (↑u⁻¹ : R) * 17) * MvPolynomial.X 0 ^ 5 := by rw [hinvC, one_mul]
        _ = MvPolynomial.C (↑u⁻¹ : R) * (17 * MvPolynomial.X 0 ^ 5) := by ring
        _ = _ := by simp only [numForm, denForm]; ring
    rw [hid]
    exact I.sub_mem (I.mul_mem_left _ hF0) (I.mul_mem_left _ hF1)
  have hX1 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) ∈ I.radical := by
    refine ⟨5, ?_⟩
    have hid : (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) ^ 5 =
        MvPolynomial.C (↑u⁻¹ : R) * (3 * MvPolynomial.X 0 ^ 2 + 17 * MvPolynomial.X 1 ^ 2) *
          denForm R -
        MvPolynomial.C (↑u⁻¹ : R) * (9 * MvPolynomial.X 0 * MvPolynomial.X 1) * numForm R := by
      calc
        (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) ^ 5
            = (MvPolynomial.C (↑u⁻¹ : R) * 17) * MvPolynomial.X 1 ^ 5 := by rw [hinvC, one_mul]
        _ = MvPolynomial.C (↑u⁻¹ : R) * (17 * MvPolynomial.X 1 ^ 5) := by ring
        _ = _ := by simp only [numForm, denForm]; ring
    rw [hid]
    exact I.sub_mem (I.mul_mem_left _ hF1) (I.mul_mem_left _ hF0)
  rw [Ideal.span_le]
  rintro f (rfl | rfl)
  · exact hX0
  · exact hX1

private lemma isUnit_seventeen_padicInt : IsUnit (17 : ℤ_[3]) := by
  rw [PadicInt.isUnit_iff]
  have hcop : Nat.Coprime 3 17 := by norm_num
  simpa using (PadicInt.norm_natCast_eq_one_iff (p := 3) (n := 17)).2 hcop

/-- Separability of the generic fiber `[numForm K : denForm K]` over any characteristic-`0` field
`K`. -/
private lemma isSeparable_generic {K : Type*} [Field K] [CharZero K] :
    IsSeparableProj1Morphism (numForm K) (denForm K) := by
  set ρ : RatFunc K := rationalMap (numForm K) (denForm K)
  set E := IntermediateField.adjoin K ({ρ} : Set (RatFunc K))
  let φ : Polynomial K →+* RatFunc K := algebraMap (Polynomial K) (RatFunc K)
  have hnum : affineDehomog (numForm K) = Polynomial.X ^ 3 + 6 * Polynomial.X := by
    simp [affineDehomog, numForm, MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X]
  have hden : affineDehomog (denForm K) = 3 * Polynomial.X ^ 2 + 1 := by
    simp [affineDehomog, denForm, MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X]
  have hden_ne : (3 * Polynomial.X ^ 2 + 1 : Polynomial K) ≠ 0 := by
    intro h
    have hc := congr_arg (fun q : Polynomial K => q.coeff 0) h
    simp at hc
  have hden_rf_ne : φ (3 * Polynomial.X ^ 2 + 1) ≠ 0 :=
    (map_ne_zero_iff φ (IsFractionRing.injective (Polynomial K) (RatFunc K))).2 hden_ne
  have hρ_eq : ρ * (3 * rfX K ^ 2 + 1) = rfX K ^ 3 + 6 * rfX K := by
    have h1 : φ (Polynomial.X ^ 3 + 6 * Polynomial.X) = rfX K ^ 3 + 6 * rfX K := by
      rw [map_add, map_pow, map_mul, map_ofNat]
      rfl
    have h2 : φ (3 * Polynomial.X ^ 2 + 1) = 3 * rfX K ^ 2 + 1 := by
      rw [map_add, map_mul, map_pow, map_ofNat, map_one]
      rfl
    change (φ (affineDehomog (numForm K)) / φ (affineDehomog (denForm K))) * _ = _
    rw [hnum, hden, ← h2, div_mul_cancel₀ _ hden_rf_ne, h1]
  have hX_int : IsIntegral (↥E) (rfX K) := by
    let ρE : ↥E := ⟨ρ, IntermediateField.mem_adjoin_simple_self K ρ⟩
    let P : Polynomial (↥E) :=
      Polynomial.X ^ 3 + Polynomial.C (6 : ↥E) * Polynomial.X -
        Polynomial.C ρE * (Polynomial.C (3 : ↥E) * Polynomial.X ^ 2 + 1)
    have hP_le : P.natDegree ≤ 3 := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro i hi
      simp [P, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X,
        Polynomial.coeff_one, show i ≠ 3 by omega, show i ≠ 2 by omega,
        show (1 : ℕ) ≠ i by omega, show i ≠ 0 by omega]
    have hP_c3 : P.coeff 3 = 1 := by
      simp [P, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_one]
    have hP_monic : P.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff,
        Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hP_le (by rw [hP_c3]; exact one_ne_zero)]
      exact hP_c3
    refine ⟨P, hP_monic, ?_⟩
    have hev : Polynomial.eval₂ (algebraMap (↥E) (RatFunc K)) (rfX K) P =
        rfX K ^ 3 + 6 * rfX K - ρ * (3 * rfX K ^ 2 + 1) := by
      change Polynomial.aeval (rfX K) P = _
      simp only [P, map_sub, map_add, map_mul, map_pow, map_one, Polynomial.aeval_X,
        Polynomial.aeval_C, map_ofNat]
      rfl
    rw [hev, hρ_eq, sub_self]
  have hpoly_int : ∀ q : Polynomial K, IsIntegral (↥E) (φ q) := by
    intro q
    refine Polynomial.induction_on q ?_ ?_ ?_
    · intro c
      rw [show φ (Polynomial.C c) = algebraMap K (RatFunc K) c from algebraMap_C_ratFunc c]
      exact isIntegral_algebraMap (x := algebraMap K (↥E) c)
    · intro r s hr hs
      rw [map_add]
      exact hr.add hs
    · intro n c _
      rw [map_mul, map_pow,
        show φ (Polynomial.C c) = algebraMap K (RatFunc K) c from algebraMap_C_ratFunc c]
      exact (isIntegral_algebraMap (x := algebraMap K (↥E) c)).mul (hX_int.pow (n + 1))
  have : Algebra.IsAlgebraic (↥E) (RatFunc K) := by
    refine ⟨fun z => ?_⟩
    obtain ⟨⟨q, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial K)) z
    dsimp only
    have hq : IsAlgebraic (↥E) (φ q) := (hpoly_int q).isAlgebraic
    have hs' : IsAlgebraic (↥E) (φ (s : Polynomial K)) := (hpoly_int s).isAlgebraic
    have hs_ne : φ (s : Polynomial K) ≠ 0 :=
      (map_ne_zero_iff φ (IsFractionRing.injective (Polynomial K) (RatFunc K))).2
        (mem_nonZeroDivisors_iff_ne_zero.1 s.2)
    have hmul : IsLocalization.mk' (RatFunc K) q s * φ (s : Polynomial K) = φ q :=
      (mul_comm _ _).trans (IsLocalization.mk'_spec' (RatFunc K) q s)
    have heq : IsLocalization.mk' (RatFunc K) q s = φ q / φ (s : Polynomial K) :=
      (eq_div_iff hs_ne).2 hmul
    rw [heq, div_eq_mul_inv]
    exact hq.mul hs'.inv
  have : CharZero (↥E) := charZero_domain (algebraMap (↥E) (RatFunc K))
  exact Algebra.IsSeparable.of_integral (↥E) (RatFunc K)

/-- Tame ramification of `[numForm K : denForm K]` with respect to `p = 3` over any
characteristic-`0` field `K`: every geometric ramification index belongs to `{1, 2}`. -/
private lemma isTamelyRamified_generic {K : Type*} [Field K] [CharZero K] :
    IsTamelyRamified 3 (numForm K) (denForm K) := by
  intro a b hab
  let L := AlgebraicClosure K
  have : CharZero L := charZero_codomain (algebraMap K L) (algebraMap K L).injective
  set ℓ : MvPolynomial (Fin 2) L := pointLinearForm a b
  set H : MvPolynomial (Fin 2) L := fiberForm (numForm L) (denForm L) a b
  have hram : ramificationIndex (numForm K) (denForm K) a b = multiplicity ℓ H := by
    change multiplicity (pointLinearForm a b)
      (fiberForm (MvPolynomial.map (algebraMap K L) (numForm K))
        (MvPolynomial.map (algebraMap K L) (denForm K)) a b) = multiplicity ℓ H
    rw [map_numForm, map_denForm]
  rw [hram]
  have heval0 : MvPolynomial.eval (Fin.cases a (fun _ => b)) (numForm L) =
      a ^ 3 + 6 * a * b ^ 2 := by
    have h1 : (Fin.cases a (fun _ => b) : Fin 2 → L) 1 = b := rfl
    simp [numForm, h1]
  have heval1 : MvPolynomial.eval (Fin.cases a (fun _ => b)) (denForm L) =
      3 * a ^ 2 * b + b ^ 3 := by
    have h1 : (Fin.cases a (fun _ => b) : Fin 2 → L) 1 = b := rfl
    simp [denForm, h1]
  have hH_eq : H =
      MvPolynomial.C (3 * a ^ 2 * b + b ^ 3) * numForm L -
        MvPolynomial.C (a ^ 3 + 6 * a * b ^ 2) * denForm L := by
    simp only [H, fiberForm, heval0, heval1]
  have hdvd1 : ℓ ∣ H := by
    refine ⟨MvPolynomial.C (3 * a ^ 2 + b ^ 2) * MvPolynomial.X 0 ^ 2 -
      MvPolynomial.C (17 * a * b) * MvPolynomial.X 0 * MvPolynomial.X 1 +
      MvPolynomial.C (a ^ 2 + 6 * b ^ 2) * MvPolynomial.X 1 ^ 2, ?_⟩
    rw [hH_eq]
    simp only [ℓ, pointLinearForm, numForm, denForm, map_add, map_mul, map_pow, map_ofNat]
    ring
  have hnotdvd3 : ¬ ℓ ^ 3 ∣ H := by
    rintro ⟨Q, hQ⟩
    by_cases hb : b = 0
    · have ha : a ≠ 0 := hab.resolve_right (not_not.2 hb)
      let φ : MvPolynomial (Fin 2) L →+* Polynomial L :=
        MvPolynomial.eval₂Hom Polynomial.C (fun i : Fin 2 => if i = 0 then 1 else Polynomial.X)
      have hφ := congr_arg φ hQ
      rw [map_mul, map_pow] at hφ
      have hφℓ : φ ℓ = -Polynomial.C a * Polynomial.X := by
        simp [φ, ℓ, pointLinearForm, hb]
      have hφH : φ H =
          Polynomial.C (-(3 * a ^ 3)) * Polynomial.X +
            Polynomial.C (-(a ^ 3)) * Polynomial.X ^ 3 := by
        rw [hH_eq]
        simp only [φ, numForm, denForm, hb, map_sub, map_add, map_mul, map_pow, map_neg, map_zero,
          map_ofNat, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', Fin.isValue, ↓reduceIte,
          one_ne_zero]
        ring
      rw [hφℓ, hφH] at hφ
      have hc1 := congr_arg (fun p : Polynomial L => p.coeff 1) hφ
      have hlhs : (Polynomial.C (-(3 * a ^ 3)) * Polynomial.X +
          Polynomial.C (-(a ^ 3)) * Polynomial.X ^ 3).coeff 1 = -(3 * a ^ 3) := by
        rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_one, Polynomial.coeff_X_pow, if_neg (by omega), mul_one, mul_zero,
          add_zero]
      have hrhs : ((-Polynomial.C a * Polynomial.X) ^ 3 * φ Q).coeff 1 = 0 := by
        have heq : (-Polynomial.C a * Polynomial.X) ^ 3 * φ Q =
            (Polynomial.C (-(a ^ 3)) * φ Q) * Polynomial.X ^ 3 := by
          simp only [map_neg, map_pow]
          ring
        rw [heq, Polynomial.coeff_mul_X_pow', if_neg (by omega)]
      rw [hlhs, hrhs, neg_eq_zero, mul_eq_zero] at hc1
      rcases hc1 with h3 | ha3
      · exact (by norm_num : (3 : L) ≠ 0) h3
      · exact ha (eq_zero_of_pow_eq_zero ha3)
    · set x : L := a / b
      have ha : a = b * x := (mul_div_cancel₀ a hb).symm
      let φ : MvPolynomial (Fin 2) L →+* Polynomial L :=
        MvPolynomial.eval₂Hom Polynomial.C (fun i : Fin 2 => if i = 0 then Polynomial.X else 1)
      have hφ := congr_arg (fun F => (φ F).comp (Polynomial.X + Polynomial.C x)) hQ
      rw [map_mul, map_pow, Polynomial.mul_comp, Polynomial.pow_comp] at hφ
      have hφℓ : (φ ℓ).comp (Polynomial.X + Polynomial.C x) = Polynomial.C b * Polynomial.X := by
        simp only [φ, ℓ, pointLinearForm, ha, map_sub, map_mul, MvPolynomial.eval₂Hom_C,
          MvPolynomial.eval₂Hom_X', Fin.isValue, ↓reduceIte, one_ne_zero, Polynomial.sub_comp,
          Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, Polynomial.one_comp]
        ring
      have hφH : (φ H).comp (Polynomial.X + Polynomial.C x) =
          Polynomial.C (b ^ 3 * (3 * (x ^ 4 - 5 * x ^ 2 + 2))) * Polynomial.X +
            Polynomial.C (b ^ 3 * (3 * x * (2 * x ^ 2 - 5))) * Polynomial.X ^ 2 +
            Polynomial.C (b ^ 3 * (3 * x ^ 2 + 1)) * Polynomial.X ^ 3 := by
        rw [hH_eq]
        simp only [φ, numForm, denForm, ha, map_sub, map_add, map_mul, map_pow, map_one, map_ofNat,
          MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', Fin.isValue, ↓reduceIte, one_ne_zero,
          Polynomial.sub_comp, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp,
          Polynomial.C_comp, Polynomial.X_comp, Polynomial.one_comp, Polynomial.ofNat_comp]
        ring
      rw [hφℓ, hφH] at hφ
      have hrhs_coeff : ∀ j : ℕ, j < 3 →
          ((Polynomial.C b * Polynomial.X) ^ 3 *
            (φ Q).comp (Polynomial.X + Polynomial.C x)).coeff j = 0 := by
        intro j hj
        have heq : (Polynomial.C b * Polynomial.X) ^ 3 *
            (φ Q).comp (Polynomial.X + Polynomial.C x) =
            (Polynomial.C (b ^ 3) * (φ Q).comp (Polynomial.X + Polynomial.C x)) *
              Polynomial.X ^ 3 := by
          rw [map_pow]
          ring
        rw [heq, Polynomial.coeff_mul_X_pow', if_neg (by omega)]
      have hc1 : b ^ 3 * (3 * (x ^ 4 - 5 * x ^ 2 + 2)) = 0 := by
        have h := congr_arg (fun p : Polynomial L => p.coeff 1) hφ
        rw [hrhs_coeff 1 (by omega), Polynomial.coeff_add, Polynomial.coeff_add,
          Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_one, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow,
          if_neg (by omega), if_neg (by omega), mul_one, mul_zero, mul_zero, add_zero,
          add_zero] at h
        exact h
      have hc2 : b ^ 3 * (3 * x * (2 * x ^ 2 - 5)) = 0 := by
        have h := congr_arg (fun p : Polynomial L => p.coeff 2) hφ
        rw [hrhs_coeff 2 (by omega), Polynomial.coeff_add, Polynomial.coeff_add,
          Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
          Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow,
          if_neg (by omega), if_pos rfl, if_neg (by omega), mul_zero, mul_one, mul_zero,
          zero_add, add_zero] at h
        exact h
      have hb3 : b ^ 3 ≠ 0 := pow_ne_zero 3 hb
      have h3 : (3 : L) ≠ 0 := by norm_num
      have heq1 : x ^ 4 - 5 * x ^ 2 + 2 = 0 :=
        (mul_eq_zero.1 ((mul_eq_zero.1 hc1).resolve_left hb3)).resolve_left h3
      have heq2 : x * (2 * x ^ 2 - 5) = 0 := by
        have h := (mul_eq_zero.1 hc2).resolve_left hb3
        rw [mul_assoc] at h
        exact (mul_eq_zero.1 h).resolve_left h3
      rcases mul_eq_zero.1 heq2 with hx0 | hx2
      · rw [hx0] at heq1
        norm_num at heq1
      · have h17 : (-17 : L) = 0 := by
          calc
            (-17 : L) = 4 * (x ^ 4 - 5 * x ^ 2 + 2) - (2 * x ^ 2 - 5) ^ 2 := by ring
            _ = 0 := by rw [heq1, hx2]; ring
        norm_num at h17
  have hfin : FiniteMultiplicity ℓ H := ⟨2, hnotdvd3⟩
  have hnot3 : ¬ 3 ≤ multiplicity ℓ H := fun h3le =>
    hnotdvd3 ((pow_dvd_pow ℓ h3le).trans (pow_multiplicity_dvd ℓ H))
  have hge1 : 1 ≤ multiplicity ℓ H :=
    FiniteMultiplicity.le_multiplicity_of_pow_dvd hfin (by simpa using hdvd1)
  rcases (show multiplicity ℓ H = 1 ∨ multiplicity ℓ H = 2 by omega) with h1 | h2
  · rw [h1]; norm_num
  · rw [h2]; norm_num

private lemma rationalMap_special {k : Type*} [Field k] [CharP k 3] :
    rationalMap (numForm k) (denForm k) = rfX k ^ 3 := by
  have h3 : (3 : k) = 0 := CharP.cast_eq_zero k 3
  have h6 : (6 : k) = 0 := by
    rw [show (6 : k) = (3 : k) + 3 by norm_num, h3, add_zero]
  have h6p : (6 : MvPolynomial (Fin 2) k) = 0 := by
    rw [← map_ofNat MvPolynomial.C 6, h6, map_zero]
  have h3p : (3 : MvPolynomial (Fin 2) k) = 0 := by
    rw [← map_ofNat MvPolynomial.C 3, h3, map_zero]
  simp [rationalMap, affineDehomog, numForm, denForm, rfX, h6p, h3p,
    MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X]

/-- Over any field `k` of characteristic `3`, `[numForm k : denForm k] = [X₀³ : X₁³]` is
non-constant. -/
private lemma isNonconstant_special {k : Type*} [Field k] [CharP k 3] :
    IsNonconstantProj1Morphism (numForm k) (denForm k) := by
  rw [IsNonconstantProj1Morphism, rationalMap_special]
  rintro ⟨c, hc⟩
  rw [← algebraMap_C_ratFunc c, rfX, ← map_pow] at hc
  have hpoly : Polynomial.C c = (Polynomial.X : Polynomial k) ^ 3 :=
    IsFractionRing.injective (Polynomial k) (RatFunc k) hc
  have hcoeff := congr_arg (fun q : Polynomial k => q.coeff 3) hpoly
  simp [Polynomial.coeff_X_pow] at hcoeff

/-- In `k(t)`, the indeterminate `t` does not belong to the subfield `k(t³)`. -/
private lemma rfX_not_mem_adjoin_cube {k : Type*} [Field k] :
    rfX k ∉ IntermediateField.adjoin k ({rfX k ^ 3} : Set (RatFunc k)) := by
  let φ : Polynomial k →+* RatFunc k := algebraMap (Polynomial k) (RatFunc k)
  let S : Set (RatFunc k) :=
    {r | ∃ a b : Polynomial k,
      r = φ (a.comp (Polynomial.X ^ 3)) / φ (b.comp (Polynomial.X ^ 3))}
  have hS_alg : ∀ c : k, algebraMap k (RatFunc k) c ∈ S := fun c =>
    ⟨Polynomial.C c, 1, by simp [φ, algebraMap_C_ratFunc]⟩
  have hS_add : ∀ {x y : RatFunc k}, x ∈ S → y ∈ S → x + y ∈ S := by
    rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    by_cases hb1 : φ (b₁.comp (Polynomial.X ^ 3)) = 0
    · exact ⟨a₂, b₂, by rw [hb1, div_zero, zero_add]⟩
    · by_cases hb2 : φ (b₂.comp (Polynomial.X ^ 3)) = 0
      · exact ⟨a₁, b₁, by rw [hb2, div_zero, add_zero]⟩
      · refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, ?_⟩
        rw [div_add_div _ _ hb1 hb2, Polynomial.add_comp, Polynomial.mul_comp,
          Polynomial.mul_comp, Polynomial.mul_comp, map_add, map_mul, map_mul, map_mul]
        ring
  have hS_mul : ∀ {x y : RatFunc k}, x ∈ S → y ∈ S → x * y ∈ S := by
    rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    exact ⟨a₁ * a₂, b₁ * b₂, by
      rw [div_mul_div_comm, Polynomial.mul_comp, Polynomial.mul_comp, map_mul, map_mul]⟩
  have hS_inv : ∀ x : RatFunc k, x ∈ S → x⁻¹ ∈ S := by
    rintro _ ⟨a, b, rfl⟩
    exact ⟨b, a, inv_div _ _⟩
  let F : IntermediateField k (RatFunc k) :=
    { toSubalgebra :=
        { carrier := S
          algebraMap_mem' := hS_alg
          add_mem' := hS_add
          zero_mem' := by simpa using hS_alg 0
          mul_mem' := hS_mul
          one_mem' := by simpa using hS_alg 1 }
      inv_mem' := hS_inv }
  have hX3 : rfX k ^ 3 ∈ F := ⟨Polynomial.X, 1, by simp [φ, rfX]⟩
  have hle : IntermediateField.adjoin k ({rfX k ^ 3} : Set (RatFunc k)) ≤ F :=
    IntermediateField.adjoin_le_iff.2 (Set.singleton_subset_iff.2 hX3)
  intro hmem
  obtain ⟨a, b, hab⟩ := hle hmem
  have hb_rf_ne : φ (b.comp (Polynomial.X ^ 3)) ≠ 0 := by
    intro h0
    rw [h0, div_zero] at hab
    exact rfX_ne_zero k hab
  have hmul : φ Polynomial.X * φ (b.comp (Polynomial.X ^ 3)) = φ (a.comp (Polynomial.X ^ 3)) :=
    (eq_div_iff hb_rf_ne).1 hab
  rw [← map_mul] at hmul
  have hpoly : Polynomial.X * b.comp (Polynomial.X ^ 3) = a.comp (Polynomial.X ^ 3) :=
    IsFractionRing.injective (Polynomial k) (RatFunc k) hmul
  have hb_comp_ne : b.comp (Polynomial.X ^ 3) ≠ 0 := fun h => hb_rf_ne (by simp [h])
  have hdeg := congr_arg Polynomial.natDegree hpoly
  rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hb_comp_ne, Polynomial.natDegree_X,
    Polynomial.natDegree_comp, Polynomial.natDegree_comp, Polynomial.natDegree_X_pow] at hdeg
  omega

/-- Over any field `k` of characteristic `3`, `[numForm k : denForm k] = [X₀³ : X₁³]` is not
separable. -/
private lemma not_isSeparable_special {k : Type*} [Field k] [CharP k 3] :
    ¬ IsSeparableProj1Morphism (numForm k) (denForm k) := by
  have h3 : (3 : k) = 0 := CharP.cast_eq_zero k 3
  rw [IsSeparableProj1Morphism, rationalMap_special]
  set E := IntermediateField.adjoin k ({rfX k ^ 3} : Set (RatFunc k))
  intro hsep
  have hx : IsSeparable (↥E) (rfX k) := Algebra.IsSeparable.isSeparable (↥E) (rfX k)
  let m : Polynomial (↥E) := minpoly (↥E) (rfX k)
  let x3E : ↥E := ⟨rfX k ^ 3, IntermediateField.mem_adjoin_simple_self k (rfX k ^ 3)⟩
  let g : Polynomial (↥E) := Polynomial.X ^ 3 - Polynomial.C x3E
  have hg_eval : Polynomial.aeval (rfX k) g = 0 := by
    simp only [g, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    exact sub_self _
  have hm_dvd_g : m ∣ g := minpoly.dvd (↥E) (rfX k) hg_eval
  let ι : ↥E →+* RatFunc k := algebraMap (↥E) (RatFunc k)
  let m' : Polynomial (RatFunc k) := m.map ι
  have h3rf : (3 : RatFunc k) = 0 := by
    rw [← map_ofNat (algebraMap k (RatFunc k)) 3, h3, map_zero]
  have hg_map : g.map ι = (Polynomial.X - Polynomial.C (rfX k)) ^ 3 := by
    have hsub : (Polynomial.X - Polynomial.C (rfX k)) ^ 3 =
        Polynomial.X ^ 3 - Polynomial.C (3 : RatFunc k) * Polynomial.X ^ 2 *
          Polynomial.C (rfX k) +
        Polynomial.C (3 : RatFunc k) * Polynomial.X * Polynomial.C (rfX k) ^ 2 -
        Polynomial.C (rfX k ^ 3) := by
      simp only [map_pow, map_ofNat]
      ring
    rw [hsub, h3rf, map_zero]
    have hx3 : ι x3E = rfX k ^ 3 := rfl
    simp [g, hx3, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  have hm'_dvd : m' ∣ (Polynomial.X - Polynomial.C (rfX k)) ^ 3 := by
    rw [← hg_map]
    exact Polynomial.map_dvd ι hm_dvd_g
  have hm'_sep : m'.Separable := Polynomial.Separable.map hx
  have hlin_irr : Irreducible (Polynomial.X - Polynomial.C (rfX k)) :=
    Polynomial.irreducible_X_sub_C (rfX k)
  obtain ⟨j, _, hmj⟩ := (dvd_prime_pow hlin_irr.prime 3).1 hm'_dvd
  have hj_le1 : j ≤ 1 := by
    by_contra hj2
    obtain ⟨u, hu⟩ : (Polynomial.X - Polynomial.C (rfX k)) ^ 2 ∣ m' :=
      (pow_dvd_pow _ (show 2 ≤ j by omega)).trans hmj.symm.dvd
    set q : Polynomial (RatFunc k) := Polynomial.X - Polynomial.C (rfX k)
    have hq_dvd_m : q ∣ m' := ⟨q * u, by rw [hu]; ring⟩
    have hq_dvd_d : q ∣ m'.derivative := by
      have hqd : q.derivative = 1 := by
        simp [q, Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C]
      refine ⟨2 * u + q * u.derivative, ?_⟩
      rw [hu, sq, mul_assoc, Polynomial.derivative_mul, Polynomial.derivative_mul, hqd]
      ring
    exact hlin_irr.not_isUnit (IsCoprime.isUnit_of_dvd' hm'_sep hq_dvd_m hq_dvd_d)
  have hm_int : IsIntegral (↥E) (rfX k) := Algebra.IsIntegral.isIntegral (rfX k)
  have hm_monic : m.Monic := minpoly.monic hm_int
  have hm_deg_le : m.natDegree ≤ 1 := by
    rw [← hm_monic.natDegree_map ι]
    have hpow_ne : (Polynomial.X - Polynomial.C (rfX k)) ^ j ≠ 0 :=
      pow_ne_zero j (Polynomial.X_sub_C_ne_zero (rfX k))
    have hle : m'.natDegree ≤ ((Polynomial.X - Polynomial.C (rfX k)) ^ j).natDegree :=
      Polynomial.natDegree_le_of_dvd hmj.dvd hpow_ne
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at hle
    exact hle.trans hj_le1
  have hm_pos : 0 < m.natDegree := minpoly.natDegree_pos hm_int
  have hm_deg1 : m.natDegree = 1 := by omega
  have hc1 : m.coeff 1 = 1 := by
    rw [← hm_deg1]
    exact hm_monic.leadingCoeff
  have hm_eq : m = Polynomial.X + Polynomial.C (m.coeff 0) := by
    have hlin := Polynomial.eq_X_add_C_of_natDegree_le_one hm_deg_le
    rw [hc1, map_one, one_mul] at hlin
    exact hlin
  have heval0 : Polynomial.aeval (rfX k) m = 0 := minpoly.aeval (↥E) (rfX k)
  rw [hm_eq, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at heval0
  have hX_eq : rfX k = algebraMap (↥E) (RatFunc k) (-m.coeff 0) := by
    rw [map_neg]
    exact eq_neg_of_add_eq_zero_left heval0
  have hX_mem : rfX k ∈ E := by
    rw [hX_eq]
    exact (-m.coeff 0).2
  exact rfX_not_mem_adjoin_cube hX_mem

/-- Counterexample refuting the affirmative statement of MathOverflow 368239. -/
theorem disproof : ¬ type_of% @OMA.S_mo_368239.main := by
  intro hmain
  let e : IsLocalRing.ResidueField ℤ_[3] ≃+* ZMod 3 := PadicInt.residueField (p := 3)
  have : Finite (IsLocalRing.ResidueField ℤ_[3]) := Finite.of_equiv (ZMod 3) e.symm.toEquiv
  have : CharP (IsLocalRing.ResidueField ℤ_[3]) 3 :=
    ⟨fun n => by
      rw [← map_natCast e.symm, map_eq_zero_iff e.symm e.symm.injective,
        ZMod.natCast_eq_zero_iff]⟩
  have hfin : IsFiniteProj1Morphism 3 (numForm ℚ_[3]) (denForm ℚ_[3]) :=
    ⟨by omega, isProj1Morphism_forms (IsUnit.mk0 17 (by norm_num))⟩
  have hprojO : IsProj1Morphism 3 (numForm ℤ_[3]) (denForm ℤ_[3]) :=
    isProj1Morphism_forms isUnit_seventeen_padicInt
  have hext : ExtendsProj1Morphism (numForm ℤ_[3]) (denForm ℤ_[3])
      (numForm ℚ_[3]) (denForm ℚ_[3]) :=
    ⟨1, by simp [map_numForm], by simp [map_denForm]⟩
  have hnc : IsNonconstantProj1Morphism
      (MvPolynomial.map (IsLocalRing.residue ℤ_[3]) (numForm ℤ_[3]))
      (MvPolynomial.map (IsLocalRing.residue ℤ_[3]) (denForm ℤ_[3])) := by
    rw [map_numForm, map_denForm]
    exact isNonconstant_special
  have hres := hmain ℚ_[3] ℤ_[3] (3 : ℤ_[3]) 3 inferInstance inferInstance
    (PadicInt.irreducible_p (p := 3)) Nat.prime_three
    3 (numForm ℚ_[3]) (denForm ℚ_[3]) (numForm ℤ_[3]) (denForm ℤ_[3])
    hfin isSeparable_generic isTamelyRamified_generic hprojO hext hnc
  rw [map_numForm, map_denForm] at hres
  exact not_isSeparable_special hres

end Mo368239

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_368239.main) := Mo368239.disproof
