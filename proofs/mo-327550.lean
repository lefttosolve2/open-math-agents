import OMAStatements.S_mo_327550
import Mathlib

/-
Disproof. Let R be the monoid algebra of the additive monoid of nonnegative rationals over the
complex numbers (polynomials in x with nonnegative rational exponents). R is a domain, integral
over the polynomial ring in x, hence of Krull dimension one. Let J be the kernel of the
augmentation x^q -> 1 and U the complement of V(J) in Spec R. U is a nonempty open subscheme of an
integral scheme, hence connected, and the inclusion is a monomorphism. U is not quasi-compact:
any finitely many elements of J are killed by the evaluation x^q -> exp(2 pi i q n!) for large n,
whose kernel does not contain J (it sends x^(1/(2 n!)) - 1 to -2). So U is not affine.
The ring is transported to an arbitrary universe by ULift.
-/

open CategoryTheory AlgebraicGeometry

namespace OMA.Aux327550

universe u

theorem crit_aux {A : Type u} [CommRing A] [IsDomain A] [Ring.DimensionLEOne A]
    {K : Type} [CommRing K] [IsDomain K] (φ : ℕ → A →+* K) (ψ : A →+* K)
    (h1 : ∀ a, ∃ N, ∀ n, N ≤ n → φ n a = ψ a) (h2 : ∀ n, ∃ a, ψ a = 0 ∧ φ n a ≠ 0) :
    ¬ (∀ {X Y : Scheme.{u}} (f : X ⟶ Y), IsAffine Y → ringKrullDim Γ(Y, ⊤) = 1 → Mono f →
      ConnectedSpace X → IsAffine X) := by
  intro H
  have hdim : ringKrullDim A = 1 := by
    apply eq_of_le_of_not_lt
    · rw [← Nat.cast_one, ← Ring.krullDimLE_iff]; infer_instance
    · intro h'
      have h'' : ringKrullDim A ≤ 0 := Order.le_of_lt_succ h'
      rw [← Nat.cast_zero, ← Ring.krullDimLE_iff] at h''
      have hf : IsField A := Ring.KrullDimLE.isField_of_isDomain
      obtain ⟨a, ha0, ha1⟩ := h2 0
      have ha : a ≠ 0 := by rintro rfl; simp at ha1
      obtain ⟨b, hb⟩ := hf.mul_inv_cancel ha
      have := congrArg ψ hb
      simp [ha0] at this
  have hJprime : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime ψ
  have hYdim : ringKrullDim Γ(Spec (CommRingCat.of A), ⊤) = 1 := by
    rw [ringKrullDim_eq_of_ringEquiv (Scheme.ΓSpecIso (CommRingCat.of A)).commRingCatIsoToRingEquiv]
    exact hdim
  let U : (Spec (CommRingCat.of A)).Opens :=
    ⟨(PrimeSpectrum.zeroLocus ((RingHom.ker ψ : Ideal A) : Set A))ᶜ,
      (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl⟩
  have hne : Nonempty U := by
    refine ⟨⟨⟨⊥, Ideal.isPrime_bot⟩, ?_⟩⟩
    show _ ∉ PrimeSpectrum.zeroLocus _
    rw [PrimeSpectrum.mem_zeroLocus]
    intro hsub
    obtain ⟨a, ha0, ha1⟩ := h2 0
    have : a ∈ (⊥ : Ideal A) := hsub (RingHom.mem_ker.mpr ha0)
    rw [Ideal.mem_bot] at this
    subst this
    simp at ha1
  have : IsDomain (CommRingCat.of A) := inferInstanceAs (IsDomain A)
  have : Nonempty U.toScheme := hne
  have : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  have hconn : ConnectedSpace U.toScheme := inferInstance
  have hAff : IsAffine U.toScheme := H U.ι inferInstance hYdim inferInstance hconn
  have hc : IsCompact (U : Set (Spec (CommRingCat.of A))) := IsAffineOpen.isCompact hAff
  obtain ⟨t, ht⟩ := PrimeSpectrum.isCompact_isOpen_iff.mp ⟨hc, U.isOpen⟩
  have ht' : PrimeSpectrum.zeroLocus (t : Set A) =
      PrimeSpectrum.zeroLocus ((RingHom.ker ψ : Ideal A) : Set A) := compl_injective ht
  have htJ : (t : Set A) ⊆ (RingHom.ker ψ : Ideal A) := by
    have : (⟨RingHom.ker ψ, hJprime⟩ : PrimeSpectrum A) ∈ PrimeSpectrum.zeroLocus (t : Set A) := by
      rw [ht', PrimeSpectrum.mem_zeroLocus]
    rwa [PrimeSpectrum.mem_zeroLocus] at this
  have hfin : ∀ s : Finset A, ∃ N, ∀ a ∈ s, ∀ n, N ≤ n → φ n a = ψ a := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert a s _ ih =>
      obtain ⟨N1, hN1⟩ := ih
      obtain ⟨N2, hN2⟩ := h1 a
      refine ⟨max N1 N2, ?_⟩
      intro b hb n hn
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact hN2 n ((le_max_right _ _).trans hn)
      · exact hN1 b hb n ((le_max_left _ _).trans hn)
  obtain ⟨N, hN⟩ := hfin t
  have hmem : (⟨RingHom.ker (φ N), RingHom.ker_isPrime (φ N)⟩ : PrimeSpectrum A) ∈
      PrimeSpectrum.zeroLocus (t : Set A) := by
    rw [PrimeSpectrum.mem_zeroLocus]
    intro a ha
    have h0 : ψ a = 0 := RingHom.mem_ker.mp (htJ ha)
    exact RingHom.mem_ker.mpr ((hN a ha N le_rfl).trans h0)
  rw [ht', PrimeSpectrum.mem_zeroLocus] at hmem
  obtain ⟨a, ha0, ha1⟩ := h2 N
  exact ha1 (RingHom.mem_ker.mp (hmem (RingHom.mem_ker.mpr ha0)))

open AddMonoidAlgebra

abbrev R : Type := AddMonoidAlgebra ℂ ℚ≥0

theorem isDomR : IsDomain R := inferInstance

noncomputable def chi (t : ℕ) : Multiplicative ℚ≥0 →* ℂ where
  toFun q := Complex.exp (((q.toAdd : ℚ≥0) : ℂ) * (t : ℂ) * (2 * (Real.pi : ℂ) * Complex.I))
  map_one' := by simp
  map_mul' a b := by
    rw [← Complex.exp_add]
    congr 1
    rw [toAdd_mul]
    push_cast
    ring

noncomputable def ev (t : ℕ) : R →+* ℂ := (AddMonoidAlgebra.lift ℂ ℂ ℚ≥0 (chi t)).toRingHom

theorem ev_single (t : ℕ) (q : ℚ≥0) (c : ℂ) :
    ev t (single q c) = c * Complex.exp ((q : ℂ) * (t : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) := by
  show (AddMonoidAlgebra.lift ℂ ℂ ℚ≥0 (chi t)) (single q c) = _
  rw [AddMonoidAlgebra.lift_single]
  rfl

theorem ev_smul (t : ℕ) (c : ℂ) (x : R) : ev t (c • x) = c * ev t x := by
  show (AddMonoidAlgebra.lift ℂ ℂ ℚ≥0 (chi t)) (c • x) = c * (AddMonoidAlgebra.lift ℂ ℂ ℚ≥0 (chi t)) x
  rw [map_smul, smul_eq_mul]

theorem ev_zero_single (q : ℚ≥0) (c : ℂ) : ev 0 (single q c) = c := by
  rw [ev_single]; simp

theorem ev_fact_single (q : ℚ≥0) (c : ℂ) (n : ℕ) (hn : q.den ≤ n) :
    ev n.factorial (single q c) = c := by
  rw [ev_single]
  obtain ⟨d, hd⟩ := Nat.dvd_factorial q.den_pos hn
  have hden : ((q.den : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
  have h : (q : ℂ) * ((n.factorial : ℕ) : ℂ) = ((q.num * d : ℕ) : ℂ) := by
    rw [NNRat.cast_def, hd]
    push_cast
    field_simp
  rw [h, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

theorem ev_eventually (f : R) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ev n.factorial f = ev 0 f := by
  induction f using AddMonoidAlgebra.induction_on with
  | of m =>
    refine ⟨m.den, fun n hn => ?_⟩
    rw [AddMonoidAlgebra.of_apply, toAdd_ofAdd]
    rw [ev_fact_single _ _ _ hn, ev_zero_single]
  | add x y hx hy =>
    obtain ⟨N1, h1⟩ := hx
    obtain ⟨N2, h2⟩ := hy
    refine ⟨max N1 N2, fun n hn => ?_⟩
    rw [map_add, map_add, h1 n ((le_max_left _ _).trans hn), h2 n ((le_max_right _ _).trans hn)]
  | smul r x hx =>
    obtain ⟨N, h⟩ := hx
    refine ⟨N, fun n hn => ?_⟩
    rw [ev_smul, ev_smul, h n hn]

theorem ev_witness (n : ℕ) : ∃ a : R, ev 0 a = 0 ∧ ev n.factorial a ≠ 0 := by
  refine ⟨single (1 / (2 * (n.factorial : ℚ≥0))) 1 - single 0 1, ?_, ?_⟩
  · rw [map_sub, ev_zero_single, ev_zero_single, sub_self]
  · have e0 : ev n.factorial (single (0 : ℚ≥0) (1 : ℂ)) = 1 := by
      rw [ev_single]; simp
    rw [map_sub, ev_single, e0]
    have hf : ((n.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have h : (((1 / (2 * (n.factorial : ℚ≥0)) : ℚ≥0)) : ℂ) * ((n.factorial : ℕ) : ℂ) *
        (2 * (Real.pi : ℂ) * Complex.I) = (Real.pi : ℂ) * Complex.I := by
      push_cast
      field_simp
    rw [h, Complex.exp_pi_mul_I]
    norm_num

theorem dimLEOne : Ring.DimensionLEOne R := by
  letI : Algebra (Polynomial ℂ) R :=
    (Polynomial.aeval (single (1 : ℚ≥0) (1 : ℂ) : R)).toRingHom.toAlgebra
  have hmap : ∀ p : Polynomial ℂ, algebraMap (Polynomial ℂ) R p =
      Polynomial.aeval (single (1 : ℚ≥0) (1 : ℂ) : R) p := fun p => rfl
  haveI : Algebra.IsIntegral (Polynomial ℂ) R := by
    refine ⟨fun f => ?_⟩
    induction f using AddMonoidAlgebra.induction_on with
    | of m =>
      rw [AddMonoidAlgebra.of_apply, toAdd_ofAdd]
      refine IsIntegral.of_pow m.den_pos ?_
      have : (single m (1 : ℂ) : R) ^ m.den =
          algebraMap (Polynomial ℂ) R (Polynomial.X ^ m.num) := by
        rw [hmap, map_pow, Polynomial.aeval_X, AddMonoidAlgebra.single_pow,
          AddMonoidAlgebra.single_pow, one_pow, one_pow]
        congr 1
        rw [nsmul_eq_mul, nsmul_eq_mul, mul_one, NNRat.den_mul_eq_num]
      rw [this]
      exact isIntegral_algebraMap
    | add x y hx hy => exact hx.add hy
    | smul r x hx =>
      have : r • x = algebraMap (Polynomial ℂ) R (Polynomial.C r) * x := by
        rw [hmap, Polynomial.aeval_C, Algebra.smul_def]
      rw [this]
      exact isIntegral_algebraMap.mul hx
  exact Ring.DimensionLEOne.of_isIntegral (Polynomial ℂ) R

theorem final : ¬ (∀ {X Y : Scheme.{u}} (f : X ⟶ Y), IsAffine Y → ringKrullDim Γ(Y, ⊤) = 1 →
    Mono f → ConnectedSpace X → IsAffine X) := by
  have hdom : IsDomain (ULift.{u} R) :=
    (ULift.ringEquiv : ULift.{u} R ≃+* R).toMulEquiv.isDomain R
  have hR : Ring.DimensionLEOne R := dimLEOne
  have hdim : Ring.DimensionLEOne (ULift.{u} R) :=
    Ring.DimensionLEOne.of_ringEquiv (ULift.ringEquiv : ULift.{u} R ≃+* R)
  exact crit_aux
    (fun n => (ev n.factorial).comp (ULift.ringEquiv : ULift.{u} R ≃+* R).toRingHom)
    ((ev 0).comp (ULift.ringEquiv : ULift.{u} R ≃+* R).toRingHom)
    (fun a => ev_eventually a.down)
    (fun n => by
      obtain ⟨a, ha⟩ := ev_witness n
      exact ⟨ULift.up a, ha⟩)

end OMA.Aux327550

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_327550.main) := by
  exact OMA.Aux327550.final
