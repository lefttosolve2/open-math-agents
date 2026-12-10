import OMAStatements.S_mo_449226
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

-- Crux: For every p : ℕ with Fact p.Prime, every type I, and every
-- a : OMA.S_mo_449226.localizedPoly p I with a ≠ 0, there exist n : ℕ
-- and u : (OMA.S_mo_449226.localizedPoly p I)ˣ such that
-- a = (p : OMA.S_mo_449226.localizedPoly p I) ^ n * ↑u.

open OMA.S_mo_449226

private theorem primeIdeal_eq_span (p : ℕ) [Fact p.Prime] (I : Type*) :
    primeIdealP p I = Ideal.span {(p : MvPolynomial I ℤ)} := by
  ext f
  rw [Ideal.mem_span_singleton]
  rw [show (p : MvPolynomial I ℤ) = MvPolynomial.C (p : ℤ) by simp,
    MvPolynomial.C_dvd_iff_dvd_coeff]
  change MvPolynomial.map (Int.castRingHom (ZMod p)) f = 0 ↔ _
  rw [MvPolynomial.ext_iff]
  simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_zero, Int.coe_castRingHom,
    ZMod.intCast_zmod_eq_zero_iff_dvd]

private theorem localized_maximal (p : ℕ) [Fact p.Prime] (I : Type*) :
    IsLocalRing.maximalIdeal (localizedPoly p I) = Ideal.span {(p : localizedPoly p I)} := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal (I := primeIdealP p I)]
  calc
    _ = Ideal.map (algebraMap (MvPolynomial I ℤ) (localizedPoly p I))
          (Ideal.span {(p : MvPolynomial I ℤ)}) :=
      congrArg (Ideal.map (algebraMap (MvPolynomial I ℤ) (localizedPoly p I)))
        (primeIdeal_eq_span p I)
    _ = _ := by rw [Ideal.map_span, Set.image_singleton, map_natCast]

private theorem localized_factor (p : ℕ) [Fact p.Prime] (I : Type*)
    (a : localizedPoly p I) (ha : a ≠ 0) :
    ∃ (n : ℕ) (u : (localizedPoly p I)ˣ), a = (p : localizedPoly p I) ^ n * ↑u := by
  let f := algebraMap (MvPolynomial I ℤ) (localizedPoly p I)
  obtain ⟨⟨b, c⟩, hbc⟩ := IsLocalization.surj (primeIdealP p I).primeCompl a
  change a * f c = f b at hbc
  obtain ⟨v, hv⟩ := IsLocalization.map_units (localizedPoly p I) c
  change (↑v : localizedPoly p I) = f c at hv
  have hb : b ≠ 0 := by
    intro hz
    rw [hz, map_zero, ← hv, mul_eq_zero] at hbc
    exact hbc.elim ha v.ne_zero
  have hp : ¬ IsUnit (p : MvPolynomial I ℤ) := by
    intro hu
    have hmem : (p : MvPolynomial I ℤ) ∈ primeIdealP p I := by
      rw [primeIdeal_eq_span]
      exact Ideal.subset_span (Set.mem_singleton _)
    exact (primeIdealP_isPrime p I).ne_top
      (Ideal.eq_top_of_isUnit_mem _ hmem hu)
  obtain ⟨d, hd, hnd⟩ := (FiniteMultiplicity.of_not_isUnit hp hb).exists_eq_pow_mul_and_not_dvd
  have hd' : d ∈ (primeIdealP p I).primeCompl := by
    change d ∉ primeIdealP p I
    rwa [primeIdeal_eq_span, Ideal.mem_span_singleton]
  obtain ⟨u, hu⟩ := IsLocalization.map_units (localizedPoly p I) ⟨d, hd'⟩
  change (↑u : localizedPoly p I) = f d at hu
  refine ⟨multiplicity (p : MvPolynomial I ℤ) b, u * v⁻¹, ?_⟩
  rw [Units.val_mul, ← mul_assoc, hu, ← map_natCast f p, ← map_pow, ← map_mul, ← hd,
    ← hbc, ← hv, mul_assoc]
  simp

private theorem localized_uniformizer_ne_zero (p : ℕ) [Fact p.Prime] (I : Type*) :
    (p : localizedPoly p I) ≠ 0 := by
  have hi := IsLocalization.injective (localizedPoly p I)
    ((primeIdealP p I).primeCompl_le_nonZeroDivisors)
  intro hz
  have hp : (p : MvPolynomial I ℤ) = 0 := hi (by simpa using hz)
  have hp' : (p : ℤ) = 0 := by
    simpa only [map_natCast, map_zero] using
      congrArg (MvPolynomial.constantCoeff (R := ℤ) (σ := I)) hp
  exact (Fact.out (p := p.Prime)).ne_zero (by exact_mod_cast hp')

private theorem localized_dvr (p : ℕ) [Fact p.Prime] (I : Type*) :
    IsDiscreteValuationRing (localizedPoly p I) := by
  refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨p, IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal _
      (localized_uniformizer_ne_zero p I) (localized_maximal p I), ?_⟩
  intro x hx
  obtain ⟨n, u, hu⟩ := localized_factor p I x hx
  exact ⟨n, u, by simpa only [mul_comm] using hu.symm⟩

private noncomputable def localized_residue (p : ℕ) [Fact p.Prime] (I : Type*) :
    (localizedPoly p I ⧸ IsLocalRing.maximalIdeal (localizedPoly p I)) ≃+*
      FractionRing (MvPolynomial I (ZMod p)) := by
  let f := MvPolynomial.map (σ := I) (Int.castRingHom (ZMod p))
  have hf : Function.Surjective f :=
    MvPolynomial.map_surjective _ ZMod.intCast_surjective
  let e : (MvPolynomial I ℤ ⧸ primeIdealP p I) ≃+* MvPolynomial I (ZMod p) :=
    RingHom.quotientKerEquivOfSurjective hf
  exact IsFractionRing.ringEquivOfRingEquiv (K := (primeIdealP p I).ResidueField) e

private theorem completion_properties {R : Type*} [CommRing R] [IsLocalRing R] [IsDomain R]
    (J : Ideal R) [IsHausdorff J R] (π : R) (hπ : π ≠ 0)
    (hJ : J = IsLocalRing.maximalIdeal R) (hgen : J = Ideal.span {π}) :
    let A := AdicCompletion J R
    let q := algebraMap R A π
    ∃ (_ : IsDomain A) (_ : IsDiscreteValuationRing A),
      IsLocalRing.maximalIdeal A = Ideal.span {q} ∧
      IsAdicComplete (Ideal.span {q}) A ∧
      Nonempty ((A ⧸ Ideal.span {q}) ≃+* (R ⧸ IsLocalRing.maximalIdeal R)) := by
  subst J
  let J := IsLocalRing.maximalIdeal R
  let A := AdicCompletion J R
  let q := algebraMap R A π
  change ∃ (_ : IsDomain A) (_ : IsDiscreteValuationRing A),
    IsLocalRing.maximalIdeal A = Ideal.span {q} ∧
    IsAdicComplete (Ideal.span {q}) A ∧ Nonempty ((A ⧸ Ideal.span {q}) ≃+* (R ⧸ J))
  have hfg : J.FG := by
    change (IsLocalRing.maximalIdeal R).FG
    rw [hgen]
    exact Submodule.fg_span_singleton π
  letI : IsLocalRing A := AdicCompletion.isLocalRing_of_fg hfg
  have hmap : J.map (algebraMap R A) = Ideal.span {q} := by
    have h := congrArg (Ideal.map (algebraMap R A)) hgen
    simpa only [Ideal.map_span, Set.image_singleton] using h
  have hmax : IsLocalRing.maximalIdeal A = Ideal.span {q} :=
    (AdicCompletion.maximalIdeal_eq_map_of_fg hfg).trans hmap
  have hcomplete : IsAdicComplete (Ideal.span {q}) A :=
    hmap ▸ AdicCompletion.isAdicComplete_self J hfg
  have hinj : Function.Injective (algebraMap R A) := AdicCompletion.of_injective J R
  have hq (n : ℕ) : q ^ n ≠ 0 := by
    change (algebraMap R A π) ^ n ≠ 0
    rw [← map_pow]
    intro h
    exact pow_ne_zero n hπ (hinj (h.trans (map_zero _).symm))
  have hfactor (x : A) (hx : x ≠ 0) : ∃ (n : ℕ) (u : Aˣ), x = q ^ n * ↑u := by
    have hfinite : FiniteMultiplicity q x := by
      by_contra hn
      apply hx
      exact IsHausdorff.haus' (I := Ideal.span {q}) x (fun n => by
        rw [SModEq.sub_mem, sub_zero, Ideal.smul_top_eq_map, Algebra.algebraMap_self,
          Ideal.map_id]
        change x ∈ (Ideal.span {q}) ^ n
        rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
        exact FiniteMultiplicity.not_iff_forall.mp hn n)
    obtain ⟨y, hy, hnd⟩ := hfinite.exists_eq_pow_mul_and_not_dvd
    have hu : IsUnit y := by
      by_contra hn
      have hm := (IsLocalRing.mem_maximalIdeal y).mpr hn
      rw [hmax, Ideal.mem_span_singleton] at hm
      exact hnd hm
    obtain ⟨u, rfl⟩ := hu
    exact ⟨_, u, hy⟩
  have hd : IsDomain A := by
    refine (isDomain_iff_noZeroDivisors_and_nontrivial A).mpr ⟨⟨?_⟩, inferInstance⟩
    intro x y hxy
    by_contra hn
    obtain ⟨hx, hy⟩ := not_or.mp hn
    obtain ⟨m, u, rfl⟩ := hfactor x hx
    obtain ⟨n, v, rfl⟩ := hfactor y hy
    apply hq (m + n)
    have hprod : q ^ (m + n) * (↑(u * v) : A) = 0 := by
      rw [pow_add, Units.val_mul]
      simpa only [mul_mul_mul_comm] using hxy
    exact (u * v).isUnit.mul_left_eq_zero.mp hprod
  letI : IsDomain A := hd
  have hdvr : IsDiscreteValuationRing A := by
    refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
      ⟨q, IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal q
        (by simpa only [pow_one] using hq 1) hmax, ?_⟩
    intro x hx
    obtain ⟨n, u, hu⟩ := hfactor x hx
    exact ⟨n, u, by simpa only [mul_comm] using hu.symm⟩
  refine ⟨hd, hdvr, hmax, hcomplete, ⟨?_⟩⟩
  have hker := (AdicCompletion.ker_evalOneₐ_eq_map J hfg).trans hmap
  rw [← hker]
  exact RingHom.quotientKerEquivOfSurjective (AdicCompletion.evalOneₐ_surjective J)

private theorem witt_iff (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] :
    (Ideal.span {(p : WittVector p k)} =
      RingHom.ker (WittVector.constantCoeff (p := p) (R := k))) ↔
    (∀ y : k, ∃ x : k, x ^ p = y) := by
  constructor
  · intro h y
    let z : WittVector p k := WittVector.mk p (fun _ => y)
    have hz : WittVector.verschiebung z ∈ Ideal.span {(p : WittVector p k)} := by
      rw [h, RingHom.mem_ker, WittVector.constantCoeff_apply, WittVector.verschiebung_coeff_zero]
    obtain ⟨x, hx⟩ := Ideal.mem_span_singleton.mp hz
    refine ⟨x.coeff 0, ?_⟩
    rw [mul_comm, ← WittVector.verschiebung_frobenius] at hx
    have hc := congrArg (fun w : WittVector p k => w.coeff 1) hx
    rw [WittVector.verschiebung_coeff_succ, WittVector.verschiebung_coeff_succ,
      WittVector.coeff_frobenius_charP] at hc
    exact hc.symm
  · intro h
    classical
    ext w
    rw [Ideal.mem_span_singleton, RingHom.mem_ker, WittVector.constantCoeff_apply]
    constructor
    · rintro ⟨x, rfl⟩
      rw [mul_comm, ← WittVector.verschiebung_frobenius, WittVector.verschiebung_coeff_zero]
    · intro hw
      let x : WittVector p k := WittVector.mk p (fun n => Classical.choose (h (w.coeff (n + 1))))
      refine ⟨x, ?_⟩
      rw [mul_comm, ← WittVector.verschiebung_frobenius]
      apply WittVector.ext
      intro n
      cases n with
      | zero => exact hw.trans (WittVector.verschiebung_coeff_zero _).symm
      | succ n =>
        rw [WittVector.verschiebung_coeff_succ, WittVector.coeff_frobenius_charP]
        exact (Classical.choose_spec (h (w.coeff (n + 1)))).symm

private theorem fraction_not_perfect (p : ℕ) [Fact p.Prime] (I : Type*) [Nonempty I] :
    ∃ t : FractionRing (MvPolynomial I (ZMod p)),
      ∀ x : FractionRing (MvPolynomial I (ZMod p)), x ^ p ≠ t := by
  classical
  let P := MvPolynomial I (ZMod p)
  let F := FractionRing P
  let f := algebraMap P F
  let i : I := Classical.choice inferInstance
  refine ⟨f (MvPolynomial.X i), ?_⟩
  intro x hx
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors P) x
  change x * f b = f a at hab
  have hpoly : a ^ p = MvPolynomial.X i * (b : P) ^ p := by
    apply IsFractionRing.injective P F
    change f (a ^ p) = f (MvPolynomial.X i * (b : P) ^ p)
    rw [map_pow, ← hab, mul_pow, hx, map_mul, map_pow]
  have hderiv (g : P) : MvPolynomial.pderiv i (g ^ p) = 0 := by
    rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero P p, zero_mul]
  have hd := congrArg (MvPolynomial.pderiv i) hpoly
  rw [hderiv, Derivation.leibniz, hderiv, smul_zero, zero_add, MvPolynomial.pderiv_X,
    Pi.single_eq_same, smul_eq_mul, mul_one] at hd
  exact (pow_ne_zero p (nonZeroDivisors.ne_zero b.property)) hd.symm

theorem OMA.solution : type_of% @OMA.S_mo_449226.main := by
  refine ⟨witt_iff, ?_, ?_⟩
  · intro p hp I
    let R := localizedPoly p I
    let J : Ideal R := Ideal.span {(p : R)}
    letI : IsDiscreteValuationRing R := localized_dvr p I
    letI : IsHausdorff J R := by
      change IsHausdorff (Ideal.span {(p : R)}) R
      rw [← localized_maximal p I]
      infer_instance
    obtain ⟨hd, hv, hm, hc, ⟨he⟩⟩ :=
      completion_properties J (p : R) (localized_uniformizer_ne_zero p I)
        (localized_maximal p I).symm rfl
    have hcast : algebraMap R (CohenRing p I) (p : R) = (p : CohenRing p I) := map_natCast _ _
    change IsLocalRing.maximalIdeal (CohenRing p I) = Ideal.span {algebraMap R (CohenRing p I) (p : R)} at hm
    change IsAdicComplete (Ideal.span {algebraMap R (CohenRing p I) (p : R)}) (CohenRing p I) at hc
    change ((CohenRing p I) ⧸ Ideal.span {algebraMap R (CohenRing p I) (p : R)}) ≃+*
      (R ⧸ IsLocalRing.maximalIdeal R) at he
    rw [hcast] at hm hc he
    exact ⟨hd, hv, hm, hc, ⟨he.trans (localized_residue p I)⟩⟩
  · intro p hp I hI
    obtain ⟨t, ht⟩ := fraction_not_perfect p I
    refine ⟨⟨t, ht⟩, fun h => ?_⟩
    obtain ⟨x, hx⟩ := (witt_iff p _).mp h t
    exact ht x hx
