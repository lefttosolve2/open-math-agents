import OMAStatements.S_mo_507456

/-
Crux. For every domain R, every finitely presented commutative R-algebra B,
and every commutative algebra A over both B and FractionRing R with compatible
R-algebra structures, suppose A is the localization of B at the images of
all nonzero elements of R and A is smooth over FractionRing R. Then there
exists r in R with r ≠ 0 such that the localization of B away from the image
of r is smooth over R.
-/

open scoped TensorProduct nonZeroDivisors
open OMA.S_mo_507456

universe u

private theorem smooth_principal_open
    (R B A : Type u) [CommRing R] [IsDomain R] [CommRing B] [CommRing A]
    [Algebra R B] [Algebra R A] [Algebra (FractionRing R) A] [Algebra B A]
    [IsScalarTower R B A] [IsScalarTower R (FractionRing R) A]
    [Algebra.FinitePresentation R B]
    [IsLocalization (Algebra.algebraMapSubmonoid B R⁰) A]
    [Algebra.Smooth (FractionRing R) A] :
    ∃ r : R, r ≠ 0 ∧ Algebra.Smooth R (Localization.Away (algebraMap R B r)) := by
  classical
  let M := Algebra.algebraMapSubmonoid B R⁰
  have smoothAt (p : Ideal B) [p.IsPrime] (hp : Disjoint (M : Set B) p) :
      Algebra.IsSmoothAt R p := by
    let q := p.map (algebraMap B A)
    letI : q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint M A p inferInstance hp
    have hqp : q.comap (algebraMap B A) = p :=
      IsLocalization.under_map_of_isPrime_disjoint M A inferInstance hp
    letI : IsLocalization.AtPrime (Localization.AtPrime q) p := by
      have he : (q.comap (algebraMap B A)).primeCompl = p.primeCompl := by
        ext x
        simp only [Ideal.mem_primeCompl_iff, hqp]
      change IsLocalization p.primeCompl (Localization.AtPrime q)
      rw [← he]
      exact IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M _ q
    letI : Algebra.FormallySmooth R (FractionRing R) :=
      Algebra.FormallySmooth.of_isLocalization R⁰
    letI : Algebra.FormallySmooth R (Localization.AtPrime q) :=
      Algebra.FormallySmooth.comp R (FractionRing R) _
    exact Algebra.FormallySmooth.of_equiv
      ((IsLocalization.algEquiv p.primeCompl (Localization.AtPrime q)
        (Localization.AtPrime p)).restrictScalars R)
  obtain ⟨I, hI⟩ :=
    (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp
      (Algebra.isOpen_smoothLocus (R := R) (A := B)).isClosed_compl
  -- A prime above the nonsmooth locus cannot avoid all base denominators.
  have hmeet : ¬ Disjoint (I : Set B) (M : Set B) := by
    intro hdisj
    obtain ⟨p, hp, hIp, hpM⟩ := I.exists_le_prime_disjoint M hdisj
    let x : PrimeSpectrum B := ⟨p, hp⟩
    have hx : x ∈ Algebra.smoothLocus R B := smoothAt p hpM.symm
    have hx' : x ∈ PrimeSpectrum.zeroLocus (I : Set B) := hIp
    rw [← hI] at hx'
    exact hx' hx
  obtain ⟨_, hmem, r, hr, rfl⟩ := Set.not_disjoint_iff.mp hmeet
  refine ⟨r, mem_nonZeroDivisors_iff_ne_zero.mp hr,
    Algebra.basicOpen_subset_smoothLocus_iff_smooth.mp ?_⟩
  intro p hp
  by_contra h
  have hz : p ∈ PrimeSpectrum.zeroLocus (I : Set B) := by
    rw [← hI]
    exact h
  exact (PrimeSpectrum.mem_basicOpen _ _).mp hp (hz hmem)

private theorem adjoin_isLocalization
    (R A : Type u) [CommRing R] [IsDomain R] [CommRing A] [Algebra (FractionRing R) A]
    [Algebra R A] [IsScalarTower R (FractionRing R) A]
    (s : Set A) (hs : Algebra.adjoin (FractionRing R) s = ⊤) :
    IsLocalization (Algebra.algebraMapSubmonoid (Algebra.adjoin R s) R⁰) A := by
  let B := Algebra.adjoin R s
  let M := Algebra.algebraMapSubmonoid B R⁰
  change IsLocalization M A
  apply (isLocalization_iff M A).mpr
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, r, hr, rfl⟩
    rw [← IsScalarTower.algebraMap_apply R B A, IsScalarTower.algebraMap_apply R (FractionRing R) A]
    exact (IsLocalization.map_units (FractionRing R) ⟨r, hr⟩).map (algebraMap (FractionRing R) A)
  · intro z
    have hz : z ∈ Algebra.adjoin (FractionRing R) s := by rw [hs]; trivial
    have hden :
        ∃ r : R⁰, z * algebraMap R A (r : R) ∈ B := by
      induction hz using Algebra.adjoin_induction with
      | mem x hx =>
        exact ⟨1, by simpa using (Algebra.subset_adjoin (R := R) hx : x ∈ B)⟩
      | algebraMap k =>
        obtain ⟨⟨r, d⟩, h⟩ := IsLocalization.surj R⁰ k
        refine ⟨d, ?_⟩
        rw [IsScalarTower.algebraMap_apply R (FractionRing R) A, ← map_mul, h,
          ← IsScalarTower.algebraMap_apply R (FractionRing R) A]
        exact B.algebraMap_mem r
      | add x y hx hy ihx ihy =>
        obtain ⟨r, hr⟩ := ihx
        obtain ⟨t, ht⟩ := ihy
        refine ⟨r * t, ?_⟩
        have he : (x + y) * algebraMap R A ((r * t : R⁰) : R) =
            (x * algebraMap R A (r : R)) * algebraMap R A (t : R) +
            (y * algebraMap R A (t : R)) * algebraMap R A (r : R) := by
          rw [Submonoid.coe_mul, map_mul]
          ring
        rw [he]
        exact B.add_mem (B.mul_mem hr (B.algebraMap_mem _)) (B.mul_mem ht (B.algebraMap_mem _))
      | mul x y hx hy ihx ihy =>
        obtain ⟨r, hr⟩ := ihx
        obtain ⟨t, ht⟩ := ihy
        refine ⟨r * t, ?_⟩
        rw [Submonoid.coe_mul, map_mul, mul_mul_mul_comm]
        exact B.mul_mem hr ht
    obtain ⟨r, hr⟩ := hden
    exact ⟨⟨⟨_, hr⟩, ⟨algebraMap R B (r : R), r, r.2, rfl⟩⟩, rfl⟩
  · intro x y hxy
    exact ⟨1, by simpa using (Subtype.val_injective hxy : x = y)⟩

private theorem model_of_smooth_fractionRing
    (R A : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CommRing A] [Algebra (FractionRing R) A] [Algebra.Smooth (FractionRing R) A] :
    HasSmoothAffineModel R A := by
  classical
  let K := FractionRing R
  letI : Algebra R A := (algebraMap K A).comp (algebraMap R K) |>.toAlgebra
  letI : IsScalarTower R K A := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.FiniteType K A).1
  let B := Algebra.adjoin R (s : Set A)
  letI : Algebra.FiniteType R B := (Subalgebra.fg_iff_finiteType B).mp ⟨s, rfl⟩
  letI : Algebra.FinitePresentation R B := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  letI : IsLocalization (Algebra.algebraMapSubmonoid B R⁰) A :=
    adjoin_isLocalization R A (s : Set A) hs
  obtain ⟨r, hr, hsmooth⟩ := smooth_principal_open R B A
  let b := algebraMap R B r
  let C := Localization.Away b
  refine ⟨C, inferInstance, inferInstance, hsmooth, ?_⟩
  letI : Algebra.IsPushout R B K A := Algebra.isPushout_of_isLocalization R⁰ K B A
  letI : Algebra.IsPushout R K B A :=
    Algebra.IsPushout.symm (inferInstance : Algebra.IsPushout R B K A)
  have hu : IsUnit ((1 : K) ⊗ₜ[R] b) := by
    rw [← Algebra.TensorProduct.algebraMap_apply' (R := R) (A := K) (B := B),
      IsScalarTower.algebraMap_apply R K (K ⊗[R] B)]
    exact (IsLocalization.map_units K ⟨r, mem_nonZeroDivisors_iff_ne_zero.mpr hr⟩).map
      (algebraMap K (K ⊗[R] B))
  let e := IsLocalization.atUnits (K ⊗[R] B) (Submonoid.powers ((1 : K) ⊗ₜ[R] b))
      (S := Localization.Away ((1 : K) ⊗ₜ[R] b)) (Submonoid.powers_le.mpr hu)
  exact ⟨(IsLocalization.Away.tensorProductEquivTMulRight R K b C).trans
    ((e.symm.restrictScalars K).trans (Algebra.IsPushout.equiv R K B A))⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_507456.main) := by
  rintro ⟨R, hR, hDom, hReg, A, hA, hHopf, htorus, hnomodel⟩
  letI := htorus.1
  exact hnomodel (model_of_smooth_fractionRing R A)
