import OMAStatements.S_mo_184600

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum UniformSpace
open scoped NumberField

namespace OMA.X_mo_184600

noncomputable def completionMap {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum ℤ) (w : HeightOneSpectrum (𝓞 F)) [w.asIdeal.LiesOver v.asIdeal] :
    v.adicCompletion ℚ →+* w.adicCompletion F :=
  (adicCompletion.equiv F w).symm.toRingHom.comp
    ((Completion.mapRingHom (algebraMap (WithVal (v.valuation ℚ)) (WithVal (w.valuation F)))
      (uniformContinuous_algebraMap_liesOver (K := ℚ) (L := F) (v := v) (w := w)).continuous).comp
      (adicCompletion.equiv ℚ v).toRingHom)

lemma completionMap_continuous {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum ℤ) (w : HeightOneSpectrum (𝓞 F)) [w.asIdeal.LiesOver v.asIdeal] :
    Continuous (completionMap v w) := by
  unfold completionMap
  exact (adicCompletion.continuous_ofCompletion F w).comp
    (Completion.continuous_map.comp (adicCompletion.continuous_toCompletion ℚ v))

lemma rational_comp {E F : Type} [Field E] [Field F]
    [Algebra ℚ E] [Algebra ℚ F] (f : E →+* F) (x : ℚ) :
    f (algebraMap ℚ E x) = algebraMap ℚ F x := by
  exact DFunLike.congr_fun (Subsingleton.elim (f.comp (algebraMap ℚ E)) (algebraMap ℚ F)) x

lemma disc_only_prime (ℓ k : ℕ) [Fact ℓ.Prime] {q : ℕ} (hq : q.Prime) (h : q ≠ ℓ) :
    Algebra.IsUnramifiedIn (𝓞 (CyclotomicField (ℓ ^ k) ℚ)) (Ideal.span {(q : ℤ)}) := by
  letI : NeZero (ℓ ^ k) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  letI : NeZero ((ℓ ^ k : ℕ) : ℚ) := ⟨by exact_mod_cast (NeZero.ne (ℓ ^ k))⟩
  have hC := CyclotomicField.isCyclotomicExtension (ℓ ^ k) ℚ
  have hqZ : Prime (q : ℤ) := by simpa [← Nat.prime_iff_prime_int] using hq
  apply (NumberField.not_dvd_discr_iff_isUnramifiedIn (CyclotomicField (ℓ ^ k) ℚ) _ hqZ).mp
  have hdisk := @IsCyclotomicExtension.Rat.discr_prime_pow ℓ k (CyclotomicField (ℓ ^ k) ℚ) _ _ _ hC
  rw [hdisk]
  intro hd
  rcases hqZ.dvd_mul.mp hd with hl | hr
  · exact hqZ.not_dvd_one (by simpa using hqZ.dvd_of_dvd_pow hl)
  · have hdiv : q ∣ ℓ := by exact_mod_cast hqZ.dvd_of_dvd_pow hr
    exact h (((Nat.dvd_prime (Fact.out : ℓ.Prime)).mp hdiv).resolve_left hq.ne_one)

noncomputable def basePrime (p : ℕ) [Fact p.Prime] : HeightOneSpectrum ℤ :=
  (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm ⟨p, Fact.out⟩

lemma basePrime_ideal (p : ℕ) [Fact p.Prime] :
    (basePrime p).asIdeal = Ideal.span {(p : ℤ)} := by
  dsimp only [basePrime, Rat.HeightOneSpectrum.primesEquiv, Equiv.symm,
    Equiv.coe_fn_mk, HeightOneSpectrum.ofPrime]
  change Ideal.map (Rat.IsIntegralClosure.intEquiv ℤ).symm (Ideal.span {(p : ℤ)}) = _
  rw [Ideal.map_span, Set.image_singleton, map_natCast]

lemma hasPlace {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum ℤ) :
    ∃ w : HeightOneSpectrum (𝓞 F), w.asIdeal.LiesOver v.asIdeal := by
  letI : v.asIdeal.IsMaximal := v.isMaximal
  obtain ⟨P, hP, hp⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F) v.asIdeal
  exact ⟨⟨P, hP.isPrime, Ideal.ne_bot_of_mem_primesOver v.ne_bot ⟨hP.isPrime, hp⟩⟩, hp⟩


noncomputable def padicMap (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F]
    (w : HeightOneSpectrum (𝓞 F)) [w.asIdeal.LiesOver (basePrime p).asIdeal] :
    Padic p →+* w.adicCompletion F :=
  (completionMap (basePrime p) w).comp
    (Padic.adicCompletionEquiv ℤ ⟨p, Fact.out⟩).toRingEquiv.toRingHom

lemma padicMap_continuous (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F]
    (w : HeightOneSpectrum (𝓞 F)) [w.asIdeal.LiesOver (basePrime p).asIdeal] :
    Continuous (padicMap p w) :=
  (completionMap_continuous (basePrime p) w).comp
    (Padic.adicCompletionEquiv ℤ ⟨p, Fact.out⟩).continuous

lemma adjoin_contains_image {F E K : Type} [Field F] [Field E] [Field K]
    [Algebra ℚ F] [Algebra ℚ K] [Algebra ℚ E] [Algebra F E] [IsScalarTower ℚ F E]
    [Algebra K E] [IsScalarTower ℚ K E] {z : F}
    (hz : Algebra.adjoin ℚ {z} = ⊤) (A : Subalgebra K E) (ha : algebraMap F E z ∈ A) :
    Set.range (algebraMap F E) ⊆ A := by
  let i : F →ₐ[ℚ] E := IsScalarTower.toAlgHom ℚ F E
  have hcontains : (⊤ : Subalgebra ℚ F) ≤ (A.restrictScalars ℚ).comap i := by
    rw [← hz]
    refine Algebra.adjoin_le ?_
    rintro y hy
    obtain rfl : y = z := Set.mem_singleton_iff.mp hy
    exact ha
  rintro _ ⟨x, rfl⟩
  exact hcontains (show x ∈ (⊤ : Subalgebra ℚ F) from trivial)

lemma closed_adjoin_root {K E : Type} [NontriviallyNormedField K] [CompleteSpace K]
    [Field E] [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]
    [Algebra K E] [ContinuousSMul K E] {n : ℕ} [NeZero n] {t : E} (ht : IsPrimitiveRoot t n) :
    IsClosed (Algebra.adjoin K ({t} : Set E) : Set E) := by
  let A := Algebra.adjoin K ({t} : Set E)
  let hA : IsCyclotomicExtension {n} K A := ht.adjoin_isCyclotomicExtension K
  let hfin : Module.Finite K A := IsCyclotomicExtension.finite_of_singleton n K A
  exact A.toSubmodule.closed_of_finiteDimensional

lemma cyclotomicOfDense {n : ℕ} [NeZero n]
    {F E K : Type} [Field F] [Field E] [NontriviallyNormedField K] [CompleteSpace K]
    [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]
    [Algebra ℚ F] [Algebra ℚ K] [Algebra ℚ E] [Algebra F E] [IsScalarTower ℚ F E]
    [Algebra K E] [IsScalarTower ℚ K E] [ContinuousSMul K E]
    [IsCyclotomicExtension {n} ℚ F] (hdense : DenseRange (algebraMap F E)) :
    IsCyclotomicExtension {n} K E := by
  let z := IsCyclotomicExtension.zeta n ℚ F
  have hz : IsPrimitiveRoot z n := IsCyclotomicExtension.zeta_spec n ℚ F
  let t : E := algebraMap F E z
  have ht : IsPrimitiveRoot t n := hz.map_of_injective (algebraMap F E).injective
  let A := Algebra.adjoin K ({t} : Set E)
  have hclosed : IsClosed (A : Set E) := closed_adjoin_root ht
  have hmem : algebraMap F E z ∈ A := Algebra.subset_adjoin (Set.mem_singleton t)
  have hsub : Set.range (algebraMap F E) ⊆ (A : Set E) :=
    adjoin_contains_image (IsCyclotomicExtension.adjoin_primitive_root_eq_top hz) A hmem
  have hall : Set.univ ⊆ (A : Set E) := hdense.closure_range ▸ closure_minimal hsub hclosed
  have hsubset : ({t} : Set E) ⊆ {x : E | x ^ n = 1} :=
    Set.singleton_subset_iff.mpr ht.pow_eq_one
  refine (IsCyclotomicExtension.iff_singleton n K E).2 ⟨⟨t, ht⟩, ?_⟩
  exact fun x => (Algebra.adjoin_mono hsubset) (hall (Set.mem_univ x))

set_option maxHeartbeats 500000 in
lemma cyclotomicCompletion (p n : ℕ) [Fact p.Prime] [NeZero n]
    {F : Type} [Field F] [NumberField F] [IsCyclotomicExtension {n} ℚ F]
    (w : HeightOneSpectrum (𝓞 F)) [w.asIdeal.LiesOver (basePrime p).asIdeal] :
    Nonempty (w.adicCompletion F ≃A[ℚ]
      IntermediateField.adjoin (Padic p) {z : PadicAlgCl p | z ^ n = 1}) := by
  let E := w.adicCompletion F
  letI : Algebra (Padic p) E := (padicMap p w).toAlgebra
  letI : IsScalarTower ℚ (Padic p) E :=
    IsScalarTower.of_algebraMap_eq (fun x => (rational_comp (padicMap p w) x).symm)
  letI : ContinuousSMul (Padic p) E :=
    ⟨(padicMap_continuous p w |>.comp continuous_fst).mul continuous_snd⟩
  letI : IsCyclotomicExtension {n} (Padic p) E :=
    cyclotomicOfDense (w.denseRange_algebraMap F)
  letI : Module.Finite (Padic p) E := IsCyclotomicExtension.finite_of_singleton n (Padic p) _
  let B := IntermediateField.adjoin (Padic p) {z : PadicAlgCl p | z ^ n = 1}
  have he : Nonempty (E ≃ₐ[Padic p] B) := by
    have hs : {x : PadicAlgCl p | ∃ m ∈ ({n} : Set ℕ), m ≠ 0 ∧ x ^ m = 1} =
        {x : PadicAlgCl p | x ^ n = 1} := by
      ext x
      simp [NeZero.ne n]
    have hh := IsCyclotomicExtension.nonempty_algEquiv_adjoin_of_isSepClosed
      {n} (Padic p) E (PadicAlgCl p)
    rw [hs] at hh
    exact hh
  obtain ⟨e⟩ := he
  letI : Module.Finite (Padic p) B := Module.Finite.of_injective e.symm.toLinearMap e.symm.injective
  refine ⟨{ __ := e.restrictScalars ℚ
            continuous_toFun := e.toLinearMap.continuous_of_finiteDimensional
            continuous_invFun := e.symm.toLinearMap.continuous_of_finiteDimensional }⟩

end OMA.X_mo_184600

open OMA.X_mo_184600 OMA.S_mo_184600

theorem OMA.solution : type_of% @OMA.S_mo_184600.main := by
  intro p ℓ k _ hℓ _
  let n := ℓ ^ k
  let F := CyclotomicField n ℚ
  letI : Fact ℓ.Prime := ⟨hℓ⟩
  letI : NeZero n := ⟨pow_ne_zero _ hℓ.ne_zero⟩
  letI : NeZero (n : ℚ) := ⟨by exact_mod_cast (NeZero.ne n)⟩
  let hC : IsCyclotomicExtension {n} ℚ F := CyclotomicField.isCyclotomicExtension n ℚ
  refine ⟨IsCyclotomicExtension.isGalois {n} ℚ F, fun q hq hqℓ => disc_only_prime ℓ k (q := q) hq hqℓ, ?_⟩
  obtain ⟨w, hw⟩ := hasPlace (F := F) (basePrime p)
  refine ⟨w, ?_, @cyclotomicCompletion p n _ _ F _ _ hC w hw⟩
  simpa only [basePrime_ideal] using hw
