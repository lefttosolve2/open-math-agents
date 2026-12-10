import OMAStatements.S_mo_250465

open AlgebraicGeometry CategoryTheory Filter Set Topology OMA.S_mo_250465

noncomputable section

private abbrev Y := Spec (CommRingCat.of (Polynomial ℤ))

private def sectionMap : Z ⟶ Y := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0))

private def affineProjection : Y ⟶ Z := Spec.map (CommRingCat.ofHom Polynomial.C)

private lemma section_comp : sectionMap ≫ affineProjection = 𝟙 Z := by
  rw [sectionMap, affineProjection, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext a
  exact Polynomial.eval_C

private lemma projection_finiteType : LocallyOfFiniteType affineProjection := by
  apply HasRingHomProperty.Spec_iff.mpr
  change (Polynomial.C : ℤ →+* Polynomial ℤ).FiniteType
  rw [← Polynomial.algebraMap_eq, RingHom.finiteType_algebraMap]
  infer_instance

private lemma generic_polynomial : IsGenericPoint (⊥ : PrimeSpectrum (Polynomial ℤ)) (univ : Set Y) := by
  change closure {⊥} = (univ : Set (PrimeSpectrum (Polynomial ℤ)))
  rw [PrimeSpectrum.closure_singleton, PrimeSpectrum.asIdeal_bot, PrimeSpectrum.zeroLocus_bot]

private lemma fiber_empty (x : sectionMap.fiber (⊥ : PrimeSpectrum (Polynomial ℤ))) : False := by
  let z := sectionMap.fiberHomeo _ x
  have hz : sectionMap z.1 = (⊥ : PrimeSpectrum (Polynomial ℤ)) := z.2
  have hx : Polynomial.X ∈ (sectionMap z.1 : PrimeSpectrum (Polynomial ℤ)).asIdeal := by
    change Polynomial.eval 0 Polynomial.X ∈ (z.1 : PrimeSpectrum ℤ).asIdeal
    simpa only [Polynomial.eval_X] using (z.1 : PrimeSpectrum ℤ).asIdeal.zero_mem
  rw [hz, PrimeSpectrum.asIdeal_bot, Ideal.mem_bot] at hx
  exact Polynomial.X_ne_zero hx

private lemma dim_positive {A : Type} [CommRing A] [IsDomain A] (p : PrimeSpectrum A)
    (hp : p.asIdeal ≠ ⊥) (hc : IsClosed {p}) : 0 < topologicalKrullDim (Spec (CommRingCat.of A)) := by
  let point : TopologicalSpace.IrreducibleCloseds (PrimeSpectrum A) :=
    ⟨{p}, isIrreducible_singleton, hc⟩
  let whole : TopologicalSpace.IrreducibleCloseds (PrimeSpectrum A) :=
    ⟨univ, IrreducibleSpace.isIrreducible_univ _, isClosed_univ⟩
  change 0 < Order.krullDim (TopologicalSpace.IrreducibleCloseds (PrimeSpectrum A))
  apply lt_of_not_ge
  intro h
  have hle : point ≤ whole := Set.subset_univ _
  have hlo := (Order.krullDim_nonpos_iff_forall_isMax.mp h point) hle
  have hmem : (⊥ : PrimeSpectrum A) ∈ ({p} : Set (PrimeSpectrum A)) := hlo (Set.mem_univ _)
  exact hp (congrArg PrimeSpectrum.asIdeal (Set.mem_singleton_iff.mp hmem).symm)

private def primeTwo : PrimeSpectrum ℤ :=
  ⟨Ideal.span {(2 : ℤ)}, Ideal.span_singleton_prime (by norm_num) |>.mpr (by norm_num)⟩

private lemma primeTwo_closed : IsClosed ({primeTwo} : Set (PrimeSpectrum ℤ)) := by
  apply (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr
  exact primeTwo.isPrime.isMaximal (by simp [primeTwo])

private lemma dim_z : 0 < topologicalKrullDim Z :=
  dim_positive primeTwo (by simp [primeTwo]) primeTwo_closed

private lemma dim_y : 0 < topologicalKrullDim Y := by
  let p := (sectionMap primeTwo : PrimeSpectrum (Polynomial ℤ))
  apply dim_positive p _ _
  · intro hp
    have hx : Polynomial.X ∈ p.asIdeal := by
      change Polynomial.eval 0 Polynomial.X ∈ primeTwo.asIdeal
      simp
    exact Polynomial.X_ne_zero (by simpa only [hp, Ideal.mem_bot] using hx)
  · apply PrimeSpectrum.comap_singleton_isClosed_of_surjective
    · intro a
      exact ⟨Polynomial.C a, Polynomial.eval_C⟩
    · exact primeTwo_closed

private lemma norm_eq_generator (p : Z) (hp : IsClosed ({p} : Set Z)) :
    norm p = (Submodule.IsPrincipal.generator (p : PrimeSpectrum ℤ).asIdeal).natAbs := by
  let I := (p : PrimeSpectrum ℤ).asIdeal
  let hmax : I.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp hp
  let k := Submodule.IsPrincipal.generator I
  have hI : I = Ideal.span {(k.natAbs : ℤ)} :=
    (Ideal.span_singleton_generator I).symm.trans
      (Ideal.span_singleton_eq_span_singleton.mpr (Int.associated_natAbs k))
  calc
    norm p = Nat.card I.ResidueField :=
      Nat.card_congr ((Scheme.Spec.residueFieldIso (CommRingCat.of ℤ) p).commRingCatIsoToRingEquiv.toEquiv)
    _ = Nat.card (ℤ ⧸ I) :=
      Nat.card_congr (Equiv.ofBijective _ I.bijective_algebraMap_quotient_residueField).symm
    _ = k.natAbs := by rw [hI, Nat.card_congr (Int.quotientSpanNatEquivZMod _).toEquiv, Nat.card_zmod]

private lemma finite_bounded (n : ℕ) : (boundedClosed (univ : Set Z) n).Finite := by
  apply Set.Finite.of_injOn (f := norm) (t := Iic n) (fun _ hx ↦ hx.2.2) _ (finite_Iic n)
  intro x hx y hy hxy
  apply PrimeSpectrum.ext
  have hgen (p : Z) (hp : IsClosed ({p} : Set Z)) :
      (p : PrimeSpectrum ℤ).asIdeal = Ideal.span {(norm p : ℤ)} := by
    rw [norm_eq_generator p hp]
    exact (Ideal.span_singleton_generator _).symm.trans
      (Ideal.span_singleton_eq_span_singleton.mpr (Int.associated_natAbs _))
  rw [hgen x hx.2.1, hgen y hy.2.1, hxy]

private lemma full_count : ∀ᶠ n in atTop, (boundedClosed (univ : Set Z) n).ncard ≠ 0 := by
  filter_upwards [eventually_ge_atTop (norm (X := Z) primeTwo)] with n hn
  exact ((Set.ncard_pos (finite_bounded n)).2 ⟨primeTwo, mem_univ _, primeTwo_closed, hn⟩).ne'

private lemma density_one_full : ¬ HasDensity (𝟙 Z) univ univ 0 := by
  intro h
  have hd : Dense ((𝟙 Z : Z ⟶ Z) '' (univ : Set Z)) := by simp
  rw [HasDensity, if_pos hd, univ_inter] at h
  have he : (fun n : ℕ ↦ ((boundedClosed (univ : Set Z) n).ncard : ℝ) /
      (boundedClosed (univ : Set Z) n).ncard) =ᶠ[atTop] fun _ ↦ (1 : ℝ) := by
    filter_upwards [full_count] with n hn
    exact div_self (by exact_mod_cast hn)
  have h' : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := h.congr' he
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h')

private lemma density_zero_empty : ¬ HasDensity (𝟙 Z) univ ∅ 1 := by
  intro h
  have hd : Dense ((𝟙 Z : Z ⟶ Z) '' (univ : Set Z)) := by simp
  have he : boundedClosed (∅ : Set Z) = fun _ ↦ ∅ := by
    funext n
    ext x
    simp [boundedClosed]
  rw [HasDensity, if_pos hd, inter_empty, he] at h
  simp only [ncard_empty, Nat.cast_zero, zero_div] at h
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h)

theorem OMA.solution : type_of% @OMA.S_mo_250465.main := by
  let htype : LocallyOfFiniteType affineProjection := projection_finiteType
  let hcompact : QuasiCompact affineProjection := by
    unfold affineProjection
    infer_instance
  have htest (r : ℝ) (S : Set Z) (hs : S ⊆ {x | IsClosed ({x} : Set Z)})
      (h : Transfers r) : HasDensity (𝟙 Z) univ S r :=
    h Z Y (𝟙 Z) affineProjection sectionMap section_comp inferInstance inferInstance
      htype hcompact inferInstance inferInstance dim_z dim_y _ generic_polynomial S hs
      (fun x _ ↦ (fiber_empty x).elim)
  constructor
  · intro h
    let S : Set Z := {x | IsClosed ({x} : Set Z)}
    have hS : ∀ n, boundedClosed ((univ : Set Z) ∩ S) n = boundedClosed univ n := by
      intro n
      ext x
      simp [boundedClosed, S]
    apply density_one_full
    have hd : Dense ((𝟙 Z : Z ⟶ Z) '' (univ : Set Z)) := by simp
    have hh := htest 0 S Subset.rfl h
    rw [HasDensity, if_pos hd] at hh ⊢
    simp only [hS] at hh
    simpa only [univ_inter] using hh
  · intro h
    exact density_zero_empty (htest 1 ∅ (empty_subset _) h)

end
