import OMAStatements.S_mo_267294

/-!
Use the closed line in the affine plane over the rationals. Over its closed
points choose every prime of the local ring. Elsewhere choose just the
maximal prime. The inverse image of the line is irreducible and closed,
and its prospective generic point is excluded by the basic open determined
by the transverse coordinate.
-/

open AlgebraicGeometry Set TopologicalSpace
open scoped Polynomial

namespace OMA.S_mo_267294

noncomputable section

private theorem isOpen_basic (X : Scheme) (M : PrimeSystem X) (U : X.Opens)
    (s : Γ(X, U)) : IsOpen (basic X M U s) :=
  isOpen_generateFrom_of_mem ⟨U, s, rfl⟩

private theorem continuous_projection (X : Scheme) (M : PrimeSystem X) :
    Continuous (LocalizedPoint.base (X := X) (M := M)) := by
  rw [continuous_def]
  intro V hV
  convert isOpen_basic X M ⟨V, hV⟩ 1 using 1
  ext y
  change y.base ∈ V ↔ ∃ h : y.base ∈ V,
    X.presheaf.germ ⟨V, hV⟩ y.base h 1 ∉ y.prime.asIdeal
  constructor
  · intro h
    refine ⟨h, ?_⟩
    simpa only [map_one] using y.prime.isPrime.one_notMem
  · exact fun ⟨h, _⟩ => h

private abbrev A : CommRingCat := .of (ℚ[X])
private abbrev B : CommRingCat := .of ((ℚ[X])[X])
private abbrev line : Scheme := Spec A
private abbrev plane : Scheme := Spec B

private def curve : line → plane :=
  PrimeSpectrum.comap (Polynomial.constantCoeff : ((ℚ[X])[X]) →+* (ℚ[X]))

private theorem curve_embedding : Topology.IsClosedEmbedding curve := by
  apply PrimeSpectrum.isClosedEmbedding_comap_of_surjective
  intro a
  exact ⟨Polynomial.C a, Polynomial.coeff_C_zero⟩

private def C : Set plane := range curve
private def D : Set plane := curve '' closedPoints line
private def eta : plane := curve (genericPoint line)

private theorem D_closure : closure D = C := by
  rw [D, curve_embedding.closure_image_eq, closure_closedPoints, image_univ, C]

private theorem eta_generic : IsGenericPoint eta C := by
  simpa [C, curve_embedding.isClosed_range.closure_eq, eta] using
    (genericPoint_spec line).image curve_embedding.continuous

private theorem D_irreducible : IsIrreducible D :=
  isIrreducible_iff_closure.mp (D_closure ▸ eta_generic.isIrreducible)

private theorem eta_notin_D : eta ∉ D := by
  rintro ⟨x, hx, he⟩
  have he' : x = genericPoint line := curve_embedding.injective he
  subst x
  rw [mem_closedPoints_iff, genericPoint_eq_bot_of_affine] at hx
  have hc : IsClosed ({⊥} : Set (PrimeSpectrum (ℚ[X]))) := hx
  have hf : IsField (ℚ[X]) := Ring.isField_iff_maximal_bot.mpr
    ((PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp hc)
  exact Polynomial.not_isUnit_X (isUnit_iff_exists_inv.mpr
    (hf.mul_inv_cancel (a := (Polynomial.X : ℚ[X])) Polynomial.X_ne_zero))

private def selection : PrimeSystem plane := by
  classical
  exact fun x => if x ∈ D then univ else {IsLocalRing.closedPoint (plane.presheaf.stalk x)}

private theorem selection_closed (x : plane) : IsClosed (selection x) := by
  unfold selection
  split_ifs
  · exact isClosed_univ
  · exact IsLocalRing.isClosed_singleton_closedPoint _

private def maxLift (x : plane) : LocalizedPoint plane selection :=
  ⟨x, IsLocalRing.closedPoint _, by
    unfold selection
    split_ifs <;> simp⟩

private def bottomLift (x : D) : LocalizedPoint plane selection :=
  ⟨x, ⊥, by simp [selection, x.property]⟩

private theorem germ_ne_zero {U : plane.Opens} {s : Γ(plane, U)} {x : plane}
    (hx : x ∈ U) (hs : s ≠ 0) :
    plane.presheaf.germ U x hx s ≠ 0 := by
  simpa only [map_zero] using (germ_injective_of_isIntegral plane x hx).ne hs

private theorem continuous_bottomLift : Continuous bottomLift := by
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨U, s, rfl⟩
  by_cases hs : s = 0
  · subst s
    have h : bottomLift ⁻¹' basic plane selection U 0 = ∅ := by
      ext x
      simp [basic]
    rw [h]
    exact isOpen_empty
  · have h : bottomLift ⁻¹' basic plane selection U s = Subtype.val ⁻¹' (U : Set plane) := by
      ext x
      change (∃ hx : (x : plane) ∈ U, plane.presheaf.germ U x hx s ∉ (⊥ :
        PrimeSpectrum (plane.presheaf.stalk (x : plane))).asIdeal) ↔ (x : plane) ∈ U
      simp only [PrimeSpectrum.asIdeal_bot, Ideal.mem_bot]
      exact ⟨fun ⟨hx, _⟩ => hx, fun hx => ⟨hx, germ_ne_zero hx hs⟩⟩
    rw [h]
    exact U.isOpen.preimage continuous_subtype_val

private theorem neighborhood_spreads {V : Set (LocalizedPoint plane selection)}
    (hV : IsOpen V) (y : LocalizedPoint plane selection) (hy : y ∈ V) :
    ∃ U : plane.Opens, y.base ∈ U ∧ ∀ x : D, (x : plane) ∈ U → bottomLift x ∈ V := by
  change GenerateOpen _ V at hV
  induction hV with
  | basic V h =>
    obtain ⟨U, s, rfl⟩ := h
    obtain ⟨hyU, hg⟩ := hy
    have hs : s ≠ 0 := by
      intro hz
      subst s
      exact hg (by simp)
    refine ⟨U, hyU, fun x hx => ⟨hx, ?_⟩⟩
    intro hz
    exact germ_ne_zero hx hs (Ideal.mem_bot.mp hz)
  | univ =>
    exact ⟨⊤, trivial, fun _ _ => trivial⟩
  | inter V W _ _ ihV ihW =>
    obtain ⟨U, hyU, hU⟩ := ihV hy.1
    obtain ⟨U', hyU', hU'⟩ := ihW hy.2
    exact ⟨U ⊓ U', ⟨hyU, hyU'⟩, fun x hx => ⟨hU x hx.1, hU' x hx.2⟩⟩
  | sUnion S _ ih =>
    obtain ⟨W, hWS, hyW⟩ := hy
    obtain ⟨U, hyU, hU⟩ := ih W hWS hyW
    exact ⟨U, hyU, fun x hx => ⟨W, hWS, hU x hx⟩⟩

private def overCurve : Set (LocalizedPoint plane selection) :=
  LocalizedPoint.base ⁻¹' C

private theorem overCurve_closed : IsClosed overCurve :=
  curve_embedding.isClosed_range.preimage (continuous_projection _ _)

private theorem overCurve_eq : closure (range bottomLift) = overCurve := by
  apply le_antisymm
  · apply closure_minimal _ overCurve_closed
    rintro _ ⟨x, rfl⟩
    exact image_subset_range _ _ x.property
  · intro y hy
    apply mem_closure_iff.mpr
    intro V hV hyV
    obtain ⟨U, hyU, hU⟩ := neighborhood_spreads hV y hyV
    have hy' : y.base ∈ closure D := D_closure ▸ hy
    obtain ⟨x, hxU, hxD⟩ := mem_closure_iff.mp hy' U U.isOpen hyU
    exact ⟨bottomLift ⟨x, hxD⟩, hU ⟨x, hxD⟩ hxU, mem_range_self _⟩

private theorem overCurve_irreducible : IsIrreducible overCurve := by
  rw [← overCurve_eq]
  have : IrreducibleSpace D := isIrreducible_iff_irreducibleSpace.mp D_irreducible
  rw [← image_univ]
  exact ((IrreducibleSpace.isIrreducible_univ D).image bottomLift
    continuous_bottomLift.continuousOn).closure

private def coordinate : Γ(plane, ⊤) := (Scheme.ΓSpecIso B).inv Polynomial.X

private theorem coordinate_nonzero : coordinate ≠ 0 := by
  intro h
  apply Polynomial.X_ne_zero (R := ℚ[X])
  simpa [coordinate] using congrArg (Scheme.ΓSpecIso B).hom h

private theorem overCurve_no_generic (y : LocalizedPoint plane selection) :
    ¬ IsGenericPoint y overCurve := by
  intro hy
  have hImage : LocalizedPoint.base '' overCurve = C := by
    refine Subset.antisymm (image_preimage_subset _ _) ?_
    intro x hx
    exact ⟨maxLift x, hx, rfl⟩
  have hbase : IsGenericPoint y.base C := by
    simpa [hImage, curve_embedding.isClosed_range.closure_eq, C] using
      hy.image (continuous_projection plane selection)
  have he : y.base = eta := hbase.eq eta_generic
  have hprime : y.prime = IsLocalRing.closedPoint _ := by
    have hn : y.base ∉ D := he ▸ eta_notin_D
    simpa [selection, hn] using y.selected
  let W := basic plane selection ⊤ coordinate
  have hw : IsOpen W := isOpen_basic _ _ _ _
  obtain ⟨x, hx⟩ := D_irreducible.nonempty
  have hx' : bottomLift ⟨x, hx⟩ ∈ overCurve ∩ W := by
    refine ⟨image_subset_range _ _ hx, ⟨trivial, ?_⟩⟩
    intro hz
    exact germ_ne_zero (x := x) (show x ∈ (⊤ : plane.Opens) from trivial)
      coordinate_nonzero (Ideal.mem_bot.mp hz)
  have hyW : y ∈ W := (hy.mem_open_set_iff hw).2 ⟨_, hx'⟩
  obtain ⟨ht, hyg⟩ := hyW
  rw [hprime] at hyg
  have hu : IsUnit (plane.presheaf.germ ⊤ y.base ht coordinate) := by
    simpa [IsLocalRing.closedPoint, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using hyg
  have hb : y.base ∈ plane.basicOpen coordinate := (Scheme.mem_basicOpen plane _ _ ht).2 hu
  rw [he, coordinate, basicOpen_eq_of_affine] at hb
  have hn : Polynomial.X ∉ (eta : PrimeSpectrum ((ℚ[X])[X])).asIdeal :=
    (PrimeSpectrum.mem_basicOpen _ _).mp hb
  apply hn
  change Polynomial.constantCoeff Polynomial.X ∈ (genericPoint line).asIdeal
  simp

theorem counterexample : type_of% @main := by
  refine ⟨plane, selection, fun x => ⟨selection_closed x, ⟨_, (maxLift x).selected⟩⟩,
    fun Y => ⟨?_⟩⟩
  intro e
  have hClosed := e.isClosedMap overCurve overCurve_closed
  have hIrred := overCurve_irreducible.image e e.continuous.continuousOn
  have hGen := hIrred.isGenericPoint_genericPoint hClosed
  have hBack := hGen.image e.symm.continuous
  apply overCurve_no_generic (e.symm hIrred.genericPoint)
  simpa only [← image_comp, Homeomorph.symm_comp_self, image_id, overCurve_closed.closure_eq] using hBack

end

end OMA.S_mo_267294

theorem OMA.solution : type_of% @OMA.S_mo_267294.main :=
  OMA.S_mo_267294.counterexample
