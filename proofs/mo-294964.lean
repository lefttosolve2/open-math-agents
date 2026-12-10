import OMAStatements.S_mo_294964

/-
Crux, in every universe u:
∀ (p : ℕ) [Fact p.Prime],
  IsEmpty ↥(pullback
    (PrimeSpectrum.basicOpen (p : ULift.{u} ℤ_[p]) :
      (padicBase p : Scheme.{u}).Opens).ι
    (residueInclusion p)).
-/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OMA.S_mo_294964

universe u

private noncomputable def genericOpen (p : ℕ) [Fact p.Prime] :
    (padicBase p : Scheme.{u}).Opens :=
  PrimeSpectrum.basicOpen (p : ULift.{u} ℤ_[p])

private theorem genericNonempty (p : ℕ) [Fact p.Prime] :
    Nonempty ↥((genericOpen.{u} p).toScheme) := by
  let x : PrimeSpectrum ℤ_[p] := ⟨⊥, Ideal.bot_prime⟩
  let y := PrimeSpectrum.comap (ULift.ringEquiv : ULift.{u} ℤ_[p] ≃+* ℤ_[p]).toRingHom x
  refine ⟨⟨y, (PrimeSpectrum.mem_basicOpen _ _).2 ?_⟩⟩
  rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, map_natCast]
  exact fun h => (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero) (Ideal.mem_bot.mp h)

private theorem genericQuasiCompact (p : ℕ) [Fact p.Prime] :
    QuasiCompact (genericOpen.{u} p).ι := by
  letI : QuasiSeparatedSpace ↥(padicBase p : Scheme.{u}) := by
    unfold padicBase
    infer_instance
  letI : CompactSpace ↥(padicBase p : Scheme.{u}) := by
    unfold padicBase
    infer_instance
  apply (quasiCompact_iff_compactSpace _).2
  exact isCompact_iff_compactSpace.mp (PrimeSpectrum.isCompact_basicOpen (p : ULift.{u} ℤ_[p]))

private theorem genericSpecialEmpty (p : ℕ) [Fact p.Prime] :
    IsEmpty ↥(specialFiber (genericOpen.{u} p).ι) := by
  unfold specialFiber
  apply Scheme.isEmpty_pullback
  rw [Scheme.Opens.range_ι, Set.disjoint_left]
  rintro _ hx ⟨y, rfl⟩
  let q : PrimeSpectrum (ULift.{u} (ZMod p)) := y
  let g : ULift.{u} ℤ_[p] →+* ULift.{u} (ZMod p) := (PadicInt.toZMod (p := p)).ulift
  change (p : ULift.{u} ℤ_[p]) ∉ (PrimeSpectrum.comap g q).asIdeal at hx
  apply hx
  rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, map_natCast]
  have hz : (p : ULift.{u} (ZMod p)) = 0 := ULift.ext _ _ (ZMod.natCast_self p)
  rw [hz]
  exact q.asIdeal.zero_mem

private theorem genericFlatCompletion (p : ℕ) [Fact p.Prime] :
    FlatCompletion (genericOpen.{u} p).ι := by
  intro n
  infer_instance

private theorem emptyAmple (X : Scheme.{u}) [IsEmpty X] : HasAmpleLineBundle X := by
  exact ⟨inferInstance, structureModule X, fun x => isEmptyElim x, fun x => isEmptyElim x⟩

private theorem botCoverIff {X : Scheme.{u}} (U : X.Etale) :
    ((⊥ : Sieve U) ∈ X.smallEtaleTopology U) ↔ IsEmpty ↥U.left := by
  have hs : Sieve.ofArrows (fun _ : PEmpty.{1} => U) (fun _ => 𝟙 U) = (⊥ : Sieve U) := by
    ext W g
    change (Sieve.generate (Presieve.ofArrows _ _)).arrows g ↔ False
    rw [Sieve.generate_apply]
    constructor
    · rintro ⟨V, f, h, hh, -⟩
      cases hh with
      | mk i => exact PEmpty.elim i
    · exact False.elim
  rw [← hs, Scheme.ofArrows_mem_smallEtaleTopology_iff, Set.iUnion_of_empty, eq_comm,
    Set.univ_eq_empty_iff]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_294964.main) := by
  intro h
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hSite := (@h 2 inferInstance _ (genericOpen 2).ι inferInstance (genericQuasiCompact 2)
    (genericFlatCompletion 2) (@emptyAmple _ (genericSpecialEmpty 2))).2
  let U : ((genericOpen 2).toScheme).Etale := MorphismProperty.Over.mk ⊤
    (𝟙 ((genericOpen 2).toScheme)) (by infer_instance)
  have hCover := hSite U (⊥ : Sieve U)
  rw [Sieve.functorPushforward_bot] at hCover
  let V := (completionOnEtale (genericOpen 2).ι).obj U
  have hCompleted : IsEmpty ↥V.left := ⟨fun x => (genericSpecialEmpty 2).false (V.hom x)⟩
  have hEmpty := (botCoverIff U).1 (hCover.2 ((botCoverIff V).2 hCompleted))
  obtain ⟨point⟩ := genericNonempty 2
  exact hEmpty.false point
