import OMAStatements.S_mo_380413

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology IsLocalRing

namespace OMA.MO380413

lemma key (Y : Scheme) (s : Y ⟶ Spec (CommRingCat.of ℚ)) [LocallyOfFiniteType s]
    [Nonempty Y] (φ : ℝ →+* Γ(Y, ⊤)) : False := by
  have := LocallyOfFiniteType.jacobsonSpace s
  obtain ⟨y, -, hy⟩ := nonempty_inter_closedPoints (X := Y) (Z := Set.univ) Set.univ_nonempty
    isClosed_univ.isLocallyClosed
  have : LocallyOfFiniteType (Y.fromSpecResidueField y) :=
    isClosed_singleton_iff_locallyOfFiniteType.mp hy
  have hfin : IsFinite (Y.fromSpecResidueField y ≫ s) :=
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (Y.fromSpecResidueField y ≫ s)
  rw [← hψ, IsFinite.SpecMap_iff] at hfin
  let := ψ.hom.toAlgebra
  have : Module.Finite ℚ (Y.residueField y) := hfin
  have : Countable (Y.residueField y) := Finsupp.Countable.of_moduleFinite (R := ℚ)
  let χ : ℝ →+* Y.residueField y :=
    (Y.residue y).hom.comp ((Y.presheaf.germ ⊤ y trivial).hom.comp φ)
  have : Countable ℝ := χ.injective.countable
  exact Cardinal.not_countable_real (Set.countable_univ)


noncomputable def FF : ℕ → Σ K : Type, Field K
  | 0 => ⟨ℝ, inferInstance⟩
  | n + 1 =>
    letI := (FF n).2
    ⟨(Spec (CommRingCat.of (PowerSeries (FF n).1))).residueField (genericPoint _), inferInstance⟩

noncomputable instance FFfield (n : ℕ) : Field (FF n).1 := (FF n).2

abbrev RR (n : ℕ) : Type := PowerSeries (FF n).1

noncomputable def toRes (A : CommRingCat) (x : Spec A) : A →+* (Spec A).residueField x :=
  ((Scheme.ΓSpecIso A).inv ≫ (Spec A).presheaf.germ ⊤ x trivial ≫ (Spec A).residue x).hom

noncomputable def emb : ∀ n, ℝ →+* (FF n).1
  | 0 => RingHom.id ℝ
  | n + 1 => (toRes (CommRingCat.of (RR n)) (genericPoint _)).comp
      ((PowerSeries.C (R := (FF n).1)).comp (emb n))

instance (n : ℕ) : CharZero (RR n) :=
  charZero_of_injective_ringHom (f := (PowerSeries.C (R := (FF n).1)).comp (emb n))
    (RingHom.injective _)

lemma surj_res (F : Type) [Field F] :
    Function.Surjective ((algebraMap (PowerSeries F)
      (maximalIdeal (PowerSeries F)).ResidueField).comp (PowerSeries.C (R := F))) := by
  intro z
  obtain ⟨r, rfl⟩ := Ideal.algebraMap_residueField_surjective (maximalIdeal (PowerSeries F)) z
  refine ⟨PowerSeries.constantCoeff r, ?_⟩
  rw [RingHom.comp_apply, ← sub_eq_zero, ← map_sub, Ideal.algebraMap_residueField_eq_zero,
    ← PowerSeries.ker_coeff_eq_max_ideal, RingHom.mem_ker, map_sub,
    PowerSeries.constantCoeff_C, sub_self]

noncomputable def resEquiv (F : Type) [Field F] :
    F ≃+* (maximalIdeal (PowerSeries F)).ResidueField :=
  RingEquiv.ofBijective _ ⟨RingHom.injective _, surj_res F⟩


instance isIso_snd_id {X Y : Scheme} (g : Y ⟶ X) : IsIso (pullback.snd (𝟙 X) g) :=
  pullback_snd_iso_of_left_iso _ _

noncomputable abbrev XX (n : ℕ) : Scheme := Spec (CommRingCat.of (RR n))

noncomputable def fiberIso (n : ℕ) :
    S_mo_380413.genericFiber (RR n) (𝟙 (XX n)) ≅
      S_mo_380413.specialFiber (RR (n + 1)) (𝟙 (XX (n + 1))) :=
  (@asIso _ _ _ _ (pullback.snd (𝟙 (XX n)) ((XX n).fromSpecResidueField _)) (isIso_snd_id _)) ≪≫
    Scheme.Spec.mapIso (Scheme.Spec.residueFieldIso (CommRingCat.of (RR (n + 1)))
      (closedPoint (CommRingCat.of (RR (n + 1)))) ≪≫
      (resEquiv (FF (n + 1)).1).symm.toCommRingCatIso).op ≪≫
    (@asIso _ _ _ _ (pullback.snd (𝟙 (XX (n + 1))) ((XX (n + 1)).fromSpecResidueField _)) (isIso_snd_id _)).symm

end OMA.MO380413

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_380413.main) := by
  intro h
  obtain ⟨N, hN⟩ := @h OMA.MO380413.RR OMA.MO380413.XX (fun _ => inferInstance)
    (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => inferInstance)
    (fun n => 𝟙 _) (fun _ => ⟨inferInstance, inferInstance⟩)
    (fun n => ⟨OMA.MO380413.fiberIso n⟩)
  obtain ⟨Y, π, ⟨-, ⟨P⟩, s, hs⟩, -⟩ := hN N le_rfl
  obtain ⟨t, ht⟩ := P.dense_target.nonempty
  have : Nonempty Y := ⟨P.source.ι (P.iso.inv ⟨t, ht⟩)⟩
  have : AlgebraicGeometry.LocallyOfFiniteType s := inferInstance
  exact OMA.MO380413.key Y s (π.appTop.hom.comp ((AlgebraicGeometry.Scheme.ΓSpecIso _).inv.hom.comp
    ((PowerSeries.C).comp (OMA.MO380413.emb N))))
