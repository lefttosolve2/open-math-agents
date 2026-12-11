import OMAStatements.S_mo_300589

-- Reduction mo-300589.R1 of Singular compactness for stationary reflection?
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_300589_R1

open Set OMA.S_mo_300589

universe u v

/-- Choose one stationary family whose inverse images lie in nonreflecting families at
arbitrarily large finite stages. The embeddings preserve membership in the first ω₁. -/
def H1 : Prop :=
  (∀ n : ℕ, 2 ≤ n →
    ¬ weakReflection (Cardinal.aleph ((n + 1 : ℕ) : Ordinal.{0}))
      (Cardinal.aleph (n : Ordinal.{0}))) →
  let ambient := Cardinal.aleph (Ordinal.omega0.{0} + 1)
  ∃ S : Set (Set ambient.ord.ToType), IsOmegaStationary univ S ∧
    ∀ k : ℕ, ∃ n : ℕ, k ≤ n ∧ 2 ≤ n ∧
      let μ := Cardinal.aleph ((n + 1 : ℕ) : Ordinal.{0})
      ∃ (e : μ.ord.ToType ↪ ambient.ord.ToType) (T : Set (Set μ.ord.ToType)),
        (∀ x, (Ordinal.ToType.mk.symm x).val < Ordinal.omega 1 →
          (Ordinal.ToType.mk.symm (e x)).val < Ordinal.omega 1) ∧
        IsOmegaStationary univ T ∧ (∀ a ∈ S, e ⁻¹' a ∈ T) ∧
        ∀ V : Set μ.ord.ToType,
          (∀ x, (Ordinal.ToType.mk.symm x).val < Ordinal.omega 1 → x ∈ V) →
          Cardinal.mk ↥V < Cardinal.aleph (n : Ordinal.{0}) →
          ¬ IsOmegaStationary V (T ∩ countablyInfiniteSubsets V)

/-- Stationary families project along inverse images when their projected members are
countably infinite. The ambient set for the projected family is the inverse image of `W`. -/
def H2 : Prop :=
  ∀ {X Y : Type} (e : X ↪ Y) (W : Set Y) (S : Set (Set Y)),
    IsOmegaStationary W S →
    (∀ a ∈ S, Cardinal.mk ↥(e ⁻¹' a) = Cardinal.aleph0) →
    IsOmegaStationary (e ⁻¹' W) ((fun a : Set Y => e ⁻¹' a) '' S)

theorem lt_some_finite_aleph {c : Cardinal.{u}} (h : c < Cardinal.aleph Ordinal.omega0) :
    ∃ n : ℕ, c < Cardinal.aleph (n : Ordinal.{u}) := by
  have hb : BddAbove (range (fun o : Iio Ordinal.omega0.{u} => Cardinal.aleph o.val)) :=
    ⟨Cardinal.aleph Ordinal.omega0, by
      rintro _ ⟨o, rfl⟩
      exact Cardinal.aleph_le_aleph.mpr o.property.le⟩
  rw [Cardinal.aleph_limit Ordinal.isSuccLimit_omega0] at h
  obtain ⟨o, ho⟩ := lt_ciSup_iff' hb |>.mp h
  obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp o.property
  exact ⟨n, hn ▸ ho⟩

theorem preimage_card_le {X Y : Type u} (e : X ↪ Y) (W : Set Y) :
    Cardinal.mk ↥(e ⁻¹' W) ≤ Cardinal.mk ↥W := by
  exact Cardinal.mk_le_of_injective
    (f := fun x : e ⁻¹' W => (⟨e x.val, x.property⟩ : W))
    (fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h)))

theorem stationary_mono {X : Type u} {W : Set X} {S T : Set (Set X)}
    (hS : IsOmegaStationary W S) (hST : S ⊆ T)
    (hT : T ⊆ countablyInfiniteSubsets W) : IsOmegaStationary W T := by
  refine ⟨hT, fun C hC => ?_⟩
  obtain ⟨a, haS, haC⟩ := hS.2 C hC
  exact ⟨a, hST haS, haC⟩

theorem small_universe : H1 → H2 → type_of% @OMA.S_mo_300589.main.{0} := by
  intro hWitness hProject hFailure hReflection
  obtain ⟨S, hS, hStages⟩ := hWitness hFailure
  obtain ⟨W, hLow, hSize, hTrace⟩ := hReflection S hS
  obtain ⟨k, hk⟩ := lt_some_finite_aleph hSize
  obtain ⟨n, hkn, _, e, T, hOrdinal, hT, hPreimage, hNoReflect⟩ := hStages k
  have hSmall : Cardinal.mk ↥(e ⁻¹' W) < Cardinal.aleph (n : Ordinal.{0}) :=
    (preimage_card_le e W).trans_lt (hk.trans_le (Cardinal.aleph_le_aleph.mpr (by exact_mod_cast hkn)))
  have hSegment (x) (hx : (Ordinal.ToType.mk.symm x).val < Ordinal.omega 1) :
      x ∈ e ⁻¹' W := hLow (e x) (hOrdinal x hx)
  have hProjected := hProject e W (S ∩ countablyInfiniteSubsets W) hTrace
    (fun a ha => (hT.1 (hPreimage a ha.1)).2)
  apply hNoReflect (e ⁻¹' W) hSegment hSmall
  refine stationary_mono hProjected ?_ inter_subset_right
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨hPreimage a ha.1, preimage_mono ha.2.1, (hT.1 (hPreimage a ha.1)).2⟩

theorem countablyInfinite_image_iff {X : Type u} {Y : Type v} (e : X ≃ Y) (a W : Set X) :
    e '' a ∈ countablyInfiniteSubsets (e '' W) ↔ a ∈ countablyInfiniteSubsets W := by
  have he := Cardinal.mk_congr_lift (Equiv.Set.imageOfInjOn e a e.injective.injOn)
  have hcard : Cardinal.mk ↥(e '' a) = Cardinal.aleph0 ↔ Cardinal.mk ↥a = Cardinal.aleph0 := by
    constructor <;> intro h
    · apply Cardinal.lift_injective.{v, u}
      simpa [h] using he
    · apply Cardinal.lift_injective.{u, v}
      simpa [h] using he.symm
  refine and_congr ⟨?_, image_mono⟩ hcard
  intro h x hx
  obtain ⟨y, hy, heq⟩ := h (mem_image_of_mem e hx)
  exact e.injective heq ▸ hy

theorem stationary_image {X : Type u} {Y : Type*} (e : X ≃ Y) {W : Set X} {S : Set (Set X)}
    (hS : IsOmegaStationary W S) : IsOmegaStationary (e '' W) ((fun a : Set X => e '' a) '' S) := by
  refine ⟨?_, fun C hC => ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact (countablyInfinite_image_iff e a W).2 (hS.1 ha)
  let D : Set (Set X) := {a | e '' a ∈ C}
  have hD : IsOmegaClub W D := by
    refine ⟨fun a ha => (countablyInfinite_image_iff e a W).1 (hC.1 ha), ?_, ?_⟩
    · intro a ha
      obtain ⟨b, hb, hab⟩ := hC.2.1 (e '' a) ((countablyInfinite_image_iff e a W).2 ha)
      refine ⟨e ⁻¹' b, ?_, fun x hx => hab (mem_image_of_mem e hx)⟩
      show e '' (e ⁻¹' b) ∈ C
      rwa [image_preimage_eq b e.surjective]
    · intro f hmono hf
      show e '' (⋃ n, f n) ∈ C
      rw [image_iUnion]
      exact hC.2.2 _ (fun i j hij => image_mono (hmono hij)) hf
  obtain ⟨a, haS, haD⟩ := hS.2 D hD
  exact ⟨e '' a, mem_image_of_mem _ haS, haD⟩

theorem image_trace {X : Type u} {Y : Type*} (e : X ≃ Y) (S : Set (Set X)) (W : Set X) :
    (fun a : Set X => e '' a) '' (S ∩ countablyInfiniteSubsets W) =
      ((fun a : Set X => e '' a) '' S) ∩ countablyInfiniteSubsets (e '' W) := by
  ext b
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨mem_image_of_mem _ ha.1, (countablyInfinite_image_iff e a W).2 ha.2⟩
  · rintro ⟨⟨a, ha, rfl⟩, hb⟩
    exact mem_image_of_mem _ ⟨ha, (countablyInfinite_image_iff e a W).1 hb⟩

theorem exists_lift_equiv (c : Cardinal.{0}) :
    ∃ e : c.ord.ToType ≃ (Cardinal.lift.{u} c).ord.ToType,
      ∀ x, (Ordinal.ToType.mk.symm (e x)).val = Ordinal.lift.{u} (Ordinal.ToType.mk.symm x).val := by
  let f : Set.Iio c.ord → Set.Iio (Cardinal.lift.{u} c).ord := fun a =>
    ⟨Ordinal.lift.{u} a.val, by rw [← Cardinal.lift_ord]; exact Ordinal.lift_lt.mpr a.property⟩
  have hf : Function.Bijective f := by
    refine ⟨fun a b h => Subtype.ext (Ordinal.lift_inj.mp (congrArg Subtype.val h)), ?_⟩
    intro b
    have hb : b.val < Ordinal.lift.{u} c.ord := by rw [Cardinal.lift_ord]; exact b.property
    obtain ⟨a, ha, hab⟩ := Ordinal.lt_lift_iff.mp hb
    exact ⟨⟨a, ha⟩, Subtype.ext hab⟩
  refine ⟨Ordinal.ToType.mk.symm.toEquiv.trans ((Equiv.ofBijective f hf).trans
    Ordinal.ToType.mk.toEquiv), ?_⟩
  intro x
  change (Ordinal.ToType.mk.symm (Ordinal.ToType.mk (f (Ordinal.ToType.mk.symm x)))).val = _
  rw [OrderIso.symm_apply_apply]

theorem weakReflection_lift (c b : Cardinal.{0}) :
    weakReflection (Cardinal.lift.{u} c) (Cardinal.lift.{u} b) ↔ weakReflection c b := by
  obtain ⟨e, he⟩ := exists_lift_equiv.{u} c
  have hLow (x : c.ord.ToType) :
      (Ordinal.ToType.mk.symm (e x)).val < Ordinal.omega 1 ↔
        (Ordinal.ToType.mk.symm x).val < Ordinal.omega 1 := by
    rw [he, Ordinal.lift_lt_omega_one]
  have heW (W : Set c.ord.ToType) : Cardinal.mk ↥(e '' W) = Cardinal.lift.{u} (Cardinal.mk ↥W) := by
    simpa using (Cardinal.mk_congr_lift (Equiv.Set.imageOfInjOn e W e.injective.injOn)).symm
  have hBack (A : Set (Cardinal.lift.{u} c).ord.ToType) : e '' (e.symm '' A) = A := by
    rw [image_image]
    simp
  have hBack' (A : Set c.ord.ToType) : e.symm '' (e '' A) = A := by
    rw [image_image]
    simp
  constructor
  · intro h S hS
    have hS' := stationary_image e hS
    rw [image_univ, e.surjective.range_eq] at hS'
    obtain ⟨W, hSeg, hSize, hTrace⟩ := h _ hS'
    have hs : Cardinal.mk ↥(e '' (e.symm '' W)) < Cardinal.lift.{u} b := by rwa [hBack]
    rw [heW] at hs
    refine ⟨e.symm '' W, fun x hx => ⟨e x, hSeg _ ((hLow x).2 hx), e.symm_apply_apply x⟩,
      Cardinal.lift_lt.mp hs, ?_⟩
    have h' := stationary_image e.symm hTrace
    simpa [image_trace, image_image, Function.comp_def] using h'
  · intro h S hS
    have hS' := stationary_image e.symm hS
    rw [image_univ, e.symm.surjective.range_eq] at hS'
    obtain ⟨W, hSeg, hSize, hTrace⟩ := h _ hS'
    refine ⟨e '' W, ?_, (heW W).trans_lt (Cardinal.lift_lt.2 hSize), ?_⟩
    · intro x hx
      refine ⟨e.symm x, hSeg _ ((hLow _).1 ?_), e.apply_symm_apply x⟩
      simpa only [e.apply_symm_apply] using hx
    · have h' := stationary_image e hTrace
      simpa [image_trace, image_image, Function.comp_def] using h'

theorem all_universes (hWitness : H1) (hProject : H2) : type_of% @OMA.S_mo_300589.main.{u} := by
  intro hFailure hReflection
  apply small_universe hWitness hProject
  · intro n hn hSmall
    apply hFailure n hn
    simpa using (weakReflection_lift.{u} _ _).2 hSmall
  · apply (weakReflection_lift.{u} _ _).1
    simpa only [Cardinal.lift_aleph, Ordinal.lift_omega0, Ordinal.lift_add, Ordinal.lift_one]
      using hReflection

theorem main : H1 → H2 → type_of% @OMA.S_mo_300589.main := by
  intro hWitness hProject
  exact all_universes hWitness hProject

end OMA.R_mo_300589_R1
