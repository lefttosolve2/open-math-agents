import OMAStatements.S_mo_257710
import Mathlib

open MeasureTheory OMA.S_mo_257710

lemma OMA.aux_fiberMap_injective {X Y : Type*} (f : X → Y) : Function.Injective (fiberMap f) := by
  rintro ⟨x⟩ ⟨x'⟩ h
  exact Quotient.sound h

lemma OMA.aux_fiberMap_surjective {X Y : Type*} (f : X → Y) (hf : Function.Surjective f) :
    Function.Surjective (fiberMap f) := by
  intro y
  obtain ⟨x, rfl⟩ := hf y
  exact ⟨Quotient.mk _ x, rfl⟩

lemma OMA.aux_part1 {X Y : Type*} (m : MeasurableSpace Y) (f : X → Y) (hf : Function.Surjective f) :
    ∃ e : @MeasurableEquiv (Quotient (fiberRelation f)) Y
        ((m.comap f).map (Quotient.mk (fiberRelation f))) m,
      (⇑e : Quotient (fiberRelation f) → Y) = fiberMap f := by
  letI : MeasurableSpace Y := m
  letI : MeasurableSpace X := m.comap f
  letI : MeasurableSpace (Quotient (fiberRelation f)) :=
    (m.comap f).map (Quotient.mk (fiberRelation f))
  refine ⟨{ toEquiv := Equiv.ofBijective (fiberMap f)
              ⟨OMA.aux_fiberMap_injective f, OMA.aux_fiberMap_surjective f hf⟩
            measurable_toFun := ?_
            measurable_invFun := ?_ }, rfl⟩
  · intro s hs
    show MeasurableSet[m.comap f] (Quotient.mk (fiberRelation f) ⁻¹' (fiberMap f ⁻¹' s))
    exact ⟨s, hs, rfl⟩
  · intro t ht
    obtain ⟨s, hs, hst⟩ :=
      (ht : MeasurableSet[m.comap f] (Quotient.mk (fiberRelation f) ⁻¹' t))
    have key : (Equiv.ofBijective (fiberMap f)
        ⟨OMA.aux_fiberMap_injective f, OMA.aux_fiberMap_surjective f hf⟩).symm ⁻¹' t = s := by
      ext y
      obtain ⟨x, rfl⟩ := hf y
      have h1 : (Equiv.ofBijective (fiberMap f)
          ⟨OMA.aux_fiberMap_injective f, OMA.aux_fiberMap_surjective f hf⟩).symm (f x)
          = Quotient.mk (fiberRelation f) x := by
        rw [Equiv.symm_apply_eq]; rfl
      have h2 : x ∈ f ⁻¹' s ↔ x ∈ Quotient.mk (fiberRelation f) ⁻¹' t := by rw [hst]
      simp only [Set.mem_preimage, h1]
      exact h2.symm
    show MeasurableSet[m] ((Equiv.ofBijective (fiberMap f)
        ⟨OMA.aux_fiberMap_injective f, OMA.aux_fiberMap_surjective f hf⟩).symm ⁻¹' t)
    rw [key]
    exact hs

lemma OMA.aux_meas {X Y : Type*} (m : MeasurableSpace Y) (f : X → Y) :
    @Measurable X Y (m.comap f) m f := comap_measurable f

lemma OMA.aux_part2 {X Y : Type*} (m : MeasurableSpace Y) (f : X → Y)
    (μ : @Measure X (m.comap f)) (ν : @Measure Y m) :
    @Measure.map X Y (m.comap f) m f μ = ν ↔
      ∀ s : Set Y, MeasurableSet[m] s → μ (f ⁻¹' s) = ν s := by
  letI : MeasurableSpace Y := m
  letI : MeasurableSpace X := m.comap f
  have hfm : Measurable f := OMA.aux_meas m f
  constructor
  · rintro rfl s hs
    rw [Measure.map_apply hfm hs]
  · intro h
    exact Measure.ext fun s hs => by rw [Measure.map_apply hfm hs]; exact h s hs

lemma OMA.aux_part3 {X Y : Type*} (m : MeasurableSpace Y) (f : X → Y) (hf : Function.Surjective f)
    (ν : @Measure Y m) :
    ∃! μ : @Measure X (m.comap f), @Measure.map X Y (m.comap f) m f μ = ν := by
  letI : MeasurableSpace Y := m
  letI : MeasurableSpace X := m.comap f
  have hfm : Measurable f := OMA.aux_meas m f
  have hg : Measurable (Function.surjInv hf) := by
    rintro A ⟨s, hs, rfl⟩
    have : Function.surjInv hf ⁻¹' (f ⁻¹' s) = s := by
      ext y
      simp only [Set.mem_preimage, Function.surjInv_eq hf y]
    rw [this]
    exact hs
  have hex : Measure.map f (Measure.map (Function.surjInv hf) ν) = ν := by
    rw [Measure.map_map hfm hg]
    have : f ∘ Function.surjInv hf = id := funext fun y => Function.surjInv_eq hf y
    rw [this, Measure.map_id]
  refine ⟨Measure.map (Function.surjInv hf) ν, hex, fun μ' hμ' => Measure.ext fun A hA => ?_⟩
  obtain ⟨s, hs, rfl⟩ := hA
  rw [← Measure.map_apply hfm hs, ← Measure.map_apply hfm hs, hμ', hex]

theorem OMA.solution : type_of% @OMA.S_mo_257710.main := by
  intro X Y m f hf
  exact ⟨OMA.aux_part1 m f hf, fun μ ν => OMA.aux_part2 m f μ ν, fun ν => OMA.aux_part3 m f hf ν⟩
