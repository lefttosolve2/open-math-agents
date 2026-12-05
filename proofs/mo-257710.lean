import OMAStatements.S_mo_257710
import Mathlib

/-!
The measurable sets of X for the pulled-back σ-algebra are exactly the sets f ⁻¹' s with s
measurable. Hence the fiber map is a bijection whose measurable sets correspond in both
directions, push-forward is tested on the sets f ⁻¹' s, a measurable section of f (any right
inverse) transports ν back, and a measure on X is determined by its values on the sets f ⁻¹' s.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_257710.main := by
  intro X Y m f hf q
  let _ : MeasurableSpace X := m.comap f
  let _ : MeasurableSpace (Quotient (OMA.S_mo_257710.fiberRelation f)) := (m.comap f).map q
  have hfm : Measurable f := comap_measurable f
  refine ⟨?_, ?_, ?_⟩
  · let e0 : Quotient (OMA.S_mo_257710.fiberRelation f) ≃ Y :=
      Equiv.ofBijective (OMA.S_mo_257710.fiberMap f) ⟨fun a b h => by
        induction a using Quotient.ind
        induction b using Quotient.ind
        exact Quotient.sound h, fun y => by
        obtain ⟨x, rfl⟩ := hf y
        exact ⟨Quotient.mk _ x, rfl⟩⟩
    have hto : Measurable e0 := by
      intro s hs
      show MeasurableSet[m.comap f] (q ⁻¹' (e0 ⁻¹' s))
      exact MeasurableSpace.measurableSet_comap.2 ⟨s, hs, rfl⟩
    have hinv : Measurable e0.symm := by
      intro t ht
      obtain ⟨s, hs, hst⟩ :=
        MeasurableSpace.measurableSet_comap.1 (show MeasurableSet[m.comap f] (q ⁻¹' t) from ht)
      have hts : e0.symm ⁻¹' t = s := by
        ext y
        obtain ⟨x, rfl⟩ := hf y
        have hx : e0.symm (f x) = q x := e0.symm_apply_eq.2 rfl
        rw [Set.mem_preimage, hx, ← Set.mem_preimage (f := q), ← hst, Set.mem_preimage]
      rw [hts]
      exact hs
    exact ⟨{ toEquiv := e0, measurable_toFun := hto, measurable_invFun := hinv }, rfl⟩
  · intro μ ν
    constructor
    · rintro rfl s hs
      exact (Measure.map_apply hfm hs).symm
    · intro h
      ext s hs
      rw [Measure.map_apply hfm hs]
      exact h s hs
  · intro ν
    have hg : Measurable (Function.surjInv hf) := by
      intro t ht
      obtain ⟨s, hs, rfl⟩ := MeasurableSpace.measurableSet_comap.1 ht
      have hts : Function.surjInv hf ⁻¹' (f ⁻¹' s) = s := by
        ext y
        rw [Set.mem_preimage, Set.mem_preimage, Function.surjInv_eq hf y]
      rw [hts]
      exact hs
    have hfg : Measure.map f (ν.map (Function.surjInv hf)) = ν := by
      have hcomp : f ∘ Function.surjInv hf = id := funext (Function.surjInv_eq hf)
      rw [Measure.map_map hfm hg, hcomp, Measure.map_id]
    refine ⟨_, hfg, fun μ hμ => ?_⟩
    ext t ht
    obtain ⟨s, hs, rfl⟩ := MeasurableSpace.measurableSet_comap.1 ht
    rw [← Measure.map_apply hfm hs, hμ, ← Measure.map_apply hfm hs, hfg]
