import OMAStatements.S_mo_143998
import Mathlib

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_143998.main := by
  intro C _ D _ _ _ F hE hF X Y i hi
  obtain ⟨E, j, hj⟩ := hE Y
  haveI := hi.1
  haveI := hj.1.1
  have hij : OMA.S_mo_143998.InjectiveEnvelope (i ≫ j) := by
    refine ⟨⟨inferInstance, fun Z f h => hj.1.2 Z f (hi.2 _ (j ≫ f) ?_)⟩, hj.2⟩
    rw [Category.assoc] at h; exact h
  have h1 := hF j hj
  have h2 := hF (i ≫ j) hij
  haveI : Mono (F.map j) := h1.1.1
  haveI : Mono (F.map (i ≫ j)) := h2.1.1
  refine ⟨?_, fun Z f hf => ?_⟩
  · rw [F.map_comp] at this
    exact mono_of_mono (F.map i) (F.map j)
  · haveI := hf
    have hc := pushout.condition (f := f) (g := F.map j)
    have hm : Mono (F.map (i ≫ j) ≫ pushout.inr f (F.map j)) := by
      rw [F.map_comp, Category.assoc, ← hc, ← Category.assoc]
      infer_instance
    haveI := h2.1.2 _ _ hm
    have hm2 : Mono (f ≫ pushout.inl f (F.map j)) := by rw [hc]; infer_instance
    exact mono_of_mono f (pushout.inl f (F.map j))
