import OMAStatements.S_mo_194991
import Mathlib

open MeasureTheory in
open scoped NNReal in
theorem OMA.solution : type_of% @OMA.S_mo_194991.main := by
  refine ⟨?_, ?_⟩
  · intro Ω m d 𝓕 f hcont
    constructor
    · intro hf X hX t
      let mΩ : MeasurableSpace (Set.Iic t × Ω) := Subtype.instMeasurableSpace.prod (𝓕 t)
      have h1 : Measurable (Function.uncurry
          (fun (x : Fin d → ℝ) (p : Set.Iic t × Ω) => f x p.1 p.2)) :=
        measurable_uncurry_of_continuous_of_measurable (fun p => hcont p.1 p.2)
          (fun x => hf x t)
      have h2 : Measurable (fun p : Set.Iic t × Ω => (X p.1 p.2, p)) :=
        (hX t).prodMk measurable_id
      exact h1.comp h2
    · intro h x
      exact h (fun _ _ => x) (isProgressive_const 𝓕 x)
  · refine ⟨⟨fun _ => ⊥, monotone_const, fun _ => bot_le⟩,
      fun _ _ ω => if ω then 1 else 0, fun _ _ => 0, fun t ω => continuous_const,
      isProgressive_const _ _, ?_⟩
    intro hp
    have h0 := hp 0
    have hm : @Measurable Bool ℝ ⊥ _ (fun ω : Bool => if ω then (1 : ℝ) else 0) := by
      have hi : @Measurable Bool (Set.Iic (0 : ℝ≥0) × Bool) ⊥
          (Subtype.instMeasurableSpace.prod ⊥) (fun ω => (⟨0, Set.mem_Iic.mpr (le_refl 0)⟩, ω)) := by
        apply Measurable.prodMk
        · exact measurable_const
        · exact fun s hs => hs
      exact h0.comp hi
    have hs : MeasurableSet[⊥] ((fun ω : Bool => if ω then (1 : ℝ) else 0) ⁻¹' {1}) :=
      hm (measurableSet_singleton 1)
    rw [MeasurableSpace.measurableSet_bot_iff] at hs
    rcases hs with hs | hs
    · have h1 : true ∈ (fun ω : Bool => if ω then (1 : ℝ) else 0) ⁻¹' {1} := by simp
      rw [hs] at h1
      exact h1
    · have h1 : false ∈ (fun ω : Bool => if ω then (1 : ℝ) else 0) ⁻¹' {1} := by
        rw [hs]
        trivial
      simp at h1
