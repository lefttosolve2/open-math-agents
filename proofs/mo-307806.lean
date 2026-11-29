import OMAStatements.S_mo_307806
import Mathlib

open OMA.S_mo_307806 MeasureTheory Filter Topology NNReal

namespace OMA.P_mo_307806

open Cardinal in
theorem exists_nonmeas : ∃ B : Set (Set.Iic (1 : ℝ≥0)), ¬ MeasurableSet B := by
  by_contra h
  push Not at h
  obtain ⟨b, hbc, hb⟩ := MeasurableSpace.CountablyGenerated.isCountablyGenerated (α := Set.Iic (1 : ℝ≥0))
  have hle : #{t : Set (Set.Iic (1 : ℝ≥0)) | MeasurableSet[MeasurableSpace.generateFrom b] t} ≤ 𝔠 :=
    MeasurableSpace.cardinal_measurableSet_le_continuum
      ((Cardinal.mk_le_aleph0_iff.2 hbc.to_subtype).trans aleph0_le_continuum)
  have hall : ∀ t : Set (Set.Iic (1 : ℝ≥0)), MeasurableSet[MeasurableSpace.generateFrom b] t := by
    intro t; rw [← hb]; exact h t
  have huniv : #{t : Set (Set.Iic (1 : ℝ≥0)) | MeasurableSet[MeasurableSpace.generateFrom b] t}
      = #(Set (Set.Iic (1 : ℝ≥0))) := by
    exact Cardinal.mk_congr (Equiv.subtypeUnivEquiv (fun t => hall t))
  have hc : 𝔠 ≤ #(Set.Iic (1 : ℝ≥0)) := by
    rw [← Cardinal.mk_Icc_real (show (0:ℝ) < 1 by norm_num)]
    refine Cardinal.mk_le_of_injective (f := fun x : Set.Icc (0:ℝ) 1 =>
      (⟨⟨x.1, x.2.1⟩, by show (⟨x.1, x.2.1⟩ : ℝ≥0) ≤ 1; exact_mod_cast x.2.2⟩ : Set.Iic (1:ℝ≥0))) ?_
    intro x y hxy
    apply Subtype.ext
    have := congrArg (fun z : Set.Iic (1:ℝ≥0) => ((z : ℝ≥0) : ℝ)) hxy
    exact this
  have : 𝔠 < #(Set (Set.Iic (1 : ℝ≥0))) := by
    rw [Cardinal.mk_set]
    exact lt_of_lt_of_le (Cardinal.cantor 𝔠) (Cardinal.power_le_power_left two_ne_zero hc)
  rw [← huniv] at this
  exact absurd hle (not_le.2 this)

theorem not_implication : ¬ (∀ (Ω : Type) (m : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 m) (X : ℝ≥0 → Ω → ℝ),
    UsualConditions P ℱ → Adapted ℱ X → (∀ᵐ ω ∂P, IsCadlag (fun t => X t ω)) →
    IsProgressive ℱ X) := by
  classical
  intro H
  obtain ⟨B, hB⟩ := exists_nonmeas
  let A : Set ℝ≥0 := Subtype.val '' B
  let X : ℝ≥0 → Bool → ℝ := fun t ω => if ω = false ∧ t ∈ A then 1 else 0
  let ℱ : Filtration ℝ≥0 (⊤ : MeasurableSpace Bool) := Filtration.const ℝ≥0 ⊤ le_rfl
  have hP : IsProbabilityMeasure (@Measure.dirac Bool ⊤ true) := by
    exact @Measure.dirac.isProbabilityMeasure Bool ⊤ true
  have huc : UsualConditions (@Measure.dirac Bool ⊤ true) ℱ := by
    refine ⟨fun s _ => MeasurableSpace.measurableSet_top, ⟨fun i => ?_⟩⟩
    exact le_top
  have had : Adapted ℱ X := fun i => measurable_from_top
  have hcad : ∀ᵐ ω ∂(@Measure.dirac Bool ⊤ true), IsCadlag (fun t => X t ω) := by
    rw [ae_dirac_iff (by exact MeasurableSpace.measurableSet_top)]
    intro t
    have h0 : (fun t => X t true) = fun _ => 0 := by funext t; simp [X]
    rw [h0]
    exact ⟨continuousWithinAt_const, 0, tendsto_const_nhds⟩
  have hprog := @H Bool ⊤ (@Measure.dirac Bool ⊤ true) hP ℱ X huc had hcad 1
  have hsec : Measurable (fun s : Set.Iic (1 : ℝ≥0) => X s false) :=
    hprog.comp (measurable_prodMk_right)
  have hmeas : MeasurableSet ((fun s : Set.Iic (1 : ℝ≥0) => X s false) ⁻¹' {1}) :=
    hsec (measurableSet_singleton 1)
  apply hB
  convert hmeas using 1
  ext s
  simp [X, A]
  exact fun _ => s.2

end OMA.P_mo_307806

theorem OMA.solution : type_of% @OMA.S_mo_307806.main := OMA.P_mo_307806.not_implication
