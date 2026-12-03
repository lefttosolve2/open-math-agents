import OMAStatements.S_mo_364779
import Mathlib

/-!
If `F` is the set of continuous maps for a topology `T`, a map `f` satisfying the condition pulls every
`T`-open set back to an open set (all `g ∈ F` do), so it is continuous. Conversely take for `T` the final
topology of the family `F`: a set is `T`-open exactly when all its preimages under members of `F` are open.
Members of `F` are then continuous by construction, and a `T`-continuous map satisfies the condition.
-/

theorem OMA.solution : type_of% @OMA.S_mo_364779.main := by
  intro S F
  constructor
  · rintro ⟨T, hT⟩ f hf
    rw [hT]
    exact (@continuous_def ℝ S _ T f).mpr fun U hU =>
      hf U fun g hg => (@continuous_def ℝ S _ T g).mp ((hT g).mp hg) U hU
  · intro h
    let T : TopologicalSpace S := ⨆ g : F, TopologicalSpace.coinduced (g : ℝ → S) inferInstance
    have key : ∀ U : Set S, @IsOpen S T U ↔ ∀ g ∈ F, IsOpen (g ⁻¹' U) := by
      intro U
      simp only [T, isOpen_iSup_iff, isOpen_coinduced]
      exact ⟨fun H g hg => H ⟨g, hg⟩, fun H g => H g.1 g.2⟩
    refine ⟨T, fun f => ⟨fun hf => ?_, fun hf => ?_⟩⟩
    · exact (@continuous_def ℝ S _ T f).mpr fun U hU => (key U).mp hU f hf
    · exact h f fun U hU => (@continuous_def ℝ S _ T f).mp hf U ((key U).mpr hU)
