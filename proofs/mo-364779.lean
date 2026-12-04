import OMAStatements.S_mo_364779
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_364779.main := by
  intro S F
  constructor
  · rintro ⟨T, hT⟩ f hf
    rw [hT f]
    rw [@continuous_def ℝ S _ T f]
    intro U hU
    apply hf U
    intro g hg
    exact (@continuous_def ℝ S _ T g).mp ((hT g).mp hg) U hU
  · intro h
    let T : TopologicalSpace S :=
      { IsOpen := fun U => ∀ g ∈ F, IsOpen (g ⁻¹' U)
        isOpen_univ := by intro g _; simp
        isOpen_inter := by
          intro U V hU hV g hg
          rw [Set.preimage_inter]
          exact (hU g hg).inter (hV g hg)
        isOpen_sUnion := by
          intro s hs g hg
          rw [Set.preimage_sUnion]
          exact isOpen_biUnion (fun t ht => hs t ht g hg) }
    refine ⟨T, fun f => ⟨fun hf => ?_, fun hf => ?_⟩⟩
    · rw [@continuous_def ℝ S _ T f]
      intro U hU
      exact hU f hf
    · apply h f
      intro U hU
      exact (@continuous_def ℝ S _ T f).mp hf U hU
