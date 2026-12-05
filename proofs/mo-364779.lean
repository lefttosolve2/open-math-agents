import OMAStatements.S_mo_364779
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_364779.main := by
  intro S F
  constructor
  · rintro ⟨T,hT⟩ f hf
    apply (hT f).2
    apply continuous_def.2
    intro U hU
    exact hf U fun g hg => (continuous_def.1 ((hT g).1 hg)) U hU
  · intro h
    let T : TopologicalSpace S := ⨆ f : F, TopologicalSpace.coinduced f.val inferInstance
    refine ⟨T,fun f => ?_⟩
    constructor
    · intro hf
      exact continuous_iff_coinduced_le.2
        (le_iSup (fun g : F => TopologicalSpace.coinduced g.val inferInstance) ⟨f,hf⟩)
    · intro hf
      apply h f
      intro U hU
      apply (continuous_def.1 hf) U
      exact isOpen_iSup_iff.2 (fun g => isOpen_coinduced.2 (hU g.val g.property))
