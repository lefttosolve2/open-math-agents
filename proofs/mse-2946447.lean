import OMAStatements.S_mse_2946447
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2946447.main := by
  intro S T hS hT hSa hSb hTa hTb
  obtain ⟨s0, hs0⟩ := hS
  obtain ⟨t0, ht0⟩ := hT
  have hne : ({x : ℝ | ∃ s ∈ S, ∃ t ∈ T, x = s - t}).Nonempty := ⟨s0 - t0, s0, hs0, t0, ht0, rfl⟩
  constructor
  · apply IsLUB.csSup_eq _ hne
    constructor
    · rintro x ⟨s, hs, t, ht, rfl⟩
      have := le_csSup hSa hs
      have := csInf_le hTb ht
      linarith
    · intro b hb
      have key : ∀ s ∈ S, s - b ≤ sInf T := by
        intro s hs
        apply le_csInf ⟨t0, ht0⟩
        intro t ht
        have := hb (show s - t ∈ {x : ℝ | ∃ s ∈ S, ∃ t ∈ T, x = s - t} from ⟨s, hs, t, ht, rfl⟩)
        linarith
      have : sSup S ≤ b + sInf T := by
        apply csSup_le ⟨s0, hs0⟩
        intro s hs
        have := key s hs
        linarith
      linarith
  · apply IsGLB.csInf_eq _ hne
    constructor
    · rintro x ⟨s, hs, t, ht, rfl⟩
      have := csInf_le hSb hs
      have := le_csSup hTa ht
      linarith
    · intro b hb
      have key : ∀ s ∈ S, sSup T ≤ s - b := by
        intro s hs
        apply csSup_le ⟨t0, ht0⟩
        intro t ht
        have := hb (show s - t ∈ {x : ℝ | ∃ s ∈ S, ∃ t ∈ T, x = s - t} from ⟨s, hs, t, ht, rfl⟩)
        linarith
      have : b + sSup T ≤ sInf S := by
        apply le_csInf ⟨s0, hs0⟩
        intro s hs
        have := key s hs
        linarith
      linarith
