import OMAStatements.S_mo_345253
import Mathlib

/-! Constant maps are Scott continuous, so evaluating at the empty set would turn a surjective
enumeration into a surjection from `ℕ` onto `Set ℕ`, against Cantor's theorem. -/

theorem OMA.solution : type_of% @OMA.S_mo_345253.main := by
  intro denote hsurj
  refine Function.cantor_surjective (fun n : ℕ => (denote n).1 ∅) ?_
  intro S
  obtain ⟨n, hn⟩ := hsurj ⟨Function.const (Set ℕ) S, ScottContinuous.const S⟩
  exact ⟨n, congrArg (fun g : {f : Set ℕ → Set ℕ // ScottContinuous f} => g.1 ∅) hn⟩
