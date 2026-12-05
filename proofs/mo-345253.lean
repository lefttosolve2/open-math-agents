import OMAStatements.S_mo_345253
import Mathlib

lemma constant_scott (s : Set ℕ) : ScottContinuous (fun _ : Set ℕ => s) := by
  exact ScottContinuous.const s

theorem OMA.solution : type_of% @OMA.S_mo_345253.main := by
  intro denote
  intro hsurj
  let s : Set ℕ := {n | n ∉ (denote n).1 ∅}
  let g : {f : Set ℕ → Set ℕ // ScottContinuous f} :=
    ⟨(fun _ => s), constant_scott s⟩
  obtain ⟨k, hk⟩ := hsurj g
  have heq : (denote k).1 ∅ = s := by
    have hf : (denote k).1 = (fun _ => s) := congrArg Subtype.val hk
    exact congrFun hf ∅
  have hmem : k ∈ (denote k).1 ∅ ↔ k ∈ s := by
    rw [heq]
  have hs : k ∈ s ↔ k ∉ (denote k).1 ∅ := by
    rfl
  by_cases h : k ∈ (denote k).1 ∅
  · exact (hs.mp (hmem.mp h)) h
  · exact h (hmem.mpr (hs.mpr h))
