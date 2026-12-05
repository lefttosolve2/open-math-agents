import OMAStatements.S_mo_345253
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_345253.main := by
  intro denote hsurj
  have hc : ∀ A : Set ℕ, ScottContinuous (fun _ : Set ℕ => A) := by
    intro A d hd _ a _
    rw [Set.Nonempty.image_const hd]
    exact isLUB_singleton
  apply Function.cantor_surjective (fun n => (denote n).1 ∅)
  intro A
  obtain ⟨n, hn⟩ := hsurj ⟨fun _ => A, hc A⟩
  exact ⟨n, by show (denote n).1 ∅ = A; rw [hn]⟩
