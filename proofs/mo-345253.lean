import OMAStatements.S_mo_345253
open OMA.S_mo_345253
namespace OMAAux_S_mo_345253

theorem main_aux : ∀ (denote : ℕ → {f : Set ℕ → Set ℕ // ScottContinuous f}),
    ¬ Function.Surjective denote  := by
  intro denote h
  have hc : ∀ s : Set ℕ, ScottContinuous (fun _ : Set ℕ => s) := by
    intro s d hd _ a _
    have : (fun _ : Set ℕ => s) '' d = {s} := hd.image_const s
    rw [this]
    exact isLUB_singleton
  apply Function.cantor_surjective (fun n => (denote n).1 ∅)
  intro s
  obtain ⟨n, hn⟩ := h ⟨_, hc s⟩
  exact ⟨n, by simp only [hn]⟩
end OMAAux_S_mo_345253

theorem OMA.solution : type_of% @OMA.S_mo_345253.main := by exact @OMAAux_S_mo_345253.main_aux
