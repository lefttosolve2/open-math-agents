import OMAStatements.S_mse_170506
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_170506.main := by
  refine ⟨fun S T Λ f A => ⟨Set.image_iInter_subset A f, Set.image_iUnion⟩, ?_⟩
  intro h
  have := h Bool Unit Bool (fun _ => ()) (fun b => {b})
  have hmem : () ∈ ⋂ i : Bool, (fun _ : Bool => ()) '' ({i} : Set Bool) := by
    simp
  rw [← this] at hmem
  obtain ⟨x, hx, -⟩ := hmem
  simp only [Set.mem_iInter, Set.mem_singleton_iff] at hx
  have h1 := hx true
  have h2 := hx false
  rw [h1] at h2
  exact Bool.noConfusion h2
