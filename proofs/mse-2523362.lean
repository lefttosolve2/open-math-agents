import OMAStatements.S_mse_2523362
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2523362.main := by
  intro A r hr hmono
  have mono : ∀ i j, i ≤ j → ∀ a b, r i a b → r j a b := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact fun a b h => h
    | succ k hk ih => exact fun a b h => hmono k a b (ih a b h)
  refine ⟨fun a => ⟨0, (hr 0).refl a⟩, fun ⟨i, h⟩ => ⟨i, (hr i).symm h⟩, fun ⟨i, h1⟩ ⟨j, h2⟩ => ⟨max i j, ?_⟩⟩
  exact (hr (max i j)).trans (mono i _ (le_max_left _ _) _ _ h1) (mono j _ (le_max_right _ _) _ _ h2)
