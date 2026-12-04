import OMAStatements.S_mo_334047
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_334047.main := by
  intro K _ n
  have hM : ∀ x : Fin (n+1) → K, (Matrix.of fun i j : Fin (n+1) => (1:K)^(i.val*j.val)).mulVec x = fun _ => ∑ j, x j := by
    intro x; ext i; simp [Matrix.mulVec, dotProduct]
  refine ⟨fun x => ⟨_, hM x⟩, fun c => ⟨Pi.single 0 c, by rw [hM]; simp⟩⟩
