import OMAStatements.S_mse_203023
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_203023.main := by
  intro S _ _ _ hl hr
  obtain ⟨a⟩ := ‹Nonempty S›
  have surjL : ∀ x : S, Function.Surjective (fun y => x * y) := fun x =>
    Finite.injective_iff_surjective.mp (fun y z h => hl x y z h)
  obtain ⟨e, he⟩ := surjL a a
  have he' : a * e = a := he
  have hel : ∀ x, e * x = x := fun x => hl a _ _ (by rw [← mul_assoc, he'])
  have her : ∀ x, x * e = x := fun x => hr a _ _ (by rw [mul_assoc, hel])
  refine ⟨e, fun x => ⟨hel x, her x⟩, fun x => ?_⟩
  obtain ⟨b, hb⟩ := surjL x e
  have hb' : x * b = e := hb
  refine ⟨b, hb', hl x _ _ ?_⟩
  rw [← mul_assoc, hb', hel, her]
