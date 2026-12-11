import OMAStatements.S_mse_2353783
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2353783.main := by
  intro K V _ _ _ _ S T h
  have hST : Function.Injective (S * T) := LinearMap.ker_eq_bot.mp h
  have hT : Function.Injective T := fun a b hab => hST (show S (T a) = S (T b) by rw [hab])
  have hTs : Function.Surjective T := LinearMap.injective_iff_surjective.mp hT
  rw [LinearMap.ker_eq_bot]
  intro a b hab
  obtain ⟨a', rfl⟩ := hTs a
  obtain ⟨b', rfl⟩ := hTs b
  have h2 : (S * T) a' = (S * T) b' := hab
  rw [hST h2]
