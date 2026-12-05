import OMAStatements.S_mse_2085316
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2085316.main := by
  have hS : ∀ a : ZMod 8, a ^ 2 ∈ ({0, 1, 4} : Finset (ZMod 8)) := by decide
  have key : ∀ A ∈ ({0, 1, 4} : Finset (ZMod 8)), ∀ B ∈ ({0, 1, 4} : Finset (ZMod 8)),
      ∀ C ∈ ({0, 1, 4} : Finset (ZMod 8)), ∀ D ∈ ({0, 1, 4} : Finset (ZMod 8)),
      A - 2 * B + C = -2 → B - 2 * C + D = -2 → False := by decide
  rintro ⟨x, y, z, w, t, h1, h2, h3⟩
  have e1 : y ^ 2 - 2 * z ^ 2 + w ^ 2 = -2 := by linear_combination h1 - h2
  have e2 : z ^ 2 - 2 * w ^ 2 + t ^ 2 = -2 := by linear_combination h2 - h3
  have f1 := congrArg (fun q : ℤ => (q : ZMod 8)) e1
  have f2 := congrArg (fun q : ℤ => (q : ZMod 8)) e2
  push_cast at f1 f2
  exact key _ (hS y) _ (hS z) _ (hS w) _ (hS t) f1 f2
