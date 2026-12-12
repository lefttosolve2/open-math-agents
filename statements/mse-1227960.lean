import Mathlib

/-!
# R = {(x,y) : 3 | x + y} is not an equivalence relation

The question asks whether `R = {(x, y) ∈ ℤ × ℤ : 3 ∣ x + y}` defines an equivalence relation.
Formalized here: `fun x y : ℤ => 3 ∣ x + y` is not an `Equivalence`.

Source: https://math.stackexchange.com/questions/1227960
-/

namespace OMA.S_mse_1227960

theorem main : ¬ Equivalence (fun x y : ℤ => (3 : ℤ) ∣ x + y) := by
  sorry

end OMA.S_mse_1227960
