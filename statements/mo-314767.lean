import Mathlib
import Mathlib.InformationTheory.Coding.KraftMcMillan

/-!
# The second moment of prefix complexity about Shannon entropy

Source: https://mathoverflow.net/questions/314767
Credit: @pq321

Index the positive-probability outcomes by one shortest program per outcome.
These form a uniquely decodable binary code. The conclusion also applies to
other uniquely decodable descriptions with the same pointwise redundancy bound.
-/

namespace OMA.S_mo_314767
open InformationTheory
noncomputable section

def bits (p : ℝ) : ℝ := -Real.log p / Real.log 2
def entropy {α : Type*} [Fintype α] (p : α → ℝ) : ℝ := ∑ x, p x * bits (p x)
def moment {α : Type*} [Fintype α] (p : α → ℝ) (f : α → ℝ) : ℝ :=
  ∑ x, p x * (f x - entropy p)^2

/-- Shortest length among programs which the decoder maps to the given outcome.
The theorem assumes every outcome in the finite support is described. -/
def complexity {α : Type*} (U : List Bool → Option α) (x : α) : ℕ :=
  sInf {n : ℕ | ∃ w, U w = some x ∧ w.length = n}

theorem main (n : ℕ) (U : List Bool → Option (Fin n))
    (hU : UniquelyDecodable {w | ∃ x, U w = some x})
    (reach : ∀ x, ∃ w, U w = some x)
    (p : Fin n → ℝ) (hp : ∀ x, 0 < p x) (hsum : ∑ x, p x = 1) (B : ℝ)
    (hB : 0 ≤ B) (hc : ∀ x : Fin n, (complexity U x : ℝ) ≤ bits (p x) + B) :
    (∀ t : ℝ, (∑ x : Fin n, if t ≤ bits (p x) - complexity U x then p x else 0) ≤
      Real.exp (-t * Real.log 2)) ∧
    (moment p (fun x => complexity U x) ≤
      2 * moment p (fun x => bits (p x)) + 2 * (B^2 + (2 / Real.log 2)^2)) ∧
    (moment p (fun x => bits (p x)) ≤
      2 * moment p (fun x => complexity U x) + 2 * (B^2 + (2 / Real.log 2)^2)) := by
  sorry

end
end OMA.S_mo_314767
