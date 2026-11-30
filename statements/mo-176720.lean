import Mathlib

/-!
# Equality of truncated and unrestricted BMO seminorms on a torus

https://mathoverflow.net/questions/176720

Question 2 asks whether a positive diameter cutoff gives the same BMO seminorm.
Using the answer's periodic-lift definition, take the supremum over axis-parallel
Euclidean cubes of the specified diameter. The cutoff `⊤` allows every cube.
The conjectured equality concerns literal equality of seminorm values.
-/

open Set MeasureTheory

namespace OMA.S_mo_176720

def cube {n : ℕ} (a : Fin n → ℝ) (l : ℝ) : Set (Fin n → ℝ) :=
  Icc a (fun i => a i + l)

noncomputable def cubeMean {n : ℕ} (a : Fin n → ℝ) (l : ℝ) (f : (Fin n → ℝ) → ℝ) : ℝ :=
  (∫ x in cube a l, f x) / (volume (cube a l)).toReal

noncomputable def oscillation {n : ℕ} (a : Fin n → ℝ) (l : ℝ) (f : (Fin n → ℝ) → ℝ) : ℝ :=
  cubeMean a l (fun x => |f x - cubeMean a l f|)

noncomputable def bmo {n : ℕ} (f : (Fin n → ℝ) → ℝ) (r : ENNReal) : ENNReal :=
  ⨆ (a : Fin n → ℝ) (l : ℝ) (_ : 0 < l)
    (_ : ENNReal.ofReal (l * Real.sqrt n) ≤ r), ENNReal.ofReal (oscillation a l f)

theorem main :
    ∀ (n : ℕ), 0 < n → ∀ (f : (Fin n → ℝ) → ℝ),
      (∀ i : Fin n, Function.Periodic f (Pi.single i 1)) →
      LocallyIntegrable f volume → bmo f ⊤ < ⊤ →
      ∀ r : ℝ, 0 < r → bmo f (ENNReal.ofReal r) = bmo f ⊤ := by
  sorry

end OMA.S_mo_176720
