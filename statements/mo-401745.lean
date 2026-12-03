import Mathlib

/-!
# Fractional powers of finite-interval integral transforms

Source: https://mathoverflow.net/questions/401745 (CC BY-SA 4.0).

The post asks whether the finite integration interval is an obstruction
to fractionalization. Here any finite family of continuous functions
orthonormal on [0,1] gives an integral transform with arbitrary positive
eigenvalues. Replacing the eigenvalues by their real powers gives a family
of integral transforms on the same interval. The composition law holds
on continuous inputs and order zero is the identity on the span of the
chosen functions.
-/

open MeasureTheory
open scoped BigOperators

namespace OMA.S_mo_401745

noncomputable def synthesis {m : ℕ} (φ : Fin m → ℝ → ℝ) (a : Fin m → ℝ) :
    ℝ → ℝ :=
  fun x => ∑ i, a i * φ i x

noncomputable def moment (φ f : ℝ → ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..1, φ y * f y

noncomputable def transform {m : ℕ} (φ : Fin m → ℝ → ℝ)
    (eigenvalue : Fin m → ℝ) (t : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  synthesis φ (fun i => eigenvalue i ^ t * moment (φ i) f)

noncomputable def kernel {m : ℕ} (φ : Fin m → ℝ → ℝ)
    (eigenvalue : Fin m → ℝ) (t x y : ℝ) : ℝ :=
  ∑ i, eigenvalue i ^ t * φ i x * φ i y

theorem main :
    ∀ (m : ℕ) (φ : Fin m → ℝ → ℝ) (eigenvalue : Fin m → ℝ),
      (∀ i, Continuous (φ i)) →
      (∀ i, 0 < eigenvalue i) →
      (∀ i j, moment (φ i) (φ j) = if i = j then 1 else 0) →
      (∀ t f, Continuous f → ∀ x,
        transform φ eigenvalue t f x =
          ∫ y in (0 : ℝ)..1, kernel φ eigenvalue t x y * f y) ∧
      (∀ s t f,
        transform φ eigenvalue s (transform φ eigenvalue t f) =
          transform φ eigenvalue (s + t) f) ∧
      (∀ t a, transform φ eigenvalue t (synthesis φ a) =
        synthesis φ (fun i => eigenvalue i ^ t * a i)) ∧
      (∀ a, transform φ eigenvalue 0 (synthesis φ a) = synthesis φ a) := by
  sorry

end OMA.S_mo_401745
