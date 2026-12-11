import Mathlib

/-!
# Holomorphic normal bundles of iterated diagonals

https://mathoverflow.net/questions/403078 asks whether the normal bundle sequence
splits holomorphically for the diagonal and its iterates. In tangent bundle
charts the full diagonal has derivative given by the constant tuple, and
one further duplication has derivative given by duplicating a coordinate.
The quotient identifications below intertwine these derivatives with the
standard split sequence of coordinate spaces. They commute with every complex
linear change of tangent coordinates, so the identifications glue in the
holomorphic tangent charts of any complex manifold.
-/

namespace OMA.S_mo_403078

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

def diagonal (n : ℕ) : E →ₗ[ℂ] (Fin (n + 1) → E) :=
  LinearMap.pi fun _ => LinearMap.id

def duplicate (n : ℕ) : (Fin (n + 1) → E) →ₗ[ℂ] (Fin (n + 2) → E) :=
  LinearMap.pi fun i => Fin.cases (LinearMap.proj 0) (fun j => LinearMap.proj j) i

def differences (n : ℕ) : (Fin (n + 1) → E) →ₗ[ℂ] (Fin n → E) :=
  LinearMap.pi fun (i : Fin n) =>
    (LinearMap.proj i.succ : (Fin (n + 1) → E) →ₗ[ℂ] E) - LinearMap.proj 0

def stepDifference (n : ℕ) : (Fin (n + 2) → E) →ₗ[ℂ] E :=
  (LinearMap.proj 0).comp (differences (n + 1))

theorem main : ∀ (E : Type*) [AddCommGroup E] [Module ℂ E] (n : ℕ),
    Function.Surjective (differences (E := E) n) ∧
    LinearMap.ker (differences (E := E) n) = LinearMap.range (diagonal n) ∧
    Function.Surjective (stepDifference (E := E) n) ∧
    LinearMap.ker (stepDifference (E := E) n) = LinearMap.range (duplicate n) ∧
    (∀ v : Fin (n + 1) → E,
      differences (n + 1) (duplicate n v) = Fin.cases 0 (differences n v)) ∧
    ∀ (F : Type*) [AddCommGroup F] [Module ℂ F] (A : E →ₗ[ℂ] F)
      (v : Fin (n + 1) → E) (i : Fin n),
      differences n (fun j => A (v j)) i = A (differences n v i) := by
  sorry

end OMA.S_mo_403078
