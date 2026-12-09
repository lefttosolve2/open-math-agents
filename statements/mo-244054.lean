import Mathlib

namespace OMA.S_mo_244054

open Matrix
noncomputable section

abbrev Plane := Fin 2 → ℝ

def edges (p : Fin 3 → Plane) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => p i.succ j - p 0 j

def differences (u : Fin 3 → ℝ) : Plane := fun i => u i.succ - u 0

def adjacent {n m : ℕ} (v : Fin m → Fin 3 → Fin n) (a b : Fin n) : Prop :=
  ∃ t i j, v t i = a ∧ v t j = b

abbrev Free {n : ℕ} (D : Finset (Fin n)) := {i : Fin n // i ∉ D}

def valueAt {n : ℕ} (D : Finset (Fin n)) (i : Fin n) : (Free D → ℝ) →ₗ[ℝ] ℝ :=
  if h : i ∈ D then 0 else LinearMap.proj ⟨i, h⟩

def weightedGradient {n m : ℕ} (p : Fin n → Plane) (v : Fin m → Fin 3 → Fin n)
    (D : Finset (Fin n)) : (Free D → ℝ) →ₗ[ℝ] (Fin m × Fin 2 → ℝ) :=
  LinearMap.pi fun tj =>
    let t := tj.1
    let J := edges (p ∘ v t)
    let diff := LinearMap.pi fun s : Fin 2 => valueAt D (v t s.succ) - valueAt D (v t 0)
    Real.sqrt (|J.det| / 2) • ((LinearMap.proj tj.2).comp (J⁻¹.mulVecLin.comp diff))

theorem main :
    (∀ (p : Fin 3 → Plane), (edges p).det ≠ 0 → ∀ (d : Fin 3 → ℝ) (ν : Plane),
      ν ⬝ᵥ ν = 1 → (p 2 - p 1) ⬝ᵥ ν = 0 → ∀ flux : ℝ,
      (∃ (c : ℝ) (w : Plane), (∀ i, c + p i ⬝ᵥ w = d i) ∧ ν ⬝ᵥ w = flux) ↔
        ν ⬝ᵥ ((edges p)⁻¹ *ᵥ differences d) = flux) ∧
    (∀ (n m : ℕ) (p : Fin n → Plane) (v : Fin m → Fin 3 → Fin n),
      (∀ t, (edges (p ∘ v t)).det ≠ 0) →
      (∀ a b, Relation.ReflTransGen (adjacent v) a b) →
      ∀ D : Finset (Fin n), D.Nonempty →
        let B := LinearMap.toMatrix' (weightedGradient p v D)
        ∀ rhs : Free D → ℝ, ∃! u : Free D → ℝ, (Bᵀ * B) *ᵥ u = rhs) := by
  sorry

end
end OMA.S_mo_244054
