import Mathlib

/-!
# Deformation theory of triples of matrices

Source: https://mathoverflow.net/questions/275978
Credit: @mcilwain

Does there exist, for `n ≥ 2`, a holomorphic family of regular simultaneously diagonalizable
`n × n` traceless complex matrix triples `(x, y, z)`, transverse to the diagonal `SL(n, C)`
adjoint orbits, parametrized by the manifold of `n` distinct elements of `C^3` summing to `0`
modulo `S_n`?
-/

namespace OMA.S_mo_275978

open scoped Matrix.Norms.Frobenius

abbrev Triple (n : ℕ) : Type :=
  Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ

def ZeroSum (n : ℕ) : Submodule ℂ (Fin n → Fin 3 → ℂ) where
  carrier := { v | ∑ i, v i = 0 }
  zero_mem' := by simp
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    change ∑ i, (a i + b i) = 0; rw [Finset.sum_add_distrib, ha, hb, add_zero]
  smul_mem' := fun c {a} ha => by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    change ∑ i, c • a i = 0; rw [← Finset.smul_sum, ha, smul_zero]

def DistinctConfig (n : ℕ) : Set (ZeroSum n) := { v | Function.Injective v.1 }

def permuteConfig {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : ZeroSum n) : ZeroSum n :=
  ⟨v.1 ∘ σ, by change ∑ i, v.1 (σ i) = 0; rw [Equiv.sum_comp σ v.1]; exact v.2⟩

def HasSimEigenvalues {n : ℕ} (t : Triple n) (v : ZeroSum n) : Prop :=
  ∃ P : (Matrix (Fin n) (Fin n) ℂ)ˣ,
    P.1 * t.1 * (P⁻¹).1 = Matrix.diagonal (fun i => v.1 i 0) ∧
    P.1 * t.2.1 * (P⁻¹).1 = Matrix.diagonal (fun i => v.1 i 1) ∧
    P.1 * t.2.2 * (P⁻¹).1 = Matrix.diagonal (fun i => v.1 i 2)

noncomputable def IsTransverse {n : ℕ} (f : ZeroSum n → Triple n) (v : ZeroSum n) : Prop :=
  ∀ (w : ZeroSum n) (A : Matrix (Fin n) (Fin n) ℂ), A.trace = 0 →
    fderiv ℂ f v w = (A * (f v).1 - (f v).1 * A,
      A * (f v).2.1 - (f v).2.1 * A, A * (f v).2.2 - (f v).2.2 * A) → w = 0

theorem main :
    ∀ n : ℕ, 2 ≤ n →
      ∃ f : ZeroSum n → Triple n, DifferentiableOn ℂ f (DistinctConfig n) ∧
        (∀ (σ : Equiv.Perm (Fin n)) (v : ZeroSum n),
          v ∈ DistinctConfig n → f (permuteConfig σ v) = f v) ∧
        (∀ v ∈ DistinctConfig n, HasSimEigenvalues (f v) v ∧ IsTransverse f v) := by
  sorry

end OMA.S_mo_275978
