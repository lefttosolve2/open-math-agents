import Mathlib

open scoped Polynomial

namespace OMA.S_mo_474936

def pencil {d : ℕ} (A B : Matrix (Fin d) (Fin (d+1)) ℂ) (x y : ℂ) :
    Matrix (Fin d) (Fin (d+1)) ℂ := fun i k => x * A i k + y * B i k

noncomputable def affinePencil {d : ℕ} (A B : Matrix (Fin d) (Fin (d+1)) ℂ) :
    Matrix (Fin d) (Fin (d+1)) ℂ[X] :=
  fun i k => Polynomial.C (A i k) + Polynomial.X * Polynomial.C (B i k)

theorem main : ∀ (d : ℕ) (A B : Matrix (Fin d) (Fin (d+1)) ℂ),
    (∀ x y : ℂ, x ≠ 0 ∨ y ≠ 0 → LinearIndependent ℂ (pencil A B x y).row) →
    ∀ j : Fin (d+1), ((affinePencil A B).submatrix id j.succAbove).det ≠ 0 := by
  sorry

end OMA.S_mo_474936
