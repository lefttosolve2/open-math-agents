import Mathlib

/-!
The interleaved extension of a complex block matrix is obtained by putting the original
matrix and its entrywise conjugate on separate diagonal summands and interleaving their
indices. The same construction extends a Jordan form, its change of basis, and the inverse
change of basis. Conjugating a Jordan block conjugates its eigenvalue and keeps its size.

Source: https://mathoverflow.net/questions/327503
-/

namespace OMA.S_mo_327503

open Matrix ComplexConjugate

def doubled {ι : Type*} (A : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  fromBlocks A 0 0 (A.map conj)

def interleave {ι : Type*} (κ : ι → Type*) :
    ((Σ i, κ i) ⊕ (Σ i, κ i)) ≃ (Σ i, Bool × κ i) where
  toFun := Sum.elim (fun ⟨i, k⟩ => ⟨i, false, k⟩) (fun ⟨i, k⟩ => ⟨i, true, k⟩)
  invFun := fun ⟨i, b, k⟩ => if b then Sum.inr ⟨i, k⟩ else Sum.inl ⟨i, k⟩
  left_inv := by rintro (⟨i, k⟩ | ⟨i, k⟩) <;> rfl
  right_inv := by rintro ⟨i, b, k⟩; cases b <;> rfl

def extension {ι : Type*} {κ : ι → Type*} (A : Matrix (Σ i, κ i) (Σ i, κ i) ℂ) :
    Matrix (Σ i, Bool × κ i) (Σ i, Bool × κ i) ℂ :=
  reindex (interleave κ) (interleave κ) (doubled A)

theorem main : ∀ (ι : Type*) [Fintype ι] [DecidableEq ι] (κ : ι → Type*)
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (A J V W : Matrix (Σ i, κ i) (Σ i, κ i) ℂ),
    V * W = 1 → W * V = 1 → A = V * J * W →
    (reindex (interleave κ).symm (interleave κ).symm (extension A) = doubled A) ∧
    (extension V * extension W = 1 ∧ extension W * extension V = 1) ∧
    extension A = extension V * extension J * extension W := by sorry

end OMA.S_mo_327503
