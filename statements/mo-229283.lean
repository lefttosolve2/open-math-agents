import Mathlib

/-!
# Lifting a prescribed basis across a prime element

Source: https://mathoverflow.net/questions/229283
Credit: @czm111111

Write Q = R/(x), and let v be the specified basis of P/xP. The existence
question includes changing the lifts while keeping each particular image.
For a reference R-basis b of size m, form the matrix of the reductions of
b in the coordinates of v. The criterion is freeness of rank m and a GL
lift of this matrix, expressed using a right inverse of a square matrix.
One can use any such b. A ring section of R → Q suffices in the free case,
without requiring x to lie in the Jacobson radical.

The last clause answers the edit for each choice of lifts u separately.
It includes independence, a single annihilator congruent to 1 modulo x,
and an embedding test with a free target of arbitrary rank. No freeness
assumption on the span of the u's is needed.
-/

namespace OMA.S_mo_229283
open Module

variable {R P : Type*} [CommRing R] [AddCommGroup P] [Module R P]

abbrev residue (x : R) := R ⧸ Ideal.span {x}

abbrev multiple (x : R) (P : Type*) [AddCommGroup P] [Module R P] :=
  Ideal.span {x} • (⊤ : Submodule R P)

def Lifts {x : R} {m : ℕ}
    (v : Basis (Fin m) (residue x) (P ⧸ multiple x P)) (u : Fin m → P) : Prop :=
  ∀ i, (multiple x P).mkQ (u i) = v i

def CanLift {x : R} {m : ℕ} (v : Basis (Fin m) (residue x) (P ⧸ multiple x P)) : Prop :=
  ∃ u : Fin m → P, Lifts v u ∧ Submodule.span R (Set.range u) = ⊤

noncomputable def transition {x : R} {m : ℕ}
    (v : Basis (Fin m) (residue x) (P ⧸ multiple x P)) (b : Basis (Fin m) R P) :
    Matrix (Fin m) (Fin m) (residue x) :=
  Matrix.of fun i j => v.equivFun ((multiple x P).mkQ (b j)) i

theorem main : ∀ {R P : Type*} [CommRing R] [AddCommGroup P] [Module R P]
    [IsDomain R] [IsNoetherianRing R] [Module.Finite R P] [Module.Projective R P]
    (x : R) (hx : Prime x) (m : ℕ) (v : Basis (Fin m) (residue x) (P ⧸ multiple x P)),
    (CanLift v ↔ Nonempty (Basis (Fin m) R P) ∧
      ∀ b : Basis (Fin m) R P, ∃ A B : Matrix (Fin m) (Fin m) R, A * B = 1 ∧
        ∀ i j, Ideal.Quotient.mk (Ideal.span {x}) (A i j) = transition v b i j) ∧
    ((∃ σ : residue x →+* R, Function.RightInverse σ (Ideal.Quotient.mk (Ideal.span {x}))) →
      Nonempty (Basis (Fin m) R P) → CanLift v) ∧
    (∀ u : Fin m → P, Lifts v u →
      let C := Submodule.span R (Set.range u)
      LinearIndependent R u ∧
      (∃ s : R, s ≠ 0 ∧ x ∣ s - 1 ∧ ∀ p : P, s • p ∈ C) ∧
      (C = ⊤ ↔ ∃ (F : Type*) (_a : AddCommGroup F) (_b : Module R F) (_c : Module.Free R F)
        (f : (P ⧸ C) →ₗ[R] F), Function.Injective f)) := by
  sorry

end OMA.S_mo_229283
