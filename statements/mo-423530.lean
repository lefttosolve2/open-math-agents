import Mathlib

/-!
# Index of the order of a binary form

Source: https://mathoverflow.net/questions/423530 (Stanley Yao Xiao)
Credit: @asternberg

Work in the chart with nonzero leading coefficient. In degree n+1 write
a₀,...,aₙ for the coefficients before the constant term, z for the
ordered roots, E for the matrix of embeddings of a maximal-order basis.
In the first assertion the matrix hypothesis expresses the Nakagawa basis
1, a₀θ, a₀θ²+a₁θ, ... in these coordinates. The columns of the integer
basis-change matrix express the given order in the maximal order.
The formula computes the actual additive index.

The second assertion rules out a coefficient-polynomial index form even
on monic inputs from a fixed field. Integral elements have conjugate
vectors E x with integral x. Distinct coordinates mean full degree.
A polynomial in the monic coefficients would give a symmetric polynomial
in the conjugates. Even allowing a sign, no such polynomial exists.
-/

namespace OMA.S_mo_423530

open Module Matrix MvPolynomial

noncomputable def transition {n : ℕ} (a : Fin (n+1) → ℤ) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  Matrix.of fun i j => if i = 0 then (if j = 0 then 1 else 0)
    else if i ≤ j then (a (j-i) : ℂ) else 0

def coeffSym {n : ℕ} (P : MvPolynomial (Fin n) ℂ) : Prop :=
  ∀ (z : Fin n → ℂ) (σ : Equiv.Perm (Fin n)), eval (z ∘ σ) P = eval z P

theorem main :
    (∀ (n : ℕ) (M : Type) [AddCommGroup M] (b : Basis (Fin (n+1)) ℤ M)
      (O : AddSubgroup M) (d : Basis (Fin (n+1)) ℤ O)
      (a : Fin (n+1) → ℤ) (z : Fin (n+1) → ℂ)
      (E : Matrix (Fin (n+1)) (Fin (n+1)) ℂ), E.det ≠ 0 →
      E * (Int.castRingHom ℂ).mapMatrix (b.toMatrix (fun i => (d i : M))) =
        vandermonde z * transition a →
      (O.index : ℂ)^2 =
        (((a 0 : ℂ)^n * (∏ i, ∏ j ∈ Finset.Ioi i, (z j-z i))) / E.det)^2) ∧
    ∀ n : ℕ, 2 ≤ n → ∀ E : Matrix (Fin n) (Fin n) ℂ, E.det ≠ 0 →
      ¬ ∃ P : MvPolynomial (Fin n) ℂ, coeffSym P ∧
        ∀ x : Fin n → ℤ, let z := E.mulVec (fun i => (x i : ℂ))
                         Function.Injective z →
                         (eval z P)^2 = ((vandermonde z).det / E.det)^2 := by
  sorry

end OMA.S_mo_423530
