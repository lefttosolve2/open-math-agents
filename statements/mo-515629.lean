import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Taylor expansion in the second unitary by block compression

Source: https://mathoverflow.net/questions/515629
Credit: Math Guy (question), @siddsg7 (proof). Related statement proposal #187452.

Use the very Fourier basis of the question, grouping by the second
index. Write E for the first-coordinate space ℓ²(ℤ), e for its usual
basis and D(n)e_j = exp(2πiθnj)e_j. A block from level k to level j is
A(j-k) D(j-k). Indeed this holds for the monomials U^m V^n, and the
matrix-entry relations pass to the weak-* closure. The entries of A(n)
are α_{r-s,n}. They define bounded operators since these are single
blocks composed with unitaries. For analytic elements they are lower
triangular Laurent matrices, exactly the analytic multipliers in U.

The finite-section bound below is the operator bound squared, tested
on all finitely supported inputs and all finite output windows. Bounded
matrices of this form are in the rotation von Neumann algebra by the
usual Fourier description (equivalently they commute with the right
regular unitaries). The proof works for any unitary action D, so no
rationality or small-divisor condition on θ is needed.

A term with A(n) in position n means precisely A(n)V^n. Right
multiplication by V shifts the coefficient list to the right. Replace
evaluation at V=0 by retaining only the diagonal blocks. No substitution
into a unitary or its inverse is involved.

The last estimate is trace-L² convergence: put x = e_0 and take the
supremum over all output windows. In fact it holds on every input in
a single column. We do not assert operator-norm convergence of raw
Taylor partial sums.
-/

namespace OMA.S_mo_515629
open scoped InnerProductSpace
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

abbrev Series (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] :=
  ℤ → F →L[ℂ] F

def Bounds (D : ℤ → E ≃ₗᵢ[ℂ] E) (A : Series E) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ (S T : Finset ℤ) (x : ℤ → E),
    (∑ j ∈ T, ‖∑ k ∈ S, A (j-k) (D (j-k) (x k))‖^2) ≤ C * ∑ k ∈ S, ‖x k‖^2

def Analytic (e : ℤ → E) (A : Series E) : Prop :=
  (∀ n, n < 0 → A n = 0) ∧
  ∀ n i j : ℤ, ⟪e i, A n (e j)⟫_ℂ =
    if i < j then 0 else ⟪e (i-j), A n (e 0)⟫_ℂ

def termAt (B : E →L[ℂ] E) (n : ℤ) : Series E :=
  fun m => if m = n then B else 0

def divStep (A : Series E) : Series E :=
  fun n => (A - termAt (A 0) 0) (n+1)

def poly (B : ℕ → E →L[ℂ] E) (N : ℕ) : Series E :=
  ∑ n ∈ Finset.range N, termAt (B n) n

def Claim : Prop :=
  ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (e : ℤ → F) (D : ℤ → F ≃ₗᵢ[ℂ] F)
    (_ : ∀ x, D 0 x = x) (_ : ∀ i j x, D (i+j) x = D i (D j x))
    (A : Series F) (C : ℝ), Bounds D A C → Analytic e A →
    ∃ B : ℕ → F →L[ℂ] F, ∃ g : ℕ → Series F,
      g 0 = A ∧ (∀ n, g (n+1) = divStep (g n)) ∧
      (∀ n, Analytic e (g n) ∧ (∃ c, Bounds D (g n) c) ∧
        B n = g n 0 ∧ B n = A (n : ℤ) ∧
        Analytic e (termAt (B n) 0) ∧ Bounds D (termAt (B n) 0) C) ∧
      (∀ N j, A j = poly B N j + g N (j - (N:ℤ))) ∧
      (∀ b : ℕ → F →L[ℂ] F, (∀ n : ℕ, poly b (n+1) n = A n) → b = B) ∧
      ∀ (x : F) (ε : ℝ), 0 < ε → ∃ N : ℕ, ∀ M : ℕ, N ≤ M → ∀ T : Finset ℤ,
        (∑ j ∈ T, ‖(A - poly B M) j (D j x)‖ ^ 2) < ε

theorem main : Claim := by
  sorry
end
end OMA.S_mo_515629
