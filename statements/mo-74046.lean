import Mathlib

/-!
# Existence of certain sequences defined by matrices which are quasi-isometric to $\mathbb R^d$.

Source: https://mathoverflow.net/questions/74046
Credit: @bufoproover

For a positive integer $d$ and a list of real $d \times d$ matrices
$A_1,\ldots,A_k$, let $S(A_1,\ldots,A_k)$ consist of the points
$n^{1/d} A_1^n \cdots A_k^n V$ for $n \in \mathbb N$, where
$V=(1,0,\ldots,0)^t$ and $n^{1/d}$ is a real power. The natural numbers
include zero. The count $k$ is nonnegative, with the identity matrix as the
empty product. Matrix rows, columns, and list positions are indexed from
zero in Lean; the matrix factors are multiplied in list order from left
to right before the product acts on the first coordinate vector $V$.

Is it true that for every $d \geq 1$ there are a count $k$ and $k$ orthogonal
matrices such that $S(A_1,\ldots,A_k)$ is quasi-isometric to $\mathbb R^d$?
Orthogonality means $A_i^t A_i=I$. Here quasi-isometric means only that
there is one real radius $B$ such that the open Euclidean balls of radius
$B$ centered at the points of $S$ cover $\mathbb R^d$.

The source gives $k=1$ examples in dimensions one and two: $-1$ in dimension
one and a rotation by $2\pi/\tau$ in dimension two, where
$\tau=(1+\sqrt{5})/2$ or another irrational with bounded continued-fraction
coefficients. It identifies dimension three as the first unsettled case
and notes that $k=1$ is impossible for $d\geq 3$.
-/

namespace OMA.S_mo_74046

theorem main :
    ∀ (d : ℕ) (hd : 0 < d),
      ∃ (k : ℕ) (A : Fin k → Matrix (Fin d) (Fin d) ℝ),
        (∀ i, (A i).transpose * A i = 1) ∧
          ∃ B : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), ∃ n : ℕ,
            dist x
              (Real.rpow (n : ℝ) (1 / (d : ℝ)) •
                WithLp.toLp 2
                  (Matrix.mulVec (List.ofFn (fun i : Fin k => A i ^ n)).prod
                    (Pi.single (M := fun _ : Fin d => ℝ) ⟨0, hd⟩ 1))) < B := by
  sorry

end OMA.S_mo_74046
