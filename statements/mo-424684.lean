import Mathlib.Data.Fintype.Card
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Quadratic feasibility via the affine fiber, a field-only pencil test and hardness

Source: https://mathoverflow.net/questions/424684
Credit: @siddsg7. Background: the source comments on elimination and
Schaefer's 1978 dichotomy for Boolean satisfiability.

Allow ordered pairs as columns of A, setting coefficients below the
diagonal to zero for the upper-triangular convention. First solve the
linear problem in the symmetric array Y by Gaussian elimination. Reject
an empty fiber. Parametrize the rest over the input field using r free
parameters. The first equivalence leaves only n³ quadratic equations
in r variables. They have computable coefficients. This gives a decision
and search procedure by standard effective elimination over algebraically
closed fields (external background, also in the source comments).
Recover x by dividing a pivot column by a square root of its diagonal
entry, or take zero for the zero array.

Here is a faster branch independent of any elimination package. For r ≤ 1
write the fiber U+tV (allow V=0). Read each minor as a t²+b t+c.
With no leading term, use one linear equation or check constants.
Otherwise fix any nonzero leading pivot and eliminate t² from every
other row. Either all residual equations vanish, in which case take
any root of the pivot, or test the unique candidate of a nonzero linear
residual. The decision uses only input field operations and equality
tests. After row reduction it needs O(n³) arithmetic with a first-pivot
scan, checking the candidate only once. Search adds at most two square
roots, represented algebraically. The equivalences formalize correctness,
not running time or the general elimination subroutine.

For arbitrary r the last part encodes monotone one-in-three SAT by
sparse rows with one anchor variable. Thus one should not expect a
polynomial time algorithm for all inputs unless P=NP.
-/
namespace OMA.S_mo_424684
noncomputable section
abbrev Arr (n : ℕ) := Fin n → Fin n → ℂ
variable {n m : ℕ}
def outer (x : Fin n → ℂ) : Arr n := fun i j => x i * x j
def fits (A : Fin m → Arr n) (B : Fin m → ℂ) (Y : Arr n) : Prop :=
  (∀ i j, Y i j = Y j i) ∧ ∀ l, ∑ i, ∑ j, A l i j * Y i j = B l
def feasible (A : Fin m → Arr n) (B : Fin m → ℂ) : Prop :=
  ∃ x, fits A B (outer x)

abbrev Ix (n : ℕ) := Fin n × Fin n × Fin n
def pol (U V : Arr n) (k : Ix n) :=
  let d := k.1
  let i := k.2.1
  let j := k.2.2
  U d d * V i j - U i d * V d j

def scan {I : Type} (a b c : I → ℂ) : Prop :=
  let test := fun t : ℂ => ∀ i, a i * t^2 + b i * t + c i = 0
  let lin := fun u v : I → ℂ =>
    (∀ i, u i = 0 ∧ v i = 0) ∨ (∃ i, u i ≠ 0 ∧ test (-v i / u i))
  ((∀ i, a i = 0) ∧ lin b c) ∨
  (∃ k, a k ≠ 0 ∧ lin (fun i => a k * b i - a i * b k)
    (fun i => a k * c i - a i * c k))

def pencil (U V : Arr n) (t : ℂ) : Arr n := fun i j => U i j + t * V i j

def Claim : Prop :=
  (∀ (n m r : ℕ) (A : Fin m → Arr n) (B : Fin m → ℂ)
      (U : Arr n) (V : Fin r → Arr n),
    let Y := fun (t : Fin r → ℂ) i j => U i j + ∑ l, t l * V l i j
    (∀ M, fits A B M ↔ ∃ t, M = Y t) →
    (feasible A B ↔ ∃ t, ∀ k, pol (Y t) (Y t) k = 0)) ∧
  (∀ (n m : ℕ) (A : Fin m → Arr n) (B : Fin m → ℂ) (U V : Arr n),
    (∀ M, fits A B M ↔ ∃ t, M = pencil U V t) →
    (feasible A B ↔ scan (pol V V) (fun i => pol U V i + pol V U i) (pol U U))) ∧
  (∀ (n m : ℕ) (a b c : Fin m → Fin n),
    (∃ v : Fin n → ℂ, (∀ i, v i = 0 ∨ v i = 1) ∧
      ∀ j, v (a j) + v (b j) + v (c j) = 1) ↔
    ∃ (h : ℂ) (x : Fin n → ℂ), h*h = 1 ∧ (∀ i, x i*x i - h*x i = 0) ∧
      ∀ j, h*x (a j) + h*x (b j) + h*x (c j) = 1)
end
theorem main : Claim := by
  sorry
end OMA.S_mo_424684
