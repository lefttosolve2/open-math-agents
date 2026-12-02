import Mathlib

/-! Hell, MathOverflow 176852: finding row-pair spheres in the configuration
space of the colored Tverberg problem.
https://mathoverflow.net/questions/176852

Rows index the given points, colors index the chessboard factors, and columns
index the nonempty blocks of the ordered partition. In a single colorful face
the column assignment is injective within each color. The full join of row
pairs lies in the colorful complex exactly when the choices are distinct in
every row and every Boolean selection is a colorful face. This is the
boundary complex of a cross-polytope, a sphere of dimension rows minus one.

The positive conclusion is sharp for distinct geometric points in any
dimension. The other clauses distinguish the two-column obstruction and
the failure for some labeled faces when repeated point positions are allowed.
The latter family has 2*n+1 rows, n+1 columns and dimension parameter d=1;
placing all rows at one point realizes the displayed face geometrically.
-/

namespace OMA.S_mo_176852
open Finset
variable {R G P K : Type*} [Fintype R] [Fintype G] [Fintype P] [Fintype K]
variable [DecidableEq R] [DecidableEq G] [DecidableEq P] [DecidableEq K]

def fiber (a : R → G) (c : G) := univ.filter (fun i => a i = c)

def localInj (a : R → G) (f : R → P) := ∀ i j, a i = a j → f i = f j → i=j

def sphere (a : R → G) (f g : R → P) := (∀ i, f i≠g i) ∧
  ∀ pick : R → Bool, localInj a (fun i => if pick i then g i else f i)

def isolates (f g : R → P) := ∀ σ : Equiv.Perm P,
  (∀ i, σ (f i)=f i ∨ σ (f i)=g i) → ∀ c, σ c=c

def starColor {V : Type*} : V ⊕ Option V → Option V := Sum.elim some id

def starFace {V : Type*} : V ⊕ Option V → Option V := Sum.elim some (fun _ => none)

theorem main :
    (∀ (rows colors r d : ℕ) (a : Fin rows → Fin colors) (f : Fin rows → Fin r)
      (p : Fin rows → (Fin d → ℝ)) (x : Fin d → ℝ),
      3 ≤ r → localInj a f → Function.Injective p →
      (∀ c, x ∈ convexHull ℝ (p '' {i | f i=c})) →
      ((∃ g, sphere a f g ∧ isolates f g) ↔ ∀ c, 2*(fiber a c).card ≤ r)) ∧
    (∀ (rows colors : ℕ) (a : Fin rows → Fin colors) (f g : Fin rows → Bool),
      sphere a f g → ¬isolates f g) ∧
    (∀ n : ℕ, 3 ≤ n →
      localInj (@starColor (Fin n)) starFace ∧
      (∀ c, 2*(fiber (@starColor (Fin n)) c).card ≤ n+1) ∧
      ¬∃ g, sphere (@starColor (Fin n)) starFace g ∧ isolates starFace g) := by
  sorry

end OMA.S_mo_176852
