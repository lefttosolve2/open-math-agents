import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Abel

namespace OMA.S_mo_467718

abbrev K := ZMod 2

/--
On the coefficient grid of the ordinary tensor product, the differential is
epsilon times the sum of the shifts in the two factors. Indices enumerate
the terms in the order of the differentials, starting at zero.
-/
def gridDiff (n : ℕ) :
    (Fin (n + 1) → Fin (n + 1) → K) →ₗ[K]
      (Fin (n + 1) → Fin (n + 1) → K) where
  toFun f x y :=
    (if hx : 0 < x.val then f ⟨x.val - 1, by omega⟩ y else 0) +
    (if hy : 0 < y.val then f x ⟨y.val - 1, by omega⟩ else 0)
  map_add' f g := by
    ext x y
    dsimp
    split_ifs <;> abel
  map_smul' a f := by
    ext x y
    dsimp
    split_ifs <;> simp [mul_add]

/-- In the periodic tensor product both maps are epsilon times the
two-by-two matrix of ones. Unfolding retains one block in each degree. -/
def periodicDiff (n : ℕ) :
    (Fin (n + 1) → K × K) →ₗ[K] (Fin (n + 1) → K × K) where
  toFun f x := if hx : 0 < x.val then
    let v := f ⟨x.val - 1, by omega⟩
    (v.1 + v.2, v.1 + v.2)
  else (0, 0)
  map_add' f g := by
    funext x
    apply Prod.ext <;> dsimp <;> split_ifs <;> first | rfl | exact add_add_add_comm _ _ _ _
  map_smul' a f := by
    ext x <;> dsimp <;> split_ifs <;> simp [mul_add]

/-- Write coefficients over the dual numbers as pairs of vectors using the
basis 1, epsilon. Multiplication by epsilon times D sends (u,v) to (0,Du). -/
def epsilonDiff {V : Type} [AddCommGroup V] [Module K V] (d : V →ₗ[K] V) :
    (V × V) →ₗ[K] (V × V) where
  toFun v := (0, d v.1)
  map_add' v w := by simp
  map_smul' a v := by simp

/-- The dimension of all the homology of the square-zero differential.
Its range is contained in its kernel since applying it twice is zero. -/
noncomputable def homologySize {V : Type} [AddCommGroup V] [Module K V]
    (d : V →ₗ[K] V) : ℕ :=
  Module.finrank K (epsilonDiff d).ker - Module.finrank K (epsilonDiff d).range

/--
Counterexample to the asymptotic inequality in MathOverflow 467718.
Use the rank-one free complex in each parity over the dual numbers over
the field of two elements, with both differentials multiplication by epsilon.
At i repetitions the ordinary and periodic constructions have the respective
coordinate differentials encoded by gridDiff and periodicDiff with 2i terms
in each unfolded factor. Characteristic two makes both tensor signs agree.
No fixed additive correction B suffices for the proposed inequality.
-/
theorem main :
    ∀ B i : ℕ, B + 2 ≤ i →
      homologySize (gridDiff (2 * i - 1)) + B <
        i * homologySize (periodicDiff (2 * i - 1)) := by
  sorry

end OMA.S_mo_467718
