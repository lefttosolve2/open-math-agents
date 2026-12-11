import Mathlib

/-!
# Ordinary double points of the Dwork quintic pencil

Peter Miller, The link of a singular quintic hypersurface in CP^4.
https://mathoverflow.net/questions/26276

The coefficient of the product is c. The chart where the fifth homogeneous
coordinate is 1 suffices: permutation symmetry covers all charts, and every
singular point in each chart has all coordinates nonzero. The nonsingular
complex Hessian is the ordinary double point criterion used in the answer.
The singular coefficient condition also resolves the sign of the product term.
-/

open scoped BigOperators

namespace OMA.S_mo_26276

def quintic (c : ℂ) (a : Fin 4 → ℂ) : ℂ :=
  1 + (∑ i, a i ^ 5) + c * ∏ i, a i

def quinticPartial (c : ℂ) (a : Fin 4 → ℂ) (i : Fin 4) : ℂ :=
  5 * a i ^ 4 + c * ∏ j ∈ Finset.univ.erase i, a j

def hessian (c : ℂ) (a : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j => if i = j then 20 * a i ^ 3
    else c * ∏ k ∈ (Finset.univ.erase i).erase j, a k

def IsSingular (c : ℂ) (a : Fin 4 → ℂ) : Prop :=
  quintic c a = 0 ∧ ∀ i, quinticPartial c a i = 0

theorem main :
    (∀ c a, IsSingular c a → (∀ i, a i ≠ 0) ∧ (hessian c a).det ≠ 0) ∧
    ∀ c, Nat.card {a // IsSingular c a} =
      if c ^ 5 = (-5 : ℂ) ^ 5 then 125 else 0 := by
  sorry

end OMA.S_mo_26276
