import Mathlib

open scoped BigOperators

namespace OMA.S_mo_265360

def modRows {n q : ℕ} (d : Fin n → ℕ) (hd : ∀ i, d i ∣ q)
    (A : Matrix (Fin n) (Fin n) ℤ) :
    (Fin n → ZMod q) →+ (∀ i, ZMod (d i)) where
  toFun x i := ∑ j, (A i j : ZMod (d i)) * ZMod.castHom (hd i) (ZMod (d i)) (x j)
  map_zero' := by ext i; simp
  map_add' x y := by
    ext i
    simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]

def reduce {n : ℕ} (q : ℕ) : (Fin n → ℤ) →+ (Fin n → ZMod q) where
  toFun x i := x i
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp

def solutionLattice {n q : ℕ} (d : Fin n → ℕ) (hd : ∀ i, d i ∣ q)
    (A : Matrix (Fin n) (Fin n) ℤ) : Submodule ℤ (Fin n → ℤ) :=
  ((modRows d hd A).ker.comap (reduce q)).toIntSubmodule

/-- For arbitrary positive common modulus q, the number of solutions is
q^n divided by the product of the absolute Smith diagonal coefficients
of the integer lattice cut out by the mixed row congruences. -/
theorem main :
    ∀ (n q : ℕ) [NeZero q] (d : Fin n → ℕ) (hd : ∀ i, d i ∣ q)
      (A : Matrix (Fin n) (Fin n) ℤ),
      let L := solutionLattice d hd A
      let snf := L.smithNormalForm (Pi.basisFun ℤ (Fin n))
      (∀ x : Fin n → ℤ, x ∈ L ↔ ∀ i, (d i : ℤ) ∣ ∑ j, A i j * x j) ∧
      snf.1 = n ∧
      Nat.card {x : Fin n → ZMod q // modRows d hd A x = 0} =
        q ^ n / ∏ i : Fin snf.1, (snf.2.a i).natAbs := by
  sorry

end OMA.S_mo_265360
