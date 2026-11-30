import Mathlib

/-!
# What finite simple groups we can obtain using octonions?

Source: https://mathoverflow.net/questions/270781
Credit: @xdaybreakerx

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_mo_270781

abbrev Quaternion (K : Type*) := Fin 2 → Fin 2 → K

abbrev Octonion (K : Type*) := Quaternion K × Quaternion K

def quaternionMul [Field K] (x y : Quaternion K) : Quaternion K :=
  fun i j => ∑ k : Fin 2, x i k * y k j

def quaternionConj [Neg K] (x : Quaternion K) : Quaternion K :=
  fun i j =>
    if i.val = 0 then
      if j.val = 0 then x 1 1 else -x 0 1
    else if j.val = 0 then -x 1 0 else x 0 0

def quaternionZero [Zero K] : Quaternion K := fun _ _ => 0

def quaternionOne [Zero K] [One K] : Quaternion K :=
  fun i j => if i = j then 1 else 0

def quaternionAdd [Add K] (x y : Quaternion K) : Quaternion K :=
  fun i j => x i j + y i j

def quaternionSub [Sub K] (x y : Quaternion K) : Quaternion K :=
  fun i j => x i j - y i j

def quaternionNeg [Neg K] (x : Quaternion K) : Quaternion K :=
  fun i j => -x i j

def octonionMul [Field K] (x y : Octonion K) : Octonion K :=
  (quaternionSub (quaternionMul x.1 y.1)
      (quaternionMul (quaternionConj y.2) x.2),
    quaternionAdd (quaternionMul y.2 x.1)
      (quaternionMul x.2 (quaternionConj y.1)))

def octonionConj [Neg K] (x : Octonion K) : Octonion K :=
  (quaternionConj x.1, quaternionNeg x.2)

def octonionNeg [Neg K] (x : Octonion K) : Octonion K :=
  (quaternionNeg x.1, quaternionNeg x.2)

def octonionOne [Zero K] [One K] : Octonion K :=
  (quaternionOne, quaternionZero)

def IsImaginary [Field K] (x : Octonion K) : Prop :=
  octonionMul x (octonionConj x) = octonionOne ∧
    octonionConj x = octonionNeg x ∧ x ≠ octonionOne

def IsPerpendicular [Field K] (x y : Octonion K) : Prop :=
  IsImaginary (octonionMul x y)

noncomputable def perpendicularImaginaryCount
    [Field K] [Fintype K] (u : Octonion K) : ℕ := by
  classical
  exact Fintype.card {v : Octonion K // IsImaginary v ∧ IsPerpendicular u v}

/-!
The source explicitly conjectures the count of perpendicular imaginary elements
to a fixed imaginary element. We use its parenthetical characterization
"product is imaginary" and the standard split Cayley-Dickson model over a finite
field, with the quaternion algebra represented by 2-by-2 matrices and adjugate
conjugation.
-/
theorem main :
    ∀ (K : Type*) [Field K] [Fintype K] [Nontrivial K],
      ∀ u : Octonion K, IsImaginary u →
        (perpendicularImaginaryCount u : ℤ) =
          if Even (Fintype.card K) then
            (Fintype.card K : ℤ) ^ 5 - 2
          else
            (Fintype.card K : ℤ) ^ 5 +
              (-1 : ℤ) ^ ((Fintype.card K + 1) / 2) *
                (Fintype.card K : ℤ) ^ 2 := by
  sorry

end OMA.S_mo_270781

