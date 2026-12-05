import Mathlib

/-!
# Lie brackets and commutators for the BCH group

Source: https://mathoverflow.net/questions/386764 (57Jimmy).
Credit: @deepqntm

For a finite-dimensional nilpotent Lie algebra over an algebraically closed
field of characteristic zero, the question asks whether three conditions
are equivalent. Triple Lie brackets vanish, every BCH group commutator
equals the corresponding Lie bracket, and triple BCH group commutators vanish.
-/

namespace OMA.S_mo_386764

universe u v

variable {K : Type u} [Field K] {L : Type v} [LieRing L] [LieAlgebra K L]

/-- Bracket a word from the right, with a singleton representing its letter. -/
def rightBracket : List L → L
  | [] => 0
  | [x] => x
  | x :: y :: rest => ⁅x, rightBracket (y :: rest)⁆

/-- Dynkin's formula for the BCH product truncated at the nilpotency class.
For degree `d`, a term with `m` blocks has word
`x^r₁ y^s₁ ⋯ x^rₘ y^sₘ` and coefficient
`(-1)^(m-1) / (m * d * ∏ i, (rᵢ!) * (sᵢ!))`. The exponents denote repetitions. -/
noncomputable def bch (x y : L) : L :=
  ∑ d ∈ Finset.Icc 1 (LieModule.nilpotencyLength L L),
    ∑ m ∈ Finset.Icc 1 d,
      ∑ blocks : Fin m → Fin (d + 1) × Fin (d + 1),
        if (∀ i, 0 < (blocks i).1.val + (blocks i).2.val) ∧
            (∑ i, ((blocks i).1.val + (blocks i).2.val)) = d then
          let factorials : K :=
            ∏ i, ((Nat.factorial (blocks i).1.val : K) * (Nat.factorial (blocks i).2.val : K))
          let word := (List.ofFn blocks).flatMap fun b =>
            List.replicate b.1.val x ++ List.replicate b.2.val y
          ((-1 : K) ^ (m - 1) / ((m : K) * (d : K) * factorials)) • rightBracket word
        else 0

/-- The commutator in the BCH group, whose inverse is negation. -/
noncomputable def bchCommutator (x y : L) : L :=
  bch (K := K) (bch (K := K) x y) (bch (K := K) (-x) (-y))

theorem main :
    ∀ (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
      (L : Type v) [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
      [LieRing.IsNilpotent L],
      let lieClassAtMostTwo := ∀ x y z : L, ⁅x, ⁅y, z⁆⁆ = 0
      let commutatorEqualsBracket := ∀ x y : L, bchCommutator (K := K) x y = ⁅x, y⁆
      let groupClassAtMostTwo :=
        ∀ x y z : L, bchCommutator (K := K) x (bchCommutator (K := K) y z) = 0
      (lieClassAtMostTwo ↔ commutatorEqualsBracket) ∧
        (lieClassAtMostTwo ↔ groupClassAtMostTwo) := by
  sorry

end OMA.S_mo_386764
