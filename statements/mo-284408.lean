import Mathlib

/-!
# Rationality of extremal rotation numbers for words in two generators

MathOverflow 284408 asks about Conjectures 4.4 and 4.5 in Calegari and Walker,
*Ziggurats and rotation numbers*, §4.2 (https://arxiv.org/abs/1110.0080).
Source: https://mathoverflow.net/questions/284408
Credit: Mateusz Jacniacki (@zggf-zggf)

The two generators of the free group are indexed by false and true.
-/

namespace OMA.S_mo_284408

/-- Translation numbers of the word under representations whose two generator
images meet the given separate constraints. -/
def wordValues (w : FreeGroup Bool) (P Q : CircleDeg1Liftˣ → Prop) : Set ℝ :=
  {t | ∃ ρ : FreeGroup Bool →* CircleDeg1Liftˣ,
    P (ρ (FreeGroup.of false)) ∧ Q (ρ (FreeGroup.of true)) ∧
    (ρ w).val.translationNumber = t}

/-- The lift of rigid rotation through r turns is translation by r. -/
def conjugateToRotation (r : ℝ) (f : CircleDeg1Liftˣ) : Prop :=
  IsConj f (CircleDeg1Lift.translate (Multiplicative.ofAdd r))

/-- For rational generator parameters, both the supremum with prescribed
rotation conjugacy classes and the supremum with prescribed translation
numbers are rational. -/
theorem main : ∀ (w : FreeGroup Bool) (r s : ℚ),
    (∃ q : ℚ, IsLUB (wordValues w (conjugateToRotation r) (conjugateToRotation s)) (q : ℝ)) ∧
    (∃ q : ℚ, IsLUB (wordValues w (fun f => f.val.translationNumber = (r : ℝ))
      (fun f => f.val.translationNumber = (s : ℝ))) (q : ℝ)) := by
  sorry

end OMA.S_mo_284408
