import Mathlib

/-!
# Reconstructing a Sanov word from its action on a vector

MathOverflow question 418964, problem 2. We take the generators e₁₂(2)
and e₂₁(2) named in answer 419473. An element of the free group on two
letters is identified with its unique reduced word. The proposed recovery
takes a nonzero input vector and its distinct image.
https://mathoverflow.net/questions/418964
-/

namespace OMA.S_mo_418964

open Matrix

def generator : Bool → SpecialLinearGroup (Fin 2) ℤ
  | true => ⟨!![1, 0; 2, 1], by decide⟩
  | false => ⟨!![1, 2; 0, 1], by decide⟩

def act (w : FreeGroup Bool) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  Matrix.mulVec ((FreeGroup.lift generator w : Matrix (Fin 2) (Fin 2) ℤ).map
    (Int.castRingHom ℝ)) x

theorem main :
    ∃ recover : (Fin 2 → ℝ) → (Fin 2 → ℝ) → FreeGroup Bool,
      ∀ (w : FreeGroup Bool) (x : Fin 2 → ℝ),
        x ≠ 0 → act w x ≠ x → recover x (act w x) = w := by
  sorry

end OMA.S_mo_418964
