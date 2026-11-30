import Mathlib

/-!
# A congruence-subgroup calculation modulo four
For the 2-adic congruence subgroup Γ₁ in the question, its reduction modulo
4 consists of matrices of the form I + 2A. Any two such matrices commute
modulo 4. This verifies the inclusion Γ₁′ ⊆ Γ₂ after reduction modulo 4;
it does not determine Γ₁′.

Source: https://mathoverflow.net/questions/434128
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_434128

theorem main : ∀ A B : Matrix (Fin 2) (Fin 2) (ZMod 4),
    (1 + 2 • A) * (1 + 2 • B) = (1 + 2 • B) * (1 + 2 • A) := by sorry

end OMA.S_mo_434128