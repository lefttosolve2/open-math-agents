import OMAStatements.S_mo_234100
import Mathlib

/-!
# Proof of MathOverflow 234100 (Positive representatives of zero modulo p)

Proves `OMA.S_mo_234100.main`: for any `p > 1`, no integer `a` with `1 ≤ a ≤ B < p`
satisfies `(a : ZMod p) = 0`, whereas `(p : ZMod p) = 0` and `(1 : ZMod p) ≠ 0`.
-/

namespace OMA.P_mo_234100

private lemma main_proof :
    ∀ p : ℕ, 1 < p →
      (∀ B : ℕ, B < p → ¬ ∃ a : ℕ, 1 ≤ a ∧ a ≤ B ∧ (a : ZMod p) = 0) ∧
      (p : ZMod p) = 0 ∧ (1 : ZMod p) ≠ 0 := by
  intro p hp
  refine ⟨?_, ZMod.natCast_self p, ?_⟩
  · intro B hB ⟨a, ha1, haB, ha0⟩
    have hdvd : p ∣ a := (ZMod.natCast_eq_zero_iff a p).1 ha0
    exact Nat.not_dvd_of_pos_of_lt ha1 (lt_of_le_of_lt haB hB) hdvd
  · intro h1
    rw [← Nat.cast_one, ZMod.natCast_eq_zero_iff] at h1
    exact (Nat.le_of_dvd Nat.one_pos h1).not_gt hp

end OMA.P_mo_234100

/-- Affirmative proof of `OMA.S_mo_234100.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_234100.main := OMA.P_mo_234100.main_proof
