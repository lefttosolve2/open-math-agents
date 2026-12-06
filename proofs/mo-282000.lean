import OMAStatements.S_mo_282000
import Mathlib

/-!
# Proof of MathOverflow 282000 (2×2 rank-one matrix criterion)

Proves `OMA.S_mo_282000.main`: over any field `K`, `a * d = b * c` holds if and only if
there exist `p q r s : K` with `a = p * r`, `b = p * s`, `c = q * r`, `d = q * s`.
-/

namespace OMA.P_mo_282000

private lemma main_proof :
    ∀ (K : Type*) [Field K] (a b c d : K),
      a * d = b * c ↔ ∃ p q r s : K, a = p * r ∧ b = p * s ∧ c = q * r ∧ d = q * s := by
  intro K _ a b c d
  constructor
  · intro had
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · exact ⟨0, 1, c, d, by simp [ha], by simp [hb], by simp, by simp⟩
      · refine ⟨1, d / b, a, b, by simp, by simp, ?_, ?_⟩
        · rw [ha, zero_mul] at had
          have hc : c = 0 := (mul_eq_zero.1 had.symm).resolve_left hb
          simp [ha, hc]
        · field_simp [hb]
    · refine ⟨1, c / a, a, b, by simp, by simp, ?_, ?_⟩
      · field_simp [ha]
      · calc
          d = (a * d) / a := by field_simp [ha]
          _ = (b * c) / a := by rw [had]
          _ = (c / a) * b := by ring
  · rintro ⟨p, q, r, s, rfl, rfl, rfl, rfl⟩
    ring

end OMA.P_mo_282000

/-- Affirmative proof of `OMA.S_mo_282000.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_282000.main := OMA.P_mo_282000.main_proof
