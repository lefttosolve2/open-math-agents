import OMAStatements.S_mo_427816
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_427816.main := by
  intro K _ _ p
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    exact ⟨a + b, by simp [ha, hb]⟩
  | monomial n c =>
    refine ⟨Polynomial.monomial (n+1) (c / (n+1)), ?_⟩
    rw [Polynomial.derivative_monomial]
    congr 1
    have : ((n:K)+1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    push_cast
    field_simp
