import OMAStatements.S_mo_410564
import Mathlib

namespace OMA.P_mo_410564
open Pointwise

/-- The concrete sets `{0,1,3}` have difference-set cardinality 7 and sumset cardinality 6. -/
def A : Finset ℤ := {0, 1, 3}

lemma hAcard : A.card = 3 := by decide +kernel
lemma hsubcard : (A - A).card = 7 := by decide +kernel
lemma haddcard : (A + A).card = 6 := by decide +kernel

end OMA.P_mo_410564

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_410564.main) := by
  intro h
  have hh := h ℤ OMA.P_mo_410564.A OMA.P_mo_410564.A
    (by simp [OMA.P_mo_410564.A]) (by simp [OMA.P_mo_410564.A])
  rw [show OMA.P_mo_410564.A ∪ OMA.P_mo_410564.A = OMA.P_mo_410564.A by simp,
      OMA.P_mo_410564.hsubcard, OMA.P_mo_410564.haddcard,
      OMA.P_mo_410564.hAcard] at hh
  have hlog : Real.log ((7 : ℝ) / 3) ≤ Real.log 2 := by
    convert hh using 1 <;> norm_num
  have hlt : (2 : ℝ) < 7 / 3 := by norm_num
  have hlog' := Real.strictMonoOn_log (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (7 / 3 : ℝ) ∈ Set.Ioi 0 by norm_num) hlt
  linarith
