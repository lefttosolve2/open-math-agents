import OMAStatements.S_mo_154835
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

open MeasureTheory
open OMA.S_mo_154835 (E)

theorem OMA.solution : type_of% @OMA.S_mo_154835.main := by
  intro n D hD μ ν _ _ hmap
  apply Measure.ext_of_charFun
  funext v
  refine hD.induction ?_ (isClosed_eq continuous_charFun continuous_charFun) v
  rintro _ ⟨w, hw, r, rfl⟩
  -- The characteristic function of a projection gives the values on its frequency line.
  have slice (ρ : Measure (E n)) :
      charFun (ρ.map (fun x => inner ℝ x w)) r = charFun ρ (r • w) := by
    rw [charFun_apply_real, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
    simp only [real_inner_smul_right, Complex.ofReal_mul]
  calc
    charFun μ (r • w) = charFun (μ.map (fun x => inner ℝ x w)) r := (slice μ).symm
    _ = charFun (ν.map (fun x => inner ℝ x w)) r := by rw [hmap w hw]
    _ = charFun ν (r • w) := slice ν
