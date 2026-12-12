import OMAStatements.S_mo_453867
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

open Filter Topology
open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_mo_453867.main := by
  intro V E D X _ _ _ _ _ _ _ K I J A val P δ f k c L b hk small src inv reg zero lead
  let T (u : V) := K (f+k • u)
  have hc : ContractingWith (⟨k*‖K‖,by positivity⟩ : ℝ≥0) T := by
    refine ⟨small,lipschitzWith_iff_norm_sub_le.mpr ?_⟩
    intro x y
    unfold T
    rw [← map_sub,add_sub_add_left_eq_sub,← smul_sub]
    apply (K.le_opNorm _).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hk]
    change ‖K‖ * (k * ‖x-y‖) ≤ k*‖K‖*‖x-y‖
    exact le_of_eq (by ring)
  let v := ContractingWith.fixedPoint T hc
  have fix : K (f+k • v) = v := hc.fixedPoint_isFixedPt
  obtain ⟨d,h⟩ := reg v
  refine ⟨P + I v,?_,⟨d,?_⟩,?_⟩
  · have eq := inv (f+k • v)
    rw [fix,map_add,map_smul] at eq
    rw [map_add,src,eq]
    abel
  · simp only [map_add,Pi.add_apply,add_sub_cancel_left]; exact h
  · have ht := lead.add (h.mul zero)
    simpa only [map_add,Pi.add_apply,add_mul,div_eq_mul_inv,mul_zero,add_zero] using ht
