import OMAStatements.S_mo_286246
import Mathlib
open OMA.S_mo_286246

theorem OMA.solution : type_of% @OMA.S_mo_286246.main := by
  refine ⟨by unfold shear; fun_prop, Function.bijective_iff_has_inverse.2 ⟨fun p => (p.1, p.2 - p.1 ^ 2), fun p => by simp [shear], fun p => by simp [shear]⟩, fun p a b h => congrArg Prod.fst h, fun c t => ?_, fun c t => ?_, fun p _ ⟨a, e⟩ => e ▸ rfl, fun c t f g hf hg => ⟨Prod.ext rfl ?_, sub_self _⟩⟩
  · convert (hasDerivAt_id t).prodMk ((hasDerivAt_pow 2 t).const_add c) using 1 <;> simp [leaf, shear, anchor] <;> rfl
  · simpa [leaf, shear, anchor] using (hasDerivAt_const t (1 : ℝ)).prodMk ((hasDerivAt_id t).const_mul (2 : ℝ))
  simp [push, anchor, leaf, shear, vbr, br]
  rw [deriv_fun_mul (differentiableAt_fun_id.const_mul 2) hg, deriv_fun_mul (differentiableAt_fun_id.const_mul 2) hf]
  simp
  ring
