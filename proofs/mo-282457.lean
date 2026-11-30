import OMAStatements.S_mo_282457
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

-- Problem: Lemma 2.2 of the Pillai-property paper in degree 2 (MathOverflow 282457)
-- Proof: in ZMod p take m = -(a r + b) / (2a). Then 4a f(m) = (2am + b)^2 - (b^2 - 4ac)
-- = (ar)^2 - (b^2 - 4ac) = 0 and f(m + r) - f(m) = r (2am + ar + b) = 0.

theorem OMA.solution : type_of% @OMA.S_mo_282457.main := by
  intro a b c r p hp ha h6 hd
  haveI := Fact.mk hp
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    apply h6
    have h' : ((2 : ℤ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h'
    exact (h'.trans ⟨3, rfl⟩).mul_right a
  have ha' : (a : ZMod p) ≠ 0 := by
    intro h
    apply h6
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    exact h.mul_left 6
  have hd' : (a : ZMod p) ^ 2 * (r : ZMod p) ^ 2 - ((b : ZMod p) ^ 2 - 4 * a * c) = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hd
    push_cast at this
    exact this
  set m : ZMod p := -(a * r + b) / (2 * a) with hmdef
  have hm : 2 * (a : ZMod p) * m = -(a * r + b) := by
    rw [hmdef]
    field_simp
  have h4 : 4 * (a : ZMod p) * (a * m ^ 2 + b * m + c) = 0 := by
    linear_combination hd' + (2 * (a : ZMod p) * m + b - a * r) * hm
  have hf : (a : ZMod p) * m ^ 2 + b * m + c = 0 := by
    have h4' : (4 * (a : ZMod p)) ≠ 0 := by
      have : (4 : ZMod p) = 2 * 2 := by norm_num
      rw [this]
      exact mul_ne_zero (mul_ne_zero h2 h2) ha'
    exact (mul_eq_zero.1 h4).resolve_left h4'
  refine ⟨(m.val : ℤ), ?_, ?_⟩
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val]
    exact hf
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val]
    linear_combination hf + (r : ZMod p) * hm
