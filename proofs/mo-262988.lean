import OMAStatements.S_mo_262988
import Mathlib.Tactic.Module
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Matrix Set OMA.S_mo_262988
open scoped Matrix.Norms.Elementwise

theorem OMA.solution : type_of% @OMA.S_mo_262988.main := by
  intro n p q hp hq
  have zero : OMA.S_mo_262988.segment p q 0 = p := by simp [OMA.S_mo_262988.segment]
  have one : OMA.S_mo_262988.segment p q 1 = q := by simp [OMA.S_mo_262988.segment]
  have speed (s t : ℝ) : dist (OMA.S_mo_262988.segment p q s) (OMA.S_mo_262988.segment p q t) = |s-t| * dist p q := by
    have e : OMA.S_mo_262988.segment p q s - OMA.S_mo_262988.segment p q t = (s-t) • (q-p) := by
      unfold OMA.S_mo_262988.segment
      module
    rw [dist_eq_norm, e, norm_smul, Real.norm_eq_abs, norm_sub_rev, dist_eq_norm]
  refine ⟨?_, ?_, zero, one, speed, ?_, ?_⟩
  · intro t h
    exact (hp.smul (sub_nonneg.mpr h.2)).add (hq.smul h.1)
  · intro hp' hq' t h
    rcases h.1.eq_or_lt with h0 | h0
    · rw [← h0, zero]
      exact hp'
    rcases h.2.eq_or_lt with h1 | h1
    · rw [h1, one]
      exact hq'
    exact (hp'.smul (sub_pos.mpr h1)).add (hq'.smul h0)
  · have h := speed 0 (1/2)
    rw [zero] at h
    rw [h]
    norm_num
    <;> ring
  · have h := speed (1/2) 1
    rw [one] at h
    rw [h]
    norm_num
    <;> ring
