import OMAStatements.S_mo_430750
import Mathlib

open OMA.S_mo_430750

theorem OMA.solution : type_of% @OMA.S_mo_430750.main := by
  constructor
  · intro W X Y _ _ f g h hh hc
    obtain ⟨_, A, B, hA, _, hbound⟩ := hh
    obtain ⟨C, hclose⟩ := hc
    refine ⟨A*C+B, fun x => ?_⟩
    exact (hbound (f x) (g x)).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left (hclose x) (zero_le_one.trans hA)) B)
  · have hconst : CoarseLipschitz (fun _ : ℝ => (0 : ℝ)) := by
      exact ⟨1, 0, le_rfl, le_rfl, fun x y => by simpa using (dist_nonneg : 0 ≤ dist x y)⟩
    refine ⟨id, fun _ => 0, fun _ => 0, ?_, hconst, hconst, ?_, ?_⟩
    · exact ⟨1, 0, le_rfl, le_rfl, fun x y => by simp⟩
    · exact ⟨0, fun x => by simp⟩
    · rintro ⟨C, hC⟩
      have hb := hC (|C| + 1)
      simp [Real.dist_eq, abs_of_nonneg (by positivity : 0 ≤ |C|+1)] at hb
      linarith [le_abs_self C]
