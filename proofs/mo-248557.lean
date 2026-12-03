import OMAStatements.S_mo_248557
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_248557.main := by
  intro X _ p q a b ha hb
  refine ⟨?_, ?_⟩
  · intro x y
    have h1 := dist_triangle p x q
    have h2 := dist_triangle x y q
    have h3 : dist p x = dist x p := dist_comm p x
    have hm : 0 ≤ min a b := le_min ha hb
    have hma : min a b ≤ a := min_le_left a b
    have hmb : min a b ≤ b := min_le_right a b
    have e1 : min a b * dist p q ≤ min a b * (dist x y + (dist x p + dist y q)) :=
      mul_le_mul_of_nonneg_left (by linarith) hm
    have e2 : min a b * dist x y ≤ a * dist x y :=
      mul_le_mul_of_nonneg_right hma dist_nonneg
    have e3 : min a b * (dist x p + dist y q) ≤ b * (dist x p + dist y q) :=
      mul_le_mul_of_nonneg_right hmb (add_nonneg dist_nonneg dist_nonneg)
    nlinarith
  · rcases le_total a b with h | h
    · refine ⟨p, q, ?_⟩
      simp [min_eq_left h]
    · refine ⟨p, p, ?_⟩
      simp [min_eq_right h]
