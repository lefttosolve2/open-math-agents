import OMAStatements.S_mo_364992
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_364992.main := by
  intro d x y hd hd'
  have hq : 0 < 1 - d^2/4 := by nlinarith
  have hs2 : Real.sqrt (1 - d^2/4) ^ 2 = 1 - d^2/4 := Real.sq_sqrt hq.le
  refine ⟨Real.sqrt_pos.mpr hq, ?_⟩
  constructor
  · rintro ⟨h1, h2⟩
    have hx : d * (2*x - d) = 0 := by nlinarith
    have hx' : x = d/2 := by
      rcases mul_eq_zero.mp hx with h | h
      · exact absurd h hd.ne'
      · linarith
    refine ⟨hx', ?_⟩
    apply eq_or_eq_neg_of_sq_eq_sq
    rw [hs2]
    subst hx'
    nlinarith
  · rintro ⟨rfl, rfl | rfl⟩
    · constructor <;> nlinarith [hs2]
    · constructor <;> nlinarith [hs2]
