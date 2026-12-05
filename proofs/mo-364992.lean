import OMAStatements.S_mo_364992
open OMA.S_mo_364992
namespace OMAAux_S_mo_364992

theorem main_aux : ∀ (d x y : ℝ) (hd : 0 < d) (hd' : d < 2),
    0 < Real.sqrt (1-d^2/4) ∧
    ((x^2+y^2=1 ∧ (x-d)^2+y^2=1) ↔
      x=d/2 ∧ (y=Real.sqrt (1-d^2/4) ∨ y= -Real.sqrt (1-d^2/4)))  := by
  intro d x y hd hd'
  have pos : 0 < 1 - d^2/4 := by nlinarith
  have sq : Real.sqrt (1-d^2/4) ^ 2 = 1 - d^2/4 := Real.sq_sqrt pos.le
  refine ⟨Real.sqrt_pos.mpr pos, ?_, ?_⟩
  · rintro ⟨h1, h2⟩
    have hx : x = d/2 := by
      have : d * (2 * x - d) = 0 := by linear_combination h1 - h2
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hd.ne'
      · linarith
    refine ⟨hx, sq_eq_sq_iff_eq_or_eq_neg.mp ?_⟩
    rw [sq]
    rw [hx] at h1
    linear_combination h1
  · rintro ⟨hx, hy⟩
    have y2 : y^2 = 1 - d^2/4 := by
      rw [← sq]
      exact sq_eq_sq_iff_eq_or_eq_neg.mpr hy
    rw [hx]
    constructor <;> linear_combination y2
end OMAAux_S_mo_364992

theorem OMA.solution : type_of% @OMA.S_mo_364992.main := by exact @OMAAux_S_mo_364992.main_aux
