import OMAStatements.S_mo_215296
import Mathlib

 theorem OMA.solution : type_of% @OMA.S_mo_215296.main := by
  intro r hr hr1
  have hr0 : 0 ≤ r := le_of_lt hr
  have hsq : r^2 < 1 := by nlinarith
  have hpos : 0 < 1 - r^2 := by nlinarith
  have hplus : ∀ x y : ℝ, x ≠ 0 ∨ y ≠ 0 → 0 < x^2 + 2*r*x*y + y^2 := by
    intro x y hxy
    have hform : x^2 + 2*r*x*y + y^2 = (x + r*y)^2 + (1-r^2)*y^2 := by ring
    rw [hform]
    rcases hxy with hx | hy
    · by_cases hz : x + r*y = 0
      · have hy0 : y ≠ 0 := by
          intro hy0
          apply hx
          nlinarith
        have : 0 < (1-r^2)*y^2 := mul_pos hpos (sq_pos_of_ne_zero hy0)
        nlinarith [sq_nonneg (x+r*y)]
      · have : 0 < (x+r*y)^2 := sq_pos_of_ne_zero hz
        nlinarith [sq_nonneg ((1-r^2)*y^2)]
    · by_cases hz : x + r*y = 0
      · have : 0 < (1-r^2)*y^2 := mul_pos hpos (sq_pos_of_ne_zero hy)
        nlinarith [sq_nonneg (x+r*y)]
      · have : 0 < (x+r*y)^2 := sq_pos_of_ne_zero hz
        nlinarith [sq_nonneg ((1-r^2)*y^2)]
  have hminus : ∀ x y : ℝ, x ≠ 0 ∨ y ≠ 0 → 0 < x^2 - 2*r*x*y + y^2 := by
    intro x y hxy
    have := hplus x (-y) (by rcases hxy with hx | hy <;> simp_all)
    nlinarith
  refine ⟨hplus, hminus, ?_, ?_⟩
  · intro heq
    have hentry := congr_fun (congr_fun heq (0 : Fin 2)) (1 : Fin 2)
    norm_num [OMA.S_mo_215296.R] at hentry
    nlinarith
  · unfold OMA.S_mo_215296.D
    congr 1
    ring
