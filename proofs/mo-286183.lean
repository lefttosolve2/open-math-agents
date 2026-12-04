import OMAStatements.S_mo_286183
import Mathlib

theorem OMA.L286183.conc : StrictConcaveOn ℝ Set.univ (fun x : ℝ × ℝ => -(x.1 ^ 2 + x.2 ^ 2)) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ hxy a b ha hb hab
  simp only [smul_eq_mul, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add]
  have hne : x.1 ≠ y.1 ∨ x.2 ≠ y.2 := by
    by_contra h
    push Not at h
    exact hxy (Prod.ext h.1 h.2)
  have hb' : b = 1 - a := by linarith
  subst hb'
  have hab' : 0 < a * (1 - a) := mul_pos ha hb
  rcases hne with h | h
  · have : 0 < (x.1 - y.1) ^ 2 := by positivity
    nlinarith [mul_pos hab' this, sq_nonneg (x.2 - y.2), mul_nonneg hab'.le (sq_nonneg (x.2 - y.2))]
  · have : 0 < (x.2 - y.2) ^ 2 := by positivity
    nlinarith [mul_pos hab' this, sq_nonneg (x.1 - y.1), mul_nonneg hab'.le (sq_nonneg (x.1 - y.1))]

theorem OMA.solution : type_of% @OMA.S_mo_286183.main := by
  refine ⟨fun x => -(x.1 ^ 2 + x.2 ^ 2), fun x => -(x.1 ^ 2 + x.2 ^ 2), {(0, 0)}, (0, 0),
    by fun_prop, OMA.L286183.conc, by fun_prop, OMA.L286183.conc, ?_, rfl⟩
  intro x
  simp only [Set.mem_singleton_iff, forall_eq, OMA.S_mo_286183.better]
  constructor
  · rintro rfl
    exact ⟨fun h => lt_irrefl _ h.1, fun h => lt_irrefl _ h.1⟩
  · intro h
    by_contra hx
    apply h.1
    have hne : x.1 ≠ 0 ∨ x.2 ≠ 0 := by
      by_contra h'
      push Not at h'
      exact hx (Prod.ext h'.1 h'.2)
    rcases hne with h1 | h1
    · have := pow_pos (abs_pos.2 h1) 2
      rw [sq_abs] at this
      constructor <;> nlinarith [sq_nonneg x.2]
    · have := pow_pos (abs_pos.2 h1) 2
      rw [sq_abs] at this
      constructor <;> nlinarith [sq_nonneg x.1]
