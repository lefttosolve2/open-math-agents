import OMAStatements.S_mo_286183
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_286183.main := by
  have hu : ContDiff ℝ 1 (fun x : ℝ × ℝ => -(x.1 ^ 2 + x.2 ^ 2)) := by fun_prop
  have hc : StrictConcaveOn ℝ Set.univ (fun x : ℝ × ℝ => -(x.1 ^ 2 + x.2 ^ 2)) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ hxy a b ha hb hab
    have hne : 0 < (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 := by
      by_contra h
      have h' : (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 ≤ 0 := not_lt.mp h
      have h1 : (x.1 - y.1) ^ 2 = 0 := by nlinarith [sq_nonneg (x.1 - y.1), sq_nonneg (x.2 - y.2)]
      have h2 : (x.2 - y.2) ^ 2 = 0 := by nlinarith [sq_nonneg (x.1 - y.1), sq_nonneg (x.2 - y.2)]
      apply hxy
      have e1 : x.1 - y.1 = 0 := by simpa using h1
      have e2 : x.2 - y.2 = 0 := by simpa using h2
      exact Prod.ext (by linarith) (by linarith)
    have hprod : 0 < a * b * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) := mul_pos (mul_pos ha hb) hne
    have hb' : b = 1 - a := by linarith
    subst hb'
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    nlinarith [hprod]
  refine ⟨fun x => -(x.1 ^ 2 + x.2 ^ 2), fun x => -(x.1 ^ 2 + x.2 ^ 2), {(0, 0)}, (0, 0),
    hu, hc, hu, hc, ?_, rfl⟩
  intro x
  simp only [Set.mem_singleton_iff, forall_eq, OMA.S_mo_286183.better]
  constructor
  · rintro rfl
    simp
  · intro h
    by_contra hx
    have hpos : 0 < x.1 ^ 2 + x.2 ^ 2 := by
      by_contra h0
      have h0' : x.1 ^ 2 + x.2 ^ 2 ≤ 0 := not_lt.mp h0
      apply hx
      have h1 : x.1 ^ 2 = 0 := by nlinarith [sq_nonneg x.1, sq_nonneg x.2]
      have h2 : x.2 ^ 2 = 0 := by nlinarith [sq_nonneg x.1, sq_nonneg x.2]
      have e1 : x.1 = 0 := by simpa using h1
      have e2 : x.2 = 0 := by simpa using h2
      exact Prod.ext e1 e2
    apply h.1
    constructor <;> simp <;> linarith
