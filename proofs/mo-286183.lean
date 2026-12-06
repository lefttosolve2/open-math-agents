import OMAStatements.S_mo_286183
import Mathlib

lemma mo286183_pos (x y : ℝ × ℝ) (hxy : x ≠ y) :
    0 < (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 := by
  by_contra h
  have h1 : (x.1 - y.1) ^ 2 = 0 := by
    nlinarith [sq_nonneg (x.1 - y.1), sq_nonneg (x.2 - y.2)]
  have h2 : (x.2 - y.2) ^ 2 = 0 := by
    nlinarith [sq_nonneg (x.1 - y.1), sq_nonneg (x.2 - y.2)]
  exact hxy (Prod.ext (sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h1))
    (sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h2)))

lemma mo286183_smooth :
    ContDiff ℝ 1 (fun x : ℝ × ℝ => -(x.1 ^ 2 + x.2 ^ 2)) :=
  ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).neg

lemma mo286183_concave :
    StrictConcaveOn ℝ Set.univ (fun x : ℝ × ℝ => -(x.1 ^ 2 + x.2 ^ 2)) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
  obtain rfl : b = 1 - a := by linarith
  have h := mul_pos (mul_pos ha hb) (mo286183_pos x y hxy)
  nlinarith [h]

theorem OMA.solution : type_of% @OMA.S_mo_286183.main := by
  refine ⟨fun x => -(x.1 ^ 2 + x.2 ^ 2), fun x => -(x.1 ^ 2 + x.2 ^ 2), {0}, 0,
    mo286183_smooth, mo286183_concave, mo286183_smooth, mo286183_concave, ?_, rfl⟩
  intro x
  constructor
  · intro hx y hy
    rw [Set.mem_singleton_iff] at hx hy
    subst hx hy
    simp [OMA.S_mo_286183.better]
  · intro h
    by_contra hx
    rw [Set.mem_singleton_iff] at hx
    apply (h 0 (Set.mem_singleton _)).1
    have hp := mo286183_pos x 0 hx
    simp only [Prod.fst_zero, Prod.snd_zero, sub_zero] at hp
    have hlt : -(x.1 ^ 2 + x.2 ^ 2) < -((0 : ℝ × ℝ).1 ^ 2 + (0 : ℝ × ℝ).2 ^ 2) := by
      norm_num [Prod.fst_zero, Prod.snd_zero]
      linarith
    exact ⟨hlt, hlt⟩
