import OMAStatements.S_mse_3563263
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3563263.main := by
  intro E _ _ f hf _
  constructor
  · intro hc x y
    have h1 := hc.2 (Set.mem_univ x) (Set.mem_univ y) (show (0:ℝ) ≤ 1 / 2 by norm_num) (show (0:ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    have h2 := hf 2 (by norm_num) ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y)
    have e : (2 : ℝ) • ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) = x + y := by
      rw [smul_add, smul_smul, smul_smul]
      norm_num
    rw [e] at h2
    rw [smul_eq_mul, smul_eq_mul] at h1
    linarith
  · intro hs
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    rw [smul_eq_mul, smul_eq_mul]
    rcases ha.eq_or_lt with h | ha'
    · subst h
      have hb1 : b = 1 := by linarith
      subst hb1
      simp
    rcases hb.eq_or_lt with h | hb'
    · subst h
      have ha1 : a = 1 := by linarith
      subst ha1
      simp
    calc f (a • x + b • y) ≤ f (a • x) + f (b • y) := hs _ _
      _ = a * f x + b * f y := by rw [hf a ha' x, hf b hb' y]
