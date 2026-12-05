import OMAStatements.S_arxiv_2403_01531
import Mathlib

-- Problem: arxiv-2403.01531
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_01531.main := by
  have hle : ∀ a b : ℝ, 0 ≤ a → a ^ 2 + b ^ 2 = 1 → a ≤ 1 := by
    intro a b ha h
    nlinarith [sq_nonneg b, sq_nonneg (a - 1)]
  constructor
  · intro k hk
    rw [Set.disjoint_left]
    rintro ⟨x, y, t, u⟩ ⟨h0, h1⟩ ⟨_, h2⟩
    simp only [Int.cast_zero, mul_zero, add_zero, zero_mul, sub_zero] at h0 h1 h2
    have a1 := hle _ _ (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) h0) h1
    have a2 := hle _ _ (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) h0) h2
    have hk1 : (2:ℝ) ≤ |(k:ℝ)| := by exact_mod_cast hk
    have hk2 : (4:ℝ) ≤ (k:ℝ) ^ 2 := by nlinarith [abs_nonneg (k:ℝ), sq_abs (k:ℝ)]
    nlinarith [sq_nonneg (x + (x + 2 * (k:ℝ))), sq_nonneg y, sq_nonneg x, sq_nonneg (x + 2 * (k:ℝ))]
  · ext ⟨x, y, t, u⟩
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, OMA.S_arxiv_2403_01531.starSphere, Set.mem_setOf_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h0, h1⟩, ⟨_, h2⟩⟩
      simp only [Int.cast_zero, Int.cast_one, mul_zero, add_zero, zero_mul, sub_zero, mul_one] at h1 h2
      have a1 := hle _ _ (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) h0) h1
      have a2 := hle _ _ (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) h0) h2
      have hs : (x + 1) ^ 2 + y ^ 2 + u ≤ 0 := by nlinarith
      have hx0 : (x + 1) ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg y]) (sq_nonneg _)
      have hy0 : y ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg (x + 1)]) (sq_nonneg _)
      have hu : u = 0 := le_antisymm (by nlinarith [sq_nonneg (x + 1), sq_nonneg y]) h0
      have hx1 : x = -1 := by
        have h3 := pow_eq_zero_iff (two_ne_zero) |>.mp hx0
        linarith
      have hy : y = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp hy0
      subst hx1 hy hu
      have ht2 : t ^ 2 = 0 := by nlinarith
      exact ⟨rfl, rfl, pow_eq_zero_iff (two_ne_zero) |>.mp ht2, rfl⟩
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      norm_num
