import OMAStatements.S_arxiv_2403_01531

namespace OMA.P_arxiv_2403_01531

open OMA.S_arxiv_2403_01531

theorem solution : type_of% @OMA.S_arxiv_2403_01531.main := by
  have hbound : ∀ (k : ℤ) (p : ℝ × ℝ × ℝ × ℝ), p ∈ starSphere k →
      (p.1 + 2 * (k : ℝ)) ^ 2 + p.2.1 ^ 2 + p.2.2.2 ≤ 1 := by
    intro k p hp
    rcases hp with ⟨hh, heq⟩
    have hnn : 0 ≤ (p.1 + 2 * (k : ℝ)) ^ 2 + p.2.1 ^ 2 + p.2.2.2 := by
      nlinarith [sq_nonneg (p.1 + 2 * (k : ℝ)), sq_nonneg p.2.1]
    have hsq : ((p.1 + 2 * (k : ℝ)) ^ 2 + p.2.1 ^ 2 + p.2.2.2) ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg (p.2.2.1 - 4 * (k : ℝ) * p.2.1)]
    nlinarith
  constructor
  · intro k hk
    rw [Set.disjoint_left]
    intro p hp0 hpk
    have h0 := hbound 0 p hp0
    have h1 := hbound k p hpk
    simp only [Int.cast_zero, mul_zero, add_zero] at h0
    have hx0 : p.1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg p.2.1, hp0.1]
    have hxk : (p.1 + 2 * (k : ℝ)) ^ 2 ≤ 1 := by nlinarith [sq_nonneg p.2.1, hpk.1]
    have hx0_abs : |p.1| ≤ 1 := by
      rw [abs_le]
      constructor <;> nlinarith
    have hxk_abs : |p.1 + 2 * (k : ℝ)| ≤ 1 := by
      rw [abs_le]
      constructor <;> nlinarith
    rw [abs_le] at hx0_abs hxk_abs
    have hk_real : (2 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast hk
    rcases le_or_gt (0 : ℝ) (k : ℝ) with hkpos | hkneg
    · rw [abs_of_nonneg hkpos] at hk_real
      linarith
    · rw [abs_of_neg hkneg] at hk_real
      linarith
  · ext ⟨x, y, t, h⟩
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨hp0, hp1⟩
      have h0 := hbound 0 (x, y, t, h) hp0
      have h1 := hbound 1 (x, y, t, h) hp1
      simp only [Int.cast_zero, mul_zero, add_zero, Int.cast_one, mul_one] at h0 h1
      have hx : x = -1 := by nlinarith [sq_nonneg y, hp0.1]
      have hy : y = 0 := by nlinarith [hp0.1]
      have hh : h = 0 := by nlinarith [hp0.1]
      have ht : t = 0 := by
        have heq := hp0.2
        simp only [Int.cast_zero, mul_zero, add_zero, sub_zero, hx, hy, hh] at heq
        nlinarith
      exact ⟨hx, hy, ht, hh⟩
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      constructor <;> simp [starSphere] <;> norm_num

end OMA.P_arxiv_2403_01531

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_01531.main :=
  OMA.P_arxiv_2403_01531.solution
