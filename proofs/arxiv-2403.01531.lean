import OMAStatements.S_arxiv_2403_01531
import Mathlib

open OMA.S_arxiv_2403_01531

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_01531.main := by
  refine ⟨?_, ?_⟩
  · intro k hk
    rw [Set.disjoint_left]
    rintro ⟨a, b, c, h⟩ ⟨h0, e0⟩ ⟨_, ek⟩
    simp only at h0 e0 ek
    push_cast at e0 ek
    have hk' : (2 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast hk
    have q0 : a ^ 2 + b ^ 2 + h ≤ 1 := by
      nlinarith [sq_nonneg (a ^ 2 + b ^ 2 + h - 1), sq_nonneg c, sq_nonneg a, sq_nonneg b]
    have qk : (a + 2 * k) ^ 2 + b ^ 2 + h ≤ 1 := by
      nlinarith [sq_nonneg ((a + 2 * k) ^ 2 + b ^ 2 + h - 1), sq_nonneg (c - 4 * k * b),
        sq_nonneg (a + 2 * k), sq_nonneg b]
    have ha : a ^ 2 ≤ 1 := by nlinarith [sq_nonneg b]
    have hak : (a + 2 * k) ^ 2 ≤ 1 := by nlinarith [sq_nonneg b]
    have h1 : |a| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; exact ha
    have h2 : |a + 2 * k| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; exact hak
    have h3 : |(2 : ℝ) * k| ≤ 2 := by
      have := abs_sub (a + 2 * k) a
      simp only [add_sub_cancel_left] at this
      linarith
    rw [abs_mul] at h3
    norm_num at h3
    linarith
  · ext ⟨a, b, c, h⟩
    simp only [starSphere, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_singleton_iff,
      Prod.mk.injEq]
    push_cast
    constructor
    · rintro ⟨⟨h0, e0⟩, ⟨_, e1⟩⟩
      have q0 : a ^ 2 + b ^ 2 + h ≤ 1 := by
        nlinarith [sq_nonneg (a ^ 2 + b ^ 2 + h - 1), sq_nonneg c, sq_nonneg a, sq_nonneg b]
      have q1 : (a + 2 * 1) ^ 2 + b ^ 2 + h ≤ 1 := by
        nlinarith [sq_nonneg ((a + 2 * 1) ^ 2 + b ^ 2 + h - 1), sq_nonneg (c - 4 * 1 * b),
          sq_nonneg (a + 2), sq_nonneg b]
      have ha : a = -1 := by nlinarith [sq_nonneg b, sq_nonneg (a + 1)]
      subst ha
      have hb : b = 0 := by nlinarith [sq_nonneg b]
      subst hb
      have hh : h = 0 := by nlinarith
      subst hh
      have hc : c = 0 := by nlinarith [sq_nonneg c]
      exact ⟨rfl, rfl, hc, rfl⟩
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      norm_num
