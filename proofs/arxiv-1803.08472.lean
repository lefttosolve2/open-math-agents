import OMAStatements.S_arxiv_1803_08472
import Mathlib

namespace P180308472
open OMA.S_arxiv_1803_08472

def S : Set (ℝ × ℝ) := {q | q.2 - q.1 ≤ 3 ∧ 4 * q.1 + q.2 ≤ 8 ∧ 6 ≤ 3 * q.1 + 2 * q.2}

theorem tri_sub : triangle ⊆ S := by
  apply convexHull_min
  · intro q hq
    simp only [vertices, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl <;> simp only [S, Set.mem_setOf_eq] <;> norm_num
  · intro x hx y hy a b ha hb hab
    simp only [S, Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hx hy ⊢
    obtain ⟨hx1, hx2, hx3⟩ := hx
    obtain ⟨hy1, hy2, hy3⟩ := hy
    refine ⟨?_, ?_, ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_left hx1 ha, mul_le_mul_of_nonneg_left hy1 hb]
    · nlinarith [mul_le_mul_of_nonneg_left hx2 ha, mul_le_mul_of_nonneg_left hy2 hb]
    · nlinarith [mul_le_mul_of_nonneg_left hx3 ha, mul_le_mul_of_nonneg_left hy3 hb]

theorem hv03 : ((0 : ℝ), (3 : ℝ)) ∈ triangle :=
  subset_convexHull ℝ vertices (by simp [vertices])
theorem hv14 : ((1 : ℝ), (4 : ℝ)) ∈ triangle :=
  subset_convexHull ℝ vertices (by simp [vertices])
theorem hv20 : ((2 : ℝ), (0 : ℝ)) ∈ triangle :=
  subset_convexHull ℝ vertices (by simp [vertices])

theorem mem_tri_of (p q r : ℝ × ℝ) (hp : p ∈ triangle) (hq : q ∈ triangle) (hr : r ∈ triangle)
    (a b : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1) :
    a • p + (1 - a) • (b • q + (1 - b) • r) ∈ triangle := by
  have hc := convex_convexHull ℝ vertices
  exact hc hp (hc hq hr hb (by linarith) (by ring)) ha (by linarith) (by ring)

theorem hv12 : ((1 : ℝ), (2 : ℝ)) ∈ triangle := by
  have := mem_tri_of _ _ _ hv03 hv14 hv20 (2/5) (1/3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  convert this using 1
  ext <;> norm_num

theorem hv13 : ((1 : ℝ), (3 : ℝ)) ∈ triangle := by
  have := mem_tri_of _ _ _ hv03 hv14 hv20 (1/5) (3/4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  convert this using 1
  ext <;> norm_num

end P180308472

open OMA.S_arxiv_1803_08472 P180308472 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1803_08472.main := by
  constructor
  · ext d
    simp only [Set.mem_setOf_eq, Set.mem_Icc]
    constructor
    · rintro ⟨q, hq, hd⟩
      obtain ⟨h1, h2, h3⟩ := tri_sub hq
      have e1 : (-2 : ℝ) ≤ d := by linarith
      have e2 : (d : ℝ) ≤ 3 := by linarith
      exact ⟨by exact_mod_cast e1, by exact_mod_cast e2⟩
    · rintro ⟨h1, h2⟩
      have h1' : (-2 : ℝ) ≤ d := by exact_mod_cast h1
      have h2' : (d : ℝ) ≤ 3 := by exact_mod_cast h2
      have hc := convex_convexHull ℝ vertices
      refine ⟨(((d : ℝ) + 2) / 5) • ((0 : ℝ), (3 : ℝ)) + (1 - ((d : ℝ) + 2) / 5) • ((2 : ℝ), (0 : ℝ)),
        hc hv03 hv20 (by linarith) (by linarith) (by ring), ?_⟩
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
  · ext d
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, y, hxy, rfl⟩
      obtain ⟨h1, h2, h3⟩ := tri_sub hxy
      simp only at h1 h2 h3
      have i1 : y - x ≤ 3 := by exact_mod_cast h1
      have i2 : 4 * x + y ≤ 8 := by exact_mod_cast h2
      have i3 : 6 ≤ 3 * x + 2 * y := by exact_mod_cast h3
      omega
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨2, 0, by exact_mod_cast hv20, by norm_num⟩
      · exact ⟨1, 2, by exact_mod_cast hv12, by norm_num⟩
      · exact ⟨1, 3, by exact_mod_cast hv13, by norm_num⟩
      · exact ⟨0, 3, by exact_mod_cast hv03, by norm_num⟩
