import OMAStatements.S_arxiv_1803_08472
import Mathlib

open OMA.S_arxiv_1803_08472 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1803_08472.main := by
  have houter : ∀ q : ℝ × ℝ, q ∈ triangle →
      q.2 - q.1 ≤ 3 ∧ q.2 + 4 * q.1 ≤ 8 ∧ 6 ≤ 2 * q.2 + 3 * q.1 := by
    have hsub : convexHull ℝ vertices ⊆
        {q : ℝ × ℝ | q.2 - q.1 ≤ 3 ∧ q.2 + 4 * q.1 ≤ 8 ∧ 6 ≤ 2 * q.2 + 3 * q.1} := by
      apply convexHull_min
      · intro q hq
        simp only [vertices, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl | rfl
        · show (3 : ℝ) - 0 ≤ 3 ∧ (3 : ℝ) + 4 * 0 ≤ 8 ∧ (6 : ℝ) ≤ 2 * 3 + 3 * 0
          norm_num
        · show (4 : ℝ) - 1 ≤ 3 ∧ (4 : ℝ) + 4 * 1 ≤ 8 ∧ (6 : ℝ) ≤ 2 * 4 + 3 * 1
          norm_num
        · show (0 : ℝ) - 2 ≤ 3 ∧ (0 : ℝ) + 4 * 2 ≤ 8 ∧ (6 : ℝ) ≤ 2 * 0 + 3 * 2
          norm_num
      · intro p hp q hq a b ha hb hab
        obtain ⟨hp1, hp2, hp3⟩ := hp
        obtain ⟨hq1, hq2, hq3⟩ := hq
        show (a • p + b • q).2 - (a • p + b • q).1 ≤ 3 ∧
          (a • p + b • q).2 + 4 * (a • p + b • q).1 ≤ 8 ∧
          6 ≤ 2 * (a • p + b • q).2 + 3 * (a • p + b • q).1
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        refine ⟨?_, ?_, ?_⟩
        · nlinarith [mul_le_mul_of_nonneg_left hp1 ha, mul_le_mul_of_nonneg_left hq1 hb]
        · nlinarith [mul_le_mul_of_nonneg_left hp2 ha, mul_le_mul_of_nonneg_left hq2 hb]
        · nlinarith [mul_le_mul_of_nonneg_left hp3 ha, mul_le_mul_of_nonneg_left hq3 hb]
    intro q hq
    exact hsub hq
  have hC : Convex ℝ triangle := convex_convexHull ℝ _
  have hv1 : ((0 : ℝ), (3 : ℝ)) ∈ triangle :=
    subset_convexHull ℝ vertices (by simp [vertices])
  have hv2 : ((1 : ℝ), (4 : ℝ)) ∈ triangle :=
    subset_convexHull ℝ vertices (by simp [vertices])
  have hv3 : ((2 : ℝ), (0 : ℝ)) ∈ triangle :=
    subset_convexHull ℝ vertices (by simp [vertices])
  have mid : (1 / 2 : ℝ) • ((0 : ℝ), (3 : ℝ)) + (1 / 2 : ℝ) • ((2 : ℝ), (0 : ℝ)) ∈ triangle :=
    hC hv1 hv3 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have p13 : ((1 : ℝ), (3 : ℝ)) ∈ triangle := by
    have h := hC hv2 mid (by norm_num : (0 : ℝ) ≤ 3 / 5) (by norm_num : (0 : ℝ) ≤ 2 / 5)
      (by norm_num)
    have e : (3 / 5 : ℝ) • ((1 : ℝ), (4 : ℝ)) + (2 / 5 : ℝ) •
        ((1 / 2 : ℝ) • ((0 : ℝ), (3 : ℝ)) + (1 / 2 : ℝ) • ((2 : ℝ), (0 : ℝ))) =
        ((1 : ℝ), (3 : ℝ)) := by
      simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]; norm_num
    rw [e] at h; exact h
  have p12 : ((1 : ℝ), (2 : ℝ)) ∈ triangle := by
    have h := hC hv2 mid (by norm_num : (0 : ℝ) ≤ 1 / 5) (by norm_num : (0 : ℝ) ≤ 4 / 5)
      (by norm_num)
    have e : (1 / 5 : ℝ) • ((1 : ℝ), (4 : ℝ)) + (4 / 5 : ℝ) •
        ((1 / 2 : ℝ) • ((0 : ℝ), (3 : ℝ)) + (1 / 2 : ℝ) • ((2 : ℝ), (0 : ℝ))) =
        ((1 : ℝ), (2 : ℝ)) := by
      simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]; norm_num
    rw [e] at h; exact h
  constructor
  · ext d
    constructor
    · rintro ⟨q, hq, hqd⟩
      obtain ⟨h1, h2, h3⟩ := houter q hq
      have ha : (-2 : ℝ) ≤ (d : ℝ) := by linarith
      have hb : (d : ℝ) ≤ 3 := by linarith
      exact ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩
    · rintro ⟨hd1, hd2⟩
      have ha : (-2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      have hb : (d : ℝ) ≤ 3 := by exact_mod_cast hd2
      obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ((d : ℝ) + 2) / 5 := ⟨_, rfl⟩
      refine ⟨(1 - t) • ((2 : ℝ), (0 : ℝ)) + t • ((0 : ℝ), (3 : ℝ)),
        hC hv3 hv1 (by rw [ht]; linarith) (by rw [ht]; linarith) (by ring), ?_⟩
      simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
      rw [ht]; ring
  · ext d
    constructor
    · rintro ⟨x, y, hxy, hd⟩
      obtain ⟨h1, h2, h3⟩ := houter _ hxy
      dsimp only at h1 h2 h3
      have h1' : y - x ≤ 3 := by exact_mod_cast h1
      have h2' : y + 4 * x ≤ 8 := by exact_mod_cast h2
      have h3' : 6 ≤ 2 * y + 3 * x := by exact_mod_cast h3
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
    · intro hd
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · exact ⟨2, 0, by simpa using hv3, by norm_num⟩
      · exact ⟨1, 2, by simpa using p12, by norm_num⟩
      · exact ⟨1, 3, by simpa using p13, by norm_num⟩
      · exact ⟨0, 3, by simpa using hv1, by norm_num⟩
