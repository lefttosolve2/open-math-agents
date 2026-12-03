import OMAStatements.S_arxiv_1803_08472

open OMA.S_arxiv_1803_08472 Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_1803_08472.main := by
  have conv : Convex ℝ triangle := convex_convexHull ℝ _
  have v1 : ((0 : ℝ), (3 : ℝ)) ∈ triangle := subset_convexHull ℝ _ (by simp [vertices])
  have v2 : ((1 : ℝ), (4 : ℝ)) ∈ triangle := subset_convexHull ℝ _ (by simp [vertices])
  have v3 : ((2 : ℝ), (0 : ℝ)) ∈ triangle := subset_convexHull ℝ _ (by simp [vertices])
  have seg : ∀ p q : ℝ × ℝ, p ∈ triangle → q ∈ triangle → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (1 - t) • p + t • q ∈ triangle :=
    fun p q hp hq t h0 h1 => conv hp hq (by linarith) h0 (by ring)
  let B : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 ≤ 2 ∧ 6 ≤ 3 * p.1 + 2 * p.2 ∧
    p.2 ≤ p.1 + 3 ∧ 4 * p.1 + p.2 ≤ 8}
  have hBc : Convex ℝ B := by
    intro p hp q hq a b ha hb hab
    obtain ⟨p1, p2, p3, p4, p5⟩ := hp
    obtain ⟨q1, q2, q3, q4, q5⟩ := hq
    simp only [B, mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · nlinarith [mul_nonneg ha p1, mul_nonneg hb q1]
    · nlinarith [mul_nonneg ha (sub_nonneg.2 p2), mul_nonneg hb (sub_nonneg.2 q2)]
    · nlinarith [mul_nonneg ha (sub_nonneg.2 p3), mul_nonneg hb (sub_nonneg.2 q3)]
    · nlinarith [mul_nonneg ha (sub_nonneg.2 p4), mul_nonneg hb (sub_nonneg.2 q4)]
    · nlinarith [mul_nonneg ha (sub_nonneg.2 p5), mul_nonneg hb (sub_nonneg.2 q5)]
  have hB : triangle ⊆ B := by
    apply convexHull_min _ hBc
    intro p hp
    simp only [vertices, mem_insert_iff, mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl <;> simp only [B, mem_ofPred_eq] <;> norm_num
  refine ⟨?_, ?_⟩
  · ext d
    simp only [mem_ofPred_eq, mem_Icc]
    constructor
    · rintro ⟨q, hq, hd⟩
      obtain ⟨h1, h2, h3, h4, h5⟩ := hB hq
      constructor
      · have : (-2 : ℝ) ≤ d := by linarith
        exact_mod_cast this
      · have : (d : ℝ) ≤ 3 := by linarith
        exact_mod_cast this
    · rintro ⟨h1, h2⟩
      have h1' : (-2 : ℝ) ≤ d := by exact_mod_cast h1
      have h2' : (d : ℝ) ≤ 3 := by exact_mod_cast h2
      refine ⟨_, seg _ _ v3 v1 ((d + 2) / 5) (by linarith) (by linarith), ?_⟩
      simp only [Prod.snd_add, Prod.fst_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
  · have hm : ((1 : ℝ), (3 / 2 : ℝ)) ∈ triangle := by
      convert seg _ _ v1 v3 (1 / 2) (by norm_num) (by norm_num) using 1
      ext <;> simp <;> norm_num
    ext d
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨x, y, hmem, rfl⟩
      obtain ⟨h1, h2, h3, h4, h5⟩ := hB hmem
      simp only at h1 h2 h3 h4 h5
      have g1 : (0 : ℤ) ≤ x := by exact_mod_cast h1
      have g2 : x ≤ 2 := by exact_mod_cast h2
      have g3 : 6 ≤ 3 * x + 2 * y := by exact_mod_cast h3
      have g4 : y ≤ x + 3 := by exact_mod_cast h4
      have g5 : 4 * x + y ≤ 8 := by exact_mod_cast h5
      omega
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨2, 0, by simpa using v3, by norm_num⟩
      · refine ⟨1, 2, ?_, by norm_num⟩
        convert seg _ _ hm v2 (1 / 5) (by norm_num) (by norm_num) using 1
        ext <;> simp <;> norm_num
      · refine ⟨1, 3, ?_, by norm_num⟩
        convert seg _ _ hm v2 (3 / 5) (by norm_num) (by norm_num) using 1
        ext <;> simp <;> norm_num
      · exact ⟨0, 3, by simpa using v1, by norm_num⟩
