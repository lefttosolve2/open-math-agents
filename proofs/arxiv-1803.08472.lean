import OMAStatements.S_arxiv_1803_08472
import Mathlib

/-!
The triangle lies in the three half-planes y ≤ x + 3, y ≤ 8 - 4x, 6 ≤ 3x + 2y (convexHull_min),
which bound y - x to [-2, 3] and leave only the lattice points (0,3), (1,2), (1,3), (1,4), (2,0).
Conversely the fibers are hit by points of the edge from (0,3) to (2,0), and the lattice
points (1,2), (1,3) are explicit convex combinations of the vertices.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_08472.main := by
  have hT : OMA.S_arxiv_1803_08472.triangle =
      convexHull ℝ ({(0, 3), (1, 4), (2, 0)} : Set (ℝ × ℝ)) := rfl
  have hH : ∀ q ∈ OMA.S_arxiv_1803_08472.triangle,
      q.2 ≤ q.1 + 3 ∧ q.2 ≤ 8 - 4 * q.1 ∧ 6 ≤ 3 * q.1 + 2 * q.2 := by
    intro q hq
    rw [hT] at hq
    have hsub : convexHull ℝ ({(0, 3), (1, 4), (2, 0)} : Set (ℝ × ℝ)) ⊆
        {q : ℝ × ℝ | q.2 ≤ q.1 + 3 ∧ q.2 ≤ 8 - 4 * q.1 ∧ 6 ≤ 3 * q.1 + 2 * q.2} := by
      apply convexHull_min
      · intro v hv
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl <;> norm_num
      · intro x hx y hy a b ha hb hab
        rw [Set.mem_ofPred_eq] at hx hy ⊢
        obtain ⟨x1, x2, x3⟩ := hx
        obtain ⟨y1, y2, y3⟩ := hy
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        refine ⟨?_, ?_, ?_⟩
        · nlinarith [mul_le_mul_of_nonneg_left x1 ha, mul_le_mul_of_nonneg_left y1 hb]
        · nlinarith [mul_le_mul_of_nonneg_left x2 ha, mul_le_mul_of_nonneg_left y2 hb]
        · nlinarith [mul_le_mul_of_nonneg_left x3 ha, mul_le_mul_of_nonneg_left y3 hb]
    exact hsub hq
  have key : ∀ u v z : ℝ × ℝ, u ∈ OMA.S_arxiv_1803_08472.triangle →
      v ∈ OMA.S_arxiv_1803_08472.triangle → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      z = a • u + b • v → z ∈ OMA.S_arxiv_1803_08472.triangle := by
    intro u v z hu hv a b ha hb hab hz
    rw [hz]
    rw [hT] at hu hv ⊢
    exact convex_convexHull ℝ _ hu hv ha hb hab
  have v1 : ((0 : ℝ), (3 : ℝ)) ∈ OMA.S_arxiv_1803_08472.triangle := by
    rw [hT]; exact subset_convexHull ℝ _ (by simp)
  have v2 : ((1 : ℝ), (4 : ℝ)) ∈ OMA.S_arxiv_1803_08472.triangle := by
    rw [hT]; exact subset_convexHull ℝ _ (by simp)
  have v3 : ((2 : ℝ), (0 : ℝ)) ∈ OMA.S_arxiv_1803_08472.triangle := by
    rw [hT]; exact subset_convexHull ℝ _ (by simp)
  have m : ((1 : ℝ), (3 / 2 : ℝ)) ∈ OMA.S_arxiv_1803_08472.triangle :=
    key _ _ _ v1 v3 (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · ext d
    rw [Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨q, hq, hd⟩
      obtain ⟨h1, h2, h3⟩ := hH q hq
      have e1 : (-2 : ℝ) ≤ d := by linarith
      have e2 : (d : ℝ) ≤ 3 := by linarith
      exact ⟨by exact_mod_cast e1, by exact_mod_cast e2⟩
    · rintro ⟨h1, h2⟩
      have e1 : (-2 : ℝ) ≤ d := by exact_mod_cast h1
      have e2 : (d : ℝ) ≤ 3 := by exact_mod_cast h2
      refine ⟨(2 - 2 * ((d + 2) / 5), 3 * ((d + 2) / 5)), ?_, by ring⟩
      refine key _ _ _ v1 v3 ((d + 2) / 5) (1 - (d + 2) / 5) (by linarith) (by linarith)
        (by ring) ?_
      simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
      constructor <;> ring
  · ext d
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, y, hq, hd⟩
      obtain ⟨h1, h2, h3⟩ := hH _ hq
      dsimp only at h1 h2 h3
      have h1' : y ≤ x + 3 := by exact_mod_cast h1
      have h2' : y ≤ 8 - 4 * x := by exact_mod_cast h2
      have h3' : 6 ≤ 3 * x + 2 * y := by exact_mod_cast h3
      omega
    · rintro (rfl | rfl | rfl | rfl)
      · refine ⟨2, 0, ?_, by norm_num⟩
        exact key _ _ _ v3 v3 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · refine ⟨1, 2, ?_, by norm_num⟩
        exact key _ _ _ v2 m (1 / 5) (4 / 5) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)
      · refine ⟨1, 3, ?_, by norm_num⟩
        exact key _ _ _ v2 m (3 / 5) (2 / 5) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)
      · refine ⟨0, 3, ?_, by norm_num⟩
        exact key _ _ _ v1 v1 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
