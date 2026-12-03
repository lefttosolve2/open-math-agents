import OMAStatements.S_arxiv_1803_08472
import Mathlib

open OMA.S_arxiv_1803_08472

private lemma mem_triangle_iff (q : ℝ × ℝ) :
    q ∈ triangle ↔ ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
      q = (b + 2 * c, 3 * a + 4 * b) := by
  let S : Set (ℝ × ℝ) :=
    {p | ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧ p = (b + 2 * c, 3 * a + 4 * b)}
  have hS_conv : Convex ℝ S := by
    rintro p1 ⟨a1, b1, c1, ha1, hb1, hc1, hs1, rfl⟩ p2 ⟨a2, b2, c2, ha2, hb2, hc2, hs2, rfl⟩
      u v hu hv huv
    refine ⟨u * a1 + v * a2, u * b1 + v * b2, u * c1 + v * c2,
      by positivity, by positivity, by positivity, by linear_combination u * hs1 + v * hs2 + huv, ?_⟩
    refine Prod.ext ?_ ?_ <;> simp <;> ring
  have hv_sub : vertices ⊆ S := by
    intro p hp
    simp only [vertices, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  constructor
  · intro hq
    exact convexHull_min hv_sub hS_conv hq
  · rintro ⟨a, b, c, ha, hb, hc, hs, rfl⟩
    have hv1 : ((0 : ℝ), (3 : ℝ)) ∈ triangle := subset_convexHull ℝ vertices (by simp [vertices])
    have hv2 : ((1 : ℝ), (4 : ℝ)) ∈ triangle := subset_convexHull ℝ vertices (by simp [vertices])
    have hv3 : ((2 : ℝ), (0 : ℝ)) ∈ triangle := subset_convexHull ℝ vertices (by simp [vertices])
    have hconv := convex_convexHull ℝ vertices
    by_cases hab : a + b = 0
    · have ha0 : a = 0 := by linarith
      have hb0 : b = 0 := by linarith
      have hc1 : c = 1 := by linarith
      subst ha0; subst hb0; subst hc1
      simpa using hv3
    · have hab_pos : 0 < a + b := lt_of_le_of_ne (by linarith) (Ne.symm hab)
      have hp12 : (a / (a + b)) • ((0 : ℝ), (3 : ℝ)) + (b / (a + b)) • ((1 : ℝ), (4 : ℝ)) ∈ triangle :=
        hconv hv1 hv2 (div_nonneg ha hab_pos.le) (div_nonneg hb hab_pos.le)
          (by field_simp)
      have hp123 := hconv hp12 hv3 hab_pos.le hc (by linarith)
      have heq : (a + b) • ((a / (a + b)) • ((0 : ℝ), (3 : ℝ)) +
          (b / (a + b)) • ((1 : ℝ), (4 : ℝ))) + c • ((2 : ℝ), (0 : ℝ)) =
          (b + 2 * c, 3 * a + 4 * b) := by
        refine Prod.ext ?_ ?_ <;> (simp; field_simp)
      rwa [heq] at hp123

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_08472.main := by
  constructor
  · ext d
    simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨q, hq, hdiff⟩
      rcases (mem_triangle_iff q).mp hq with ⟨a, b, c, ha, hb, hc, hs, rfl⟩
      have hd : (d : ℝ) = 3 - 5 * c := by linarith
      have hlow : (-2 : ℝ) ≤ (d : ℝ) := by linarith
      have hhigh : (d : ℝ) ≤ (3 : ℝ) := by linarith
      exact ⟨by exact_mod_cast hlow, by exact_mod_cast hhigh⟩
    · rintro ⟨h1, h2⟩
      have h1r : (-2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast h1
      have h2r : (d : ℝ) ≤ (3 : ℝ) := by exact_mod_cast h2
      let c : ℝ := (3 - (d : ℝ)) / 5
      refine ⟨(2 * c, 3 * (1 - c)), ?_, ?_⟩
      · rw [mem_triangle_iff]
        refine ⟨1 - c, 0, c, by dsimp only [c]; linarith, le_rfl,
          by dsimp only [c]; linarith, by ring, by simp⟩
      · dsimp only [c]; ring
  · ext d
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, y, hxy, hdiff⟩
      rcases (mem_triangle_iff ((x : ℝ), (y : ℝ))).mp hxy with ⟨a, b, c, ha, hb, hc, hs, heq⟩
      have hx : (x : ℝ) = b + 2 * c := congrArg Prod.fst heq
      have hy : (y : ℝ) = 3 * a + 4 * b := congrArg Prod.snd heq
      have hdyx : (d : ℝ) = (y : ℝ) - (x : ℝ) := by exact_mod_cast hdiff.symm
      have hc_eq : 5 * c = 3 - (d : ℝ) := by linarith
      have hb_eq : 5 * b = 5 * (x : ℝ) - 6 + 2 * (d : ℝ) := by linarith
      have ha_eq : 5 * a = 8 - 5 * (x : ℝ) - (d : ℝ) := by linarith
      have h1 : (d : ℝ) ≤ 3 := by linarith
      have h2 : (-2 : ℝ) ≤ (d : ℝ) := by linarith
      have h3 : (6 : ℝ) ≤ 5 * (x : ℝ) + 2 * (d : ℝ) := by linarith
      have h4 : 5 * (x : ℝ) + (d : ℝ) ≤ 8 := by linarith
      have h1z : d ≤ 3 := by exact_mod_cast h1
      have h2z : -2 ≤ d := by exact_mod_cast h2
      have h3z : 6 ≤ 5 * x + 2 * d := by exact_mod_cast h3
      have h4z : 5 * x + d ≤ 8 := by exact_mod_cast h4
      omega
    · rintro (rfl | rfl | rfl | rfl)
      · refine ⟨2, 0, ?_, by norm_num⟩
        rw [mem_triangle_iff]
        exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
      · refine ⟨1, 2, ?_, by norm_num⟩
        rw [mem_triangle_iff]
        exact ⟨2 / 5, 1 / 5, 2 / 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
      · refine ⟨1, 3, ?_, by norm_num⟩
        rw [mem_triangle_iff]
        exact ⟨1 / 5, 3 / 5, 1 / 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
      · refine ⟨0, 3, ?_, by norm_num⟩
        rw [mem_triangle_iff]
        exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
