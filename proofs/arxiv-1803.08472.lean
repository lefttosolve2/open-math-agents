import OMAStatements.S_arxiv_1803_08472
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `arxiv-1803.08472`: The thin triangle fails lattice projection integrality

The triangle `triangle = convexHull ℝ {(0, 3), (1, 4), (2, 0)}` is contained in the convex region
`halfspaces = {(x, y) | y - x ≤ 3 ∧ 6 ≤ 3 x + 2 y ∧ 4 x + y ≤ 8}`, as each of the three vertices
satisfies all three linear inequalities.

1. For every `q ∈ triangle ⊆ halfspaces`, `q.2 - q.1 ≤ 3` and
   `q.2 - q.1 = (3 * q.1 + 2 * q.2) - (4 * q.1 + q.2) ≥ 6 - 8 = -2`. Conversely, for every
   `d ∈ [-2, 3]`, the convex combination `((3 - d) / 5) • (2, 0) + ((d + 2) / 5) • (0, 3)` lies in
   `triangle` and has coordinate difference `d`.
2. For any lattice point `(x, y) ∈ triangle ⊆ halfspaces`, the three integer inequalities
   `y - x ≤ 3`, `6 ≤ 3 x + 2 y`, and `4 x + y ≤ 8` force `x ∈ {0, 1, 2}` and `y - x ∈ {-2, 1, 2, 3}`.
   Conversely, `(2, 0)`, `(1, 2)`, `(1, 3)`, and `(0, 3)` all lie in `triangle` (expressed directly
   as iterated binary convex combinations of the vertices) and realize `-2, 1, 2, 3`.
-/

open OMA.S_arxiv_1803_08472

private def halfspaces : Set (ℝ × ℝ) :=
  {q | q.2 - q.1 ≤ 3 ∧ 6 ≤ 3 * q.1 + 2 * q.2 ∧ 4 * q.1 + q.2 ≤ 8}

private lemma triangle_subset_halfspaces : triangle ⊆ halfspaces := by
  refine convexHull_min ?_ ?_
  · intro q hq
    simp only [vertices, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num, by norm_num⟩
  · intro p hp q hq a b ha hb hab
    simp only [halfspaces, Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
      Prod.snd_add, smul_eq_mul] at hp hq ⊢
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

private lemma mem_triangle_A : ((0 : ℝ), (3 : ℝ)) ∈ triangle :=
  subset_convexHull ℝ vertices (by simp [vertices])

private lemma mem_triangle_B : ((1 : ℝ), (4 : ℝ)) ∈ triangle :=
  subset_convexHull ℝ vertices (by simp [vertices])

private lemma mem_triangle_C : ((2 : ℝ), (0 : ℝ)) ∈ triangle :=
  subset_convexHull ℝ vertices (by simp [vertices])

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_08472.main := by
  have hconv : Convex ℝ triangle := convex_convexHull ℝ vertices
  constructor
  · ext d
    simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨q, hq, hdiff⟩
      have hh := triangle_subset_halfspaces hq
      have hlo : (-2 : ℝ) ≤ (d : ℝ) := by linarith [hh.2.1, hh.2.2]
      have hhi : (d : ℝ) ≤ 3 := by linarith [hh.1]
      exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
    · rintro ⟨hd1, hd2⟩
      have hd1' : (-2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      have hd2' : (d : ℝ) ≤ 3 := by exact_mod_cast hd2
      let a : ℝ := ((d : ℝ) + 2) / 5
      let b : ℝ := (3 - (d : ℝ)) / 5
      have ha : 0 ≤ a := by dsimp only [a]; linarith
      have hb : 0 ≤ b := by dsimp only [b]; linarith
      have hab : a + b = 1 := by dsimp only [a, b]; ring
      refine ⟨a • ((0 : ℝ), (3 : ℝ)) + b • ((2 : ℝ), (0 : ℝ)),
        hconv mem_triangle_A mem_triangle_C ha hb hab, ?_⟩
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul, a, b]
      ring
  · ext d
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, y, hxy, rfl⟩
      have hh := triangle_subset_halfspaces hxy
      have h1 : y - x ≤ 3 := by
        have h : (y : ℝ) - (x : ℝ) ≤ 3 := hh.1
        exact_mod_cast h
      have h2 : 6 ≤ 3 * x + 2 * y := by
        have h : (6 : ℝ) ≤ 3 * (x : ℝ) + 2 * (y : ℝ) := hh.2.1
        exact_mod_cast h
      have h3 : 4 * x + y ≤ 8 := by
        have h : 4 * (x : ℝ) + (y : ℝ) ≤ 8 := hh.2.2
        exact_mod_cast h
      omega
    · rintro (rfl | rfl | rfl | rfl)
      · refine ⟨2, 0, ?_, by norm_num⟩
        simpa using mem_triangle_C
      · refine ⟨1, 2, ?_, by norm_num⟩
        have hAB : ((2 / 3 : ℝ) • ((0 : ℝ), (3 : ℝ)) + (1 / 3 : ℝ) • ((1 : ℝ), (4 : ℝ))) ∈
            triangle :=
          hconv mem_triangle_A mem_triangle_B (by norm_num) (by norm_num) (by norm_num)
        have hpt := hconv hAB mem_triangle_C (by norm_num : (0 : ℝ) ≤ 3 / 5)
          (by norm_num : (0 : ℝ) ≤ 2 / 5) (by norm_num)
        have heq : (3 / 5 : ℝ) • ((2 / 3 : ℝ) • ((0 : ℝ), (3 : ℝ)) +
            (1 / 3 : ℝ) • ((1 : ℝ), (4 : ℝ))) + (2 / 5 : ℝ) • ((2 : ℝ), (0 : ℝ)) =
            (((1 : ℤ) : ℝ), ((2 : ℤ) : ℝ)) := by
          ext
          · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul, Int.cast_one]
            norm_num
          · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, Int.cast_ofNat]
            norm_num
        rwa [heq] at hpt
      · refine ⟨1, 3, ?_, by norm_num⟩
        have hAB : ((1 / 4 : ℝ) • ((0 : ℝ), (3 : ℝ)) + (3 / 4 : ℝ) • ((1 : ℝ), (4 : ℝ))) ∈
            triangle :=
          hconv mem_triangle_A mem_triangle_B (by norm_num) (by norm_num) (by norm_num)
        have hpt := hconv hAB mem_triangle_C (by norm_num : (0 : ℝ) ≤ 4 / 5)
          (by norm_num : (0 : ℝ) ≤ 1 / 5) (by norm_num)
        have heq : (4 / 5 : ℝ) • ((1 / 4 : ℝ) • ((0 : ℝ), (3 : ℝ)) +
            (3 / 4 : ℝ) • ((1 : ℝ), (4 : ℝ))) + (1 / 5 : ℝ) • ((2 : ℝ), (0 : ℝ)) =
            (((1 : ℤ) : ℝ), ((3 : ℤ) : ℝ)) := by
          ext
          · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul, Int.cast_one]
            norm_num
          · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, Int.cast_ofNat]
            norm_num
        rwa [heq] at hpt
      · refine ⟨0, 3, ?_, by norm_num⟩
        simpa using mem_triangle_A
