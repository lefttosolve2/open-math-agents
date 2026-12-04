import OMAStatements.S_arxiv_1803_08472

-- Problem: Ehrhart-like polynomials from root system chip-firing (a slice-integrality example)
-- Upstream: formal-conjectures statements/arxiv-1803.08472.lean:0 (declaration OMA.S_arxiv_1803_08472.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)
-- The triangle with vertices (0,3), (1,4), (2,0) is cut out by 3 + x - y >= 0, 3x + 2y - 6 >= 0,
-- 8 - 4x - y >= 0 (these are 5 times the barycentric coordinates). Hence y - x ranges over [-2, 3],
-- while the lattice points (2,0), (1,2), (1,3), (0,3), (1,4) give only -2, 1, 2, 3.

namespace OMA.Arxiv180308472

open OMA.S_arxiv_1803_08472

theorem tri_iff (q : ℝ × ℝ) : q ∈ triangle ↔
    0 ≤ 3 + q.1 - q.2 ∧ 0 ≤ 3 * q.1 + 2 * q.2 - 6 ∧ 0 ≤ 8 - 4 * q.1 - q.2 := by
  constructor
  · intro hq
    have hconv : Convex ℝ {q : ℝ × ℝ | 0 ≤ 3 + q.1 - q.2 ∧ 0 ≤ 3 * q.1 + 2 * q.2 - 6 ∧
        0 ≤ 8 - 4 * q.1 - q.2} := by
      intro p hp r hr a b ha hb hab
      obtain ⟨hp1, hp2, hp3⟩ := hp
      obtain ⟨hr1, hr2, hr3⟩ := hr
      simp only [Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul]
      refine ⟨?_, ?_, ?_⟩
      · nlinarith [mul_nonneg ha hp1, mul_nonneg hb hr1]
      · nlinarith [mul_nonneg ha hp2, mul_nonneg hb hr2]
      · nlinarith [mul_nonneg ha hp3, mul_nonneg hb hr3]
    have hsub : vertices ⊆ {q : ℝ × ℝ | 0 ≤ 3 + q.1 - q.2 ∧ 0 ≤ 3 * q.1 + 2 * q.2 - 6 ∧
        0 ≤ 8 - 4 * q.1 - q.2} := by
      rintro v (rfl | rfl | rfl) <;> norm_num
    exact convexHull_min hsub hconv hq
  · rintro ⟨h1, h2, h3⟩
    have hv : ∀ i : Fin 3, (![(0, 3), (1, 4), (2, 0)] : Fin 3 → ℝ × ℝ) i ∈ convexHull ℝ vertices := by
      intro i
      apply subset_convexHull
      fin_cases i <;> simp [vertices]
    have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
        0 ≤ (![(8 - 4 * q.1 - q.2) / 5, (3 * q.1 + 2 * q.2 - 6) / 5, (3 + q.1 - q.2) / 5] :
          Fin 3 → ℝ) i := by
      intro i _
      fin_cases i <;> simp <;> linarith
    have hw1 : ∑ i : Fin 3, (![(8 - 4 * q.1 - q.2) / 5, (3 * q.1 + 2 * q.2 - 6) / 5,
        (3 + q.1 - q.2) / 5] : Fin 3 → ℝ) i = 1 := by
      simp [Fin.sum_univ_three]
      ring
    have hmem := (convex_convexHull ℝ vertices).sum_mem hw0 hw1 (fun i _ => hv i)
    have hq : q = ∑ i : Fin 3, (![(8 - 4 * q.1 - q.2) / 5, (3 * q.1 + 2 * q.2 - 6) / 5,
        (3 + q.1 - q.2) / 5] : Fin 3 → ℝ) i • (![(0, 3), (1, 4), (2, 0)] : Fin 3 → ℝ × ℝ) i := by
      refine Prod.ext ?_ ?_ <;> simp [Fin.sum_univ_three] <;> ring
    rw [hq]
    exact hmem

end OMA.Arxiv180308472

open OMA.Arxiv180308472 OMA.S_arxiv_1803_08472 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1803_08472.main := by
  constructor
  · ext d
    simp only [Set.mem_setOf_eq, Set.mem_Icc]
    constructor
    · rintro ⟨q, hq, h⟩
      obtain ⟨h1, h2, h3⟩ := (tri_iff q).mp hq
      constructor
      · have : (-2 : ℝ) ≤ (d : ℝ) := by linarith
        exact_mod_cast this
      · have : (d : ℝ) ≤ 3 := by linarith
        exact_mod_cast this
    · rintro ⟨h1, h2⟩
      have h1' : (-2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast h1
      have h2' : (d : ℝ) ≤ 3 := by exact_mod_cast h2
      refine ⟨(2 - 2 * (((d : ℝ) + 2) / 5), 3 * (((d : ℝ) + 2) / 5)), (tri_iff _).mpr ?_, ?_⟩
      · refine ⟨?_, ?_, ?_⟩ <;> simp only <;> linarith
      · simp only
        ring
  · ext d
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, y, hxy, rfl⟩
      obtain ⟨h1, h2, h3⟩ := (tri_iff _).mp hxy
      simp only at h1 h2 h3
      have h1' : 0 ≤ 3 + x - y := by exact_mod_cast h1
      have h2' : 0 ≤ 3 * x + 2 * y - 6 := by exact_mod_cast h2
      have h3' : 0 ≤ 8 - 4 * x - y := by exact_mod_cast h3
      omega
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨2, 0, (tri_iff _).mpr (by norm_num), by norm_num⟩
      · exact ⟨1, 2, (tri_iff _).mpr (by norm_num), by norm_num⟩
      · exact ⟨1, 3, (tri_iff _).mpr (by norm_num), by norm_num⟩
      · exact ⟨0, 3, (tri_iff _).mpr (by norm_num), by norm_num⟩
