import OMAStatements.S_arxiv_2101_01296
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_01296.main := by
  intro M A hA hlo hhi
  set e := M / (8 * Real.pi) - 1 with he
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_lt_four
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
  have hM1 : 8 * Real.pi < M := by
    have : 3 * Real.pi ^ 2 ≤ (2 : ℝ) ^ (1 / 3 : ℝ) * 3 * Real.pi ^ 2 := by
      have : 0 ≤ 3 * Real.pi ^ 2 := by positivity
      nlinarith
    nlinarith
  have hsq : Real.pi ^ (3 / 2 : ℝ) = Real.pi * Real.sqrt Real.pi := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hpi, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hs2 : Real.sqrt Real.pi < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt hpi.le hpi4
  have hM2 : M < 16 * Real.pi := by
    rw [hsq] at hhi
    nlinarith
  have he0 : 0 < e := by
    rw [he, sub_pos, lt_div_iff₀ (by positivity)]
    linarith
  have he1 : e < 1 := by
    rw [he, sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro r hr s hs hrs
    simp only [OMA.S_arxiv_2101_01296.prefactor]
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (le_of_lt hr) hrs he0) hA
  · refine ⟨convex_Ioi 0, fun x hx y hy hxy a b ha hb hab => ?_⟩
    have h := (Real.strictConcaveOn_rpow he0 he1).2 (Set.mem_Ici.mpr (le_of_lt hx))
      (Set.mem_Ici.mpr (le_of_lt hy)) hxy ha hb hab
    simp only [smul_eq_mul] at h ⊢
    simp only [OMA.S_arxiv_2101_01296.prefactor]
    nlinarith [mul_lt_mul_of_pos_left h hA]
  · exact (tendsto_rpow_atTop he0).const_mul_atTop hA
