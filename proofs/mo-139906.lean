import OMAStatements.S_mo_139906
import Mathlib

theorem OMA.mo139906_aux (p q : ℂ) (a : ℝ) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (h : p + q = (a : ℂ) * p) : q = p ∨ q = -p := by
  have hq' : q = ((a - 1 : ℝ) : ℂ) * p := by push_cast; linear_combination h
  have habs : |a - 1| = 1 := by
    have := congrArg norm hq'
    rw [norm_mul, hp, hq, Complex.norm_real, Real.norm_eq_abs, mul_one] at this
    linarith
  rcases (abs_eq zero_le_one).mp habs with h1 | h1
  · left; rw [hq', h1]; simp
  · right; rw [hq', h1]; push_cast; ring

theorem OMA.solution : type_of% @OMA.S_mo_139906.main := by
  refine ⟨3, SimpleGraph.pathGraph 3, SimpleGraph.pathGraph_connected 2, ?_, ?_⟩
  · intro h
    have h02 : ¬ (SimpleGraph.pathGraph 3).Adj 0 2 := by simp [SimpleGraph.pathGraph_adj]
    rw [h] at h02
    exact h02 (by simp)
  · unfold OMA.S_mo_139906.ForcesSigns
    intro z a hz ha hsum
    have h0 : z 0 + z 1 = (a 0 : ℂ) * z 0 := by
      have h := hsum 0
      rw [Finset.sum_eq_single_of_mem 1 ?_ ?_] at h
      · exact h
      · simp [SimpleGraph.pathGraph_adj]
      · intro b hb hb1
        exfalso
        rw [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj] at hb
        fin_cases b <;> simp_all
    have h2 : z 2 + z 1 = (a 2 : ℂ) * z 2 := by
      have h := hsum 2
      rw [Finset.sum_eq_single_of_mem 1 ?_ ?_] at h
      · exact h
      · simp [SimpleGraph.pathGraph_adj]
      · intro b hb hb1
        exfalso
        rw [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj] at hb
        fin_cases b <;> simp_all
    have A := OMA.mo139906_aux (z 0) (z 1) (a 0) (hz 0) (hz 1) h0
    have B := OMA.mo139906_aux (z 2) (z 1) (a 2) (hz 2) (hz 1) h2
    have C : z 2 = z 0 ∨ z 2 = -z 0 := by
      rcases A with h1 | h1 <;> rcases B with h3 | h3
      · left; linear_combination h1 - h3
      · right; linear_combination h3 - h1
      · right; linear_combination h1 - h3
      · left; linear_combination h3 - h1
    refine ⟨z 0, fun i => ?_⟩
    fin_cases i
    · left; rfl
    · exact A
    · exact C
