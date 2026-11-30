import OMAStatements.S_mo_139906
import Mathlib

open OMA.S_mo_139906

theorem S8_pm (u v : ℂ) (r : ℝ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : v = (r : ℂ) * u) :
    v = u ∨ v = -u := by
  have hr : |r| = 1 := by
    rw [h, norm_mul, Complex.norm_real, hu, mul_one] at hv
    simpa using hv
  rcases (abs_eq zero_le_one).1 hr with h1 | h1
  · left; rw [h, h1]; simp
  · right; rw [h, h1]; simp

theorem OMA.solution : type_of% @OMA.S_mo_139906.main := by
  classical
  refine ⟨3, SimpleGraph.pathGraph 3, SimpleGraph.pathGraph_connected 2, ?_, ?_⟩
  · intro h
    have : (SimpleGraph.pathGraph 3).Adj 0 2 := by rw [h]; decide
    rw [SimpleGraph.pathGraph_adj] at this
    simp at this
  · intro z a hz _ h
    have N0 : (SimpleGraph.pathGraph 3).neighborFinset 0 = {1} := by
      ext j; rw [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj]
      fin_cases j <;> simp
    have N2 : (SimpleGraph.pathGraph 3).neighborFinset 2 = {1} := by
      ext j; rw [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj]
      fin_cases j <;> simp
    have h0 := h 0
    have h2 := h 2
    rw [N0, Finset.sum_singleton] at h0
    rw [N2, Finset.sum_singleton] at h2
    have e1 : z 1 = z 0 ∨ z 1 = -z 0 :=
      S8_pm (z 0) (z 1) (a 0 - 1) (hz 0) (hz 1) (by push_cast; linear_combination h0)
    have e2 : z 2 = z 1 ∨ z 2 = -z 1 := by
      rcases S8_pm (z 2) (z 1) (a 2 - 1) (hz 2) (hz 1) (by push_cast; linear_combination h2)
        with h' | h'
      · left; exact h'.symm
      · right; rw [h']; ring
    have e3 : z 2 = z 0 ∨ z 2 = -z 0 := by
      rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2
      · left; rw [e2, e1]
      · right; rw [e2, e1]
      · right; rw [e2, e1]
      · left; rw [e2, e1]; ring
    refine ⟨z 0, fun i => ?_⟩
    fin_cases i
    · exact Or.inl rfl
    · exact e1
    · exact e3
