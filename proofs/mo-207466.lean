import OMAStatements.S_mo_207466
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_207466.main := by
  refine ⟨{x : ℝ | 0 < id x}, id, contDiff_id, rfl, ?_, ?_, ?_⟩
  · intro x _
    simp
  · have h1 : ({x : ℝ | 0 < id x} : Set ℝ) = Set.Ioi 0 := rfl
    have h2 : Metric.ball (0:ℝ) 1 = Set.Ioo (-1) 1 := by
      ext x; simp [abs_lt]
    rw [h1, h2]
    exact ⟨(Real.expOrderIso.symm.toHomeomorph).trans (orderIsoIooNegOneOne ℝ).toHomeomorph⟩
  · rintro ⟨f, K, hK, -, hf⟩
    have hx : (0:ℝ) < id 1 := by simp
    have hy : (0:ℝ) < id (1 + 3 * K) := by simp; linarith
    obtain ⟨h, -⟩ := hf ⟨1, hx⟩ ⟨1 + 3 * K, hy⟩
    have hd : dist (⟨1, hx⟩ : {x : ℝ | 0 < id x}) ⟨1 + 3 * K, hy⟩ = 3 * K := by
      rw [Subtype.dist_eq, Real.dist_eq]
      show |1 - (1 + 3 * K)| = 3 * K
      rw [abs_of_neg (by linarith)]; ring
    have hb : dist (f ⟨1, hx⟩) (f ⟨1 + 3 * K, hy⟩) < 2 := by
      rw [Subtype.dist_eq]
      have a := (f ⟨1, hx⟩).2
      have b := (f ⟨1 + 3 * K, hy⟩).2
      rw [Metric.mem_ball] at a b
      calc _ ≤ dist ((f ⟨1, hx⟩ : ℝ)) 0 + dist (0:ℝ) (f ⟨1 + 3 * K, hy⟩) := dist_triangle _ _ _
        _ < 1 + 1 := by rw [dist_comm (0:ℝ)]; exact add_lt_add a b
        _ = 2 := by norm_num
    rw [hd] at h
    nlinarith
