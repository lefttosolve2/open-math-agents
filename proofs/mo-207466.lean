import OMAStatements.S_mo_207466
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_207466.main := by
  refine ⟨Set.Ioi (0 : ℝ), fun x => x, contDiff_id, rfl, ?_, ?_, ?_⟩
  · intro x _
    simp
  · exact ⟨Real.expOrderIso.toHomeomorph.symm.trans Homeomorph.unitBall⟩
  · rintro ⟨f, K, hK, -, h⟩
    have h1 : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := by
      simp only [Set.mem_Ioi]; linarith
    have h2 : (2 * K + 2 : ℝ) ∈ Set.Ioi (0 : ℝ) := by
      simp only [Set.mem_Ioi]; linarith
    have key := (h ⟨1, h1⟩ ⟨2 * K + 2, h2⟩).1
    have hd : dist (f ⟨1, h1⟩) (f ⟨2 * K + 2, h2⟩) < 2 := by
      have a := (f ⟨1, h1⟩).2
      have b := (f ⟨2 * K + 2, h2⟩).2
      rw [Metric.mem_ball] at a b
      rw [Subtype.dist_eq]
      have t := dist_triangle_right (f ⟨1, h1⟩ : ℝ) (f ⟨2 * K + 2, h2⟩ : ℝ) 0
      linarith
    have hx : dist (⟨1, h1⟩ : Set.Ioi (0 : ℝ)) ⟨2 * K + 2, h2⟩ = 2 * K + 1 := by
      rw [Subtype.dist_eq, Real.dist_eq]
      show |(1 : ℝ) - (2 * K + 2)| = 2 * K + 1
      rw [abs_of_nonpos (by linarith)]
      ring
    rw [hx] at key
    have m := mul_lt_mul_of_pos_left hd hK
    linarith
