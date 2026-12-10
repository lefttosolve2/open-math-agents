import OMAStatements.S_wp_tammes_problem_for_numbers_of_nodes_greater_than_14_except_24
import Mathlib

open OMA.S_wp_tammes_problem_for_numbers_of_nodes_greater_than_14_except_24

noncomputable def ff (s : ℝ) : Fin 18 → Point := fun i =>
  ![(1,0,0), (-1,0,0), (0,1,0), (0,-1,0), (0,0,1), (0,0,-1),
    (s/2,s/2,0), (s/2,-(s/2),0), (-(s/2),s/2,0), (-(s/2),-(s/2),0),
    (s/2,0,s/2), (s/2,0,-(s/2)), (-(s/2),0,s/2), (-(s/2),0,-(s/2)),
    (0,s/2,s/2), (0,s/2,-(s/2)), (0,-(s/2),s/2), (0,-(s/2),-(s/2))] i

set_option maxHeartbeats 0 in
theorem sepAll (s : ℝ) (hs2 : s ^ 2 = 2) (hs0 : 0 ≤ s) (hs1 : s ≤ 2) (i j : Fin 18) (h : i ≠ j) :
    2 - s ≤ chordSq (ff s i) (ff s j) := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | (simp [ff, chordSq]; nlinarith)

theorem OMA.solution : type_of% @OMA.S_wp_tammes_problem_for_numbers_of_nodes_greater_than_14_except_24.main := by
  have hs2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hs0 := Real.sqrt_nonneg 2
  have hlt : Real.sqrt 2 < 2 := by nlinarith
  have hinj : Function.Injective (ff (Real.sqrt 2)) := by
    intro i j hij
    by_contra hne
    have := sepAll _ hs2 hs0 hlt.le i j hne
    rw [hij] at this
    simp [chordSq] at this <;> linarith
  refine ⟨Finset.univ.image (ff (Real.sqrt 2)), by rw [Finset.card_image_of_injective _ hinj]; simp, ?_, ?_⟩
  · intro a ha
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at ha
    obtain ⟨i, rfl⟩ := ha
    fin_cases i <;> simp [ff, dot] <;> try nlinarith
  · intro a ha b hb hab
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at ha hb
    obtain ⟨i, rfl⟩ := ha
    obtain ⟨j, rfl⟩ := hb
    exact sepAll _ hs2 hs0 hlt.le i j (fun h => hab (by rw [h]))
