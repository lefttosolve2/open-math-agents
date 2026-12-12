import OMAStatements.S_wp_tammes_problem_for_numbers_of_nodes_greater_than_14_except_24
import Mathlib

open OMA.S_wp_tammes_problem_for_numbers_of_nodes_greater_than_14_except_24

namespace OMA.AuxTammes

/-- The 18 roots of `B₃`, normalised: `w` stands for `√2 / 2`. -/
def P (w : ℝ) : Fin 18 → Point :=
  ![(1, 0, 0),
    (-1, 0, 0),
    (0, 1, 0),
    (0, -1, 0),
    (0, 0, 1),
    (0, 0, -1),
    (w, w, 0),
    (w, -w, 0),
    (-w, w, 0),
    (-w, -w, 0),
    (w, 0, w),
    (w, 0, -w),
    (-w, 0, w),
    (-w, 0, -w),
    (0, w, w),
    (0, w, -w),
    (0, -w, w),
    (0, -w, -w)]

lemma unit (w : ℝ) (hw : w ^ 2 = 1 / 2) : ∀ i : Fin 18, dot (P w i) (P w i) = 1 := by
  intro i
  fin_cases i <;> simp [P, dot] <;> nlinarith

set_option maxHeartbeats 4000000 in
lemma sep (w : ℝ) (hw : w ^ 2 = 1 / 2) (h1 : 7 / 10 < w) (h2 : w < 8 / 10) :
    ∀ i j : Fin 18, i ≠ j → 2 - 2 * w ≤ chordSq (P w i) (P w j) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (simp [P, chordSq] <;> nlinarith)

end OMA.AuxTammes

open OMA.AuxTammes

theorem OMA.solution : type_of% @OMA.S_wp_tammes_problem_for_numbers_of_nodes_greater_than_14_except_24.main := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  obtain ⟨w, hwdef⟩ : ∃ w : ℝ, w = Real.sqrt 2 / 2 := ⟨_, rfl⟩
  have hw : w ^ 2 = 1 / 2 := by rw [hwdef, div_pow, hs2]; norm_num
  have h1 : 7 / 10 < w := by
    rw [hwdef]; nlinarith
  have h2 : w < 8 / 10 := by
    rw [hwdef]; nlinarith
  have e2 : (2:ℝ) - Real.sqrt 2 = 2 - 2 * w := by rw [hwdef]; ring
  have hsep := sep w hw h1 h2
  have hinj : Function.Injective (P w) := by
    intro i j hij
    by_contra hne
    have := hsep i j hne
    rw [hij] at this
    have h0 : chordSq (P w j) (P w j) = 0 := by simp [chordSq]
    rw [h0] at this
    linarith
  classical
  refine ⟨Finset.univ.image (P w), ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj]; rfl
  · intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 ha
    exact unit w hw i
  · intro a ha b hb hab
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hb
    rw [e2]
    exact hsep i j (fun h => hab (by rw [h]))
