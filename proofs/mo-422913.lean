import OMAStatements.S_mo_422913
import Mathlib.Tactic

-- Problem: the maximal torus through x ≠ 0 in so(3) (MathOverflow 422913)
-- Credit: @yhay81
-- With X = [[0,a,b],[-a,0,c],[-b,-c,0]] and Y likewise with (d,e,f), XY = YX says
-- bf = ce, af = dc, ae = db, i.e. (d,e,f) is parallel to (a,b,c) ≠ 0.

namespace OMA.P422913

theorem skew_form (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M.transpose = -M) :
    M = !![0, M 0 1, M 0 2; -M 0 1, 0, M 1 2; -M 0 2, -M 1 2, 0] := by
  have h : ∀ i j, M j i = -M i j := fun i j => by
    have := congrFun (congrFun hM i) j
    simpa using this
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  all_goals first
    | (have := h 0 0; linarith)
    | (have := h 1 1; linarith)
    | (have := h 2 2; linarith)
    | (have := h 0 1; linarith)
    | (have := h 0 2; linarith)
    | (have := h 1 2; linarith)

theorem key (a b c d e f : ℝ) (hne : ¬ (a = 0 ∧ b = 0 ∧ c = 0))
    (h1 : b * f = c * e) (h2 : a * f = d * c) (h3 : a * e = d * b) :
    ∃ k : ℝ, d = k * a ∧ e = k * b ∧ f = k * c := by
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · have hc : c ≠ 0 := fun hc => hne ⟨ha, hb, hc⟩
      subst ha hb
      refine ⟨f / c, ?_, ?_, ?_⟩
      · have : d * c = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · simp [h]
        · exact absurd h hc
      · have : c * e = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h hc
        · simp [h]
      · field_simp
    · subst ha
      refine ⟨e / b, ?_, ?_, ?_⟩
      · have : d * b = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · simp [h]
        · exact absurd h hb
      · field_simp
      · field_simp; linarith
  · refine ⟨d / a, ?_, ?_, ?_⟩
    · field_simp
    · field_simp; linarith
    · field_simp; linarith

end OMA.P422913

open OMA.P422913 in
theorem OMA.solution : type_of% @OMA.S_mo_422913.main := by
  intro X hX hX0 Y hY
  constructor
  · intro hXY
    rw [skew_form X hX, skew_form Y hY] at hXY
    have e01 := congrFun (congrFun hXY 0) 1
    have e02 := congrFun (congrFun hXY 0) 2
    have e12 := congrFun (congrFun hXY 1) 2
    simp [Matrix.mul_apply, Fin.sum_univ_three] at e01 e02 e12
    have hne : ¬ (X 0 1 = 0 ∧ X 0 2 = 0 ∧ X 1 2 = 0) := by
      rintro ⟨h1, h2, h3⟩
      apply hX0
      rw [skew_form X hX, h1, h2, h3]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    obtain ⟨k, hd, he, hf⟩ := key (X 0 1) (X 0 2) (X 1 2) (Y 0 1) (Y 0 2) (Y 1 2) hne
      (by linarith) (by linarith) (by linarith)
    refine ⟨k, ?_⟩
    rw [skew_form X hX, skew_form Y hY, hd, he, hf]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  · rintro ⟨c, rfl⟩
    rw [Matrix.mul_smul, Matrix.smul_mul]
