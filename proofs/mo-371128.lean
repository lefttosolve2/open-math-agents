import OMAStatements.S_mo_371128
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_371128.main := by
  intro V _ _ G ω J
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    ext <;> simp [J]
  · intro x y
    simp only [ω, G, J, inner_neg_left]
    ring
  · intro x y
    simp only [ω, G, J, Prod.fst_neg, Prod.snd_neg, inner_neg_left, neg_neg]
    ring
  · intro x y
    simp only [G, J, inner_neg_left, inner_neg_right, neg_neg]
    ring
  · intro α g hα
    constructor
    · intro y
      rw [hα y]
      simp only [ω, G, J, Prod.fst_neg, Prod.snd_neg, inner_neg_left, neg_neg]
      ring
    · intro X hX
      have h1 : ∀ a : V, inner ℝ (X.2 + g.1) a = (0:ℝ) := by
        intro a
        have := hX (a, 0)
        rw [hα] at this
        simp only [ω, G, inner_zero_right] at this
        rw [inner_add_left]
        linarith
      have h2 : ∀ b : V, inner ℝ (X.1 - g.2) b = (0:ℝ) := by
        intro b
        have := hX (0, b)
        rw [hα] at this
        simp only [ω, G, inner_zero_right] at this
        rw [inner_sub_left]
        linarith
      have e1 : X.2 + g.1 = 0 := inner_self_eq_zero.mp (h1 _)
      have e2 : X.1 - g.2 = 0 := inner_self_eq_zero.mp (h2 _)
      ext
      · simp [J]; exact sub_eq_zero.mp e2
      · simp [J]; exact eq_neg_of_add_eq_zero_left e1
