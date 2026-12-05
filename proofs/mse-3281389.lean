import OMAStatements.S_mse_3281389
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3281389.main := by
  refine ⟨?_, ?_⟩
  · intro f h1 h5 hle
    have step : ∀ x, f (x + 1) = f x + 1 := by
      intro x
      have a1 : f (x + 2) ≤ f (x + 1) + 1 := by
        have := hle (x + 1); rwa [show x + 1 + 1 = x + 2 by ring] at this
      have a2 : f (x + 3) ≤ f (x + 2) + 1 := by
        have := hle (x + 2); rwa [show x + 2 + 1 = x + 3 by ring] at this
      have a3 : f (x + 4) ≤ f (x + 3) + 1 := by
        have := hle (x + 3); rwa [show x + 3 + 1 = x + 4 by ring] at this
      have a4 : f (x + 5) ≤ f (x + 4) + 1 := by
        have := hle (x + 4); rwa [show x + 4 + 1 = x + 5 by ring] at this
      have a0 := hle x
      have b := h5 x
      linarith
    have hn : ∀ n : ℕ, f ((n : ℝ) + 1) = (n : ℝ) + 1 := by
      intro n
      induction n with
      | zero => simpa using h1
      | succ k ih =>
        push_cast
        rw [step, ih]
    have h2016 : f 2016 = 2016 := by
      have := hn 2015
      norm_num at this
      exact this
    refine ⟨by rw [h2016]; norm_num, ?_, by rw [h2016]; norm_num⟩
    intro h
    have := h 0
    linarith
  · have hf : ⌊(1 / 2 : ℝ)⌋ = 0 := by
      rw [Int.floor_eq_zero_iff]
      constructor <;> norm_num
    refine ⟨fun x => (⌊x⌋ : ℝ), ?_, ?_, ?_, ?_⟩
    · simp
    · intro x
      show (⌊x + 5⌋ : ℝ) ≥ (⌊x⌋ : ℝ) + 5
      have e : ⌊x + 5⌋ = ⌊x⌋ + 5 := by
        first
        | (have := Int.floor_add_intCast x 5; push_cast at this; exact this)
        | (have := Int.floor_add_natCast x 5; push_cast at this; exact this)
        | (rw [show x + 5 = x + ((5 : ℤ) : ℝ) by norm_num, Int.floor_add_intCast])
        | simp
      rw [e]
      push_cast
      linarith
    · intro x
      show (⌊x + 1⌋ : ℝ) ≤ (⌊x⌋ : ℝ) + 1
      rw [Int.floor_add_one]
      push_cast
      linarith
    · intro h
      have := h 0 (1 / 2)
      simp only [zero_add, Int.floor_zero, Int.cast_zero, hf] at this
      norm_num at this
