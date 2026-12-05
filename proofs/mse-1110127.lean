import OMAStatements.S_mse_1110127
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1110127.main := by
  intro x
  constructor
  · rintro ⟨m, rfl⟩ n _
    have hf : ∀ k : ℕ, ⌊(k : ℝ) * (m : ℝ)⌋ = (k : ℤ) * m := by
      intro k
      rw [show (k : ℝ) * (m : ℝ) = ((k * m : ℤ) : ℝ) by push_cast; ring, Int.floor_intCast]
    simp only [hf, Int.floor_intCast]
    have s : ∀ N : ℕ, 2 * ∑ k ∈ Finset.Icc 1 N, (k : ℤ) * m = (N : ℤ) * (m + N * m) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
        push_cast; ring
    exact s n
  · intro h
    set a : ℕ → ℤ := fun n => ⌊(n : ℝ) * x⌋ with ha
    have hrec : ∀ n : ℕ, 1 ≤ n → ((n : ℤ) - 1) * a (n + 1) = n * a n - a 1 := by
      intro n hn
      have h1 := h n hn
      have h2 := h (n + 1) (by omega)
      rw [Finset.sum_Icc_succ_top (by omega)] at h2
      simp only [ha] at h1 h2 ⊢
      push_cast at h1 h2 ⊢
      simp only [Nat.cast_one, one_mul] at h1 h2 ⊢
      linarith
    set c := a 2 - a 1 with hc
    have hlin : ∀ n : ℕ, 1 ≤ n → a n = a 1 + ((n : ℤ) - 1) * c := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
        rcases Nat.lt_or_ge n 2 with hn2 | hn2
        · interval_cases n
          · simp
          · simp [hc]
        · have e := hrec n (by omega)
          rw [ih (by omega)] at e
          have hpos : (0 : ℤ) < (n : ℤ) - 1 := by
            have : (2 : ℤ) ≤ n := by exact_mod_cast hn2
            linarith
          have : ((n : ℤ) - 1) * a (n + 1) = ((n : ℤ) - 1) * (a 1 + ((n + 1 : ℕ) - 1) * c) := by
            rw [e]; push_cast; ring
          have := mul_left_cancel₀ hpos.ne' this
          exact this
    have ha1 : a 1 = ⌊x⌋ := by simp [ha]
    set d : ℤ := c - ⌊x⌋ with hd
    set e : ℝ := x - ⌊x⌋ with he
    have he0 : 0 ≤ e := by have := Int.floor_le x; linarith
    have he1 : e < 1 := by have := Int.lt_floor_add_one x; linarith
    have key : ∀ n : ℕ, 1 ≤ n →
        (((n : ℤ) - 1) * d : ℝ) ≤ n * e ∧ (n : ℝ) * e < ((n : ℤ) - 1) * d + 1 := by
      intro n hn
      have hl := hlin n hn
      rw [ha1] at hl
      have f1 := Int.floor_le ((n : ℝ) * x)
      have f2 := Int.lt_floor_add_one ((n : ℝ) * x)
      have hl' : (a n : ℝ) = (⌊x⌋ : ℝ) + ((n : ℝ) - 1) * (c : ℝ) := by
        rw [hl]; push_cast; ring
      simp only [ha] at hl'
      rw [hl'] at f1 f2
      rw [he, hd]
      push_cast
      constructor <;> nlinarith
    refine ⟨⌊x⌋, ?_⟩
    by_contra hne
    have hepos : 0 < e := by
      rcases he0.eq_or_lt with h0 | h0
      · exact absurd (by linarith : x = ⌊x⌋) hne
      · exact h0
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / e + 1 / (1 - e))
    have hN1 : 1 ≤ N := by
      have : (0 : ℝ) < 1 / e + 1 / (1 - e) := by
        have : 0 < 1 - e := by linarith
        positivity
      exact_mod_cast (show (0 : ℝ) < N by linarith)
    obtain ⟨k1, k2⟩ := key N hN1
    push_cast at k1 k2
    have hNe : 1 < (N : ℝ) * e := by
      have : 1 / e < N := by
        have : 0 < 1 / (1 - e) := by have : 0 < 1 - e := by linarith
                                     positivity
        linarith
      rw [div_lt_iff₀ hepos] at this; linarith
    have hNe' : 1 < (N : ℝ) * (1 - e) := by
      have : 1 / (1 - e) < N := by
        have : 0 < 1 / e := by positivity
        linarith
      rw [div_lt_iff₀ (by linarith)] at this; linarith
    rcases le_or_gt d 0 with hd0 | hd0
    · have : (((N : ℤ) - 1) * d : ℝ) ≤ 0 := by
        have : (0 : ℝ) ≤ (N : ℝ) - 1 := by
          have : (1 : ℝ) ≤ N := by exact_mod_cast hN1
          linarith
        have : (d : ℝ) ≤ 0 := by exact_mod_cast hd0
        push_cast; nlinarith
      push_cast at this
      linarith
    · have : (((N : ℤ) - 1) : ℝ) ≤ (((N : ℤ) - 1) * d : ℝ) := by
        have : (1 : ℝ) ≤ d := by exact_mod_cast hd0
        have : (0 : ℝ) ≤ (N : ℝ) - 1 := by
          have : (1 : ℝ) ≤ N := by exact_mod_cast hN1
          linarith
        push_cast; nlinarith
      push_cast at this
      linarith
