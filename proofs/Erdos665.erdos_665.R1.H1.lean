import OMAReductions.R_Erdos665_erdos_665_R1
import Mathlib

open Filter in
theorem OMA.solution : OMA.R_Erdos665_erdos_665_R1.H1 := by
  rintro ⟨C, N, hC, h⟩
  refine ⟨(C : ℝ), by exact_mod_cast hC, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨H, h1, h2⟩ := h n hn
  refine ⟨H, ⟨fun e he => (h1 e he).1, ?_⟩, ?_⟩
  · intro S hS
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hS
    obtain ⟨e, ⟨he, hx, hy⟩, huniq⟩ := h2 x y hxy
    refine ⟨e, ⟨he, ?_⟩, ?_⟩
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hx
      · exact hy
    · rintro e' ⟨he', hsub⟩
      exact huniq e' ⟨he', hsub (by simp), hsub (by simp)⟩
  · intro e he
    obtain ⟨_, h3, h4⟩ := h1 e he
    refine ⟨h3, ?_⟩
    have h5 : (n : ℝ) < ((e.card : ℝ) + (C : ℝ)) ^ 2 := by exact_mod_cast h4
    have h6 : (0 : ℝ) < (e.card : ℝ) + (C : ℝ) := by
      have : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
      positivity
    have h7 : Real.sqrt (n : ℝ) < (e.card : ℝ) + (C : ℝ) := (Real.sqrt_lt' h6).mpr h5
    linarith
