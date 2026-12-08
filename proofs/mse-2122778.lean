import OMAStatements.S_mse_2122778
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2122778.main := by
  intro a ha hs ε hε
  by_contra h
  rw [Filter.not_frequently] at h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h
  have hε' := hε.ne'
  have h1 : Summable (fun n : ℕ => ε / ((n + (N + 1) : ℕ) : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      ((summable_nat_add_iff (f := a) (N + 1)).mpr hs)
    have hn := hN (n + (N + 1)) (by omega)
    push_neg at hn
    have hpos : (0 : ℝ) < ((n + (N + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_iff₀ hpos]
    linarith [mul_comm (((n + (N + 1) : ℕ) : ℝ)) (a (n + (N + 1)))]
  have h3 : Summable (fun n : ℕ => 1 / ((n + (N + 1) : ℕ) : ℝ)) := by
    refine (h1.mul_left (1 / ε)).congr (fun n => ?_)
    have hpos : ((n + (N + 1) : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
    first
    | (field_simp; done)
    | (field_simp; ring)
  exact Real.not_summable_one_div_natCast
    ((summable_nat_add_iff (f := fun m : ℕ => 1 / (m : ℝ)) (N + 1)).mp h3)
