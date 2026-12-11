import OMAStatements.S_mse_2303799
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2303799.main := by
  intro n hn
  set φ := Real.pi / (2 * (n : ℝ) + 1) with hφ
  have key : ∀ m : ℕ, 2 * Real.sin φ * ∑ k ∈ Finset.Icc (1 : ℕ) m, Real.cos (2 * k * φ) = Real.sin ((2 * m + 1) * φ) - Real.sin φ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
      have h1 : Real.sin ((2 * ((m + 1 : ℕ) : ℝ) + 1) * φ) = Real.sin (2 * ((m : ℝ) + 1) * φ + φ) := by
        congr 1
        push_cast
        ring
      have h2 : Real.sin ((2 * (m : ℝ) + 1) * φ) = Real.sin (2 * ((m : ℝ) + 1) * φ - φ) := by
        congr 1
        ring
      have h3 : Real.cos (2 * ((m + 1 : ℕ) : ℝ) * φ) = Real.cos (2 * ((m : ℝ) + 1) * φ) := by
        rw [Nat.cast_succ]
      rw [h1, h2, h3, Real.sin_add, Real.sin_sub]
      ring
  have hk := key n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hπ : (2 * (n : ℝ) + 1) * φ = Real.pi := by
    rw [hφ]
    field_simp
  rw [hπ, Real.sin_pi] at hk
  have hs : 0 < Real.sin φ := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [hφ, div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hsum : ∑ k ∈ Finset.Icc (1 : ℕ) n, Real.cos (2 * k * Real.pi / (2 * n + 1)) = ∑ k ∈ Finset.Icc (1 : ℕ) n, Real.cos (2 * k * φ) :=
    Finset.sum_congr rfl (fun k _ => by congr 1; rw [hφ]; ring)
  rw [hsum]
  have h2 : Real.sin φ * (2 * ∑ k ∈ Finset.Icc (1 : ℕ) n, Real.cos (2 * k * φ) + 1) = 0 := by
    linear_combination hk
  rcases mul_eq_zero.mp h2 with h | h
  · linarith
  · linarith
