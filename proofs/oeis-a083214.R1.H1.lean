import OMAReductions.R_oeis_a083214_R1

namespace A9A083214

open Filter Asymptotics

theorem bridge (a : ℕ → ℕ)
    (h : ∀ m : ℕ, 0 < m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      m * a n ≤ (3 * m + 1) * n ∧ 3 * m * n ≤ m * a n + n) :
    (fun n : ℕ => (a n : ℝ) - 3 * n) =o[Filter.atTop] (fun n : ℕ => (n : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / c)
  have hpos : (0 : ℝ) < 1 / c := by positivity
  have hmr : (0 : ℝ) < m := hpos.trans hm
  have hm0 : 0 < m := by exact_mod_cast hmr
  obtain ⟨N, hN⟩ := h m hm0
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h1, h2⟩ := hN n hn
  have h1' : (m : ℝ) * a n ≤ (3 * m + 1) * n := by exact_mod_cast h1
  have h2' : 3 * (m : ℝ) * n ≤ m * a n + n := by exact_mod_cast h2
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hcm : 1 ≤ c * m := by
    rw [div_lt_iff₀ hc] at hm
    linarith
  have hkey : (n : ℝ) ≤ c * m * n := by nlinarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hn0, abs_le]
  constructor
  · nlinarith
  · nlinarith

end A9A083214

theorem OMA.solution : OMA.R_oeis_a083214_R1.H1 := by
  unfold OMA.R_oeis_a083214_R1.H1
  exact A9A083214.bridge _
