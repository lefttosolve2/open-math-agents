import OMAStatements.S_arxiv_2610_21889
import Mathlib

/-!
arXiv 2610.21889, Lemma 3.3: stability on fixed-length blocks.
Choose N with consecutive differences below δ = ε/(2(m+1)) past N. By
induction |x (n+d) - x n| ≤ d δ, which is below ε/2 for d ≤ m; conclude with
the triangle inequality.

AI-assisted (Claude). Credit @timlantin.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_21889.main := by
  intro x hx η ε m hε
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = ε / (2 * ((m:ℝ) + 1)) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; positivity
  have hmδ : ((m:ℝ) + 1) * δ = ε / 2 := by rw [hδdef]; field_simp
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hx) δ hδ
  refine ⟨N, fun n hn hclose k hnk hkm => ?_⟩
  have step : ∀ d : ℕ, |x (n + d) - x n| ≤ (d:ℝ) * δ := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 := hN (n + d) (by omega)
      simp only [Real.dist_eq, sub_zero] at h1
      have h2 : x (n + (d+1)) - x n = (x (n + d + 1) - x (n+d)) + (x (n+d) - x n) := by
        rw [← Nat.add_assoc]; ring
      have h3 := abs_add_le (x (n + d + 1) - x (n+d)) (x (n+d) - x n)
      have h4 : ((d+1:ℕ):ℝ) * δ = (d:ℝ) * δ + δ := by push_cast; ring
      rw [h2, h4]
      linarith
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnk
  have hd : (d:ℝ) ≤ (m:ℝ) := by exact_mod_cast (by omega : d ≤ m)
  have h4 := step d
  have h5 : (d:ℝ) * δ ≤ (m:ℝ) * δ := mul_le_mul_of_nonneg_right hd hδ.le
  have h6 : ((m:ℝ) + 1) * δ = (m:ℝ) * δ + δ := by ring
  have h7 : x (n + d) - η = (x (n+d) - x n) + (x n - η) := by ring
  have h8 := abs_add_le (x (n+d) - x n) (x n - η)
  rw [h7]
  linarith
