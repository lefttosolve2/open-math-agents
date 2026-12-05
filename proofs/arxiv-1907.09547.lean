import OMAStatements.S_arxiv_1907_09547
import Mathlib

/-!
Take a nearest point y of the closed set S to x (proper space). Adding the weak subgradient
inequality at y, the normal cone inequality at y and sharpness at x, and using Cauchy-Schwarz,
we get the norm of a + b times d is at least mu d - eta/2 d^2, where d = dist x y > 0. The distance
bound eta d at most gamma mu then gives the norm is at least (1 - gamma/2) mu.
-/

open scoped InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_arxiv_1907_09547.main := by
  intro n f X U η μ γ m hXU _ _ _ hη _ _ _ _ S hSne hScl hsharp x hxX hxS hdist
  rw [Metric.le_infEDist]
  rintro v ⟨a, ha, b, hb, rfl⟩
  rw [edist_dist, dist_zero_left]
  apply ENNReal.ofReal_le_ofReal
  obtain ⟨y, hyS, hxy⟩ := hScl.exists_infDist_eq_dist hSne x
  obtain ⟨hyX, hfy⟩ := hyS
  have hne : x ≠ y := by
    rintro rfl
    exact hxS ⟨hyX, hfy⟩
  have hd : 0 < dist x y := dist_pos.mpr hne
  have hnorm : ‖y - x‖ = dist x y := by rw [dist_comm, dist_eq_norm]
  have h1 : f x + ⟪a, y - x⟫_ℝ ≤ f y + η / 2 * ‖y - x‖ ^ 2 := ha y (hXU hyX)
  have h2 : ⟪b, y - x⟫_ℝ ≤ 0 := hb y hyX
  have h3 := hsharp x hxX
  rw [hxy] at h3 hdist
  have hcs := neg_le_of_abs_le (abs_real_inner_le_norm (a + b) (y - x))
  rw [inner_add_left] at hcs
  rw [hnorm] at h1 hcs
  rw [hfy] at h1
  have h4 : η * dist x y ≤ γ * μ := by
    rw [le_div_iff₀ hη] at hdist
    linarith
  have key : (1 - γ / 2) * μ * dist x y ≤ ‖a + b‖ * dist x y := by
    nlinarith [mul_le_mul_of_nonneg_right h4 hd.le]
  exact le_of_mul_le_mul_right key hd
