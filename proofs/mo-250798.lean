import OMAStatements.S_mo_250798
import Mathlib

-- Problem: mo-250798
-- Upstream: https://mathoverflow.net/questions/250798
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux250798
open OMA.S_mo_250798

theorem expand {E F G : Type} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (A : E →ₗ[ℝ] F) (J : E →ₗ[ℝ] G) (b : F) (α : ℝ) (x h : E) (t : ℝ) :
    l2Loss A J b α (x + t • h) = l2Loss A J b α x +
      2 * t * (inner ℝ (A x - b) (A h) + α * inner ℝ (J x) (J h)) +
      t ^ 2 * (‖A h‖ ^ 2 + α * ‖J h‖ ^ 2) := by
  unfold l2Loss
  have h1 : A (x + t • h) - b = (A x - b) + t • A h := by
    rw [map_add, map_smul]; abel
  have h2 : J (x + t • h) = J x + t • J h := by rw [map_add, map_smul]
  rw [h1, h2, norm_add_sq_real, norm_add_sq_real, norm_smul, norm_smul, inner_smul_right,
    inner_smul_right, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
  ring

end OMA.Aux250798

open OMA.S_mo_250798 in
theorem OMA.solution : type_of% @OMA.S_mo_250798.main := by
  intro E F G H _ _ _ _ _ _ _ _ A J D b α x y hα hx hy
  have hxy := hx y
  have hyx := hy x
  set c := inner ℝ (A x - b) (A (y - x)) + α * inner ℝ (J x) (J (y - x)) with hc
  set q := ‖A (y - x)‖ ^ 2 + α * ‖J (y - x)‖ ^ 2 with hq
  have hq0 : 0 ≤ q := by positivity
  have hc0 : c = 0 := by
    have key := hx (x + (-c / (q + 1)) • (y - x))
    rw [OMA.Aux250798.expand] at key
    rw [← hc, ← hq] at key
    have hq1 : 0 < q + 1 := by linarith
    have : 0 ≤ c ^ 2 * (-(q + 2)) / (q + 1) ^ 2 := by
      have e : 2 * (-c / (q + 1)) * c + (-c / (q + 1)) ^ 2 * q =
          c ^ 2 * (-(q + 2)) / (q + 1) ^ 2 := by field_simp; ring
      linarith
    have h3 : c ^ 2 * (-(q + 2)) / (q + 1) ^ 2 ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      nlinarith [sq_nonneg c]
    have h4 : c ^ 2 * (q + 2) = 0 := by
      have : c ^ 2 * (-(q + 2)) / (q + 1) ^ 2 = 0 := le_antisymm h3 this
      rw [div_eq_zero_iff] at this
      rcases this with h | h
      · linarith
      · exfalso; have : (q + 1) ^ 2 ≠ 0 := by positivity
        exact this h
    rcases mul_eq_zero.mp h4 with h | h
    · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
    · linarith
  have hLy : l2Loss A J b α y = l2Loss A J b α x + q := by
    have := OMA.Aux250798.expand A J b α x (y - x) 1
    rw [one_smul, add_sub_cancel] at this
    rw [this, ← hc, ← hq, hc0]; ring
  have hsym : ‖A (x - y)‖ ^ 2 + α * ‖J (x - y)‖ ^ 2 = q := by
    rw [hq, ← neg_sub y x, map_neg, map_neg, norm_neg, norm_neg]
  have hD : ‖D y‖ ^ 2 ≤ ‖D x‖ ^ 2 := by nlinarith
  refine ⟨?_, ?_⟩
  · exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hD
  · rw [hsym]; nlinarith
