import OMAStatements.S_mo_430216
import Mathlib

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_430216.main := by
  intro E _ _ _ R k r hsym hk hsec U V Vpp hU hV hVpp
  obtain ⟨h1, h2, h3, _⟩ := hsym
  refine ⟨by rw [hVpp, norm_neg], ?_⟩
  set c : ℝ := k * ‖U‖ ^ 2 with hc
  have hc0 : 0 ≤ c := mul_nonneg hk (sq_nonneg _)
  -- symmetry of the Jacobi form
  have hS : ∀ x z : E, ⟪R x U U, z⟫_ℝ = ⟪R z U U, x⟫_ℝ := by
    intro x z
    rw [h3 x U U z, h1 U z x, inner_neg_left, h2 z U x U, neg_neg]
  have hup : ∀ x : E, ⟪R x U U, x⟫_ℝ ≤ c * ‖x‖ ^ 2 := by
    intro x
    have := (hsec x U).2
    have : k * (‖x‖ ^ 2 * ‖U‖ ^ 2 - ⟪x, U⟫_ℝ ^ 2) ≤ k * (‖x‖ ^ 2 * ‖U‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ⟪x, U⟫_ℝ]) hk
    rw [hc]; nlinarith
  set w := R V U U with hw
  have hb : ⟪R V U U, w⟫_ℝ = ‖w‖ ^ 2 := by rw [← hw, real_inner_self_eq_norm_sq]
  have hexp : ∀ t : ℝ, ⟪R (V - t • w) U U, V - t • w⟫_ℝ =
      ⟪R V U U, V⟫_ℝ - 2 * t * ‖w‖ ^ 2 + t ^ 2 * ⟪R w U U, w⟫_ℝ := by
    intro t
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, inner_sub_left,
      inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [hS w V, hb]; ring
  have key : ∀ t : ℝ, 0 ≤ c * ‖V‖ ^ 2 - 2 * t * ‖w‖ ^ 2 + t ^ 2 * (c * ‖w‖ ^ 2) := by
    intro t
    have h0 := (hsec (V - t • w) U).1
    rw [hexp] at h0
    have ha := hup V
    have hd := hup w
    nlinarith [sq_nonneg t]
  have hwc : ‖w‖ ^ 2 ≤ c ^ 2 * ‖V‖ ^ 2 := by
    rcases hc0.lt_or_eq with hcp | hc0'
    · have := key (1 / c)
      have e1 : (1 / c) ^ 2 * (c * ‖w‖ ^ 2) = ‖w‖ ^ 2 / c := by field_simp
      rw [e1] at this
      have e2 : 2 * (1 / c) * ‖w‖ ^ 2 = 2 * (‖w‖ ^ 2 / c) := by ring
      rw [e2] at this
      have : ‖w‖ ^ 2 / c ≤ c * ‖V‖ ^ 2 := by linarith
      rw [div_le_iff₀ hcp] at this
      nlinarith
    · have := key 1
      rw [← hc0'] at this
      nlinarith [sq_nonneg ‖w‖]
  have hwn : ‖w‖ ≤ c * ‖V‖ := by
    have hcv : 0 ≤ c * ‖V‖ := mul_nonneg hc0 (norm_nonneg _)
    nlinarith [norm_nonneg w, sq_nonneg (‖w‖ - c * ‖V‖), sq_nonneg (‖w‖ + c * ‖V‖)]
  have hU2 : ‖U‖ ^ 2 ≤ r ^ 2 := by
    have := norm_nonneg U
    nlinarith
  calc ‖w‖ ≤ c * ‖V‖ := hwn
    _ ≤ c * 1 := mul_le_mul_of_nonneg_left hV.le hc0
    _ = k * ‖U‖ ^ 2 := by rw [hc]; ring
    _ ≤ k * r ^ 2 := mul_le_mul_of_nonneg_left hU2 hk
