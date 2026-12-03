import OMAStatements.S_arxiv_2501_17488
import Mathlib

open scoped InnerProductSpace

namespace OMA.PProx

theorem first_order {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {η : ℝ} (hη : 0 < η) {a v x y : E} {X : Set E} (hX : Convex ℝ X) (hx : x ∈ X)
    (hy : y ∈ X)
    (hmin : ∀ z ∈ X, ⟪a, x⟫_ℝ + (1 / (2 * η)) * ‖x - v‖ ^ 2 ≤
      ⟪a, z⟫_ℝ + (1 / (2 * η)) * ‖z - v‖ ^ 2) :
    0 ≤ ⟪a, y - x⟫_ℝ + (1 / η) * ⟪x - v, y - x⟫_ℝ := by
  set z := y - x with hz
  set A := ⟪a, z⟫_ℝ + (1 / η) * ⟪x - v, z⟫_ℝ with hA
  set B := (1 / (2 * η)) * ‖z‖ ^ 2 with hB
  have hB0 : 0 ≤ B := by positivity
  have hc : (1 / η) = 2 * (1 / (2 * η)) := by field_simp
  have key : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ A + t * B := by
    intro t ht0 ht1
    have hmem : x + t • z ∈ X := hX.add_smul_sub_mem hx hy ⟨ht0.le, ht1⟩
    have h1 := hmin _ hmem
    have e1 : x + t • z - v = (x - v) + t • z := by abel
    rw [e1, norm_add_sq_real, inner_add_right, inner_smul_right, inner_smul_right, norm_smul,
      mul_pow, Real.norm_eq_abs, sq_abs] at h1
    have h2 : 0 ≤ t * (A + t * B) := by
      rw [hA, hB, hc]
      nlinarith [h1]
    exact (mul_nonneg_iff_of_pos_left ht0).mp h2
  by_contra hneg
  have hA0 : A < 0 := not_le.mp hneg
  have hden : 0 < -A + 2 * B + 1 := by linarith
  set t := -A / (-A + 2 * B + 1) with ht
  have ht0 : 0 < t := div_pos (by linarith) hden
  have ht1 : t ≤ 1 := by rw [div_le_one hden]; linarith
  have htm : t * (-A + 2 * B + 1) = -A := div_mul_cancel₀ _ hden.ne'
  have hk := key t ht0 ht1
  nlinarith [mul_nonneg hk hden.le]

theorem three_point {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {η : ℝ} (hη : 0 < η) {a v x y : E} {X : Set E} (hX : Convex ℝ X) (hx : x ∈ X)
    (hy : y ∈ X)
    (hmin : ∀ z ∈ X, ⟪a, x⟫_ℝ + (1 / (2 * η)) * ‖x - v‖ ^ 2 ≤
      ⟪a, z⟫_ℝ + (1 / (2 * η)) * ‖z - v‖ ^ 2) :
    ⟪a, x - y⟫_ℝ ≤ (1 / (2 * η)) * (‖y - v‖ ^ 2 - ‖y - x‖ ^ 2 - ‖x - v‖ ^ 2) := by
  have h := first_order hη hX hx hy hmin
  have pol : ‖y - v‖ ^ 2 = ‖y - x‖ ^ 2 + 2 * ⟪y - x, x - v⟫_ℝ + ‖x - v‖ ^ 2 := by
    have e : y - v = (y - x) + (x - v) := by abel
    rw [e, norm_add_sq_real]
  have e2 : ⟪a, x - y⟫_ℝ = - ⟪a, y - x⟫_ℝ := by rw [← inner_neg_right, neg_sub]
  have hc : (1 / η) = 2 * (1 / (2 * η)) := by field_simp
  rw [pol, e2, real_inner_comm (x - v) (y - x)]
  rw [hc] at h
  linarith

theorem amgm {η a b : ℝ} (hη : 0 < η) :
    a * b ≤ η * a ^ 2 + (1 / (4 * η)) * b ^ 2 := by
  have e : η * a ^ 2 + (1 / (4 * η)) * b ^ 2 - a * b = (1 / (4 * η)) * (2 * η * a - b) ^ 2 := by
    field_simp
    ring
  have : 0 ≤ (1 / (4 * η)) * (2 * η * a - b) ^ 2 := by positivity
  linarith

end OMA.PProx

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_17488.main := by
  intro d D η hη g h v Δ w u X hΔ hw hu hΔmin hwmin
  have hXc : Convex ℝ X := convex_closedBall _ _
  have T1 := OMA.PProx.three_point hη hXc hw hu (fun z hz => isMinOn_iff.mp hwmin z hz)
  have T2 := OMA.PProx.three_point hη hXc hΔ hw (fun z hz => isMinOn_iff.mp hΔmin z hz)
  have split : ⟪g, Δ - u⟫_ℝ = ⟪g, w - u⟫_ℝ + ⟪h, Δ - w⟫_ℝ + ⟪g - h, Δ - w⟫_ℝ := by
    simp only [inner_sub_left, inner_sub_right]
    ring
  have CS : ⟪g - h, Δ - w⟫_ℝ ≤ ‖g - h‖ * ‖Δ - w‖ := real_inner_le_norm _ _
  have AM := OMA.PProx.amgm (a := ‖g - h‖) (b := ‖Δ - w‖) hη
  rw [norm_sub_rev g h] at AM CS
  rw [norm_sub_rev w Δ] at T2
  have hc : 1 / (2 * η) = 2 * (1 / (4 * η)) := by field_simp; ring
  rw [hc] at T1 T2 ⊢
  linarith
