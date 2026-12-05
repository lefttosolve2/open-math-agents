import OMAStatements.S_arxiv_1907_09547
import Mathlib

namespace Ax190709547

open OMA.S_arxiv_1907_09547
open scoped InnerProductSpace

theorem main' (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (X U : Set (EuclideanSpace ℝ (Fin n))) (η μ γ m : ℝ)
    (hXU : X ⊆ U) (hη : 0 < η) (hμ : 0 < μ) (hγ : 0 < γ) (hγ2 : γ < 2) :
    let S := {z ∈ X | f z = m}
    S.Nonempty → IsClosed S →
    (∀ z ∈ X, μ * Metric.infDist z S ≤ f z - m) →
    ∀ x ∈ X, x ∉ S → Metric.infDist x S ≤ γ * μ / η →
      ENNReal.ofReal ((1 - γ / 2) * μ) ≤
        Metric.infEDist 0 {v | ∃ a ∈ weakSubgrad f U η x, ∃ b ∈ normalCone X x, a + b = v} := by
  intro S hSne hScl hsharp x hx hxS hd
  obtain ⟨y, hyS, hy⟩ := hScl.exists_infDist_eq_dist hSne x
  have hyX : y ∈ X := hyS.1
  have hfy : f y = m := hyS.2
  have hdpos : 0 < dist x y := by
    rw [dist_pos]
    rintro rfl
    exact hxS hyS
  rw [Metric.le_infEDist]
  rintro v ⟨a, ha, b, hb, rfl⟩
  rw [edist_dist, dist_zero_left]
  apply ENNReal.ofReal_le_ofReal
  have h1 := ha y (hXU hyX)
  have h2 := hb y hyX
  have h3 := hsharp x hx
  rw [hy] at h3 hd
  have hd' : dist x y = ‖y - x‖ := by rw [dist_comm, dist_eq_norm]
  have h4 : ⟪a + b, y - x⟫_ℝ ≤ -(μ * dist x y) + η / 2 * dist x y ^ 2 := by
    rw [inner_add_left, hd']
    rw [hd'] at h3
    linarith
  have h5 : -(‖a + b‖ * dist x y) ≤ ⟪a + b, y - x⟫_ℝ := by
    have h6 := abs_real_inner_le_norm (a + b) (y - x)
    have h7 := neg_abs_le ⟪a + b, y - x⟫_ℝ
    rw [hd']
    linarith
  have h8 : μ - η / 2 * dist x y ≤ ‖a + b‖ := by
    by_contra hcon
    rw [not_le] at hcon
    nlinarith
  have h9 : η * dist x y ≤ γ * μ := by
    rw [le_div_iff₀ hη] at hd
    linarith
  nlinarith

end Ax190709547

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_09547.main := fun n f X U η μ γ m hXU _ _ _ hη hμ hγ hγ2 _ => Ax190709547.main' n f X U η μ γ m hXU hη hμ hγ hγ2
