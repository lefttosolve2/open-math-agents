import OMAStatements.S_arxiv_1907_09547
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `arxiv-1907.09547`: Subgradients are bounded away from zero in the sharpness tube

Let `S = {z ∈ X | f z = m}` and `d = Metric.infDist x S`. Since `S` is nonempty and closed in the
finite-dimensional proper space `EuclideanSpace ℝ (Fin n)`, there exists a closest point `z ∈ S`
with `dist x z = d`, so `‖z - x‖ = d`; moreover `x ∉ S` implies `0 < d`.

For any `a ∈ weakSubgrad f U η x` and `b ∈ normalCone X x`, since `z ∈ S ⊆ X ⊆ U` and `f z = m`:
- `f x + ⟪a, z - x⟫_ℝ ≤ m + η / 2 * d ^ 2`,
- `⟪b, z - x⟫_ℝ ≤ 0`,
- `μ * d ≤ f x - m` (sharpness at `x`).

Combining these with Cauchy–Schwarz `-⟪a + b, z - x⟫_ℝ ≤ ‖a + b‖ * d` yields
`μ * d ≤ ‖a + b‖ * d + η / 2 * d ^ 2`. Using `η * d ≤ γ * μ` and dividing by `d > 0` gives
`μ ≤ ‖a + b‖ + γ / 2 * μ`, i.e., `(1 - γ / 2) * μ ≤ ‖a + b‖`. Taking the infimum over all
`v = a + b` concludes the extended-distance lower bound.
-/

namespace OMA.S_arxiv_1907_09547.ProofAux

open scoped InnerProductSpace

private lemma main_proof (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (X U : Set (EuclideanSpace ℝ (Fin n))) (η μ γ m : ℝ)
    (hXU : X ⊆ U) (_ : Convex ℝ X) (_ : IsOpen U)
    (_ : ConvexOn ℝ U (fun x => f x + η / 2 * ‖x‖ ^ 2))
    (hη : 0 < η) (_ : 0 < μ) (_ : 0 < γ) (_ : γ < 2)
    (_ : ∀ z ∈ X, m ≤ f z)
    (hS_ne : {z ∈ X | f z = m}.Nonempty) (hS_closed : IsClosed {z ∈ X | f z = m})
    (hsharp : ∀ z ∈ X, μ * Metric.infDist z {z ∈ X | f z = m} ≤ f z - m)
    (x : EuclideanSpace ℝ (Fin n)) (hxX : x ∈ X) (hxS : x ∉ {z ∈ X | f z = m})
    (hd_le : Metric.infDist x {z ∈ X | f z = m} ≤ γ * μ / η) :
    ENNReal.ofReal ((1 - γ / 2) * μ) ≤
      Metric.infEDist 0 {v | ∃ a ∈ weakSubgrad f U η x, ∃ b ∈ normalCone X x, a + b = v} := by
  set S : Set (EuclideanSpace ℝ (Fin n)) := {z ∈ X | f z = m}
  set d : ℝ := Metric.infDist x S
  obtain ⟨z, hzS, hdist⟩ := hS_closed.exists_infDist_eq_dist hS_ne x
  have hd_pos : 0 < d :=
    lt_of_le_of_ne Metric.infDist_nonneg
      (Ne.symm (mt (hS_closed.mem_iff_infDist_zero hS_ne).2 hxS))
  have hnorm_zx : ‖z - x‖ = d := by
    rw [show d = dist x z from hdist, dist_comm, dist_eq_norm]
  have hηd : η * d ≤ γ * μ := by
    have h := (le_div_iff₀ hη).1 hd_le
    linarith
  rw [Metric.le_infEDist]
  rintro v ⟨a, ha, b, hb, rfl⟩
  rw [edist_dist, dist_eq_norm, zero_sub, norm_neg]
  apply ENNReal.ofReal_le_ofReal
  have ha_le : f x + ⟪a, z - x⟫_ℝ ≤ f z + η / 2 * ‖z - x‖ ^ 2 := ha z (hXU hzS.1)
  have hb_le : ⟪b, z - x⟫_ℝ ≤ 0 := hb z hzS.1
  have hsharp_x : μ * d ≤ f x - m := hsharp x hxX
  have hinner : -⟪a + b, z - x⟫_ℝ ≤ ‖a + b‖ * ‖z - x‖ := by
    calc -⟪a + b, z - x⟫_ℝ
        = ⟪-(a + b), z - x⟫_ℝ := (inner_neg_left (a + b) (z - x)).symm
      _ ≤ ‖-(a + b)‖ * ‖z - x‖ := real_inner_le_norm (-(a + b)) (z - x)
      _ = ‖a + b‖ * ‖z - x‖ := by rw [norm_neg]
  rw [hnorm_zx] at ha_le hinner
  rw [inner_add_left] at hinner
  have hmul : μ * d ≤ ‖a + b‖ * d + η / 2 * d ^ 2 := by
    have hfz : f z = m := hzS.2
    linarith
  have hstep : μ * d ≤ (‖a + b‖ + γ / 2 * μ) * d := by
    calc μ * d
        ≤ ‖a + b‖ * d + η / 2 * d ^ 2 := hmul
      _ = ‖a + b‖ * d + (η * d) / 2 * d := by ring
      _ ≤ ‖a + b‖ * d + (γ * μ) / 2 * d := by
          have h1 : (η * d) / 2 * d ≤ (γ * μ) / 2 * d :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right hηd (by norm_num)) hd_pos.le
          linarith
      _ = (‖a + b‖ + γ / 2 * μ) * d := by ring
  have hle : μ ≤ ‖a + b‖ + γ / 2 * μ := le_of_mul_le_mul_right hstep hd_pos
  rw [sub_mul, one_mul]
  linarith

end OMA.S_arxiv_1907_09547.ProofAux

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_09547.main :=
  OMA.S_arxiv_1907_09547.ProofAux.main_proof
