import OMAReductions.R_mo_510489_R1
import Mathlib.Tactic

namespace OMA.R_mo_510489_R1_H2_R1

open Set Metric
open scoped NNReal InnerProductSpace
open OMA.S_mo_510489

/-- Polygonal construction with supported cuts and uniformly controlled disk models. -/
def H1 : Prop :=
  let polygon (P : Set Plane) :=
    IsOpen P ∧ Bornology.IsBounded P ∧ OMA.S_mo_510489.IsSimplyConnected P ∧
    ∃ (s : Curve) (m : ℕ) (t : Fin (m+1) → ℝ),
      3 ≤ m ∧ StrictMono t ∧ t 0 = 0 ∧ t (Fin.last m) = 1 ∧
      ContinuousOn s interval ∧ InjOn s (Ico 0 1) ∧ s 0 = s 1 ∧ s '' interval = frontier P ∧
      ∀ i : Fin m, MapsTo s (Icc (t i.castSucc) (t i.succ))
        (segment ℝ (s (t i.castSucc)) (s (t i.succ)))
  ∃ (D : ℝ≥0) (M k : ℝ), 1 ≤ D ∧ 0 < M ∧ 0 < k ∧
    ∀ P : Set Plane, polygon P → ∃ G : Set Curve,
      (∀ g ∈ G, IsCrosscut P g ∧
        ∃ (a v : ℂ) (w : ℝ) (c : Plane) (r : ℝ),
          EqOn g (fun t => Complex.orthonormalBasisOneI.repr
            (a + v * (t : ℂ) * dslope Complex.exp 0 ((w : ℂ) * Complex.I * (t : ℂ)))) interval ∧
          |w| ≤ 2 * Real.pi ∧ ball c r ⊆ P ∧ MapsTo g interval (closedBall c r) ∧
          g 0 ∈ sphere c r ∧ g 1 ∈ sphere c r ∧ ‖v‖ ≤ M * dist (g 0) (g 1) ∧
          k * ‖v‖ * r ≤ |⟪Complex.orthonormalBasisOneI.repr v, g 0 - c⟫_ℝ|) ∧
      (∀ g ∈ G, ∀ h ∈ G, g ≠ h → Disjoint (g '' Ioo 0 1) (h '' Ioo 0 1)) ∧
      LocallyFinite (fun g : G => (Subtype.val : P → Plane) ⁻¹' (g.val '' Ioo 0 1)) ∧
      (∀ w ∈ remainder P G, ∃ (F : Plane ≃ₜ Plane) (L J : ℝ≥0),
          0 < L ∧ 0 < J ∧ LipschitzWith L F ∧ LipschitzWith J F.symm ∧ L * J ≤ D ∧
          F '' ball 0 1 = connectedComponentIn (remainder P G) w)

/-- Separation and quantitative paths for a cut family with controlled disk models. -/
def H2 : Prop :=
  ∀ (P : Set Plane) (G : Set Curve) (D : ℝ≥0),
    IsOpen P → (∀ g ∈ G, IsCrosscut P g) → (∀ g ∈ G, ∀ h ∈ G, g ≠ h → Disjoint (g '' Ioo 0 1) (h '' Ioo 0 1)) →
    LocallyFinite (fun g : G => (Subtype.val : P → Plane) ⁻¹' (g.val '' Ioo 0 1)) →
    (∀ w ∈ remainder P G, ∃ (F : Plane ≃ₜ Plane) (L J : ℝ≥0),
          0 < L ∧ 0 < J ∧ LipschitzWith L F ∧ LipschitzWith J F.symm ∧ L * J ≤ D ∧
          F '' ball 0 1 = connectedComponentIn (remainder P G) w) →
      (∀ g ∈ G, ∀ h ∈ G, g ≠ h → ∀ x ∈ (g '' Ioo 0 1), ∀ y ∈ (h '' Ioo 0 1),
        ∀ r > 0, ball x r ⊆ P → ball y r ⊆ P → (1 / (1 + (D : ℝ))) * r ≤ dist x y) ∧
      ∀ x y, (∃ g : Curve, IsPath (remainder P G) x y g) →
        ∃ g : Curve, IsPath (remainder P G) x y g ∧
          LipschitzOnWith ((2 * D) * ⟨dist x y, dist_nonneg⟩) g interval ∧
          ∀ t ∈ Ioo 0 1, ∀ z ∉ remainder P G,
            dist x y / ((2 * D : ℝ≥0) : ℝ) * min t (1-t) ≤ dist (g t) z

theorem main : H1 → H2 → OMA.R_mo_510489_R1.H2 := by
  intro hmodels hpaths
  obtain ⟨D, M, k, hD, hM, hk, hpoly⟩ := hmodels
  refine ⟨2 * D, 1 / (1 + (D : ℝ)), M, k, by linarith, by positivity, hM, hk, ?_⟩
  intro P hp
  obtain ⟨G, hcut, hdis, hloc, hmodel⟩ := hpoly P hp
  exact ⟨G, hcut, hpaths P G D hp.1 (fun g hg => (hcut g hg).1) hdis hloc hmodel⟩

end OMA.R_mo_510489_R1_H2_R1
