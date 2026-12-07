import OMAStatements.S_mo_435196

namespace OMA.R_mo_435196_R1

open OMA.S_mo_435196 MeasureTheory Set

/-- Translation preserves the first Neumann eigenfunction condition and nodal length. -/
def H1 : Prop := ∀ (Ω : Set Plane) (a : Plane) (u : Plane → ℝ), IsOpen Ω →
  (isFirstNeumannEigenfunction ((fun z => z+a) ⁻¹' Ω) (fun z => u (z+a)) ↔
    isFirstNeumannEigenfunction Ω u) ∧
  nodalLength ((fun z => z+a) ⁻¹' Ω) (fun z => u (z+a)) = nodalLength Ω u

/-- The maximization problem with all domains containing the origin and lying in the same ball. -/
def H2 : Prop :=
  ∃ (Ω : Set Plane) (u : Plane → ℝ),
    admissible Ω ∧ 0 ∈ Ω ∧ Ω ⊆ Metric.closedBall 0 2 ∧
      isFirstNeumannEigenfunction Ω u ∧ nodalLength Ω u < ⊤ ∧
      ∀ (D : Set Plane) (v : Plane → ℝ), admissible D → 0 ∈ D →
        D ⊆ Metric.closedBall 0 2 → isFirstNeumannEigenfunction D v →
        nodalLength D v ≤ nodalLength Ω u

theorem centered_domain {D : Set Plane} (hD : admissible D) {a : Plane} (ha : a ∈ D) :
    let D' := (fun z => z+a) ⁻¹' D
    admissible D' ∧ 0 ∈ D' ∧ D' ⊆ Metric.closedBall 0 2 := by
  intro D'
  let e := IsometryEquiv.addRight a
  have h0 : (0 : Plane) ∈ D' := by simpa [D'] using ha
  obtain ⟨ho, _, hc, hb, hd⟩ := hD
  have hb' : Bornology.IsBounded D' := e.isometry.antilipschitz.isBounded_preimage hb
  have hd' : Metric.diam D' = 2 := (e.diam_preimage D).trans hd
  have hO : IsOpen D' := ho.preimage e.continuous
  refine ⟨⟨hO, ⟨0,h0⟩, hc.translate_preimage_left a, hb', hd'⟩, h0, ?_⟩
  intro x hx
  rw [Metric.mem_closedBall, ← hd']
  exact Metric.dist_le_diam_of_mem hb' hx h0

theorem main : H1 → H2 → type_of% @OMA.S_mo_435196.main := by
  intro translate ⟨Ω, u, hΩ, _, _, hu, hfinite, hmax⟩
  refine ⟨Ω, u, hΩ, hu, hfinite, ?_⟩
  intro D v hD hv
  obtain ⟨a, ha⟩ := hD.2.1
  obtain ⟨hD', h0, hball⟩ := centered_domain hD ha
  obtain ⟨heigen, hlength⟩ := translate D a v hD.1
  rw [← hlength]
  exact hmax _ _ hD' h0 hball (heigen.mpr hv)

end OMA.R_mo_435196_R1
