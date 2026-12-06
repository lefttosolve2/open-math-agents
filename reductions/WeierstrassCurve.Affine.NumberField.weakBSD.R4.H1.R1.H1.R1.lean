import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R4.H1.R1.H1.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R4.H1.R1.H1
-- Credit: @CrimsonSithria

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1_H1_R1

/-- Modularity over `ℚ`: a weight-two cusp form whose Fourier coefficients are the
elliptic-curve coefficients. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)

/-- The Hecke L-function of such a matching cusp form supplies the Hasse-Weil
meromorphic continuation of the rational elliptic curve. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1.H1 := by
  intro hmod hhecke K _ _ _ E hE hdeg
  have hbij : Function.Bijective (algebraMap ℚ K) :=
    Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hdeg
  let eQK : ℚ ≃+* K := RingEquiv.ofBijective (algebraMap ℚ K) hbij
  let eKQ : K ≃+* ℚ := eQK.symm
  let E0 : WeierstrassCurve.Affine ℚ := E.map eKQ.toRingHom
  haveI : E0.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.map_Δ]
    exact (E.isElliptic_iff.mp hE).map eKQ.toRingHom
  obtain ⟨N, hN, f, hcoeff⟩ := hmod E0
  haveI : NeZero N := ⟨hN.ne'⟩
  obtain ⟨L, hL⟩ := hhecke E0 N f hcoeff
  refine ⟨L, ?_⟩
  have hLF : E.LFunction = E0.LFunction :=
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4.LFunction_eq_of_ringEquiv eKQ E
  refine ⟨hL.1, fun s hs ↦ ?_⟩
  rw [hL.2 s hs]
  unfold WeierstrassCurve.LSeries
  rw [hLF]

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1_H1_R1
