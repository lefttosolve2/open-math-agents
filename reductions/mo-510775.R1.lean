import OMAStatements.S_mo_510775

namespace OMA.R_mo_510775_R1

open OMA.S_mo_510775 Filter
open scoped ContDiff

/-- No off-diagonal intertwiner exists between the center and transverse linearizations. -/
def H1 : Prop := ∀ (c d : ℕ) (B : Matrix (Fin c) (Fin c) ℝ) (C : Matrix (Fin d) (Fin d) ℝ),
  (∀ z : ℂ, IsEigenvalue B z → ‖z‖ = 1) →
  (∀ z : ℂ, IsEigenvalue C z → ‖z‖ ≠ 1) →
  ∀ P : Matrix (Fin c) (Fin d) ℝ, B * P = P * C → P = 0

/-- Existence of a differentiable reduction whose derivative fixes the center subspace
and induces an invertible map on the transverse quotient. -/
def H2 : Prop :=
  ∀ (c d : ℕ) (B : Matrix (Fin c) (Fin c) ℝ) (C : Matrix (Fin d) (Fin d) ℝ)
    (F : Phase c d → Phase c d),
    (∀ z : ℂ, IsEigenvalue B z → ‖z‖ = 1) →
    (∀ z : ℂ, IsEigenvalue C z → ‖z‖ ≠ 1) → C.det ≠ 0 →
    F 0 = 0 → ContDiffAt ℝ ∞ F 0 →
    HasFDerivAt F ((linearPart B).prodMap (linearPart C)) 0 →
    ∃ (h : Coords c → Coords d) (H : OpenPartialHomeomorph (Phase c d) (Phase c d))
      (P : Matrix (Fin c) (Fin d) ℝ) (Q : Coords d ≃L[ℝ] Coords d),
      let a := ContinuousLinearMap.fst ℝ (Coords c) (Coords d)
      let b := ContinuousLinearMap.snd ℝ (Coords c) (Coords d)
      let L := (a + (LinearMap.toContinuousLinearMap P.toLin').comp b).prod
        (Q.toContinuousLinearMap.comp b)
      h 0 = 0 ∧ ContDiffAt ℝ 2 h 0 ∧
      HasFDerivAt h (0 : Coords c →L[ℝ] Coords d) 0 ∧
      (∀ᶠ ξ in nhds 0, (F (ξ, h ξ)).2 = h (F (ξ, h ξ)).1) ∧
      0 ∈ H.source ∧ H 0 = 0 ∧ HasFDerivAt (fun z ↦ H z) L 0 ∧
      ∀ᶠ z in nhds 0,
        H (F z) = ((F ((H z).1, h (H z).1)).1, linearPart C (H z).2)

theorem model_derivative {c d : ℕ} {B : Matrix (Fin c) (Fin c) ℝ}
    {C : Matrix (Fin d) (Fin d) ℝ} {F : Phase c d → Phase c d} {h : Coords c → Coords d}
    (hh0 : h 0 = 0) (hh : HasFDerivAt h (0 : Coords c →L[ℝ] Coords d) 0)
    (hF : HasFDerivAt F ((linearPart B).prodMap (linearPart C)) 0) :
    HasFDerivAt (fun z : Phase c d => ((F (z.1, h z.1)).1, linearPart C z.2))
      ((linearPart B).prodMap (linearPart C)) 0 := by
  let a : Phase c d →L[ℝ] Coords c := ContinuousLinearMap.fst ℝ (Coords c) (Coords d)
  let b : Phase c d →L[ℝ] Coords d := ContinuousLinearMap.snd ℝ (Coords c) (Coords d)
  have hg : HasFDerivAt (fun z : Phase c d => (z.1, h z.1)) (a.prod 0) 0 := by
    have ht : HasFDerivAt h (0 : Coords c →L[ℝ] Coords d) (a 0) := hh
    have ht' := ht.comp (0 : Phase c d) a.hasFDerivAt
    rw [ContinuousLinearMap.zero_comp] at ht'
    exact a.hasFDerivAt.prodMk ht'
  have hf : HasFDerivAt F ((linearPart B).prodMap (linearPart C)) ((0 : Coords c), h 0) := by
    rw [hh0]
    exact hF
  have hd := ((hf.comp 0 hg).fst).prodMk ((linearPart C).comp b).hasFDerivAt
  have hdeq : ((a.comp (((linearPart B).prodMap (linearPart C)).comp (a.prod 0))).prod
      ((linearPart C).comp b)) = (linearPart B).prodMap (linearPart C) := by
    apply ContinuousLinearMap.ext
    intro z
    rfl
  rw [hdeq] at hd
  exact hd

theorem main : H1 → H2 → type_of% @OMA.S_mo_510775.main := by
  intro spectral existence c d B C F hB hC hdet hF0 hFs hF
  obtain ⟨h, H, P, Q, hh0, hhs, hh, hinv, hHs, hH0, hdH, conjugates⟩ :=
    existence c d B C F hB hC hdet hF0 hFs hF
  let a := ContinuousLinearMap.fst ℝ (Coords c) (Coords d)
  let b := ContinuousLinearMap.snd ℝ (Coords c) (Coords d)
  let L := (a + (LinearMap.toContinuousLinearMap P.toLin').comp b).prod
    (Q.toContinuousLinearMap.comp b)
  let D := (linearPart B).prodMap (linearPart C)
  let G (z : Phase c d) := ((F (z.1, h z.1)).1, linearPart C z.2)
  change HasFDerivAt (fun z => H z) L 0 at hdH
  have hHG : HasFDerivAt G D (H 0) := by rw [hH0]; exact model_derivative hh0 hh hF
  have hHF : HasFDerivAt (fun z => H z) L (F 0) := by rw [hF0]; exact hdH
  have hleft := hHF.comp 0 hF
  have hright := hHG.comp 0 hdH
  have heq : L.comp D = D.comp L := hleft.unique (hright.congr_of_eventuallyEq conjugates)
  have hP : B * P = P * C := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro y
    have hy := congrArg (fun A : Phase c d →L[ℝ] Phase c d => (A (0, y)).1) heq
    simpa [L, D, a, b, linearPart, Matrix.toLin'_mul] using hy.symm
  have hzero := spectral c d B C hB hC P hP
  have hQ (y : Coords d) : Q (linearPart C y) = linearPart C (Q y) :=
    congrArg (fun A : Phase c d →L[ℝ] Phase c d => (A (0, y)).2) heq
  have hQi (y : Coords d) : Q.symm (linearPart C y) = linearPart C (Q.symm y) := by
    apply Q.injective
    rw [Q.apply_symm_apply, hQ, Q.apply_symm_apply]
  let E := (ContinuousLinearEquiv.refl ℝ (Coords c)).prodCongr Q.symm
  let J := H.trans E.toHomeomorph.toOpenPartialHomeomorph
  have hJ (z : Phase c d) : J z = ((H z).1, Q.symm (H z).2) := rfl
  refine ⟨h, J, hh0, hhs, hh, hinv, ?_, ?_, ?_, ?_⟩
  · simpa [J] using hHs
  · rw [hJ, hH0]
    simp
  · have hj := (E.toContinuousLinearMap.hasFDerivAt (x := H 0)).comp 0 hdH
    have hcomp : E.toContinuousLinearMap.comp L = ContinuousLinearMap.id ℝ (Phase c d) := by
      apply ContinuousLinearMap.ext
      intro z
      simp [E, L, a, b, hzero]
    rw [hcomp] at hj
    exact hj
  · filter_upwards [conjugates] with z hz
    rw [hJ (F z), hJ z, hz]
    simp only [hQi]

end OMA.R_mo_510775_R1
