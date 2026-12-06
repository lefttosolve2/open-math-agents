import OMAReductions.R_mo_486656_R1

/-!
# Proof of `OMA.R_mo_486656_R1.H4`

Taking the exterior derivative of `A φ dx + B φ dy = u dv` near the origin, where
`A φ = -∂_x φ` and `B φ = x - ∂_y φ`, yields `∂_x B φ - ∂_y A φ = 1` on one side (by symmetry
of second derivatives of `φ`) and `∂_x (u ∂_y v) - ∂_y (u ∂_x v) = jac u v` on the other side
(by the product rule and symmetry of second derivatives of `v`).
-/

namespace OMA.P_mo_486656_R1_H4

open OMA.S_mo_486656 Filter
open scoped Topology ContDiff

private lemma diff_fderiv {g : Plane → ℝ} {z : Plane}
    (hg : ContDiffAt ℝ ∞ g z) : DifferentiableAt ℝ (fderiv ℝ g) z :=
  (hg.fderiv_right (by norm_cast) : ContDiffAt ℝ 1 (fderiv ℝ g) z).differentiableAt (by simp)

private lemma dir_deriv_diffAt {g : Plane → ℝ} {z : Plane}
    (hg : ContDiffAt ℝ ∞ g z) (e : Plane) :
    DifferentiableAt ℝ (fun w => (fderiv ℝ g w) e) z :=
  (ContinuousLinearMap.apply ℝ ℝ e).differentiableAt.comp z (diff_fderiv hg)

private lemma fderiv_apply_dir {g : Plane → ℝ} {z : Plane}
    (hg : ContDiffAt ℝ ∞ g z) (e₁ e₂ : Plane) :
    (fderiv ℝ (fun w => (fderiv ℝ g w) e₁) z) e₂ =
      (fderiv ℝ (fderiv ℝ g) z e₂) e₁ := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ g) z := diff_fderiv hg
  have hcomp : HasFDerivAt (fun w => (ContinuousLinearMap.apply ℝ ℝ e₁) (fderiv ℝ g w))
      ((ContinuousLinearMap.apply ℝ ℝ e₁).comp (fderiv ℝ (fderiv ℝ g) z)) z :=
    (ContinuousLinearMap.apply ℝ ℝ e₁).hasFDerivAt.comp z hfd.hasFDerivAt
  have heq := hcomp.fderiv
  change fderiv ℝ (fun w => (fderiv ℝ g w) e₁) z =
    (ContinuousLinearMap.apply ℝ ℝ e₁).comp (fderiv ℝ (fderiv ℝ g) z) at heq
  rw [heq]
  rfl

private lemma partial_mul {u h : Plane → ℝ} {z : Plane}
    (hu : DifferentiableAt ℝ u z) (hh : DifferentiableAt ℝ h z) (e : Plane) :
    (fderiv ℝ (fun w => u w * h w) z) e =
      u z * (fderiv ℝ h z) e + h z * (fderiv ℝ u z) e := by
  have hmul : HasFDerivAt (fun w => u w * h w)
      (u z • fderiv ℝ h z + h z • fderiv ℝ u z) z :=
    hu.hasFDerivAt.mul hh.hasFDerivAt
  rw [hmul.fderiv]
  simp

theorem main_proof : OMA.R_mo_486656_R1.H4 := by
  intro φ u v hφ hu hv hrel
  have hrel_nhds : ∀ᶠ z in 𝓝 (0 : Plane),
      (A φ =ᶠ[𝓝 z] fun w => u w * dx v w) ∧
      (B φ =ᶠ[𝓝 z] fun w => u w * dy v w) := by
    filter_upwards [hrel.eventually_nhds] with z hz
    exact ⟨hz.mono fun _ h => h.1, hz.mono fun _ h => h.2⟩
  filter_upwards [hφ, hu, hv, hrel_nhds] with z hφz huz hvz ⟨hEqA, hEqB⟩
  have hsymm_φ : (fderiv ℝ (fderiv ℝ φ) z (1, 0)) (0, 1) =
      (fderiv ℝ (fderiv ℝ φ) z (0, 1)) (1, 0) :=
    (hφz.isSymmSndFDerivAt (by simp [minSmoothness]; try norm_cast)).eq (1, 0) (0, 1)
  have hsymm_v : (fderiv ℝ (fderiv ℝ v) z (1, 0)) (0, 1) =
      (fderiv ℝ (fderiv ℝ v) z (0, 1)) (1, 0) :=
    (hvz.isSymmSndFDerivAt (by simp [minSmoothness]; try norm_cast)).eq (1, 0) (0, 1)
  have hA_diff : DifferentiableAt ℝ (fun w => dx φ w) z :=
    dir_deriv_diffAt hφz (1, 0)
  have hdy_A : dy (A φ) z = - (fderiv ℝ (fderiv ℝ φ) z (0, 1)) (1, 0) := by
    unfold dy
    have hneg : fderiv ℝ (A φ) z = - fderiv ℝ (fun w => dx φ w) z := by
      change fderiv ℝ (fun w => - dx φ w) z = - fderiv ℝ (fun w => dx φ w) z
      exact fderiv_neg
    rw [hneg, neg_apply]
    congr 1
    exact fderiv_apply_dir hφz (1, 0) (0, 1)
  have hB_diff_1 : DifferentiableAt ℝ (fun w : Plane => w.1) z :=
    ContinuousLinearMap.fst ℝ ℝ ℝ |>.differentiableAt
  have hB_diff_2 : DifferentiableAt ℝ (fun w => dy φ w) z :=
    dir_deriv_diffAt hφz (0, 1)
  have hdx_B : dx (B φ) z = 1 - (fderiv ℝ (fderiv ℝ φ) z (1, 0)) (0, 1) := by
    unfold dx
    have hsub : fderiv ℝ (B φ) z =
        fderiv ℝ (fun w : Plane => w.1) z - fderiv ℝ (fun w => dy φ w) z := by
      change fderiv ℝ (fun w : Plane => w.1 - dy φ w) z = _
      exact fderiv_sub hB_diff_1 hB_diff_2
    rw [hsub, sub_apply]
    have hfst : fderiv ℝ (fun w : Plane => w.1) z (1, 0) = 1 := by
      have hf : HasFDerivAt (fun w : Plane => w.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
      rw [hf.fderiv]
      rfl
    rw [hfst]
    change 1 - (fderiv ℝ (fun w => (fderiv ℝ φ w) (0, 1)) z) (1, 0) = _
    rw [fderiv_apply_dir hφz (0, 1) (1, 0)]
  have hLHS : dx (B φ) z - dy (A φ) z = 1 := by
    rw [hdx_B, hdy_A, hsymm_φ]
    ring
  have hu_diff : DifferentiableAt ℝ u z := huz.differentiableAt (by simp)
  have hdxv_diff : DifferentiableAt ℝ (dx v) z :=
    dir_deriv_diffAt hvz (1, 0)
  have hdyv_diff : DifferentiableAt ℝ (dy v) z :=
    dir_deriv_diffAt hvz (0, 1)
  have hdy_A' : dy (A φ) z =
      u z * (fderiv ℝ (fderiv ℝ v) z (0, 1)) (1, 0) + dx v z * dy u z := by
    unfold dy
    rw [hEqA.fderiv_eq, partial_mul hu_diff hdxv_diff (0, 1)]
    rw [show (fderiv ℝ (dx v) z) (0, 1) = (fderiv ℝ (fderiv ℝ v) z (0, 1)) (1, 0) from
      fderiv_apply_dir hvz (1, 0) (0, 1)]
  have hdx_B' : dx (B φ) z =
      u z * (fderiv ℝ (fderiv ℝ v) z (1, 0)) (0, 1) + dy v z * dx u z := by
    unfold dx
    rw [hEqB.fderiv_eq, partial_mul hu_diff hdyv_diff (1, 0)]
    rw [show (fderiv ℝ (dy v) z) (1, 0) = (fderiv ℝ (fderiv ℝ v) z (1, 0)) (0, 1) from
      fderiv_apply_dir hvz (0, 1) (1, 0)]
  unfold jac
  calc dx u z * dy v z - dy u z * dx v z
      = (u z * (fderiv ℝ (fderiv ℝ v) z (1, 0)) (0, 1) + dy v z * dx u z) -
        (u z * (fderiv ℝ (fderiv ℝ v) z (0, 1)) (1, 0) + dx v z * dy u z) := by
          rw [hsymm_v]; ring
    _ = dx (B φ) z - dy (A φ) z := by rw [← hdx_B', ← hdy_A']
    _ = 1 := hLHS

end OMA.P_mo_486656_R1_H4

theorem OMA.solution : OMA.R_mo_486656_R1.H4 :=
  OMA.P_mo_486656_R1_H4.main_proof
