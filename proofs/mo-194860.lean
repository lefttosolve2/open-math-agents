import OMAStatements.S_mo_194860

/-!
# Disproof of OMA.S_mo_194860.main

Pointwise Lagrangian subspaces cannot distinguish positive constant multiples of the
standard area form on a bounded open set, because every 1-dimensional subspace of `ℝ²`
is Lagrangian for `omega a` for every `a`.

Taking `U = (0, 1) × (0, 1)`, `a = 1`, and `b = 2`, both forms have the exact same
Lagrangian subspaces, yet any `C^1` bijection `f : U → U` pulling back `omega 2` to
`omega 1` satisfies `det (fderiv ℝ f x) = 1 / 2` everywhere on `U`. By the change-of-variables
formula for `∫ _ in U, (1 : ℝ)`, `volume U = 1` gives `1 = 1 / 2`, a contradiction.
-/

namespace MO194860Disproof

open OMA.S_mo_194860 MeasureTheory

private lemma lag_iff_finrank_eq_one (a : ℝ) (T : Submodule ℝ Plane) :
    lag a T ↔ Module.finrank ℝ T = 1 := by
  constructor
  · exact fun h => h.1
  · intro hfin
    refine ⟨hfin, fun u hu v hv => ?_⟩
    let b := Module.finBasis ℝ T
    let i₀ : Fin (Module.finrank ℝ T) := ⟨0, by omega⟩
    have hrep : ∀ x : T, (x : Plane) = (b.repr x i₀) • (b i₀ : Plane) := by
      intro x
      have hx : x = (b.repr x i₀) • b i₀ := by
        conv_lhs => rw [← b.sum_repr x]
        exact Finset.sum_eq_single i₀
          (fun j _ hj => by exfalso; apply hj; ext; omega)
          (fun h => absurd (Finset.mem_univ i₀) h)
      exact congrArg Subtype.val hx
    have hu' : u = (b.repr ⟨u, hu⟩ i₀) • (b i₀ : Plane) := hrep ⟨u, hu⟩
    have hv' : v = (b.repr ⟨v, hv⟩ i₀) • (b i₀ : Plane) := hrep ⟨v, hv⟩
    rw [hu', hv']
    dsimp [omega]
    change a * ((b.repr ⟨u, hu⟩ i₀ * (b i₀ : Plane) 0) * (b.repr ⟨v, hv⟩ i₀ * (b i₀ : Plane) 1) -
      (b.repr ⟨u, hu⟩ i₀ * (b i₀ : Plane) 1) * (b.repr ⟨v, hv⟩ i₀ * (b i₀ : Plane) 0)) = 0
    ring

private lemma det_fderiv_of_symplectic {L : Plane →L[ℝ] Plane}
    (hω : ∀ u v : Plane, omega 2 (L u) (L v) = omega 1 u v) :
    L.toLinearMap.det = 1 / 2 := by
  let b := Pi.basisFun ℝ (Fin 2)
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have hM00 : LinearMap.toMatrix b b L.toLinearMap 0 0 = (L (b 0)) 0 := by
    rw [LinearMap.toMatrix_apply]
    rfl
  have hM01 : LinearMap.toMatrix b b L.toLinearMap 0 1 = (L (b 1)) 0 := by
    rw [LinearMap.toMatrix_apply]
    rfl
  have hM10 : LinearMap.toMatrix b b L.toLinearMap 1 0 = (L (b 0)) 1 := by
    rw [LinearMap.toMatrix_apply]
    rfl
  have hM11 : LinearMap.toMatrix b b L.toLinearMap 1 1 = (L (b 1)) 1 := by
    rw [LinearMap.toMatrix_apply]
    rfl
  rw [hM00, hM01, hM10, hM11]
  have h01 := hω (b 0) (b 1)
  have hb00 : b 0 0 = 1 := by simp [b]
  have hb01 : b 0 1 = 0 := by simp [b]
  have hb10 : b 1 0 = 0 := by simp [b]
  have hb11 : b 1 1 = 1 := by simp [b]
  dsimp [omega] at h01
  rw [hb00, hb01, hb10, hb11] at h01
  linarith

theorem disproof_main : ¬ (type_of% @OMA.S_mo_194860.main) := by
  intro hmain
  let U : Set Plane := Set.univ.pi fun _ : Fin 2 => Set.Ioo (0 : ℝ) 1
  have hU_open : IsOpen U := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  have hU_meas : MeasurableSet U := hU_open.measurableSet
  have hlag : ∀ T, lag 1 T ↔ lag 2 T := fun T => by
    rw [lag_iff_finrank_eq_one 1 T, lag_iff_finrank_eq_one 2 T]
  obtain ⟨f, _, hf_bij, _, _, _, hf_diff, _, hf_symp⟩ :=
    hmain U hU_open 1 2 zero_lt_one (by norm_num) hlag
  have hU_vol : volume U = 1 := by
    dsimp [U]
    rw [volume_pi_pi]
    simp [Real.volume_Ioo]
  have hf_deriv : ∀ x ∈ U, HasFDerivWithinAt f (fderiv ℝ f x) U x := fun x hx =>
    ((hf_diff x hx).differentiableWithinAt (by simp)).differentiableAt
      (hU_open.mem_nhds hx) |>.hasFDerivAt.hasFDerivWithinAt
  have hcv := integral_image_eq_integral_abs_det_fderiv_smul volume hU_meas hf_deriv
    hf_bij.injOn (fun _ => (1 : ℝ))
  rw [hf_bij.image_eq] at hcv
  have hcon : Set.EqOn (fun x => |(fderiv ℝ f x).toLinearMap.det| • (1 : ℝ))
      (fun _ => (1 / 2 : ℝ)) U := by
    intro x hx
    dsimp only
    rw [det_fderiv_of_symplectic (hf_symp x hx)]
    norm_num
  rw [setIntegral_congr_fun hU_meas hcon] at hcv
  simp only [setIntegral_const, smul_eq_mul, mul_one, Measure.real, hU_vol,
    ENNReal.toReal_one, one_mul] at hcv
  norm_num at hcv

end MO194860Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_194860.main) := MO194860Disproof.disproof_main
