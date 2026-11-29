import OMAStatements.S_mo_337612

namespace OMA.S_mo_337612

namespace Proof

open Set MeasureTheory
open scoped RealInnerProductSpace

private theorem main_proof :
    ∀ (L : ℝ), 0 ≤ L → L ≤ 2 * Real.pi →
    ∀ (γ v : ℝ → Plane),
      ContinuousOn v (Set.Icc 0 L) →
      (∀ t ∈ Set.Icc 0 L, HasDerivWithinAt γ (v t) (Set.Icc 0 L) t ∧ ‖v t‖ = 1) →
      (∀ t ∈ Set.Icc 0 L, ∀ s ∈ Set.Icc 0 L, t < s → s < t + Real.pi →
        InnerProductGeometry.angle (v t) (v s) ≤ s - t) →
      2 * Real.sin (L / 2) ≤ dist (γ L) (γ 0) := by
  intro L hL0 hLpi γ v hv_cont hγ hang
  by_cases hL_eq0 : L = 0
  · subst hL_eq0
    simp
  by_cases hL_eq2pi : L = 2 * Real.pi
  · subst hL_eq2pi
    have hsin : Real.sin (2 * Real.pi / 2) = 0 := by
      have : 2 * Real.pi / 2 = Real.pi := by ring
      rw [this, Real.sin_pi]
    rw [hsin, mul_zero]
    exact dist_nonneg
  have hL_pos : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hL_eq0)
  have hL_lt : L < 2 * Real.pi := lt_of_le_of_ne hLpi hL_eq2pi
  set u : Plane := v (L / 2)
  have hmid : L / 2 ∈ Icc 0 L := ⟨by linarith, by linarith⟩
  have hu_norm : ‖u‖ = 1 := (hγ (L / 2) hmid).2
  have hu_ne : u ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hu_norm
    norm_num at hu_norm
  let φ : ℝ → ℝ := fun t => ⟪u, γ t⟫
  let φ' : ℝ → ℝ := fun t => ⟪u, v t⟫
  have hφ_deriv_within : ∀ t ∈ Icc 0 L, HasDerivWithinAt φ (φ' t) (Icc 0 L) t := by
    intro t ht
    exact (innerSL ℝ u).hasFDerivAt.comp_hasDerivWithinAt t (hγ t ht).1
  have hφ_cont : ContinuousOn φ (Icc 0 L) :=
    fun t ht => (hφ_deriv_within t ht).continuousWithinAt
  have hφ_deriv_open : ∀ t ∈ Ioo 0 L, HasDerivAt φ (φ' t) t := by
    intro t ht
    exact (hφ_deriv_within t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hφ'_cont : ContinuousOn φ' (Icc 0 L) :=
    (innerSL ℝ u).continuous.comp_continuousOn hv_cont
  have hφ'_int : IntervalIntegrable φ' volume 0 L :=
    hφ'_cont.intervalIntegrable_of_Icc hL0
  have hftc : ∫ t in (0 : ℝ)..L, φ' t = φ L - φ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL0 hφ_cont hφ_deriv_open hφ'_int
  have hcs : φ L - φ 0 ≤ dist (γ L) (γ 0) := by
    have hsub : φ L - φ 0 = ⟪u, γ L - γ 0⟫ := by
      simp only [φ, inner_sub_right]
    rw [hsub, dist_eq_norm]
    calc ⟪u, γ L - γ 0⟫ ≤ ‖u‖ * ‖γ L - γ 0‖ := real_inner_le_norm u (γ L - γ 0)
      _ = ‖γ L - γ 0‖ := by rw [hu_norm, one_mul]
  have hpt : ∀ t ∈ Icc 0 L, Real.cos (t - L / 2) ≤ φ' t := by
    intro t ht
    have hvt_norm : ‖v t‖ = 1 := (hγ t ht).2
    have hcos_eq : Real.cos (InnerProductGeometry.angle u (v t)) = φ' t := by
      rw [InnerProductGeometry.cos_angle, hu_norm, hvt_norm, mul_one, div_one]
    rw [← hcos_eq, ← Real.cos_abs (t - L / 2)]
    have hang_le : InnerProductGeometry.angle u (v t) ≤ |t - L / 2| := by
      rcases lt_trichotomy t (L / 2) with hlt | rfl | hgt
      · have h1 := hang t ht (L / 2) hmid hlt (by linarith [ht.1])
        rw [InnerProductGeometry.angle_comm, abs_of_neg (by linarith : t - L / 2 < 0)]
        linarith
      · rw [InnerProductGeometry.angle_self hu_ne, sub_self, abs_zero]
      · have h1 := hang (L / 2) hmid t ht hgt (by linarith [ht.2])
        rw [abs_of_pos (by linarith : 0 < t - L / 2)]
        exact h1
    have habs_le : |t - L / 2| ≤ Real.pi := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨InnerProductGeometry.angle_nonneg u (v t), le_trans hang_le habs_le⟩
      ⟨abs_nonneg _, habs_le⟩
      hang_le
  have hmono : ∫ t in (0 : ℝ)..L, Real.cos (t - L / 2) ≤ ∫ t in (0 : ℝ)..L, φ' t :=
    intervalIntegral.integral_mono_on hL0
      ((show Continuous (fun t : ℝ => Real.cos (t - L / 2)) by fun_prop).intervalIntegrable 0 L)
      hφ'_int hpt
  have hcos_int : ∫ t in (0 : ℝ)..L, Real.cos (t - L / 2) = 2 * Real.sin (L / 2) := by
    have hd : ∀ t ∈ uIcc (0 : ℝ) L,
        HasDerivAt (fun s : ℝ => Real.sin (s - L / 2)) (Real.cos (t - L / 2)) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => Real.sin (s - L / 2)) (Real.cos (t - L / 2) * 1) t :=
        ((hasDerivAt_id t).sub_const (L / 2)).sin
      simpa using h1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((show Continuous (fun t : ℝ => Real.cos (t - L / 2)) by fun_prop).intervalIntegrable 0 L)]
    have h1 : L - L / 2 = L / 2 := by ring
    have h2 : (0 : ℝ) - L / 2 = -(L / 2) := by ring
    rw [h1, h2, Real.sin_neg]
    ring
  linarith

end Proof

end OMA.S_mo_337612

theorem OMA.solution : type_of% @OMA.S_mo_337612.main :=
  OMA.S_mo_337612.Proof.main_proof
