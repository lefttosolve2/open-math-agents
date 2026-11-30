import OMAReductions.R_oeis_a003185_R2

-- Step oeis-a003185.R2.H3: hypothesis H3 of reduction oeis-a003185.R2
-- The witness is the oldform E(z) = 2 E₂(96 z) - E₂(48 z), built from Mathlib's quasimodular E₂:
-- the defects D2 of the two scaled copies cancel on Γ₀(96), boundedness at every cusp follows from
-- that of E₂ ∣ γ for γ ∈ SL(2, ℤ), and the q-expansion 1 + 24 q^48 + ⋯ comes from Mathlib's
-- q-expansion of E₂.

open CongruenceSubgroup UpperHalfPlane ModularForm Matrix.SpecialLinearGroup EisensteinSeries
open scoped MatrixGroups ModularForm Manifold Pointwise

namespace OMA_a003185_H3

noncomputable def AN (N : ℕ) [NeZero N] : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(N : ℝ), 0; 0, 1]
    (by simp [Matrix.det_fin_two]; exact NeZero.ne _)

lemma AN_coe (N : ℕ) [NeZero N] :
    (AN N : Matrix (Fin 2) (Fin 2) ℝ) = !![(N : ℝ), 0; 0, 1] := by
  simp [AN]

lemma AN_det (N : ℕ) [NeZero N] : (AN N).det.val = N := by
  simp [Matrix.GeneralLinearGroup.val_det_apply, AN_coe, Matrix.det_fin_two]

lemma AN_det_pos (N : ℕ) [NeZero N] : 0 < (AN N).det.val := by
  rw [AN_det]; exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)

lemma sigma_AN (N : ℕ) [NeZero N] (z : ℂ) : σ (AN N) z = z := by
  have h := AN_det_pos N
  rw [Matrix.GeneralLinearGroup.val_det_apply] at h
  simp [σ, h]

lemma denom_AN (N : ℕ) [NeZero N] (z : ℂ) : denom (AN N) z = 1 := by
  simp [denom, AN_coe]

lemma coe_AN_smul (N : ℕ) [NeZero N] (z : ℍ) : ((AN N • z : ℍ) : ℂ) = N * z := by
  rw [coe_smul_of_det_pos (AN_det_pos N)]
  simp [num, denom, AN_coe]

lemma slash_AN (N : ℕ) [NeZero N] (f : ℍ → ℂ) (z : ℍ) :
    (f ∣[(2 : ℤ)] AN N) z = N * f (AN N • z) := by
  rw [slash_def]
  simp only [sigma_AN, denom_AN, AN_det]
  simp
  ring

/-- `diag(N,1) δ diag(N,1)⁻¹` for `N ∣ c`. -/
def scaleSL (N : ℕ) (δ : SL(2, ℤ)) (h : (N : ℤ) ∣ δ 1 0) : SL(2, ℤ) :=
  ⟨!![δ 0 0, N * δ 0 1; δ 1 0 / N, δ 1 1], by
    obtain ⟨c, hc⟩ := h
    have hd := δ.det_coe
    rw [Matrix.det_fin_two] at hd
    rw [Matrix.det_fin_two_of]
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN; simp at hc; rw [hc] at hd; simp at hd ⊢; linarith
    · rw [hc, Int.mul_ediv_cancel_left _ (by exact_mod_cast hN.ne')]
      rw [hc] at hd; linarith⟩

lemma scaleSL_coe (N : ℕ) (δ : SL(2, ℤ)) (h : (N : ℤ) ∣ δ 1 0) :
    (scaleSL N δ h : Matrix (Fin 2) (Fin 2) ℤ) = !![δ 0 0, N * δ 0 1; δ 1 0 / N, δ 1 1] := rfl

lemma key (N : ℕ) [NeZero N] (δ : SL(2, ℤ)) (h : (N : ℤ) ∣ δ 1 0) :
    AN N * mapGL ℝ δ = mapGL ℝ (scaleSL N δ h) * AN N := by
  obtain ⟨c, hc⟩ := h
  have hN : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [AN_coe, scaleSL_coe, Matrix.mul_apply, Fin.sum_univ_two, hc,
      Int.mul_ediv_cancel_left _ hN] <;> ring


lemma mapGL_slash (f : ℍ → ℂ) (γ : SL(2, ℤ)) : f ∣[(2:ℤ)] (mapGL ℝ γ) = f ∣[(2:ℤ)] γ := by
  rw [SL_slash]
  rfl

lemma D2_scale (N : ℕ) [NeZero N] (δ : SL(2, ℤ)) (h : (N : ℤ) ∣ δ 1 0) (z : ℍ) :
    (D2 (scaleSL N δ h) ∣[(2:ℤ)] AN N) z =
      2 * Real.pi * Complex.I * (δ 1 0 : ℂ) / ((δ 1 0 : ℂ) * z + δ 1 1) := by
  obtain ⟨c, hc⟩ := h
  have hN : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [slash_AN]
  simp only [D2, denom, coe_AN_smul]
  simp [scaleSL_coe, hc, Int.mul_ediv_cancel_left _ hN]
  ring


lemma sub_slash' (f g : ℍ → ℂ) (A : GL (Fin 2) ℝ) : (f - g) ∣[(2:ℤ)] A = f ∣[(2:ℤ)] A - g ∣[(2:ℤ)] A := by
  rw [sub_eq_add_neg, SlashAction.add_slash, SlashAction.neg_slash, ← sub_eq_add_neg]

lemma slash_GN (N : ℕ) [NeZero N] (δ : SL(2, ℤ)) (h : (N : ℤ) ∣ δ 1 0) :
    (E2 ∣[(2:ℤ)] AN N) ∣[(2:ℤ)] mapGL ℝ δ =
      E2 ∣[(2:ℤ)] AN N - (1 / (2 * riemannZeta 2)) • (D2 (scaleSL N δ h) ∣[(2:ℤ)] AN N) := by
  rw [← SlashAction.slash_mul, key N δ h, SlashAction.slash_mul, mapGL_slash, E2_slash_action,
    sub_slash', smul_slash, sigma_AN]


lemma sigma_mapGL (δ : SL(2, ℤ)) (z : ℂ) : σ (mapGL ℝ δ) z = z := by
  have h : 0 < (mapGL ℝ δ).det.val := by simp
  rw [Matrix.GeneralLinearGroup.val_det_apply] at h
  simp [σ]

/-- `2 E₂(96 z) - E₂(48 z)`. -/
noncomputable def F : ℍ → ℂ := (1 / 48 : ℂ) • (E2 ∣[(2:ℤ)] AN 96 - E2 ∣[(2:ℤ)] AN 48)

lemma F_slash (δ : SL(2, ℤ)) (hδ : δ ∈ Gamma0 96) : F ∣[(2:ℤ)] mapGL ℝ δ = F := by
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hδ
  have h96 : ((96 : ℕ) : ℤ) ∣ δ 1 0 := by exact_mod_cast hδ
  have h48 : ((48 : ℕ) : ℤ) ∣ δ 1 0 := dvd_trans (by norm_num) h96
  have hD : D2 (scaleSL 96 δ h96) ∣[(2:ℤ)] AN 96 = D2 (scaleSL 48 δ h48) ∣[(2:ℤ)] AN 48 := by
    funext z
    rw [D2_scale, D2_scale]
  unfold F
  rw [smul_slash, sigma_mapGL, sub_slash', slash_GN 96 δ h96, slash_GN 48 δ h48, hD]
  congr 1
  abel


lemma F_holo : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F := by
  unfold F
  exact ((E2_mdifferentiable.slash 2 (AN 96)).sub (E2_mdifferentiable.slash 2 (AN 48))).const_smul _

lemma D2_bdd (γ : SL(2, ℤ)) : IsBoundedAtImInfty (D2 γ) := by
  rw [isBoundedAtImInfty_iff]
  refine ⟨2 * Real.pi, 1, fun z hz => ?_⟩
  have hden : denom γ z = ((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ) := by
    simp [denom]
  simp only [D2, hden]
  rcases eq_or_ne (γ 1 0) 0 with h0 | h0
  · simp [h0]; positivity
  · have hc : (1 : ℝ) ≤ |((γ 1 0 : ℤ) : ℝ)| := by
      have := Int.one_le_abs h0
      exact_mod_cast this
    have him : (((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)).im = (γ 1 0 : ℝ) * z.im := by
      simp
    have hge : |((γ 1 0 : ℤ) : ℝ)| ≤ ‖((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)‖ := by
      calc |((γ 1 0 : ℤ) : ℝ)| ≤ |((γ 1 0 : ℤ) : ℝ)| * z.im := by
            nlinarith [abs_nonneg ((γ 1 0 : ℤ) : ℝ), z.im_pos]
        _ = |(((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)).im| := by
            rw [him, abs_mul, abs_of_pos z.im_pos]
        _ ≤ _ := Complex.abs_im_le_norm _
    have hpos : 0 < ‖((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ)‖ := by linarith
    rw [norm_div, div_le_iff₀ hpos]
    have : ‖2 * (Real.pi : ℂ) * Complex.I * ((γ 1 0 : ℤ) : ℂ)‖ = 2 * Real.pi * |((γ 1 0 : ℤ) : ℝ)| := by
      simp [abs_of_pos Real.pi_pos]
    rw [this]
    have := Real.pi_pos
    nlinarith

lemma E2_slash_bdd (γ : SL(2, ℤ)) : IsBoundedAtImInfty (E2 ∣[(2:ℤ)] γ) := by
  rw [E2_slash_action]
  exact isBoundedAtImInfty_E2.sub ((D2_bdd γ).smul _)


lemma E2_bdd_at (c : OnePoint ℝ) (hc : IsCusp c (mapGL ℝ : SL(2, ℤ) →* GL (Fin 2) ℝ).range) : c.IsBoundedAt E2 2 := by
  rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
  intro γ _
  exact E2_slash_bdd γ

lemma conj_le (N : ℕ) [NeZero N] (hN : N ∣ 96) :
    ConjAct.toConjAct (AN N) • (Subgroup.map (mapGL ℝ) (Gamma0 96)) ≤ (mapGL ℝ : SL(2, ℤ) →* GL (Fin 2) ℝ).range := by
  intro x hx
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv,
    ConjAct.toConjAct_smul, inv_inv] at hx
  obtain ⟨δ, hδ, hδx⟩ := Subgroup.mem_map.mp hx
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hδ
  have h : (N : ℤ) ∣ δ 1 0 := dvd_trans (by exact_mod_cast hN) hδ
  refine ⟨scaleSL N δ h, ?_⟩
  have hk := key N δ h
  rw [hδx] at hk
  calc mapGL ℝ (scaleSL N δ h) = mapGL ℝ (scaleSL N δ h) * AN N * (AN N)⁻¹ := by group
    _ = AN N * ((AN N)⁻¹ * x * AN N) * (AN N)⁻¹ := by rw [← hk]
    _ = x := by group

lemma GN_bdd (N : ℕ) [NeZero N] (hN : N ∣ 96) (c : OnePoint ℝ)
    (hc : IsCusp c (Subgroup.map (mapGL ℝ) (Gamma0 96))) :
    c.IsBoundedAt (E2 ∣[(2:ℤ)] AN N) 2 := by
  rw [← OnePoint.IsBoundedAt.smul_iff]
  exact E2_bdd_at _ ((hc.smul (AN N)).mono (conj_le N hN))

lemma F_bdd (c : OnePoint ℝ) (hc : IsCusp c (Subgroup.map (mapGL ℝ) (Gamma0 96))) :
    c.IsBoundedAt F 2 := by
  intro g hg
  have h1 := GN_bdd 96 (by norm_num) c hc g hg
  have h2 := GN_bdd 48 (by norm_num) c hc g hg
  unfold F
  rw [smul_slash, sub_slash', sub_eq_add_neg]
  exact Filter.BoundedAtFilter.smul _ (Filter.BoundedAtFilter.add h1 (Filter.BoundedAtFilter.neg h2))


noncomputable def Emf : ModularForm (Gamma0 96) 2 where
  toFun := F
  slash_action_eq' := by
    intro γ hγ
    obtain ⟨δ, hδ, rfl⟩ := Subgroup.mem_map.mp hγ
    exact F_slash δ hδ
  holo' := F_holo
  bdd_at_cusps' := fun hc => F_bdd _ hc

lemma Emf_apply (τ : ℍ) : Emf τ = F τ := rfl

/-- coefficients of `E₂` -/
noncomputable def e (m : ℕ) : ℂ := if m = 0 then 1 else -24 * (ArithmeticFunction.sigma 1 m : ℂ)

noncomputable def b (N n : ℕ) : ℂ := if N ∣ n then e (n / N) else 0

lemma exp_scale (N : ℕ) [NeZero N] (τ : ℍ) :
    Complex.exp (2 * Real.pi * Complex.I * ((AN N • τ : ℍ) : ℂ)) = Function.Periodic.qParam 1 τ ^ N := by
  rw [coe_AN_smul, Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma hasSum_E2_scale (N : ℕ) [NeZero N] (τ : ℍ) :
    HasSum (fun n => b N n • Function.Periodic.qParam 1 τ ^ n) (E2 (AN N • τ)) := by
  have hN : N ≠ 0 := NeZero.ne N
  have H := hasSum_qExpansion_E2 (z := AN N • τ)
  rw [exp_scale] at H
  have hinj : Function.Injective (fun m : ℕ => N * m) := fun x y hxy => by
    simpa [hN] using hxy
  rw [← hinj.hasSum_iff]
  · convert H using 1
    funext m
    simp only [Function.comp, b, dvd_mul_right, if_true, Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hN), e]
    rw [pow_mul]
  · intro x hx
    have : ¬ N ∣ x := by
      rintro ⟨m, rfl⟩
      exact hx ⟨m, rfl⟩
    simp [b, this]

noncomputable def d (n : ℕ) : ℂ := (1 / 48) * (96 * b 96 n - 48 * b 48 n)

lemma hasSum_F (τ : ℍ) : HasSum (fun n => d n • Function.Periodic.qParam 1 τ ^ n) (Emf τ) := by
  have H96 := hasSum_E2_scale 96 τ
  have H48 := hasSum_E2_scale 48 τ
  have H := ((H96.mul_left 96).sub (H48.mul_left 48)).mul_left (1 / 48)
  rw [Emf_apply]
  have hF : F τ = (1 / 48) * (96 * E2 (AN 96 • τ) - 48 * E2 (AN 48 • τ)) := by
    unfold F
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, slash_AN]
    push_cast
    ring
  rw [hF]
  have he : (fun n => d n • Function.Periodic.qParam 1 (τ : ℂ) ^ n) = (fun i =>
      1 / 48 * (96 * b 96 i • Function.Periodic.qParam 1 (τ : ℂ) ^ i -
        48 * b 48 i • Function.Periodic.qParam 1 (τ : ℂ) ^ i)) := by
    funext n
    simp only [d, smul_eq_mul]
    ring
  rw [he]
  exact H

lemma d_zero : d 0 = 1 := by
  simp [d, b, e]
  norm_num

lemma d_small (n : ℕ) (h1 : 0 < n) (h2 : n < 48) : d n = 0 := by
  have h48 : ¬ 48 ∣ n := fun h => by have := Nat.le_of_dvd h1 h; omega
  have h96 : ¬ 96 ∣ n := fun h => by have := Nat.le_of_dvd h1 h; omega
  simp [d, b, h48, h96]

lemma level_one : (1 : ℝ) ∈ (Gamma0 96 : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp

theorem main : ∃ E : ModularForm (Gamma0 96) 2, 33 ≤ (1 - qExpansion 1 E).order := by
  refine ⟨Emf, ?_⟩
  have hcoeff : ∀ n, d n = (PowerSeries.coeff n) (qExpansion 1 Emf) := fun n =>
    ModularFormClass.qExpansion_coeff_unique one_pos level_one (fun τ => hasSum_F τ) n
  have := PowerSeries.nat_le_order (1 - qExpansion 1 Emf) 33 (fun i hi => by
    rw [map_sub, PowerSeries.coeff_one, ← hcoeff]
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · simp [d_zero]
    · rw [d_small i hpos (by omega)]
      simp [hpos.ne'])
  exact_mod_cast this

end OMA_a003185_H3

theorem OMA.solution : OMA.R_oeis_a003185_R2.H3 := by
  exact OMA_a003185_H3.main
