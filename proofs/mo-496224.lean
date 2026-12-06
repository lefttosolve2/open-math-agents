import OMAStatements.S_mo_496224

open OMA.S_mo_496224 Set InnerProductSpace
open scoped ContDiff Laplacian BigOperators RealInnerProductSpace

private noncomputable def profile (n : ℕ) (ε t : ℝ) (x : Space n) : ℝ :=
  (2 * (n : ℝ) + ε)⁻¹ * (1 + t - ‖x‖ ^ 2)

private theorem laplacian_norm_squared (n : ℕ) (x : Space n) :
    (Δ (fun y : Space n => ‖y‖ ^ 2)) x = 2 * (n : ℝ) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, fderiv_norm_sq]
  let A : Space n →L[ℝ] (Space n →L[ℝ] ℝ) := 2 • innerSL ℝ
  change (∑ i : Fin n, (fderiv ℝ A x) (b i) (b i)) = 2 * (n : ℝ)
  rw [A.fderiv]
  calc
    (∑ i : Fin n, A (b i) (b i)) = ∑ _ : Fin n, (2 : ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      have hinner : (innerSL ℝ (b i)) (b i) = 1 := by
        rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, b.norm_eq_one]
        norm_num
      simp [A, hinner]
    _ = 2 * (n : ℝ) := by simp [mul_comm]

private theorem profile_smooth (n : ℕ) (ε : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (profile n ε)) := by
  change ContDiff ℝ ∞ (fun p : ℝ × Space n => (2 * (n : ℝ) + ε)⁻¹ * (1 + p.1 - ‖p.2‖ ^ 2))
  exact contDiff_const.mul ((contDiff_const.add contDiff_fst).sub
    ((contDiff_norm_sq ℝ).comp contDiff_snd))

private theorem profile_time (n : ℕ) (ε t : ℝ) (x : Space n) :
    deriv (fun s => profile n ε s x) t = (2 * (n : ℝ) + ε)⁻¹ := by
  have h := ((((hasDerivAt_id t).const_add 1).sub_const (‖x‖ ^ 2)).const_mul
    ((2 * (n : ℝ) + ε)⁻¹)).deriv
  simpa [profile, id] using h

private theorem profile_laplacian (n : ℕ) (ε t : ℝ) (x : Space n) :
    (Δ (profile n ε t)) x = (2 * (n : ℝ) + ε)⁻¹ * (-(2 * (n : ℝ))) := by
  let a : Space n → ℝ := fun _ => 1 + t
  let b : Space n → ℝ := fun y => ‖y‖ ^ 2
  have ha : ContDiffAt ℝ 2 a x := contDiff_const.contDiffAt
  have hb : ContDiffAt ℝ 2 b x := (contDiff_norm_sq ℝ).contDiffAt
  have hc : ContDiffAt ℝ 2 (a - b) x := ha.sub hb
  change (Δ ((2 * (n : ℝ) + ε)⁻¹ • (a - b))) x = _
  rw [laplacian_smul _ hc, ha.laplacian_sub hb]
  have hl : (Δ b) x = 2 * (n : ℝ) := laplacian_norm_squared n x
  simp [a, hl]

private theorem profile_approximation (n : ℕ) (hn : 1 ≤ (n : ℝ)) {ε t : ℝ}
    (he : 0 ≤ ε) (ht : t ≤ 1) (x : Space n) (hx : ‖x‖ ^ 2 ≤ 1 + t) :
    |profile n ε t x - profile n 0 t x| ≤ ε := by
  let d : ℝ := 2 * (n : ℝ)
  let q : ℝ := 1 + t - ‖x‖ ^ 2
  have hd : 2 ≤ d := by dsimp [d]; linarith
  have hd' : 0 < d := by linarith
  have hde : 0 < d + ε := by linarith
  have hq0 : 0 ≤ q := sub_nonneg.mpr hx
  have hq2 : q ≤ 2 := by
    dsimp [q]
    linarith [sq_nonneg ‖x‖]
  have hprod : 2 ≤ (d + ε) * d := by
    calc
      2 ≤ 2 * 2 := by norm_num
      _ ≤ (d + ε) * d := by gcongr <;> linarith
  have hden : 0 < (d + ε) * d := mul_pos hde hd'
  have heq : profile n ε t x - profile n 0 t x = -(ε * q / ((d + ε) * d)) := by
    change (d + ε)⁻¹ * q - (d + 0)⁻¹ * q = _
    rw [add_zero]
    field_simp [hd'.ne', hde.ne']
    <;> ring
  rw [heq, abs_neg, abs_of_nonneg (div_nonneg (mul_nonneg he hq0) hden.le)]
  apply (div_le_iff₀ hden).2
  calc
    ε * q ≤ ε * 2 := mul_le_mul_of_nonneg_left hq2 he
    _ ≤ ε * ((d + ε) * d) := mul_le_mul_of_nonneg_left hprod he

private theorem endpoint_obstruction (n : ℕ) (hn : 0 < (n : ℝ)) (v : ℝ → ℝ)
    (hv : ContinuousOn v (Icc 0 1)) (hd : DifferentiableOn ℝ v (Ioo 0 1))
    (h0 : |v 0 - profile n 0 0 0| ≤ (8 * (n : ℝ))⁻¹)
    (h1 : |v 1 - profile n 0 1 0| ≤ (8 * (n : ℝ))⁻¹) :
    ∃ t ∈ Ioo (0 : ℝ) 1, (4 * (n : ℝ))⁻¹ ≤ deriv v t := by
  obtain ⟨t, ht, ht'⟩ := exists_deriv_eq_slope v zero_lt_one hv hd
  refine ⟨t, ht, ?_⟩
  simp only [sub_zero, div_one] at ht'
  rw [ht']
  have h0' := (abs_le.mp h0).2
  have h1' := (abs_le.mp h1).1
  have hfirst : profile n 0 0 0 = (2 * (n : ℝ))⁻¹ := by simp [profile]
  have hlast : profile n 0 1 0 = 2 * (2 * (n : ℝ))⁻¹ := by
    simp only [profile, add_zero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero,
      one_add_one_eq_two, mul_comm]
  rw [hfirst] at h0'
  rw [hlast] at h1'
  have hfour : (2 * (n : ℝ))⁻¹ = 4 * (8 * (n : ℝ))⁻¹ := by
    field_simp [hn.ne']
    <;> ring
  have htwo : (4 * (n : ℝ))⁻¹ = 2 * (8 * (n : ℝ))⁻¹ := by
    field_simp [hn.ne']
    <;> ring
  rw [htwo]
  linarith [hfour]

theorem OMA.solution : type_of% @OMA.S_mo_496224.main := by
  intro n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hn)
  refine ⟨profile n, profile_smooth n, ?_, ?_, ?_, ?_, endpoint_obstruction n hn'⟩
  · intro ε hε t _ x _
    rw [profile_time, profile_laplacian]
    have hpos : 0 < 2 * (n : ℝ) + ε := by positivity
    field_simp [hpos.ne']
    <;> ring
  · intro ε _ t _ x hx
    simp [profile, hx]
  · intro ε hε t ht x hx
    exact profile_approximation n hn1 hε.1 ht.2 x hx
  · intro ε hε t _
    rw [profile_time]
    exact inv_anti₀ (by linarith [hε.1]) (by linarith [hε.2])
