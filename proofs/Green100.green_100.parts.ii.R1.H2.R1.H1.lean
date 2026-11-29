import OMAReductions.R_Green100_green_100_parts_ii_R1_H2_R1

open Filter
open scoped Topology Matrix.Norms.Frobenius

private abbrev U (n : ℕ) := Matrix.unitaryGroup (Fin n) ℂ

private lemma hs_eq {n : ℕ} (u v : U n) : hsDist u v = ‖u.val - v.val‖ / Real.sqrt n := by
  rw [hsDist, Real.sqrt_div (by positivity), Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  simp [Matrix.sub_apply]

private lemma hs_tri {n : ℕ} (u v w : U n) : hsDist u w ≤ hsDist u v + hsDist v w := by
  simp only [hs_eq, ← add_div]
  exact div_le_div_of_nonneg_right (by simpa only [dist_eq_norm] using dist_triangle u.val v.val w.val)
    (Real.sqrt_nonneg _)

private lemma hs_mul_l {n : ℕ} (a u v : U n) : hsDist (a * u) (a * v) = hsDist u v := by
  have st (M : Matrix (Fin n) (Fin n) ℂ) : ∑ i, ∑ j, ‖M i j‖ ^ 2 = (Matrix.trace (star M * M)).re := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Complex.star_def,
      ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [Finset.sum_comm]
  unfold hsDist; congr 2
  change (∑ i, ∑ j, ‖((a.val * u.val - a.val * v.val) i j)‖ ^ 2) = ∑ i, ∑ j, ‖((u.val - v.val) i j)‖ ^ 2
  rw [← mul_sub, st, st, star_mul, mul_assoc, ← mul_assoc (star a.val), a.property.1, one_mul]

private lemma hs_inv {n : ℕ} (u v : U n) : hsDist u⁻¹ v⁻¹ = hsDist u v := by
  rw [hs_eq, hs_eq]; change ‖star u.val - star v.val‖ / _ = _
  rw [← star_sub, Matrix.star_eq_conjTranspose, Matrix.frobenius_norm_conjTranspose]

private def nullSeq (d : ℕ → ℕ) (L : Filter ℕ) : Subgroup ((i : ℕ) → U (d i)) where
  carrier := {x | Tendsto (fun i => hsDist (x i) 1) L (𝓝 0)}
  one_mem' := by simp [hsDist, tendsto_const_nhds]
  mul_mem' {x y} hx hy := squeeze_zero (fun _ => Real.sqrt_nonneg _)
    (fun i => by have ht := hs_tri (x i * y i) (x i * 1) 1; rwa [hs_mul_l, mul_one] at ht)
    (by simpa only [add_zero] using hy.add hx)
  inv_mem' {x} hx := by
    change Tendsto (fun i => hsDist (x i)⁻¹ 1) L (𝓝 0)
    change Tendsto (fun i => hsDist (x i) 1) L (𝓝 0) at hx
    simpa only [show ∀ i, hsDist (x i)⁻¹ 1 = hsDist (x i) 1 from
      fun i => by simpa only [inv_one] using hs_inv (x i) 1] using hx

private instance (d : ℕ → ℕ) (L : Filter ℕ) : (nullSeq d L).Normal where
  conj_mem x hx a := by
    change Tendsto (fun i => hsDist (a i * x i * (a i)⁻¹) 1) L (𝓝 0)
    change Tendsto (fun i => hsDist (x i) 1) L (𝓝 0) at hx
    have eq (i : ℕ) : hsDist (a i * x i * (a i)⁻¹) 1 = hsDist (x i) 1 := by
      have hr (u v : U (d i)) : hsDist (u * a i) (v * a i) = hsDist u v := by
        rw [← hs_inv (u * a i), mul_inv_rev, mul_inv_rev, hs_mul_l, hs_inv]
      rw [← hr (a i * x i * (a i)⁻¹) 1, one_mul, inv_mul_cancel_right]
      simpa using hs_mul_l (a i) (x i) 1
    simpa only [eq] using hx

theorem OMA.solution : OMA.R_Green100_green_100_parts_ii_R1_H2_R1.H1 := by
  classical
  intro k R w S vanishes η positive
  by_contra noTol; push Not at noTol
  choose d hd u rel sep using fun i : ℕ => noTol (1 / (i + 1 : ℝ)) (by positivity)
  let L : Filter ℕ := hyperfilter ℕ
  let N := Subgroup.normalClosure (nullSeq d L : Set ((i : ℕ) → U (d i)))
  let raw := MonoidHom.pi fun i => FreeGroup.lift (u i)
  let q := (QuotientGroup.mk' N).comp raw
  have hker : Subgroup.normalClosure S ≤ q.ker := Subgroup.normalClosure_le_normal <| by
    rintro _ ⟨r, hr, rfl⟩
    exact (QuotientGroup.eq_one_iff _).mpr <| Subgroup.subset_normalClosure <|
      squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun i => rel i r hr)
        (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop)
  have hN : raw w ∈ N := (QuotientGroup.eq_one_iff _).mp (vanishes d hd (QuotientGroup.lift _ q hker))
  have hzero : Tendsto (fun i => hsDist (FreeGroup.lift (u i) w) 1) L (𝓝 0) :=
    Subgroup.normalClosure_le_normal (fun _ hx => hx) hN
  exact (not_le_of_gt positive) (ge_of_tendsto' hzero sep)
