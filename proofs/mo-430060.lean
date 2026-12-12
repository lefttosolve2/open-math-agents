import OMAStatements.S_mo_430060
import Mathlib
-- Credit: @pankajarm
namespace OMA.X170w3B

open OMA.S_mo_430060 Finset

theorem one_sub_exp_ne {y : ℝ} (hy : y ≠ 0) : 1 - Real.exp (-y) ≠ 0 := by
  intro h
  have : Real.exp (-y) = 1 := by linarith
  rw [Real.exp_eq_one_iff] at this
  exact hy (by linarith)

theorem todd_div {y : ℝ} (hy : y ≠ 0) : toddFunc y / y = (1 - Real.exp (-y))⁻¹ := by
  unfold toddFunc
  have := one_sub_exp_ne hy
  field_simp

theorem todd_odd (t : ℝ) (ht : t ≠ 0) : toddFunc t - toddFunc (-t) = t := by
  unfold toddFunc
  have h1 := one_sub_exp_ne ht
  have h2 := one_sub_exp_ne (neg_ne_zero.mpr ht)
  rw [neg_neg] at h2
  rw [neg_neg]
  have hE : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  field_simp
  linear_combination (-1 : ℝ) * hE

theorem slope_lim :
    Filter.Tendsto (fun t : ℝ => (1 - Real.exp (-t)) / t) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
  have hd : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t)) 1 0 := by
    have := ((Real.hasDerivAt_exp (-0)).comp 0 (hasDerivAt_neg (0 : ℝ))).const_sub 1
    simpa [Function.comp_def] using this
  have := hd.tendsto_slope_zero
  refine this.congr' (Filter.Eventually.of_forall fun t => ?_)
  simp [div_eq_inv_mul]

theorem second_lim :
    Filter.Tendsto (fun t : ℝ => (Real.exp (-t) - 1 + t) / t ^ 2) (nhdsWithin 0 {0}ᶜ)
      (nhds (1 / 2)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨min 1 ε, lt_min one_pos hε, fun {t} ht hdist => ?_⟩
  have ht0 : t ≠ 0 := ht
  rw [Real.dist_eq, sub_zero] at hdist
  have h1 : |t| < 1 := lt_of_lt_of_le hdist (min_le_left _ _)
  have h2 : |t| < ε := lt_of_lt_of_le hdist (min_le_right _ _)
  have hb := Real.exp_bound (x := -t) (by rw [abs_neg]; exact h1.le) (n := 3) (by norm_num)
  simp [Finset.sum_range_succ, Nat.factorial] at hb
  rw [Real.dist_eq]
  have htp : 0 < |t| := abs_pos.mpr ht0
  have hsq : 0 < t ^ 2 := by positivity
  have e : (Real.exp (-t) - 1 + t) / t ^ 2 - 1 / 2 =
      (Real.exp (-t) - (1 + -t + t ^ 2 / 2)) / t ^ 2 := by
    field_simp; ring
  rw [e, abs_div, abs_of_pos hsq, div_lt_iff₀ hsq]
  have h3 : |t| ^ 3 = |t| * t ^ 2 := by rw [← sq_abs]; ring
  norm_num at hb
  calc _ ≤ |t| ^ 3 * (4 / (6 * 3)) := by convert hb using 2; ring
    _ < ε * t ^ 2 := by
      rw [h3]; nlinarith [mul_pos htp hsq]

theorem todd_lim : Filter.Tendsto toddFunc (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
  have := slope_lim.inv₀ one_ne_zero
  rw [inv_one] at this
  refine this.congr' (Filter.Eventually.of_forall fun t => ?_)
  simp [toddFunc, inv_div]

theorem todd_lim2 :
    Filter.Tendsto (fun t : ℝ => (toddFunc t - 1) / t) (nhdsWithin 0 {0}ᶜ) (nhds (1 / 2 : ℝ)) := by
  have := second_lim.div slope_lim one_ne_zero
  rw [div_one] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ht
  have h1 := one_sub_exp_ne ht0
  show (Real.exp (-t) - 1 + t) / t ^ 2 / ((1 - Real.exp (-t)) / t) = (toddFunc t - 1) / t
  unfold toddFunc
  field_simp
  ring


/-! Vandermonde part. -/

noncomputable def dfun {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  Real.exp (∑ i : Fin n, weylRho n i * x i) * weylDenom x

theorem prod_ioi_eq {n : ℕ} (f : Fin n → Fin n → ℝ) :
    ∏ i : Fin n, ∏ j ∈ Ioi i, f i j = ∏ i : Fin n, ∏ j : Fin n, if i < j then f i j else 1 := by
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_filter]
  congr 1
  ext j
  simp

theorem prod_rev {n : ℕ} (v : Fin n → ℝ) :
    ∏ i : Fin n, ∏ j ∈ Ioi i, (v (Fin.rev j) - v (Fin.rev i)) =
      ∏ i : Fin n, ∏ j ∈ Ioi i, (v i - v j) := by
  rw [prod_ioi_eq, prod_ioi_eq, ← Equiv.prod_comp Fin.revPerm]
  conv_lhs => arg 2; ext b; rw [← Equiv.prod_comp Fin.revPerm]
  simp only [Fin.revPerm_apply, Fin.rev_rev, Fin.rev_lt_rev]
  exact Finset.prod_comm

theorem dfun_prod {n : ℕ} (x : Fin n → ℝ) :
    dfun x = ∏ i : Fin n, ∏ j ∈ Ioi i, (Real.exp (x i) - Real.exp (x j)) := by
  unfold dfun weylDenom
  rw [Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hc : weylRho n i = ((Ioi i).card : ℝ) := by
    unfold weylRho; rw [Fin.card_Ioi]
  rw [hc, Real.exp_nat_mul, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [mul_sub, mul_one, ← Real.exp_add]
  congr 2
  ring

theorem dfun_det {n : ℕ} (x : Fin n → ℝ) :
    dfun x = ((Matrix.vandermonde (fun i => Real.exp (x i))).submatrix id Fin.revPerm).det := by
  rw [Matrix.det_permute', ← Matrix.det_permute, dfun_prod]
  have : (Matrix.vandermonde (fun i => Real.exp (x i))).submatrix Fin.revPerm id =
      Matrix.vandermonde (fun i => Real.exp (x (Fin.rev i))) := by
    ext i j; simp [Matrix.vandermonde]
  rw [this, Matrix.det_vandermonde, prod_rev (fun i => Real.exp (x i))]

theorem dfun_perm {n : ℕ} (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    dfun (fun i => x (σ i)) = (Equiv.Perm.sign σ : ℝ) * dfun x := by
  rw [dfun_det, dfun_det]
  have : (Matrix.vandermonde (fun i => Real.exp (x (σ i)))).submatrix id Fin.revPerm =
      ((Matrix.vandermonde (fun i => Real.exp (x i))).submatrix id Fin.revPerm).submatrix σ id := by
    ext i j; simp [Matrix.vandermonde]
  rw [this, Matrix.det_permute]

theorem weyl_denom_id {n : ℕ} (x : Fin n → ℝ) :
    (∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℝ) * Real.exp (∑ i : Fin n, weylRho n i * x (σ i))) =
      Real.exp (∑ i : Fin n, weylRho n i * x i) * weylDenom x := by
  change _ = dfun x
  rw [dfun_det, Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Matrix.submatrix_apply, id, Matrix.vandermonde_apply, Fin.revPerm_apply,
    Fin.val_rev]
  rw [← Real.exp_nat_mul]
  congr 1
  unfold weylRho
  congr 2
  omega

theorem dfun_ne {n : ℕ} (x : Fin n → ℝ) (hx : Function.Injective x) : dfun x ≠ 0 := by
  unfold dfun weylDenom
  refine mul_ne_zero (Real.exp_pos _).ne' ?_
  rw [Finset.prod_ne_zero_iff]
  intro i _
  rw [Finset.prod_ne_zero_iff]
  intro j hj
  refine one_sub_exp_ne (sub_ne_zero.mpr fun h => ?_)
  have := hx h
  simp at hj
  exact absurd this (ne_of_lt hj)


theorem term_eq {n : ℕ} (μ x : Fin n → ℝ) (hx : Function.Injective x)
    (σ : Equiv.Perm (Fin n)) :
    toddLocalizationTerm μ x σ =
      ((Equiv.Perm.sign σ : ℝ) *
        Real.exp (∑ i : Fin n, (μ i + weylRho n i) * x (σ i))) /
        (Real.exp (∑ i : Fin n, weylRho n i * x i) * weylDenom x) := by
  have hinj : Function.Injective (fun i => x (σ i)) := hx.comp σ.injective
  have hprod : ∏ i : Fin n, ∏ j ∈ Ioi i,
      (toddFunc (x (σ i) - x (σ j)) / (x (σ i) - x (σ j))) =
      (weylDenom (fun i => x (σ i)))⁻¹ := by
    unfold weylDenom
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hij : i ≠ j := ne_of_lt (by simpa using hj)
    exact todd_div (sub_ne_zero.mpr fun h => hij (hinj h))
  have hD := dfun_perm x σ
  have hne := dfun_ne x hx
  have hW' : weylDenom (fun i => x (σ i)) ≠ 0 := by
    have := dfun_ne _ hinj
    unfold dfun at this
    exact right_ne_zero_of_mul this
  unfold dfun at hD hne
  have hs : (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign σ : ℝ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  unfold toddLocalizationTerm
  rw [hprod]
  rw [show (∑ i : Fin n, (μ i + weylRho n i) * x (σ i)) =
      (∑ i : Fin n, μ i * x (σ i)) + ∑ i : Fin n, weylRho n i * x (σ i) by
    rw [← Finset.sum_add_distrib]; congr 1; ext i; ring, Real.exp_add]
  beta_reduce at hD
  have hEW : Real.exp (∑ i : Fin n, weylRho n i * x i) * weylDenom x =
      (Equiv.Perm.sign σ : ℝ) * (Real.exp (∑ i : Fin n, weylRho n i * x (σ i)) *
        weylDenom (fun i => x (σ i))) := by
    linear_combination (-(Equiv.Perm.sign σ : ℝ)) * hD -
      (Real.exp (∑ i : Fin n, weylRho n i * x i) * weylDenom x) * hs
  rw [eq_div_iff hne, hEW]
  field_simp

theorem sum_eq {n : ℕ} (μ x : Fin n → ℝ) (hx : Function.Injective x) :
    (∑ σ : Equiv.Perm (Fin n), toddLocalizationTerm μ x σ) = weylCharSum μ x := by
  unfold weylCharSum
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun σ _ => term_eq μ x hx σ

theorem genus {n : ℕ} (x : Fin n → ℝ) (hx : Function.Injective x) :
    (∑ σ : Equiv.Perm (Fin n), toddLocalizationTerm (fun _ => 0) x σ) = 1 := by
  rw [sum_eq _ x hx]
  unfold weylCharSum
  simp only [zero_add]
  rw [weyl_denom_id]
  have := dfun_ne x hx
  unfold dfun at this
  exact div_self this

theorem sl2 (m : ℕ) (a b : ℝ) (hab : a ≠ b) :
    Real.exp ((m : ℝ) * a) * (toddFunc (a - b) / (a - b)) +
      Real.exp ((m : ℝ) * b) * (toddFunc (b - a) / (b - a)) =
      ∑ k ∈ Finset.range (m + 1), Real.exp ((k : ℝ) * a + ((m - k : ℕ) : ℝ) * b) := by
  rw [todd_div (sub_ne_zero.mpr hab), todd_div (sub_ne_zero.mpr hab.symm)]
  rw [neg_sub, neg_sub, Real.exp_sub, Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul]
  have hA : Real.exp a ≠ 0 := (Real.exp_pos a).ne'
  have hB : Real.exp b ≠ 0 := (Real.exp_pos b).ne'
  have hAB : Real.exp a - Real.exp b ≠ 0 :=
    sub_ne_zero.mpr fun h => hab (Real.exp_injective h)
  have hBA : Real.exp b - Real.exp a ≠ 0 :=
    sub_ne_zero.mpr fun h => hab (Real.exp_injective h).symm
  have hg := geom_sum₂_mul (Real.exp a) (Real.exp b) (m + 1)
  have hr : ∑ k ∈ Finset.range (m + 1), Real.exp ((k : ℝ) * a + ((m - k : ℕ) : ℝ) * b) =
      ∑ i ∈ Finset.range (m + 1), Real.exp a ^ i * Real.exp b ^ (m + 1 - 1 - i) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Nat.add_sub_cancel]
  rw [hr, eq_div_of_mul_eq hAB hg, one_sub_div hA, one_sub_div hB, inv_div, inv_div]
  field_simp
  ring

theorem sl2_lim (m : ℕ) :
    Filter.Tendsto
      (fun t : ℝ => Real.exp ((m : ℝ) * t) * (toddFunc t / t) + toddFunc (-t) / (-t))
      (nhdsWithin 0 {0}ᶜ) (nhds ((m : ℝ) + 1)) := by
  have hc : Continuous (fun t : ℝ =>
      ∑ k ∈ Finset.range (m + 1), Real.exp ((k : ℝ) * t + ((m - k : ℕ) : ℝ) * 0)) := by
    fun_prop
  have h0 : (∑ k ∈ Finset.range (m + 1), Real.exp ((k : ℝ) * 0 + ((m - k : ℕ) : ℝ) * 0)) =
      (m : ℝ) + 1 := by
    simp
  have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  rw [h0] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ht
  have := sl2 m t 0 ht0
  simp only [sub_zero, zero_sub, mul_zero, Real.exp_zero, one_mul] at this
  rw [this]
  simp

theorem everything : type_of% @OMA.S_mo_430060.main :=
  ⟨⟨todd_odd, todd_lim, todd_lim2⟩, fun _ μ x hx => ⟨term_eq μ x hx, sum_eq μ x hx⟩,
    fun _ x => weyl_denom_id x, fun _ x hx => genus x hx, fun m => ⟨sl2 m, sl2_lim m⟩⟩

end OMA.X170w3B

theorem OMA.solution : type_of% @OMA.S_mo_430060.main := OMA.X170w3B.everything
