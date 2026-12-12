import OMAStatements.S_mo_90440

namespace OMA.P_mo_90440

private lemma norm_eq_one_of_sq_eq_one {E : Type*} [SeminormedAddCommGroup E] {x : E}
    (hx : ‖x‖ ^ 2 = 1) : ‖x‖ = 1 := by
  nlinarith [norm_nonneg x]

private lemma hasDerivAt_abs_rpow {p : ℝ} (hp : 2 ≤ p) (t : ℝ) :
    HasDerivAt (fun s : ℝ => |s| ^ p) (p * |t| ^ (p - 2) * t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have h_ev : (fun s : ℝ => |s| ^ p) =ᶠ[nhds t] fun s => (-s) ^ p := by
      filter_upwards [eventually_lt_nhds ht] with s hs
      rw [abs_of_neg hs]
    have h1 : HasDerivAt (fun s : ℝ => (-s) ^ p) (p * (-t) ^ (p - 1) * (-1)) t := by
      have hneg : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id t).neg
      have hr : HasDerivAt (fun u : ℝ => u ^ p) (p * (-t) ^ (p - 1)) (-t) :=
        Real.hasDerivAt_rpow_const (Or.inl (neg_pos.mpr ht).ne')
      exact hr.comp t hneg
    have h2 : p * (-t) ^ (p - 1) * (-1) = p * |t| ^ (p - 2) * t := by
      rw [abs_of_neg ht]
      have hpos : 0 < -t := neg_pos.mpr ht
      have hsub : p - 1 = (p - 2) + 1 := by ring
      rw [hsub, Real.rpow_add hpos, Real.rpow_one]
      ring
    rw [h2] at h1
    exact h1.congr_of_eventuallyEq h_ev
  · have h_zero : p * |0| ^ (p - 2) * 0 = 0 := by ring
    rw [h_zero]
    rw [hasDerivAt_iff_tendsto_slope]
    have hp1 : 0 < p - 1 := by linarith
    have htend : Filter.Tendsto (fun s : ℝ => |s| ^ (p - 1)) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
      have hcont : Continuous (fun s : ℝ => |s| ^ (p - 1)) :=
        continuous_abs.rpow_const (fun _ => Or.inr hp1.le)
      have h0 : |(0 : ℝ)| ^ (p - 1) = 0 := by simp [hp1.ne']
      convert (hcont.tendsto 0).mono_left nhdsWithin_le_nhds using 2
      exact h0.symm
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ htend
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hs
    simp only [slope_def_field, sub_zero, abs_zero, Real.zero_rpow (by linarith : p ≠ 0),
      Real.norm_eq_abs, abs_div]
    have hsub : p = (p - 1) + 1 := by ring
    have hspos : 0 < |s| := abs_pos.mpr hs
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg s) _), hsub, Real.rpow_add hspos, Real.rpow_one]
    field_simp [hspos.ne']
    simp only [add_sub_cancel_right]
    exact le_rfl
  · have h_ev : (fun s : ℝ => |s| ^ p) =ᶠ[nhds t] fun s => s ^ p := by
      filter_upwards [eventually_gt_nhds ht] with s hs
      rw [abs_of_pos hs]
    have h1 : HasDerivAt (fun s : ℝ => s ^ p) (p * t ^ (p - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht.ne')
    have h2 : p * t ^ (p - 1) = p * |t| ^ (p - 2) * t := by
      rw [abs_of_pos ht]
      have hsub : p - 1 = (p - 2) + 1 := by ring
      rw [hsub, Real.rpow_add ht, Real.rpow_one]
      ring
    rw [h2] at h1
    exact h1.congr_of_eventuallyEq h_ev

private lemma hasDerivAt_deriv_abs_rpow {p : ℝ} (hp : 2 < p) (t : ℝ) :
    HasDerivAt (fun s : ℝ => p * |s| ^ (p - 2) * s) (p * (p - 1) * |t| ^ (p - 2)) t := by
  have hp2 : 0 < p - 2 := by linarith
  have hp1 : 0 < p - 1 := by linarith
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have h_ev : (fun s : ℝ => p * |s| ^ (p - 2) * s) =ᶠ[nhds t]
        fun s => -p * (-s) ^ (p - 1) := by
      filter_upwards [eventually_lt_nhds ht] with s hs
      rw [abs_of_neg hs]
      have hpos : 0 < -s := neg_pos.mpr hs
      have hsub : p - 1 = (p - 2) + 1 := by ring
      rw [hsub, Real.rpow_add hpos, Real.rpow_one]
      ring
    have h1 : HasDerivAt (fun s : ℝ => -p * (-s) ^ (p - 1))
        (-p * ((p - 1) * (-t) ^ ((p - 1) - 1) * (-1))) t := by
      have hneg : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id t).neg
      have hr : HasDerivAt (fun u : ℝ => u ^ (p - 1)) ((p - 1) * (-t) ^ ((p - 1) - 1)) (-t) :=
        Real.hasDerivAt_rpow_const (Or.inl (neg_pos.mpr ht).ne')
      exact (hr.comp t hneg).const_mul (-p)
    have h2 : -p * ((p - 1) * (-t) ^ ((p - 1) - 1) * (-1)) = p * (p - 1) * |t| ^ (p - 2) := by
      rw [abs_of_neg ht]
      have hsub : (p - 1) - 1 = p - 2 := by ring
      rw [hsub]
      ring
    rw [h2] at h1
    exact h1.congr_of_eventuallyEq h_ev
  · have h_zero : p * (p - 1) * |0| ^ (p - 2) = 0 := by
      simp [hp2.ne']
    rw [h_zero]
    rw [hasDerivAt_iff_tendsto_slope]
    have htend : Filter.Tendsto (fun s : ℝ => p * |s| ^ (p - 2))
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
      have hcont : Continuous (fun s : ℝ => p * |s| ^ (p - 2)) :=
        continuous_const.mul (continuous_abs.rpow_const (fun _ => Or.inr hp2.le))
      have h0 : p * |(0 : ℝ)| ^ (p - 2) = 0 := by simp [hp2.ne']
      convert (hcont.tendsto 0).mono_left nhdsWithin_le_nhds using 2
      exact h0.symm
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ htend
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hs
    simp only [slope_def_field, mul_zero, sub_zero, Real.norm_eq_abs, abs_div, abs_mul]
    rw [abs_of_nonneg (by linarith : 0 ≤ p), abs_of_nonneg (Real.rpow_nonneg (abs_nonneg s) _)]
    have hspos : 0 < |s| := abs_pos.mpr hs
    field_simp [hspos.ne']
    exact le_rfl
  · have h_ev : (fun s : ℝ => p * |s| ^ (p - 2) * s) =ᶠ[nhds t]
        fun s => p * s ^ (p - 1) := by
      filter_upwards [eventually_gt_nhds ht] with s hs
      rw [abs_of_pos hs]
      have hsub : p - 1 = (p - 2) + 1 := by ring
      rw [hsub, Real.rpow_add hs, Real.rpow_one]
      ring
    have h1 : HasDerivAt (fun s : ℝ => p * s ^ (p - 1)) (p * ((p - 1) * t ^ ((p - 1) - 1))) t :=
      (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul p
    have h2 : p * ((p - 1) * t ^ ((p - 1) - 1)) = p * (p - 1) * |t| ^ (p - 2) := by
      rw [abs_of_pos ht]
      have hsub : (p - 1) - 1 = p - 2 := by ring
      rw [hsub]
      ring
    rw [h2] at h1
    exact h1.congr_of_eventuallyEq h_ev

private lemma contDiff_two_abs_rpow {p : ℝ} (hp : 2 ≤ p) :
    ContDiff ℝ 2 (fun t : ℝ => |t| ^ p) := by
  have h1 : ∀ t, HasDerivAt (fun s : ℝ => |s| ^ p) (p * |t| ^ (p - 2) * t) t :=
    hasDerivAt_abs_rpow hp
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t => (h1 t).differentiableAt, fun h => absurd h (by decide), ?_⟩
  have hderiv_eq : deriv (fun s : ℝ => |s| ^ p) = fun t => p * |t| ^ (p - 2) * t := by
    ext t
    exact (h1 t).deriv
  rw [hderiv_eq]
  rcases eq_or_lt_of_le hp with rfl | hp_gt
  · have heq : (fun t : ℝ => 2 * |t| ^ ((2 : ℝ) - 2) * t) = fun t => 2 * t := by
      ext t
      simp
    rw [heq]
    exact contDiff_const.mul contDiff_id
  · have h2 : ∀ t, HasDerivAt (fun s : ℝ => p * |s| ^ (p - 2) * s)
        (p * (p - 1) * |t| ^ (p - 2)) t :=
      hasDerivAt_deriv_abs_rpow hp_gt
    have hdiff : Differentiable ℝ (fun s : ℝ => p * |s| ^ (p - 2) * s) :=
      fun t => (h2 t).differentiableAt
    have hderiv2_eq : deriv (fun s : ℝ => p * |s| ^ (p - 2) * s) =
        fun t => (p * (p - 1)) * |t| ^ (p - 2) := by
      ext t
      exact (h2 t).deriv
    have hcont : Continuous (deriv (fun s : ℝ => p * |s| ^ (p - 2) * s)) := by
      rw [hderiv2_eq]
      exact continuous_const.mul (continuous_abs.rpow_const (fun _ => Or.inr (by linarith)))
    exact contDiff_one_iff_deriv.mpr ⟨hdiff, hcont⟩

end OMA.P_mo_90440

theorem OMA.solution : type_of% @OMA.S_mo_90440.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    refine ⟨OMA.P_mo_90440.contDiff_two_abs_rpow hp, ?_⟩
    intro n x hx
    constructor
    · have hterm : ∀ i : Fin n,
          HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => |y i| ^ p)
            ((p * |x i| ^ (p - 2) * x i) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
        intro i
        have hd := OMA.P_mo_90440.hasDerivAt_abs_rpow hp (x i)
        have hpj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => y i)
            (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
        exact hd.comp_hasFDerivAt x hpj
      exact HasFDerivAt.fun_sum (fun i _ => hterm i)
    · have hitem : ∀ i : Fin n, p * |x i| ^ (p - 2) * x i * x i = p * |x i| ^ p := by
        intro i
        by_cases hxi : x i = 0
        · simp [hxi, (by linarith : p ≠ 0)]
        · have hpos : 0 < |x i| := abs_pos.mpr hxi
          have hsq : x i * x i = |x i| ^ (2 : ℝ) := by
            rw [← sq, ← sq_abs (x i), Real.rpow_two]
          have hsub : (p - 2) + 2 = p := by ring
          calc
            p * |x i| ^ (p - 2) * x i * x i
                = p * (|x i| ^ (p - 2) * (x i * x i)) := by ring
            _ = p * (|x i| ^ (p - 2) * |x i| ^ (2 : ℝ)) := by rw [hsq]
            _ = p * |x i| ^ ((p - 2) + 2) := by rw [← Real.rpow_add hpos]
            _ = p * |x i| ^ p := by rw [hsub]
      simp_rw [hitem, ← Finset.mul_sum, hx, mul_one]
  · intro n b v hb hbv
    dsimp only
    by_cases hv : ‖v‖ = 0
    · have hv0 : v = 0 := norm_eq_zero.mp hv
      simp only [if_pos hv]
      refine ⟨fun _ => hb, trivial, ?_, ?_⟩
      · rw [hv0]
        exact hasDerivAt_const 0 b
      · intro t
        have hderiv : (fun s : ℝ => deriv (fun _ : ℝ => b) s) =
            fun _ => (0 : EuclideanSpace ℝ (Fin n)) := by
          funext s
          exact deriv_const s b
        rw [hderiv, hv, zero_pow two_ne_zero, neg_zero, zero_smul]
        exact hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin n))
    · simp only [if_neg hv]
      have hderiv1 : ∀ t : ℝ,
          HasDerivAt (fun s => Real.cos (‖v‖ * s) • b + (Real.sin (‖v‖ * s) / ‖v‖) • v)
            ((-‖v‖ * Real.sin (‖v‖ * t)) • b + Real.cos (‖v‖ * t) • v) t := by
        intro t
        have hlin : HasDerivAt (fun s => ‖v‖ * s) ‖v‖ t := by
          simpa using (hasDerivAt_id t).const_mul ‖v‖
        have hcos : HasDerivAt (fun s => Real.cos (‖v‖ * s)) (-Real.sin (‖v‖ * t) * ‖v‖) t :=
          (Real.hasDerivAt_cos (‖v‖ * t)).comp t hlin
        have hsin : HasDerivAt (fun s => Real.sin (‖v‖ * s) / ‖v‖)
            (Real.cos (‖v‖ * t) * ‖v‖ / ‖v‖) t :=
          ((Real.hasDerivAt_sin (‖v‖ * t)).comp t hlin).div_const ‖v‖
        have h1 : HasDerivAt (fun s => Real.cos (‖v‖ * s) • b)
            ((-‖v‖ * Real.sin (‖v‖ * t)) • b) t := by
          simpa [mul_comm, neg_mul] using hcos.smul_const b
        have h2 : HasDerivAt (fun s => (Real.sin (‖v‖ * s) / ‖v‖) • v)
            (Real.cos (‖v‖ * t) • v) t := by
          have hcancel : Real.cos (‖v‖ * t) * ‖v‖ / ‖v‖ = Real.cos (‖v‖ * t) := by
            field_simp [hv]
          simpa [hcancel] using hsin.smul_const v
        exact h1.add h2
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro t
        have hvb : inner ℝ v b = 0 := by rw [real_inner_comm]; exact hbv
        have hsq : ‖Real.cos (‖v‖ * t) • b + (Real.sin (‖v‖ * t) / ‖v‖) • v‖ ^ 2 = 1 := by
          rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
            inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
            inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
          simp only [RCLike.conj_to_real, hbv, hvb, real_inner_self_eq_norm_sq, hb, one_pow]
          have hsincos := Real.sin_sq_add_cos_sq (‖v‖ * t)
          field_simp [hv]
          calc Real.cos (‖v‖ * t) * (‖v‖ * Real.cos (‖v‖ * t) + Real.sin (‖v‖ * t) * 0) +
                Real.sin (‖v‖ * t) * (Real.cos (‖v‖ * t) * 0 + ‖v‖ * Real.sin (‖v‖ * t))
              = ‖v‖ * (Real.sin (‖v‖ * t) ^ 2 + Real.cos (‖v‖ * t) ^ 2) := by ring
            _ = ‖v‖ := by rw [hsincos, mul_one]
        exact OMA.P_mo_90440.norm_eq_one_of_sq_eq_one hsq
      · simp
      · simpa using hderiv1 0
      · intro t
        have hdeq : (fun s => deriv (fun u => Real.cos (‖v‖ * u) • b +
            (Real.sin (‖v‖ * u) / ‖v‖) • v) s) =
            fun s => (-‖v‖ * Real.sin (‖v‖ * s)) • b + Real.cos (‖v‖ * s) • v := by
          funext s
          exact (hderiv1 s).deriv
        rw [hdeq]
        have hlin : HasDerivAt (fun s => ‖v‖ * s) ‖v‖ t := by
          simpa using (hasDerivAt_id t).const_mul ‖v‖
        have hsin' : HasDerivAt (fun s => -‖v‖ * Real.sin (‖v‖ * s))
            (-‖v‖ * (Real.cos (‖v‖ * t) * ‖v‖)) t :=
          ((Real.hasDerivAt_sin (‖v‖ * t)).comp t hlin).const_mul (-‖v‖)
        have hcos' : HasDerivAt (fun s => Real.cos (‖v‖ * s))
            (-Real.sin (‖v‖ * t) * ‖v‖) t :=
          (Real.hasDerivAt_cos (‖v‖ * t)).comp t hlin
        have hcomb := (hsin'.smul_const b).add (hcos'.smul_const v)
        have htarget : (-‖v‖ * (Real.cos (‖v‖ * t) * ‖v‖)) • b +
            (-Real.sin (‖v‖ * t) * ‖v‖) • v =
            (-(‖v‖ ^ 2)) • (Real.cos (‖v‖ * t) • b + (Real.sin (‖v‖ * t) / ‖v‖) • v) := by
          rw [smul_add, smul_smul, smul_smul]
          congr 1
          · congr 1
            ring
          · congr 1
            field_simp [hv]
        rw [← htarget]
        exact hcomb
  · intro n a b ha hb hab
    set q : ℝ := inner ℝ a b
    have hq_le : q ≤ 1 := by
      have hcs := real_inner_le_norm a b
      rw [ha, hb, mul_one] at hcs
      exact hcs
    rcases eq_or_lt_of_le hq_le with hq1 | hq_lt
    · have hab_eq : a = b := by
        have hnorm : ‖a - b‖ ^ 2 = 0 := by
          rw [norm_sub_sq_real, ha, hb, one_pow]
          change 1 - 2 * q + 1 = 0
          linarith
        exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))
      refine ⟨0, inner_zero_right b, ?_, ?_⟩
      · simp [hab_eq]
      · dsimp only
        simp only [norm_zero, ↓reduceIte]
        have hc : b = (2 * q) • b - a := by
          rw [hq1, hab_eq]
          module
        refine ⟨hc, hb, ?_⟩
        rw [real_inner_self_eq_norm_sq, hb, one_pow, hq1]
    · have hba : inner ℝ b a = q := (real_inner_comm b a).symm
      set w : EuclideanSpace ℝ (Fin n) := q • b - a
      have hbw : inner ℝ b w = 0 := by
        dsimp only [w]
        rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hb, one_pow, mul_one,
          hba]
        exact sub_self q
      have hw_sq : ‖w‖ ^ 2 = 1 - q ^ 2 := by
        dsimp only [w]
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hb, one_pow, mul_one,
          inner_smul_left, RCLike.conj_to_real, hba, ha, one_pow]
        change q ^ 2 - 2 * (q * q) + 1 = 1 - q ^ 2
        ring
      have h1q_pos : 0 < 1 - q ^ 2 := by nlinarith
      have hw_pos : 0 < ‖w‖ := by
        have hw_ne : ‖w‖ ≠ 0 := by
          intro h0
          rw [h0, zero_pow two_ne_zero] at hw_sq
          linarith
        exact lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw_ne)
      have hw_eq : ‖w‖ = Real.sqrt (1 - q ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg w), hw_sq]
      set θ : ℝ := Real.arccos q
      have hθ_pos : 0 < θ := Real.arccos_pos.mpr hq_lt
      have hcos_θ : Real.cos θ = q := Real.cos_arccos (by linarith) hq_le
      have hsin_θ : Real.sin θ = ‖w‖ := by
        rw [Real.sin_arccos, hw_eq]
      set v : EuclideanSpace ℝ (Fin n) := (θ / ‖w‖) • w
      have hbv : inner ℝ b v = 0 := by
        dsimp only [v]
        rw [inner_smul_right, hbw, mul_zero]
      have hv_norm : ‖v‖ = θ := by
        dsimp only [v]
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hθ_pos.le hw_pos.le)]
        field_simp [hw_pos.ne']
      have hnv_norm : ‖-v‖ = θ := by
        rw [norm_neg, hv_norm]
      refine ⟨v, hbv, ?_, ?_⟩
      · rw [hnv_norm, if_neg hθ_pos.ne', hcos_θ, hsin_θ]
        dsimp only [v]
        rw [smul_neg, smul_smul]
        have hcoef : (‖w‖ / θ) * (θ / ‖w‖) = 1 := by
          field_simp [hθ_pos.ne', hw_pos.ne']
        rw [hcoef, one_smul]
        dsimp only [w]
        module
      · dsimp only
        rw [hv_norm, if_neg hθ_pos.ne', hcos_θ, hsin_θ]
        have hc_eq : q • b + (‖w‖ / θ) • v = (2 * q) • b - a := by
          dsimp only [v]
          rw [smul_smul]
          have hcoef : (‖w‖ / θ) * (θ / ‖w‖) = 1 := by
            field_simp [hθ_pos.ne', hw_pos.ne']
          rw [hcoef, one_smul]
          dsimp only [w]
          module
        have hc_norm : ‖(2 * q) • b - a‖ = 1 := by
          have hsq : ‖(2 * q) • b - a‖ ^ 2 = 1 := by
            rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hb, one_pow,
              mul_one, inner_smul_left, RCLike.conj_to_real, hba, ha, one_pow]
            change (2 * q) ^ 2 - 2 * (2 * q * q) + 1 = 1
            ring
          exact OMA.P_mo_90440.norm_eq_one_of_sq_eq_one hsq
        have hc_inner : inner ℝ ((2 * q) • b - a) b = q := by
          rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
            hb, one_pow, mul_one]
          change 2 * q - q = q
          ring
        refine ⟨hc_eq, ?_, ?_⟩
        · rw [hc_eq]
          exact hc_norm
        · rw [hc_eq]
          exact hc_inner
