import OMAStatements.S_mo_361587

namespace OMA.P_mo_361587

open OMA.S_mo_361587 MeasureTheory Matrix

private lemma one_sub_cos_le_half_sq (t : ℝ) : 1 - Real.cos t ≤ t ^ 2 / 2 := by
  have hcos : Real.cos t = 1 - 2 * (Real.sin (t / 2)) ^ 2 := by
    have := Real.cos_two_mul' (t / 2)
    have h2 : 2 * (t / 2) = t := by ring
    rw [h2, Real.cos_sq'] at this
    linarith
  have hsin : |Real.sin (t / 2)| ≤ |t / 2| := Real.abs_sin_le_abs
  have hsq : (Real.sin (t / 2)) ^ 2 ≤ (t / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (t / 2)), ← sq_abs (t / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
  linarith

private lemma kernel_nonneg {δ : ℝ} (u t : ℝ) (ht : 0 < t) :
    0 ≤ (1 - Real.cos (t * u)) / t ^ (1 + δ) := by
  apply div_nonneg
  · linarith [Real.cos_le_one (t * u)]
  · exact (Real.rpow_pos_of_pos ht _).le

private lemma kernel_integrable {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (u : ℝ) :
    IntegrableOn (fun t : ℝ => (1 - Real.cos (t * u)) / t ^ (1 + δ)) (Set.Ioi 0) volume := by
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hunion]
  apply IntegrableOn.union
  · have hdom : IntegrableOn (fun t : ℝ => (u ^ 2 / 2) * t ^ (1 - δ)) (Set.Ioc 0 1) volume := by
      have hcont : ContinuousOn (fun t : ℝ => (u ^ 2 / 2) * t ^ (1 - δ)) (Set.Icc 0 1) := by
        refine ContinuousOn.mul continuousOn_const ?_
        exact ContinuousOn.rpow_const continuousOn_id (fun _ _ => Or.inr (by linarith))
      exact (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    refine hdom.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      refine ContinuousOn.div ?_ ?_ ?_
      · exact (continuous_const.sub (Real.continuous_cos.comp (continuous_id.mul continuous_const))).continuousOn
      · exact ContinuousOn.rpow_const continuousOn_id (fun x hx => Or.inl (ne_of_gt hx.1))
      · intro x hx; exact (Real.rpow_pos_of_pos hx.1 _).ne'
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_of_nonneg (kernel_nonneg u t ht.1)]
      have ht_pos : 0 < t := ht.1
      have h1 : 1 - Real.cos (t * u) ≤ (t * u) ^ 2 / 2 := one_sub_cos_le_half_sq (t * u)
      calc (1 - Real.cos (t * u)) / t ^ (1 + δ)
          ≤ ((t * u) ^ 2 / 2) / t ^ (1 + δ) :=
            div_le_div_of_nonneg_right h1 (Real.rpow_pos_of_pos ht_pos _).le
        _ = (u ^ 2 / 2) * (t ^ (2 : ℝ) / t ^ (1 + δ)) := by
            rw [mul_pow, Real.rpow_two]; ring
        _ = (u ^ 2 / 2) * t ^ (1 - δ) := by
            rw [← Real.rpow_sub ht_pos]; congr 2; ring
  · have hdom : IntegrableOn (fun t : ℝ => 2 * t ^ (-(1 + δ))) (Set.Ioi 1) volume :=
      (integrableOn_Ioi_rpow_of_lt (show -(1 + δ) < -1 by linarith) zero_lt_one).const_mul 2
    refine hdom.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine ContinuousOn.div ?_ ?_ ?_
      · exact (continuous_const.sub (Real.continuous_cos.comp (continuous_id.mul continuous_const))).continuousOn
      · exact ContinuousOn.rpow_const continuousOn_id (fun x hx => Or.inl (by linarith [hx.out]))
      · intro x hx; exact (Real.rpow_pos_of_pos (by linarith [hx.out]) _).ne'
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_pos : 0 < t := by linarith [ht.out]
      rw [Real.norm_of_nonneg (kernel_nonneg u t ht_pos)]
      have h1 : 1 - Real.cos (t * u) ≤ 2 := by linarith [Real.neg_one_le_cos (t * u)]
      rw [Real.rpow_neg ht_pos.le, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right h1 (Real.rpow_pos_of_pos ht_pos _).le

private noncomputable def cDelta (δ : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), (1 - Real.cos t) / t ^ (1 + δ)

private lemma cDelta_pos {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) : 0 < cDelta δ := by
  unfold cDelta
  have hint : IntegrableOn (fun t : ℝ => (1 - Real.cos t) / t ^ (1 + δ)) (Set.Ioi 0) volume := by
    simpa using kernel_integrable hδ0 hδ1 1
  have hsub : Set.Ioc (Real.pi / 2) Real.pi ⊆ Set.Ioi (0 : ℝ) := by
    intro t ht; exact lt_trans (by positivity) ht.1
  have hle1 : ∫ t in Set.Ioc (Real.pi / 2) Real.pi, (1 - Real.cos t) / t ^ (1 + δ) ≤
      ∫ t in Set.Ioi (0 : ℝ), (1 - Real.cos t) / t ^ (1 + δ) := by
    apply setIntegral_mono_set hint
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simpa using kernel_nonneg (δ := δ) 1 t ht
    · exact hsub.eventuallyLE
  have hle2 : ∫ t in Set.Ioc (Real.pi / 2) Real.pi, (Real.pi ^ (-(1 + δ))) ≤
      ∫ t in Set.Ioc (Real.pi / 2) Real.pi, (1 - Real.cos t) / t ^ (1 + δ) := by
    apply setIntegral_mono_on (integrableOn_const (by simp)) (hint.mono_set hsub) measurableSet_Ioc
    intro t ht
    have ht_pos : 0 < t := lt_trans (by positivity) ht.1
    have hcos : Real.cos t ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le ht.1.le (by linarith [ht.2, Real.pi_pos])
    have hpow : t ^ (1 + δ) ≤ Real.pi ^ (1 + δ) :=
      Real.rpow_le_rpow ht_pos.le ht.2 (by linarith)
    rw [Real.rpow_neg Real.pi_pos.le, ← one_div]
    calc 1 / Real.pi ^ (1 + δ) ≤ 1 / t ^ (1 + δ) :=
          one_div_le_one_div_of_le (Real.rpow_pos_of_pos ht_pos _) hpow
      _ ≤ (1 - Real.cos t) / t ^ (1 + δ) :=
          div_le_div_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos ht_pos _).le
  have hconst : ∫ _t in Set.Ioc (Real.pi / 2) Real.pi, (Real.pi ^ (-(1 + δ))) =
      (Real.pi - Real.pi / 2) * Real.pi ^ (-(1 + δ)) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
  have hpos : 0 < (Real.pi - Real.pi / 2) * Real.pi ^ (-(1 + δ)) := by
    have : 0 < Real.pi - Real.pi / 2 := by linarith [Real.pi_pos]
    positivity
  linarith

private lemma integral_scaling {δ : ℝ} (hδ0 : 0 < δ) (u : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ), (1 - Real.cos (t * u)) / t ^ (1 + δ) = cDelta δ * |u| ^ δ := by
  by_cases hu : u = 0
  · subst hu
    simp [Real.zero_rpow hδ0.ne']
  · have habs : 0 < |u| := abs_pos.mpr hu
    have hcos_eq : ∀ t : ℝ, Real.cos (t * u) = Real.cos (|u| * t) := by
      intro t
      rcases lt_or_gt_of_ne hu with hneg | hpos
      · rw [abs_of_neg hneg]; rw [show (-u) * t = -(t * u) by ring, Real.cos_neg]
      · rw [abs_of_pos hpos, mul_comm]
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
      (fun s : ℝ => (1 - Real.cos s) / s ^ (1 + δ)) 0 habs
    simp only [mul_zero, smul_eq_mul] at hcomp
    have hrew : (∫ t in Set.Ioi (0 : ℝ), (1 - Real.cos (|u| * t)) / (|u| * t) ^ (1 + δ)) =
        |u| ^ (-(1 + δ)) * ∫ t in Set.Ioi (0 : ℝ), (1 - Real.cos (t * u)) / t ^ (1 + δ) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [hcos_eq t, Real.mul_rpow habs.le ht.out.le, Real.rpow_neg habs.le]
      ring
    rw [hrew] at hcomp
    have hpow_ne : |u| ^ (1 + δ) ≠ 0 := (Real.rpow_pos_of_pos habs _).ne'
    have hstep := congrArg (fun z => |u| ^ (1 + δ) * z) hcomp
    rw [← mul_assoc, ← Real.rpow_add habs, add_neg_cancel, Real.rpow_zero, one_mul] at hstep
    rw [hstep]
    unfold cDelta
    have hexp : |u| ^ (1 + δ) * |u|⁻¹ = |u| ^ δ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add habs]; congr 1; ring
    rw [← mul_assoc, hexp, mul_comm]

private lemma gram_quadratic_form {m : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (x : Fin (m + 1) → ℝ) (v : Fin m → ℝ) :
    ∑ i : Fin m, ∑ j : Fin m,
      v i * ((|x i.succ - x 0| ^ δ + |x j.succ - x 0| ^ δ - |x i.succ - x j.succ| ^ δ) / 2) * v j =
    (1 / (2 * cDelta δ)) *
      ∫ t in Set.Ioi (0 : ℝ),
        (((∑ i : Fin m, v i * (Real.cos (t * x i.succ) - Real.cos (t * x 0))) ^ 2 +
          (∑ i : Fin m, v i * (Real.sin (t * x i.succ) - Real.sin (t * x 0))) ^ 2) /
          t ^ (1 + δ)) := by
  have hc_pos : 0 < cDelta δ := cDelta_pos hδ0 hδ1
  have hc_ne : cDelta δ ≠ 0 := hc_pos.ne'
  have hpoint : ∀ t : ℝ,
      ((∑ i : Fin m, v i * (Real.cos (t * x i.succ) - Real.cos (t * x 0))) ^ 2 +
       (∑ i : Fin m, v i * (Real.sin (t * x i.succ) - Real.sin (t * x 0))) ^ 2) =
      ∑ i : Fin m, ∑ j : Fin m,
        v i * v j * ((1 - Real.cos (t * (x i.succ - x 0))) +
          (1 - Real.cos (t * (x j.succ - x 0))) - (1 - Real.cos (t * (x i.succ - x j.succ)))) := by
    intro t
    rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hc1 : Real.cos (t * (x i.succ - x 0)) =
        Real.cos (t * x i.succ) * Real.cos (t * x 0) + Real.sin (t * x i.succ) * Real.sin (t * x 0) := by
      rw [mul_sub, Real.cos_sub]
    have hc2 : Real.cos (t * (x j.succ - x 0)) =
        Real.cos (t * x j.succ) * Real.cos (t * x 0) + Real.sin (t * x j.succ) * Real.sin (t * x 0) := by
      rw [mul_sub, Real.cos_sub]
    have hc3 : Real.cos (t * (x i.succ - x j.succ)) =
        Real.cos (t * x i.succ) * Real.cos (t * x j.succ) + Real.sin (t * x i.succ) * Real.sin (t * x j.succ) := by
      rw [mul_sub, Real.cos_sub]
    have hpyth0 : Real.cos (t * x 0) ^ 2 + Real.sin (t * x 0) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    rw [hc1, hc2, hc3]
    linear_combination v i * v j * hpyth0
  have hfun_eq : (fun t : ℝ =>
      (((∑ i : Fin m, v i * (Real.cos (t * x i.succ) - Real.cos (t * x 0))) ^ 2 +
        (∑ i : Fin m, v i * (Real.sin (t * x i.succ) - Real.sin (t * x 0))) ^ 2) /
        t ^ (1 + δ))) =
      (fun t : ℝ => ∑ i : Fin m, ∑ j : Fin m,
        (v i * v j) *
          (((1 - Real.cos (t * (x i.succ - x 0))) / t ^ (1 + δ)) +
           ((1 - Real.cos (t * (x j.succ - x 0))) / t ^ (1 + δ)) -
           ((1 - Real.cos (t * (x i.succ - x j.succ))) / t ^ (1 + δ)))) := by
    ext t
    rw [hpoint t, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hfun_eq]
  have hint_ij : ∀ i j : Fin m,
      IntegrableOn (fun t : ℝ => (v i * v j) *
        (((1 - Real.cos (t * (x i.succ - x 0))) / t ^ (1 + δ)) +
         ((1 - Real.cos (t * (x j.succ - x 0))) / t ^ (1 + δ)) -
         ((1 - Real.cos (t * (x i.succ - x j.succ))) / t ^ (1 + δ)))) (Set.Ioi 0) volume := by
    intro i j
    exact (((kernel_integrable hδ0 hδ1 (x i.succ - x 0)).add
      (kernel_integrable hδ0 hδ1 (x j.succ - x 0))).sub
      (kernel_integrable hδ0 hδ1 (x i.succ - x j.succ))).const_mul (v i * v j)
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hint_ij i j))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ (fun j _ => hint_ij i j), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]
  have hadd : IntegrableOn
      (fun t => (1 - Real.cos (t * (x i.succ - x 0))) / t ^ (1 + δ) +
        (1 - Real.cos (t * (x j.succ - x 0))) / t ^ (1 + δ)) (Set.Ioi 0) volume :=
    (kernel_integrable hδ0 hδ1 _).add (kernel_integrable hδ0 hδ1 _)
  rw [integral_sub hadd (kernel_integrable hδ0 hδ1 _),
    integral_add (kernel_integrable hδ0 hδ1 _) (kernel_integrable hδ0 hδ1 _),
    integral_scaling hδ0, integral_scaling hδ0, integral_scaling hδ0]
  field_simp [hc_ne]

private lemma embeddable_pred (n : ℕ) (hn : 1 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Embeddable n δ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel]
  intro x
  let G : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j =>
    (|x i.succ - x 0| ^ δ + |x j.succ - x 0| ^ δ - |x i.succ - x j.succ| ^ δ) / 2
  have hG_herm : G.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, G, Matrix.of_apply]
    rw [abs_sub_comm (x j.succ) (x i.succ)]
    ring
  have hG_psd : G.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hG_herm, fun v => ?_⟩
    have hdot : star v ⬝ᵥ (G *ᵥ v) =
        ∑ i : Fin m, ∑ j : Fin m,
          v i * ((|x i.succ - x 0| ^ δ + |x j.succ - x 0| ^ δ - |x i.succ - x j.succ| ^ δ) / 2) * v j := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, G, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hdot, gram_quadratic_form hδ0 hδ1 x v]
    have hc_pos : 0 < cDelta δ := cDelta_pos hδ0 hδ1
    apply mul_nonneg (by positivity)
    apply setIntegral_nonneg measurableSet_Ioi
    intro t ht
    apply div_nonneg (by positivity) (Real.rpow_pos_of_pos ht _).le
  let U : Matrix (Fin m) (Fin m) ℝ := hG_herm.eigenvectorUnitary
  let ev : Fin m → ℝ := hG_herm.eigenvalues
  have hev_nn : ∀ k, 0 ≤ ev k := fun k => hG_psd.eigenvalues_nonneg k
  have hG_eq : ∀ i j : Fin m, G i j = ∑ k : Fin m, (Real.sqrt (ev k) * U i k) * (Real.sqrt (ev k) * U j k) := by
    intro i j
    have hspec : G = U * Matrix.diagonal ev * star U := by
      have h1 := hG_herm.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at h1
      simpa [U, ev] using h1
    have hij := congrFun (congrFun hspec i) j
    rw [hij]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, star_trivial, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsq : Real.sqrt (ev k) * Real.sqrt (ev k) = ev k := Real.mul_self_sqrt (hev_nn k)
    calc U i k * ev k * U j k
        = (Real.sqrt (ev k) * Real.sqrt (ev k)) * U i k * U j k := by rw [hsq]; ring
      _ = (Real.sqrt (ev k) * U i k) * (Real.sqrt (ev k) * U j k) := by ring
  let w : Fin m → Fin m → ℝ := fun i k => Real.sqrt (ev k) * U i k
  let ξ : Fin (m + 1) → Fin m → ℝ := Fin.cases (fun _ => 0) w
  refine ⟨ξ, fun a b => ?_⟩
  refine Fin.cases ?_ (fun i => ?_) a
  · refine Fin.cases ?_ (fun j => ?_) b
    · simp [ξ, Real.zero_rpow hδ0.ne']
    · simp only [ξ, Fin.cases_zero, Fin.cases_succ, zero_sub, neg_sq]
      have hjj := hG_eq j j
      dsimp only [G, Matrix.of_apply] at hjj
      rw [sub_self, abs_zero, Real.zero_rpow hδ0.ne'] at hjj
      rw [abs_sub_comm (x 0) (x j.succ)]
      have : ∑ k : Fin m, w j k ^ 2 = ∑ k : Fin m, w j k * w j k := by
        refine Finset.sum_congr rfl fun k _ => sq _
      rw [this, ← hjj]
      ring
  · refine Fin.cases ?_ (fun j => ?_) b
    · simp only [ξ, Fin.cases_zero, Fin.cases_succ, sub_zero]
      have hii := hG_eq i i
      dsimp only [G, Matrix.of_apply] at hii
      rw [sub_self, abs_zero, Real.zero_rpow hδ0.ne'] at hii
      have : ∑ k : Fin m, w i k ^ 2 = ∑ k : Fin m, w i k * w i k := by
        refine Finset.sum_congr rfl fun k _ => sq _
      rw [this, ← hii]
      ring
    · simp only [ξ, Fin.cases_succ]
      have hsq : ∑ k : Fin m, (w i k - w j k) ^ 2 =
          (∑ k : Fin m, w i k * w i k) + (∑ k : Fin m, w j k * w j k) -
          2 * ∑ k : Fin m, w i k * w j k := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hsq, ← hG_eq i i, ← hG_eq j j, ← hG_eq i j]
      dsimp only [G, Matrix.of_apply]
      rw [sub_self, sub_self, abs_zero, Real.zero_rpow hδ0.ne']
      ring

private lemma sin_ortho_integral (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), Real.sin ((a : ℝ) * t) * Real.sin ((b : ℝ) * t) =
      if a = b then Real.pi else 0 := by
  have htrig : ∀ t : ℝ, Real.sin ((a : ℝ) * t) * Real.sin ((b : ℝ) * t) =
      (Real.cos (((a : ℝ) - (b : ℝ)) * t) - Real.cos (((a : ℝ) + (b : ℝ)) * t)) / 2 := by
    intro t
    have h1 := Real.cos_sub ((a : ℝ) * t) ((b : ℝ) * t)
    have h2 := Real.cos_add ((a : ℝ) * t) ((b : ℝ) * t)
    have he1 : ((a : ℝ) - (b : ℝ)) * t = (a : ℝ) * t - (b : ℝ) * t := by ring
    have he2 : ((a : ℝ) + (b : ℝ)) * t = (a : ℝ) * t + (b : ℝ) * t := by ring
    rw [he1, he2, h1, h2]
    ring
  simp_rw [htrig]
  have hcos_int : ∀ c : ℤ, c ≠ 0 →
      ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos ((c : ℝ) * t) = 0 := by
    intro c hc
    have hcR : (c : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun u : ℝ => Real.sin ((c : ℝ) * u) / (c : ℝ)) (Real.cos ((c : ℝ) * t)) t := by
      intro t _
      have h1 := ((Real.hasDerivAt_sin ((c : ℝ) * t)).comp t ((hasDerivAt_id t).const_mul (c : ℝ))).div_const (c : ℝ)
      have hval : Real.cos ((c : ℝ) * t) * ((c : ℝ) * 1) / (c : ℝ) = Real.cos ((c : ℝ) * t) := by
        field_simp [hcR]
      rwa [hval] at h1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have h2pi : Real.sin ((c : ℝ) * (2 * Real.pi)) = 0 := by
      rw [show (c : ℝ) * (2 * Real.pi) = ((2 * c : ℤ) : ℝ) * Real.pi by push_cast; ring]
      exact Real.sin_int_mul_pi (2 * c)
    rw [h2pi, mul_zero, Real.sin_zero, zero_div, sub_self]
  have hsum_ne : ((a : ℤ) + (b : ℤ)) ≠ 0 := by omega
  have h2 : ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos (((a : ℝ) + (b : ℝ)) * t) = 0 := by
    have := hcos_int ((a : ℤ) + (b : ℤ)) hsum_ne
    push_cast at this
    exact this
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    h2, sub_zero]
  split_ifs with hab
  · subst hab
    simp [sub_self, Real.cos_zero]
  · have hdiff_ne : ((a : ℤ) - (b : ℤ)) ≠ 0 := by omega
    have h1 := hcos_int ((a : ℤ) - (b : ℤ)) hdiff_ne
    push_cast at h1
    rw [h1, zero_div]

private lemma pred_le_of_embeddable {n s : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (h : Embeddable n δ s) : n - 1 ≤ s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel]
  by_contra hlt
  push_neg at hlt
  let x : Fin (m + 1) → ℝ := fun i => (i.1 : ℝ)
  obtain ⟨ξ, hξ⟩ := h x
  let w : Fin m → (Fin s → ℝ) := fun i k => ξ i.succ k - ξ 0 k
  have hfinrank : Module.finrank ℝ (Fin s → ℝ) < Fintype.card (Fin m) := by
    rw [Module.finrank_pi, Fintype.card_fin, Fintype.card_fin]
    exact hlt
  have hdep : ¬ LinearIndependent ℝ w := fun hli => by
    have := hli.fintype_card_le_finrank
    omega
  rw [Fintype.linearIndependent_iff] at hdep
  push_neg at hdep
  obtain ⟨v, hv_sum, i₀, hi₀⟩ := hdep
  have hG_zero : ∑ i : Fin m, ∑ j : Fin m,
      v i * ((|x i.succ - x 0| ^ δ + |x j.succ - x 0| ^ δ - |x i.succ - x j.succ| ^ δ) / 2) * v j = 0 := by
    have hdot_ij : ∀ i j : Fin m,
        (|x i.succ - x 0| ^ δ + |x j.succ - x 0| ^ δ - |x i.succ - x j.succ| ^ δ) / 2 =
        ∑ k : Fin s, w i k * w j k := by
      intro i j
      rw [hξ i.succ 0, hξ j.succ 0, hξ i.succ j.succ]
      have hsub : ∀ k : Fin s, ξ i.succ k - ξ j.succ k = w i k - w j k := fun k => by
        dsimp [w]; ring
      simp_rw [hsub]
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => by dsimp [w]; ring
    simp_rw [hdot_ij]
    have hswap : ∑ i : Fin m, ∑ j : Fin m, v i * (∑ k : Fin s, w i k * w j k) * v j =
        ∑ k : Fin s, (∑ i : Fin m, v i * w i k) ^ 2 := by
      have h1 : ∀ i j : Fin m, v i * (∑ k : Fin s, w i k * w j k) * v j =
          ∑ k : Fin s, (v i * w i k) * (v j * w j k) := fun i j => by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      simp_rw [h1]
      calc ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin s, (v i * w i k) * (v j * w j k)
          = ∑ i : Fin m, ∑ k : Fin s, ∑ j : Fin m, (v i * w i k) * (v j * w j k) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ k : Fin s, ∑ i : Fin m, ∑ j : Fin m, (v i * w i k) * (v j * w j k) :=
            Finset.sum_comm
        _ = ∑ k : Fin s, (∑ i : Fin m, v i * w i k) ^ 2 :=
            Finset.sum_congr rfl fun k _ => by rw [sq, Finset.sum_mul_sum]
    rw [hswap]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk := congrFun hv_sum k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
    rw [hk, zero_pow two_ne_zero]
  rw [gram_quadratic_form hδ0 hδ1 x v] at hG_zero
  have hc_pos : 0 < cDelta δ := cDelta_pos hδ0 hδ1
  have hint_zero : ∫ t in Set.Ioi (0 : ℝ),
      (((∑ i : Fin m, v i * (Real.cos (t * x i.succ) - Real.cos (t * x 0))) ^ 2 +
        (∑ i : Fin m, v i * (Real.sin (t * x i.succ) - Real.sin (t * x 0))) ^ 2) /
        t ^ (1 + δ)) = 0 := by
    have hne : (1 / (2 * cDelta δ) : ℝ) ≠ 0 := by positivity
    exact (mul_eq_zero.mp hG_zero).resolve_left hne
  have hint_fn : IntegrableOn (fun t : ℝ =>
      (((∑ i : Fin m, v i * (Real.cos (t * x i.succ) - Real.cos (t * x 0))) ^ 2 +
        (∑ i : Fin m, v i * (Real.sin (t * x i.succ) - Real.sin (t * x 0))) ^ 2) /
        t ^ (1 + δ))) (Set.Ioi 0) volume := by
    have hpoint : ∀ t : ℝ,
        ((∑ i : Fin m, v i * (Real.cos (t * x i.succ) - Real.cos (t * x 0))) ^ 2 +
         (∑ i : Fin m, v i * (Real.sin (t * x i.succ) - Real.sin (t * x 0))) ^ 2) / t ^ (1 + δ) =
        ∑ i : Fin m, ∑ j : Fin m, (v i * v j) *
          (((1 - Real.cos (t * (x i.succ - x 0))) / t ^ (1 + δ)) +
           ((1 - Real.cos (t * (x j.succ - x 0))) / t ^ (1 + δ)) -
           ((1 - Real.cos (t * (x i.succ - x j.succ))) / t ^ (1 + δ))) := by
      intro t
      rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hc1 : Real.cos (t * (x i.succ - x 0)) =
          Real.cos (t * x i.succ) * Real.cos (t * x 0) + Real.sin (t * x i.succ) * Real.sin (t * x 0) := by
        rw [mul_sub, Real.cos_sub]
      have hc2 : Real.cos (t * (x j.succ - x 0)) =
          Real.cos (t * x j.succ) * Real.cos (t * x 0) + Real.sin (t * x j.succ) * Real.sin (t * x 0) := by
        rw [mul_sub, Real.cos_sub]
      have hc3 : Real.cos (t * (x i.succ - x j.succ)) =
          Real.cos (t * x i.succ) * Real.cos (t * x j.succ) + Real.sin (t * x i.succ) * Real.sin (t * x j.succ) := by
        rw [mul_sub, Real.cos_sub]
      have hpyth0 : Real.cos (t * x 0) ^ 2 + Real.sin (t * x 0) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
      rw [hc1, hc2, hc3]
      have hnum : (v i * (Real.cos (t * x i.succ) - Real.cos (t * x 0)) *
          (v j * (Real.cos (t * x j.succ) - Real.cos (t * x 0))) +
          v i * (Real.sin (t * x i.succ) - Real.sin (t * x 0)) *
          (v j * (Real.sin (t * x j.succ) - Real.sin (t * x 0)))) =
          v i * v j * ((1 - (Real.cos (t * x i.succ) * Real.cos (t * x 0) +
            Real.sin (t * x i.succ) * Real.sin (t * x 0))) +
            (1 - (Real.cos (t * x j.succ) * Real.cos (t * x 0) +
            Real.sin (t * x j.succ) * Real.sin (t * x 0))) -
            (1 - (Real.cos (t * x i.succ) * Real.cos (t * x j.succ) +
            Real.sin (t * x i.succ) * Real.sin (t * x j.succ)))) := by
        linear_combination v i * v j * hpyth0
      rw [hnum]; ring
    simp_rw [hpoint]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (((kernel_integrable hδ0 hδ1 _).add (kernel_integrable hδ0 hδ1 _)).sub
        (kernel_integrable hδ0 hδ1 _)).const_mul _
  have hcont : ContinuousOn (fun t : ℝ =>
      (((∑ i : Fin m, v i * (Real.cos (t * x i.succ) - Real.cos (t * x 0))) ^ 2 +
        (∑ i : Fin m, v i * (Real.sin (t * x i.succ) - Real.sin (t * x 0))) ^ 2) /
        t ^ (1 + δ))) (Set.Ioi 0) := by
    refine ContinuousOn.div ?_ ?_ ?_
    · fun_prop
    · exact ContinuousOn.rpow_const continuousOn_id (fun t ht => Or.inl (ne_of_gt ht.out))
    · intro t ht; exact (Real.rpow_pos_of_pos ht.out _).ne'
  have hnn : ∀ t ∈ Set.Ioi (0 : ℝ),
      0 ≤ (((∑ i : Fin m, v i * (Real.cos (t * x i.succ) - Real.cos (t * x 0))) ^ 2 +
        (∑ i : Fin m, v i * (Real.sin (t * x i.succ) - Real.sin (t * x 0))) ^ 2) /
        t ^ (1 + δ)) := fun t ht => div_nonneg (by positivity) (Real.rpow_pos_of_pos ht _).le
  have hae : (fun t : ℝ =>
      (((∑ i : Fin m, v i * (Real.cos (t * x i.succ) - Real.cos (t * x 0))) ^ 2 +
        (∑ i : Fin m, v i * (Real.sin (t * x i.succ) - Real.sin (t * x 0))) ^ 2) /
        t ^ (1 + δ))) =ᶠ[ae (volume.restrict (Set.Ioi 0))] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi hnn) hint_fn).mp hint_zero
  have hall_sin : ∀ t : ℝ, 0 < t → ∑ i : Fin m, v i * Real.sin (((i.1 + 1 : ℕ) : ℝ) * t) = 0 := by
    intro t ht
    have hzero_t : (((∑ i : Fin m, v i * (Real.cos (t * x i.succ) - Real.cos (t * x 0))) ^ 2 +
        (∑ i : Fin m, v i * (Real.sin (t * x i.succ) - Real.sin (t * x 0))) ^ 2) /
        t ^ (1 + δ)) = 0 := by
      have hopen : IsOpen (Set.Ioi (0 : ℝ)) := isOpen_Ioi
      by_contra hne
      have hpos_t : 0 < (((∑ i : Fin m, v i * (Real.cos (t * x i.succ) - Real.cos (t * x 0))) ^ 2 +
          (∑ i : Fin m, v i * (Real.sin (t * x i.succ) - Real.sin (t * x 0))) ^ 2) /
          t ^ (1 + δ)) := lt_of_le_of_ne (hnn t ht) (Ne.symm hne)
      have hnhds := (hcont.continuousAt (hopen.mem_nhds ht)).eventually (lt_mem_nhds hpos_t)
      have hnhds' := Filter.eventually_and.mpr ⟨hopen.mem_nhds ht, hnhds⟩
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hnhds'
      have hpos_meas : 0 < volume (Metric.ball t ε ∩ Set.Ioi 0) := by
        have hsub : Metric.ball t (min ε (t / 2)) ⊆ Metric.ball t ε ∩ Set.Ioi 0 := by
          intro y hy
          rw [Metric.mem_ball, Real.dist_eq] at hy
          refine ⟨?_, ?_⟩
          · rw [Metric.mem_ball, Real.dist_eq]; exact lt_of_lt_of_le hy (min_le_left _ _)
          · have : |y - t| < t / 2 := lt_of_lt_of_le hy (min_le_right _ _)
            rw [abs_lt] at this; exact show 0 < y by linarith
        exact lt_of_lt_of_le (Metric.measure_ball_pos volume t (lt_min hε (by linarith)))
          (measure_mono hsub)
      have hzero_meas : volume (Metric.ball t ε ∩ Set.Ioi 0) = 0 := by
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi] at hae
        have hsub : Metric.ball t ε ∩ Set.Ioi 0 ⊆ {y | ¬ (y ∈ Set.Ioi (0 : ℝ) →
            (((∑ i : Fin m, v i * (Real.cos (y * x i.succ) - Real.cos (y * x 0))) ^ 2 +
              (∑ i : Fin m, v i * (Real.sin (y * x i.succ) - Real.sin (y * x 0))) ^ 2) /
              y ^ (1 + δ)) = 0)} := by
          intro y ⟨hy1, hy2⟩ himp
          have hpos_y := (hball hy1).2
          linarith [himp hy2]
        exact measure_mono_null hsub hae
      exact hpos_meas.ne' hzero_meas
    have hnum_zero : (∑ i : Fin m, v i * (Real.cos (t * x i.succ) - Real.cos (t * x 0))) ^ 2 +
        (∑ i : Fin m, v i * (Real.sin (t * x i.succ) - Real.sin (t * x 0))) ^ 2 = 0 := by
      exact (div_eq_zero_iff.mp hzero_t).resolve_right (Real.rpow_pos_of_pos ht _).ne'
    have hsin_sq : (∑ i : Fin m, v i * (Real.sin (t * x i.succ) - Real.sin (t * x 0))) ^ 2 = 0 := by
      nlinarith [sq_nonneg (∑ i : Fin m, v i * (Real.cos (t * x i.succ) - Real.cos (t * x 0)))]
    have hsin0 : ∑ i : Fin m, v i * (Real.sin (t * x i.succ) - Real.sin (t * x 0)) = 0 :=
      sq_eq_zero_iff.mp hsin_sq
    convert hsin0 using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [x, mul_comm]
  have hint_prod : ∫ t in (0 : ℝ)..(2 * Real.pi),
      (∑ i : Fin m, v i * Real.sin (((i.1 + 1 : ℕ) : ℝ) * t)) *
        Real.sin (((i₀.1 + 1 : ℕ) : ℝ) * t) = 0 := by
    have hzero : ∀ t ∈ Set.Ioo (0 : ℝ) (2 * Real.pi),
        (∑ i : Fin m, v i * Real.sin (((i.1 + 1 : ℕ) : ℝ) * t)) *
          Real.sin (((i₀.1 + 1 : ℕ) : ℝ) * t) = 0 := by
      intro t ht; rw [hall_sin t ht.1, zero_mul]
    rw [intervalIntegral.integral_of_le (by positivity)]
    rw [MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => hzero t ht
  have hint_eval : ∫ t in (0 : ℝ)..(2 * Real.pi),
      (∑ i : Fin m, v i * Real.sin (((i.1 + 1 : ℕ) : ℝ) * t)) *
        Real.sin (((i₀.1 + 1 : ℕ) : ℝ) * t) = v i₀ * Real.pi := by
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [intervalIntegral.integral_finsetSum
      (fun i _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
    have hterm : ∀ i : Fin m,
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          v i * (Real.sin (((i.1 + 1 : ℕ) : ℝ) * t) * Real.sin (((i₀.1 + 1 : ℕ) : ℝ) * t)) =
        if i = i₀ then v i * Real.pi else 0 := by
      intro i
      rw [intervalIntegral.integral_const_mul,
        sin_ortho_integral (i.1 + 1) (i₀.1 + 1) (Nat.succ_pos _) (Nat.succ_pos _)]
      by_cases hi : i = i₀
      · subst hi; simp
      · have hne : i.1 ≠ i₀.1 := fun h => hi (Fin.ext h)
        simp [hi, hne]
    simp_rw [hterm]
    simp
  rw [hint_eval] at hint_prod
  exact hi₀ ((mul_eq_zero.mp hint_prod).resolve_right Real.pi_pos.ne')

end OMA.P_mo_361587

theorem OMA.solution : type_of% @OMA.S_mo_361587.main := by
  intro n hn δ hδ0 hδ1
  exact ⟨OMA.P_mo_361587.embeddable_pred n hn hδ0 hδ1,
    fun s hs => OMA.P_mo_361587.pred_le_of_embeddable hn hδ0 hδ1 hs⟩
