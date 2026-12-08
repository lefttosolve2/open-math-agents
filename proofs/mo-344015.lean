import OMAStatements.S_mo_344015

open Filter MeasureTheory ProbabilityTheory OMA.S_mo_344015
open scoped Topology

namespace FisherAverage

variable {d : ℕ}

noncomputable def γ (d : ℕ) : Measure (Point d) :=
  Measure.pi fun _ : Fin d => gaussianReal 0 1

noncomputable def dir (z : Point d) : Point d :=
  fun i => z i / Real.sqrt (∑ j, (z j) ^ 2)

lemma dir_meas : Measurable (dir (d := d)) := by unfold dir; fun_prop

instance : IsProbabilityMeasure (γ d) := by unfold γ; infer_instance

instance : IsProbabilityMeasure (sphereLaw d) :=
  Measure.isProbabilityMeasure_map (μ := γ d) dir_meas.aemeasurable

lemma sum_one (hd : 0 < d) :
    ∀ᵐ u ∂sphereLaw d, ∑ j, (u j)^2 = 1 := by
  change ∀ᵐ u ∂(γ d).map dir, ∑ j, (u j)^2 = 1
  rw [ae_map_iff dir_meas.aemeasurable (measurableSet_eq_fun (by fun_prop) measurable_const)]
  let i : Fin d := ⟨0, hd⟩
  have : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal one_ne_zero
  have hi : ∀ᵐ z ∂γ d, z i ≠ 0 := by
    rw [ae_iff]
    simp only [ne_eq, not_not]
    exact
      (Measure.pi_eval_preimage_null (fun _ : Fin d => gaussianReal 0 1)
        (i := i) (measure_singleton (0 : ℝ)))
  filter_upwards [hi] with z hz
  have hp : 0 < ∑ j, (z j)^2 := Finset.sum_pos' (by intros; positivity)
    ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hz⟩
  simp only [dir, div_pow, ← Finset.sum_div, Real.sq_sqrt hp.le, div_self hp.ne']

lemma coord_le (hd : 0 < d) : ∀ᵐ u ∂sphereLaw d, ‖u‖ ≤ 1 := by
  filter_upwards [sum_one hd] with u hu
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have hj : (u i)^2 ≤ ∑ j, (u j)^2 :=
    Finset.single_le_sum (f := fun j => (u j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith

lemma invariant {T : Point d → Point d} (ht : MeasurePreserving T (γ d) (γ d))
    (h : ∀ z, dir (T z) = T (dir z)) : MeasurePreserving T (sphereLaw d) (sphereLaw d) := by
  refine ⟨ht.measurable, ?_⟩
  change ((γ d).map dir).map T = (γ d).map dir
  have he : T ∘ dir = dir ∘ T := funext fun z => (h z).symm
  rw [Measure.map_map ht.measurable dir_meas, he, ← Measure.map_map dir_meas ht.measurable,
    ht.map_eq]

lemma flip (i : Fin d) : MeasurePreserving
    (fun z : Point d => fun j => if j = i then -z j else z j) (sphereLaw d) (sphereLaw d) := by
  apply invariant
  · let f := fun j : Fin d => fun x : ℝ => if j = i then -x else x
    refine measurePreserving_pi (fun _ => gaussianReal 0 1) (fun _ => gaussianReal 0 1) (f := f) ?_
    intro j
    by_cases hj : j = i
    · simp only [f, hj, if_true]
      exact ⟨measurable_id.neg, by rw [gaussianReal_map_neg, neg_zero]⟩
    · simp only [f, hj, if_false]
      exact MeasurePreserving.id _
  · intro z
    have he : ∑ j, (if j = i then -z j else z j)^2 = ∑ j, (z j)^2 := by
      apply Finset.sum_congr rfl
      intro j _
      split <;> simp
    funext j
    simp only [dir, he]
    by_cases e : j = i <;> simp [e, neg_div]

lemma perm (e : Equiv.Perm (Fin d)) :
    MeasurePreserving (fun z : Point d => fun j => z (e j)) (sphereLaw d) (sphereLaw d) := by
  apply invariant
  · have ht := measurePreserving_piCongrLeft (α := fun _ : Fin d => ℝ)
      (fun _ => gaussianReal 0 1) e.symm
    have he : (⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin d => ℝ) e.symm)) =
        (fun z : Point d => fun j => z (e j)) := by
      funext z j
      change Equiv.piCongrLeft (fun _ : Fin d => ℝ) e.symm z j = _
      simpa using Equiv.piCongrLeft_apply_apply (fun _ : Fin d => ℝ) e.symm z (e j)
    rw [he] at ht
    exact ht
  · intro z
    funext j
    simp only [dir, Equiv.sum_comp e (fun i => (z i)^2)]

lemma mean_eq {T : Point d → Point d} (ht : MeasurePreserving T (sphereLaw d) (sphereLaw d))
    {f : Point d → ℝ} (hf : Measurable f) :
    (∫ u, f (T u) ∂sphereLaw d) = ∫ u, f u ∂sphereLaw d := by
  rw [← integral_map ht.measurable.aemeasurable hf.aestronglyMeasurable, ht.map_eq]

lemma sq_int (hd : 0 < d) (i : Fin d) :
    Integrable (fun u => (u i)^2) (sphereLaw d) := by
  refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1 ?_
  filter_upwards [coord_le hd] with u h
  simpa [norm_pow] using pow_le_one₀ (norm_nonneg (u i))
    ((norm_le_pi_norm u i).trans h) (n := 2)

lemma diag (hd : 0 < d) (i : Fin d) :
    (∫ u, (u i)^2 ∂sphereLaw d) = 1 / (d : ℝ) := by
  have eq (j : Fin d) : (∫ u, (u j)^2 ∂sphereLaw d) = ∫ u, (u i)^2 ∂sphereLaw d := by
    simpa using mean_eq (perm (Equiv.swap i j)) (f := fun u => (u i)^2) (by fun_prop)
  have h := integral_congr_ae (μ := sphereLaw d) (f := fun u => ∑ j, (u j)^2)
    (g := fun _ => (1 : ℝ)) (sum_one hd)
  rw [integral_finsetSum _ (fun j _ => sq_int hd j)] at h
  simp only [eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, integral_const, probReal_univ, one_smul] at h
  exact (eq_div_iff (by positivity : (d : ℝ) ≠ 0)).mpr (by rw [mul_comm]; exact h)

lemma cross (i j : Fin d) (hij : i ≠ j) :
    (∫ u, u i * u j ∂sphereLaw d) = 0 := by
  have h := mean_eq (flip i) (f := fun u => u i * u j) (by fun_prop)
  simp only [if_true, Ne.symm hij, if_false, neg_mul, integral_neg] at h
  linarith

lemma quadratic_mean (A : Matrix (Fin d) (Fin d) ℝ) (hd : 0 < d) :
    (∫ u, quadratic A u ∂sphereLaw d) = A.trace / (d : ℝ) := by
  have hi (i j : Fin d) : Integrable (fun u => u i * A i j * u j) (sphereLaw d) := by
    refine Integrable.of_bound (by fun_prop) ‖A i j‖ ?_
    filter_upwards [coord_le hd] with u h
    rw [norm_mul, norm_mul]
    exact (mul_le_of_le_one_right (by positivity) ((norm_le_pi_norm u j).trans h)).trans
      (mul_le_of_le_one_left (norm_nonneg _) ((norm_le_pi_norm u i).trans h))
  have line (i j : Fin d) : (∫ u, u i * A i j * u j ∂sphereLaw d) =
      (∫ u, u i * u j ∂sphereLaw d) * A i j := by
    rw [← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun u => mul_right_comm _ _ _)
  unfold quadratic
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j)),
    Matrix.trace, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j), Finset.sum_eq_single i]
  · rw [line i i]
    change _ = A i i / (d : ℝ)
    simp_rw [← sq, diag hd]
    ring
  · intro j _ hji
    rw [line i j, cross i j (Ne.symm hji), zero_mul]
  · simp

-- Subtracting the linear term gives a separate nonnegative error at each outcome.
noncomputable def err (a b : ℝ) := a * Real.log (a / b) - a + b

lemma err_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |err a b| ≤ (a - b)^2 / b := by
  have l := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos (div_pos ha hb)) ha.le
  have u := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos ha hb)) ha.le
  have leq : a * (1 - (a / b)⁻¹) = a - b := by field_simp
  have ueq : a * (a / b - 1) - a + b = (a - b)^2 / b := by field_simp; ring
  unfold err
  rw [abs_of_nonneg (by linarith)]
  linarith

lemma ray (f : ℝ → ℝ) (hp : ∀ t, 0 < f t) (hf : ContDiff ℝ 2 f) :
    Tendsto (fun t => err (f t) (f 0) / t^2) (𝓝[≠] (0 : ℝ))
      (𝓝 (deriv f 0 ^ 2 / (2 * f 0))) := by
  have h (t : ℝ) := (hf.differentiable (by norm_num) t).hasDerivAt
  have he (t : ℝ) : HasDerivAt (fun s => err (f s) (f 0))
      (deriv f t * (Real.log (f t) - Real.log (f 0))) t := by
    have ht := (((h t).mul (((h t).log (hp t).ne').sub_const (Real.log (f 0)))).sub
      (h t)).add_const (f 0)
    simp only [err, Real.log_div (hp _).ne' (hp 0).ne']
    have hx : f t * (deriv f t / f t) = deriv f t := by field_simp [(hp t).ne']
    simp only [hx, add_sub_cancel_right] at ht
    exact ht
  have hs (t : ℝ) : HasDerivAt (fun s : ℝ => s ^ 2) (2*t) t := by
    have ht := (hasDerivAt_id' t).pow 2
    norm_num at ht
    exact ht
  refine HasDerivAt.lhopital_zero_nhdsNE (Eventually.of_forall he) (Eventually.of_forall hs)
    (by filter_upwards [self_mem_nhdsWithin] with t ht
        exact mul_ne_zero two_ne_zero (show t ≠ 0 from ht)) ?_ ?_ ?_
  · have ht := (he 0).continuousAt.continuousWithinAt (s := ({0} : Set ℝ)ᶜ)
    simpa [ContinuousWithinAt, err, (hp 0).ne'] using ht
  · simpa [ContinuousWithinAt] using
      (hs 0).continuousAt.continuousWithinAt (s := ({0} : Set ℝ)ᶜ)
  · have hg := ((h 0).log (hp 0).ne').tendsto_slope_zero
    simp only [zero_add, smul_eq_mul] at hg
    have hd : Tendsto (deriv f) (𝓝[≠] (0 : ℝ)) (𝓝 (deriv f 0)) :=
      (hf.continuous_deriv (by norm_num)).continuousAt.continuousWithinAt
    convert (hd.mul hg).div_const 2 using 2
    · ring
    · ring

lemma local_bound (f : Point d → ℝ) (θ : Point d) (hf : DifferentiableAt ℝ f θ)
    (hp : ∀ z, 0 < f z) :
    ∃ K : ℝ, ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), ∀ u : Point d, ‖u‖ ≤ 1 →
      ‖err (f (θ + t • u)) (f θ) / t^2‖ ≤ K := by
  obtain ⟨C, hC, h⟩ := hf.isBigO_sub.exists_pos
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp h.bound
  refine ⟨C^2 / f θ, ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ),
    self_mem_nhdsWithin] with t ht ht0
  intro u hu
  have ht' : t ≠ 0 := ht0
  have hs : ‖θ + t • u - θ‖ ≤ ‖t‖ := by
    rw [add_sub_cancel_left, norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) hu
  have he : ‖f (θ + t • u) - f θ‖ ≤ C * ‖t‖ := by
    refine le_trans (hd (y := θ + t • u) ?_) (mul_le_mul_of_nonneg_left hs hC.le)
    rw [dist_eq_norm]
    exact hs.trans_lt (by simpa [Metric.mem_ball, dist_zero_right] using ht)
  have he2 := pow_le_pow_left₀ (norm_nonneg _) he 2
  simp only [Real.norm_eq_abs, mul_pow, sq_abs] at he2
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg t)]
  apply (div_le_div_of_nonneg_right (err_bound (hp _) (hp θ)) (sq_nonneg t)).trans
  rw [div_le_iff₀ (sq_pos_of_ne_zero ht'), div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right he2 (hp θ).le

lemma deriv_line (f : Point d → ℝ) (θ u : Point d) (h : DifferentiableAt ℝ f θ) :
    HasDerivAt (fun t : ℝ => f (θ + t • u)) ((fderiv ℝ f θ) u) 0 := by
  have hg : HasDerivAt (fun t : ℝ => θ + t • u) u 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add θ)
  have hh : HasFDerivAt f (fderiv ℝ f θ) (θ + (0 : ℝ) • u) := by
    simpa using h.hasFDerivAt
  exact hh.comp_hasDerivAt 0 hg

variable {m : ℕ}

lemma fisher_ray (p : Point d → Fin m → ℝ) (θ u : Point d)
    (hp : ∀ z x, 0 < p z x) (hs : ∀ x, ContDiff ℝ 2 (fun z => p z x)) :
    quadratic (fisher p θ) u =
      ∑ x, ((fderiv ℝ (fun z => p z x) θ) u)^2 / p θ x := by
  let D := fun x => fderiv ℝ (fun z => p z x) θ
  have score (x : Fin m) (i : Fin d) : logScore p θ x i =
      D x (Pi.single i 1) / p θ x := by
    have h := deriv_line (fun z => p z x) θ (Pi.single i 1)
      ((hs x).differentiable (by norm_num) θ)
    simpa only [zero_smul, add_zero, logScore, D] using (h.log (hp _ x).ne').deriv
  have decomp : ∑ i, u i • (Pi.single i 1 : Point d) = u := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  have lin (x : Fin m) : D x u = ∑ i, u i * D x (Pi.single i 1) := by
    calc
      _ = D x (∑ i, u i • (Pi.single i 1 : Point d)) := by rw [decomp]
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]
  let H := fun i j x => u i * (p θ x * logScore p θ x i * logScore p θ x j) * u j
  calc
    quadratic (fisher p θ) u = ∑ i, ∑ j, ∑ x, H i j x := by
      simp only [quadratic, fisher, H, Finset.mul_sum, Finset.sum_mul]
    _ = ∑ x, ∑ i, ∑ j, H i j x := by
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m)))]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      change _ = (D x u)^2 / p θ x
      rw [lin x, sq, Finset.sum_mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [H, score]
      field_simp [(hp θ x).ne']

lemma pointwise (p : Point d → Fin m → ℝ) (θ u : Point d)
    (hp : ∀ z x, 0 < p z x) (hs : ∀ x, ContDiff ℝ 2 (fun z => p z x)) :
    Tendsto (fun t : ℝ => ∑ x, err (p (θ + t • u) x) (p θ x) / t^2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (quadratic (fisher p θ) u / 2)) := by
  rw [fisher_ray p θ u hp hs, Finset.sum_div]
  refine tendsto_finsetSum _ fun x _ => ?_
  have hu : ContDiff ℝ 2 (fun t : ℝ => p (θ + t • u) x) :=
    (hs x).comp (show ContDiff ℝ 2 (fun t : ℝ => θ + t • u) by fun_prop)
  have ht := ray (fun t : ℝ => p (θ + t • u) x) (fun t => hp _ x) hu
  have hl := deriv_line (fun z => p z x) θ u ((hs x).differentiable (by norm_num) θ)
  simp only [zero_smul, add_zero, hl.deriv] at ht
  convert ht using 2
  ring

lemma kl_mean (p : Point d → Fin m → ℝ) (θ : Point d) (hd : 0 < d)
    (hp : ∀ z x, 0 < p z x) (hn : ∀ z, ∑ x, p z x = 1)
    (hs : ∀ x, ContDiff ℝ 2 (fun z => p z x)) :
    Tendsto (fun t : ℝ =>
      (∫ u, divergence p (θ + t • u) θ ∂sphereLaw d) / t ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 ((fisher p θ).trace / (2 * (d : ℝ)))) := by
  let F := fun (t : ℝ) (u : Point d) => ∑ x, err (p (θ + t • u) x) (p θ x) / t^2
  have he (t : ℝ) (u : Point d) : F t u = divergence p (θ + t • u) θ / t^2 := by
    simp only [F, err, divergence, ← Finset.sum_div, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, hn, sub_add_cancel]
  have hm (t : ℝ) : AEStronglyMeasurable (F t) (sphereLaw d) := by
    have hc (x : Fin m) : Measurable (fun u : Point d => p (θ + t • u) x) :=
      (hs x).continuous.measurable.comp (show Measurable (fun u : Point d => θ + t • u) by fun_prop)
    apply Measurable.aestronglyMeasurable
    unfold F err
    exact Finset.measurable_fun_sum _ fun i _ =>
      (((hc i).mul ((hc i).div_const _).log).sub (hc i) |>.add_const _).div_const _
  choose K hK using fun x => local_bound (fun z => p z x) θ
    ((hs x).differentiable (by norm_num) θ) (fun z => hp z x)
  have hb : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), ∀ᵐ u ∂sphereLaw d, ‖F t u‖ ≤ ∑ x, K x := by
    filter_upwards [eventually_all.mpr hK] with t ht
    filter_upwards [coord_le hd] with u hu
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ht x u hu)
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := sphereLaw d) (F := F) (f := fun u => quadratic (fisher p θ) u / 2)
    (fun _ => ∑ x, K x) (Eventually.of_forall hm) hb (integrable_const _)
    (Eventually.of_forall fun u => pointwise p θ u hp hs)
  simp_rw [he, integral_div, quadratic_mean (fisher p θ) hd] at h
  convert h using 2
  ring

end FisherAverage

theorem OMA.solution : type_of% @OMA.S_mo_344015.main := by
  refine ⟨fun _ A hd => FisherAverage.quadratic_mean A hd, ?_⟩
  intro d m p θ hd hp hn hs
  refine ⟨?_, FisherAverage.kl_mean p θ hd hp hn hs⟩
  simp only [Matrix.trace, Matrix.diag_apply, fisher, Finset.mul_sum, sq, mul_assoc]
  exact Finset.sum_comm
