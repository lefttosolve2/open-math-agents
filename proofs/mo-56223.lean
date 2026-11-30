import OMAStatements.S_mo_56223

-- Problem: mo-56223 (statement written in this run, statements/mo-56223.lean)
-- Credit: @julianibarz

open MeasureTheory Set SchwartzMap LineDeriv
open scoped ContDiff

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {f : E → ℝ}

private lemma integrable_pairing (hf : Integrable f μ) (v : E) (φ : 𝓢(E, ℝ)) :
    Integrable (fun x => f x * φ (x + v)) μ := by
  have hφ : Continuous (fun x : E => φ (x + v)) :=
    φ.continuous.comp (continuous_id.add continuous_const)
  simpa only [mul_comm] using
    (hf.bdd_mul hφ.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => SchwartzMap.norm_le_seminorm ℝ φ (x + v)))

-- Translation preserves the uniform bound by the zeroth Schwartz seminorm.
private noncomputable def translatedPairing (hf : Integrable f μ) (v : E) :
    𝓢(E, ℝ) →L[ℝ] ℝ := by
  let L : 𝓢(E, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun φ => ∫ x, f x * φ (x + v) ∂μ
      map_add' := fun φ ψ => by
        simpa only [add_apply, mul_add] using
          (integral_add (integrable_pairing hf v φ) (integrable_pairing hf v ψ))
      map_smul' := fun c φ => by
        simp only [RingHom.id_apply, smul_apply, smul_eq_mul]
        simp_rw [mul_left_comm (f _), integral_const_mul] }
  refine ⟨L, ?_⟩
  apply WithSeminorms.continuous_of_isBounded
    (schwartz_withSeminorms ℝ E ℝ) (norm_withSeminorms ℝ ℝ) L
  intro _
  have hnonneg : 0 ≤ ∫ x, ‖f x‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
  refine ⟨{(0, 0)}, ⟨_, hnonneg⟩, ?_⟩
  intro φ
  simp only [Finset.sup_singleton]
  change ‖∫ x, f x * φ (x + v) ∂μ‖ ≤
    (∫ x, ‖f x‖ ∂μ) * SchwartzMap.seminorm ℝ 0 0 φ
  calc
    _ ≤ ∫ x, ‖f x * φ (x + v)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, ‖f x‖ * SchwartzMap.seminorm ℝ 0 0 φ ∂μ :=
      integral_mono (integrable_pairing hf v φ).norm (hf.norm.mul_const _) fun x => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ φ _) (norm_nonneg _)
    _ = _ := integral_mul_const _ _

-- The derivative is dominated uniformly in the translation parameter.
private lemma hasDerivAt_pairing (hf : Integrable f μ) (h : E) (φ : 𝓢(E, ℝ)) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ x, f x * φ (x + s • h) ∂μ)
      (∫ x, f x * (∂_{h} φ) (x + t • h) ∂μ) t := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Set.univ)
    (F := fun s x => f x * φ (x + s • h))
    (F' := fun s x => f x * (∂_{h} φ) (x + s • h))
    (bound := fun x => ‖f x‖ * SchwartzMap.seminorm ℝ 0 0 (∂_{h} φ))
    Filter.univ_mem
    (Filter.Eventually.of_forall fun s => (integrable_pairing hf (s • h) φ).aestronglyMeasurable)
    (integrable_pairing hf (t • h) φ)
    (integrable_pairing hf (t • h) (∂_{h} φ)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x s _ => ?_)
    (hf.norm.mul_const _)
    (Filter.Eventually.of_forall fun x s _ => ?_)).2
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ _ _) (norm_nonneg _)
  · have hline : HasDerivAt (fun r : ℝ => x + r • h) h s := by
      simpa only [id_eq, one_smul] using (((hasDerivAt_id s).smul_const h).const_add x)
    have hφ := φ.hasFDerivAt (x + s • h)
    rw [SchwartzMap.lineDerivOp_apply, (hφ.hasLineDerivAt h).lineDeriv]
    exact (hφ.comp_hasDerivAt s hline).const_mul (f x)

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma smooth_and_iterates (T : ℝ → 𝓢(E, ℝ) →L[ℝ] ℝ) (h : E)
    (hderiv : ∀ (φ : 𝓢(E, ℝ)) (t : ℝ),
      HasDerivAt (fun s ↦ T s φ) (T t (∂_{h} φ)) t) :
    (∀ (φ : 𝓢(E, ℝ)), ContDiff ℝ ∞ (fun t ↦ T t φ)) ∧
    (∀ (φ : 𝓢(E, ℝ)) (k : ℕ) (t : ℝ), iteratedDeriv k (fun s ↦ T s φ) t =
      T t ((fun ψ : 𝓢(E, ℝ) ↦ ∂_{h} ψ)^[k] φ)) := by
  have hderiv_eq (φ : 𝓢(E, ℝ)) :
      deriv (fun s ↦ T s φ) = fun t ↦ T t (∂_{h} φ) :=
    funext fun t => (hderiv φ t).deriv
  constructor
  · intro φ
    apply contDiff_infty.mpr
    intro n
    induction n generalizing φ with
    | zero =>
      exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun t =>
        (hderiv φ t).continuousAt)
    | succ n ih =>
      rw [Nat.cast_succ, contDiff_succ_iff_deriv, hderiv_eq]
      exact ⟨fun t => (hderiv φ t).differentiableAt,
        fun hn => (WithTop.natCast_ne_top n hn).elim, ih _⟩
  · intro φ k
    induction k generalizing φ with
    | zero => simp
    | succ k ih =>
      intro t
      rw [iteratedDeriv_succ', hderiv_eq, Function.iterate_succ_apply]
      exact ih _ _

private lemma taylor_with_global_derivatives {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (n : ℕ) {a b : ℝ} (hab : a ≠ b) :
    g b - ∑ k ∈ Finset.range (n + 1), ((k.factorial : ℝ)⁻¹ * (b - a)^k) •
      iteratedDeriv k g a =
      ∫ t in a..b, ((b - t)^n / n.factorial) • iteratedDeriv (n+1) g t := by
  have hs (k : ℕ) (t : ℝ) (ht : t ∈ uIcc a b) :
      iteratedDerivWithin k g (uIcc a b) t = iteratedDeriv k g t :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hab)
      ((contDiff_infty.mp hg k).contDiffAt) ht
  have hsum : taylorWithinEval g n (uIcc a b) a b =
      ∑ k ∈ Finset.range (n + 1), ((k.factorial : ℝ)⁻¹ * (b - a)^k) •
        iteratedDeriv k g a := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [hs k a left_mem_uIcc]
  rw [← hsum, taylor_integral_remainder ((contDiff_infty.mp hg (n + 1)).contDiffOn)]
  exact intervalIntegral.integral_congr (fun t ht => by rw [hs (n + 1) t ht])

end

theorem OMA.solution : type_of% @OMA.S_mo_56223.main := by
  intro E _ _ _ _ μ f hf h
  let T : ℝ → (𝓢(E, ℝ) →L[ℝ] ℝ) := fun t ↦ translatedPairing hf (t • h)
  have hderiv (φ : 𝓢(E, ℝ)) (t : ℝ) :
      HasDerivAt (fun s ↦ T s φ) (T t (∂_{h} φ)) t :=
    hasDerivAt_pairing hf h φ t
  obtain ⟨hSmooth, hIterate⟩ := smooth_and_iterates T h hderiv
  refine ⟨T, fun _ _ ↦ rfl, hSmooth, hIterate, ?_⟩
  intro φ n a b hab
  simpa only [hIterate] using taylor_with_global_derivatives (hSmooth φ) n hab
