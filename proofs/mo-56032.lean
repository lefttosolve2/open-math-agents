import OMAStatements.S_mo_56032

/-!
# Distance from a character sum to the closed span of complementary frequencies

We characterize the closed span of complementary Fourier characters in `L¹(AddCircle T)`
as the intersection of the kernels of the corresponding Fourier coefficient functionals,
prove the `L¹` uniqueness property for functions with Fourier coefficients `1` on `F`,
and compute the distance and attainability for `sumChars F` relative to `outside F`.
-/

namespace OMA.Proof_mo_56032

open AddCircle MeasureTheory Set Complex
open OMA.S_mo_56032

section Helpers

variable {T : ℝ} [hT : Fact (0 < T)]

omit hT in
theorem norm_fourier_apply (n : ℤ) (x : AddCircle T) : ‖@fourier T n x‖ = 1 := by
  rw [fourier_apply, Circle.norm_coe]

theorem integral_fourier_eq_ite (n : ℤ) :
    ∫ t : AddCircle T, @fourier T n t ∂haarAddCircle = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst hn
    simp
  · simp only [hn, ↓reduceIte]
    exact integral_eq_zero_of_add_right_eq_neg (μ := haarAddCircle)
      (g := ↑(T / 2 / n)) (fun x => fourier_add_half_inv_index hn hT.out x)

theorem fourierCoeff_fourier (m n : ℤ) :
    fourierCoeff (@fourier T m) n = if m = n then 1 else 0 := by
  have hfn : (fun t : AddCircle T => @fourier T (-n) t • @fourier T m t) =
      fun t => @fourier T (m - n) t := by
    ext t
    rw [smul_eq_mul, ← fourier_add, add_comm, ← sub_eq_add_neg]
  rw [fourierCoeff, hfn, integral_fourier_eq_ite (m - n)]
  simp [sub_eq_zero]

theorem fourierCoeff_fourierLp (m n : ℤ) :
    fourierCoeff ((@fourierLp T hT 1 _ m : AddCircle T → ℂ)) n = if m = n then 1 else 0 := by
  rw [fourierCoeff_congr_ae (coeFn_fourierLp 1 m), fourierCoeff_fourier]

theorem norm_fourierLp_one (n : ℤ) :
    ‖(@fourierLp T hT 1 _ n : CircleL1 T)‖ = 1 := by
  rw [L1.norm_eq_integral_norm]
  have hcongr : (fun x : AddCircle T => ‖(@fourierLp T hT 1 _ n : AddCircle T → ℂ) x‖) =ᵐ[haarAddCircle]
      fun _ => (1 : ℝ) := by
    filter_upwards [coeFn_fourierLp 1 n] with x hx
    rw [hx, norm_fourier_apply]
  rw [integral_congr_ae hcongr, integral_const]
  simp [measureReal_def]

theorem norm_fourierCoeff_le (g : CircleL1 T) (k : ℤ) :
    ‖fourierCoeff (g : AddCircle T → ℂ) k‖ ≤ ‖g‖ := by
  rw [fourierCoeff, L1.norm_eq_integral_norm]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [norm_smul, norm_fourier_apply, one_mul]

/-- The `k`-th Fourier coefficient as a continuous linear functional on `CircleL1 T`. -/
noncomputable def fourierCoeffCLM (k : ℤ) : CircleL1 T →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun g => fourierCoeff (g : AddCircle T → ℂ) k
      map_add' := fun g h => by
        have hg : Integrable (g : AddCircle T → ℂ) haarAddCircle := L1.integrable_coeFn g
        have hh : Integrable (h : AddCircle T → ℂ) haarAddCircle := L1.integrable_coeFn h
        have hcongr := fourierCoeff_congr_ae (Lp.coeFn_add g h)
        simpa [fourierCoeff.add hg hh] using congrFun hcongr k
      map_smul' := fun c g => by
        have hcongr := fourierCoeff_congr_ae (Lp.coeFn_smul c g)
        simpa [fourierCoeff.const_smul] using congrFun hcongr k }
    1
    (fun g => by simpa using norm_fourierCoeff_le g k)

@[simp]
theorem fourierCoeffCLM_apply (k : ℤ) (g : CircleL1 T) :
    fourierCoeffCLM k g = fourierCoeff (g : AddCircle T → ℂ) k := rfl

theorem fourierCoeff_sumChars (F : Finset ℤ) (k : ℤ) :
    fourierCoeff ((sumChars (T := T) F : CircleL1 T) : AddCircle T → ℂ) k =
      if k ∈ F then 1 else 0 := by
  change fourierCoeffCLM k (∑ m ∈ F, fourierLp 1 m) = _
  rw [map_sum]
  simp only [fourierCoeffCLM_apply, fourierCoeff_fourierLp]
  classical
  rw [Finset.sum_ite_eq']

/-- Exact characterization of `outside F` as the intersection of kernels of `fourierCoeffCLM k` for `k ∈ F`. -/
theorem mem_outside_iff (F : Finset ℤ) (v : CircleL1 T) :
    v ∈ outside (T := T) F ↔ ∀ k ∈ F, fourierCoeff (v : AddCircle T → ℂ) k = 0 := by
  constructor
  · intro hv k hkF
    change v ∈ LinearMap.ker (fourierCoeffCLM (T := T) k).toLinearMap
    have hclosed : IsClosed (LinearMap.ker (fourierCoeffCLM (T := T) k).toLinearMap : Set (CircleL1 T)) :=
      isClosed_eq (fourierCoeffCLM (T := T) k).continuous continuous_const
    have hle : outside (T := T) F ≤ LinearMap.ker (fourierCoeffCLM (T := T) k).toLinearMap := by
      unfold outside
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hclosed
      rintro _ ⟨m, hm, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
        fourierCoeffCLM_apply, fourierCoeff_fourierLp]
      have hmk : m ≠ k := fun h => hm (h ▸ hkF)
      simp [hmk]
    exact hle hv
  · intro hv
    have hdense : v ∈ (Submodule.span ℂ (Set.range (@fourierLp T hT 1 _))).topologicalClosure := by
      have htop := @span_fourierLp_closure_eq_top T hT 1 _ (by norm_num)
      rw [htop]
      trivial
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hdense
    have hseq : ∃ p : ℕ → CircleL1 T,
        (∀ n, p n ∈ Submodule.span ℂ (Set.range (@fourierLp T hT 1 _))) ∧
        Filter.Tendsto p Filter.atTop (nhds v) := by
      choose p hp using fun n : ℕ => hdense (1 / (n + 1 : ℝ)) (by positivity)
      refine ⟨p, fun n => (hp n).1, ?_⟩
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn => ?_⟩
      have h1 : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) := by
        gcongr
      exact lt_of_lt_of_le (by simpa [dist_comm] using (hp n).2) (le_trans h1 hN.le)
    rcases hseq with ⟨p, hp_span, hp_tend⟩
    let q : ℕ → CircleL1 T := fun n => ∑ k ∈ F, fourierCoeffCLM k (p n) • fourierLp 1 k
    let r : ℕ → CircleL1 T := fun n => p n - q n
    have hr_mem : ∀ n, r n ∈ outside (T := T) F := by
      intro n
      have hp_fin : ∃ s : Finset ℤ, ∃ c : ℤ → ℂ, p n = ∑ m ∈ s, c m • fourierLp 1 m := by
        have hmem := hp_span n
        rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
        rcases hmem with ⟨c, hc⟩
        exact ⟨c.support, c, by simpa [Finsupp.sum] using hc.symm⟩
      rcases hp_fin with ⟨s, c, hpn⟩
      have hcoeff : ∀ k : ℤ, fourierCoeffCLM k (p n) = if k ∈ s then c k else 0 := by
        intro k
        rw [hpn, map_sum]
        simp only [map_smul, fourierCoeffCLM_apply, fourierCoeff_fourierLp, smul_eq_mul, mul_ite,
          mul_one, mul_zero]
        classical
        rw [Finset.sum_ite_eq']
      classical
      have hr_eq : r n = ∑ m ∈ s \ F, c m • (fourierLp 1 m : CircleL1 T) := by
        have hq_eq : ∑ k ∈ F, fourierCoeffCLM (T := T) k (p n) • (fourierLp 1 k : CircleL1 T) =
            ∑ k ∈ s ∩ F, c k • (fourierLp 1 k : CircleL1 T) := by
          have : ∑ k ∈ F, fourierCoeffCLM (T := T) k (p n) • (fourierLp 1 k : CircleL1 T) =
              ∑ k ∈ F, (if k ∈ s then c k • (fourierLp 1 k : CircleL1 T) else 0) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hcoeff k]
            split_ifs <;> simp
          rw [this, Finset.sum_ite_mem, Finset.inter_comm]
        change p n - ∑ k ∈ F, fourierCoeffCLM (T := T) k (p n) • (fourierLp 1 k : CircleL1 T) = _
        rw [hq_eq, hpn]
        rw [← Finset.sum_sdiff (Finset.inter_subset_left (s₁ := s) (s₂ := F))]
        have hsdiff : s \ (s ∩ F) = s \ F := by
          ext x; simp
        rw [hsdiff, add_sub_cancel_right]
      unfold outside
      refine (Submodule.le_topologicalClosure _) ?_
      rw [hr_eq]
      refine Submodule.sum_mem _ fun m hm => ?_
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      refine ⟨m, ?_, rfl⟩
      simp only [Finset.mem_sdiff, Set.mem_compl_iff, Finset.mem_coe] at hm ⊢
      exact hm.2
    have hq_tend : Filter.Tendsto q Filter.atTop (nhds 0) := by
      have hterm : ∀ k ∈ F, Filter.Tendsto (fun n => fourierCoeffCLM k (p n) • fourierLp 1 k)
          Filter.atTop (nhds (0 : CircleL1 T)) := by
        intro k hk
        have h0 : Filter.Tendsto (fun n => fourierCoeffCLM k (p n))
            Filter.atTop (nhds (fourierCoeffCLM k v)) :=
          (fourierCoeffCLM k).continuous.continuousAt.tendsto.comp hp_tend
        rw [fourierCoeffCLM_apply, hv k hk] at h0
        simpa using h0.smul_const (fourierLp 1 k)
      simpa [q] using tendsto_finsetSum F hterm
    have hr_tend : Filter.Tendsto r Filter.atTop (nhds v) := by
      simpa [r] using hp_tend.sub hq_tend
    have hclosed : IsClosed (outside (T := T) F : Set (CircleL1 T)) :=
      Submodule.isClosed_topologicalClosure _
    exact hclosed.mem_of_tendsto hr_tend (Filter.Eventually.of_forall hr_mem)

/-!
## Clause 1: Extremal L¹ functions with Fourier coefficients 1 on F
-/

theorem nullSingletonClass_haarAddCircle : NullSingletonClass (@haarAddCircle T hT) := by
  refine ⟨fun x => ?_⟩
  have hvol : (volume : Measure (AddCircle T)) {x} = 0 := by
    have hmp := AddCircle.measurePreserving_equivIoc T (a := 0)
    have hpre : (AddCircle.equivIoc T 0) ⁻¹' {AddCircle.equivIoc T 0 x} = {x} := by
      ext y; simp
    have hmeas : (volume : Measure (AddCircle T))
        ((AddCircle.equivIoc T 0) ⁻¹' {AddCircle.equivIoc T 0 x}) =
        (Measure.comap Subtype.val volume) {AddCircle.equivIoc T 0 x} :=
      hmp.measure_preimage (MeasurableSet.singleton _).nullMeasurableSet
    rw [hpre] at hmeas
    rw [hmeas, Measure.comap_apply _ Subtype.val_injective (fun _ => measurableSet_Ioc.subtype_image)
      _ (MeasurableSet.singleton _)]
    simp
  have hsmul := congrArg (fun μ : Measure (AddCircle T) => μ {x})
    (@AddCircle.volume_eq_smul_haarAddCircle T hT)
  simp only [hvol, Measure.smul_apply, smul_eq_mul] at hsmul
  have hTne : ENNReal.ofReal T ≠ 0 := by simp [hT.out]
  exact (mul_eq_zero.mp hsmul.symm).resolve_left hTne

theorem measure_fourier_eq_one_eq_zero {m : ℤ} (hm : m ≠ 0) :
    haarAddCircle {x : AddCircle T | @fourier T m x = 1} = 0 := by
  have : NullSingletonClass (@haarAddCircle T hT) := nullSingletonClass_haarAddCircle
  have hsub : {x : AddCircle T | @fourier T m x = 1} ⊆
      Set.range (fun j : ℤ => ((j * T / m : ℝ) : AddCircle T)) := by
    intro x hx
    induction x using QuotientAddGroup.induction_on with
    | H t =>
      simp only [Set.mem_ofPred_eq, fourier_coe_apply] at hx
      rw [Complex.exp_eq_one_iff] at hx
      rcases hx with ⟨j, hj⟩
      have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
        simp [Real.pi_ne_zero]
      have hdiv : (m : ℂ) * (t : ℂ) / (T : ℂ) = (j : ℂ) := by
        apply mul_left_cancel₀ h2piI
        calc (2 : ℂ) * Real.pi * Complex.I * ((m : ℂ) * t / T)
            = 2 * Real.pi * Complex.I * m * t / T := by ring
          _ = j * (2 * Real.pi * Complex.I) := hj
          _ = 2 * Real.pi * Complex.I * j := by ring
      have hre := congrArg Complex.re hdiv
      have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
      have hTre : (T : ℝ) ≠ 0 := hT.out.ne'
      have ht : t = j * T / m := by
        have h1 : (m : ℝ) * t / T = (j : ℝ) := by
          simpa [Complex.mul_re, Complex.div_ofReal_re] using hre
        field_simp [hmR, hTre] at h1 ⊢
        linarith
      refine ⟨j, ?_⟩
      rw [ht]
  exact measure_mono_null hsub ((Set.countable_range _).measure_zero haarAddCircle)

theorem complex_eq_ofReal_norm_of_re_eq_norm {z : ℂ} (h : z.re = ‖z‖) : z = (‖z‖ : ℂ) := by
  have him : z.im = 0 := by
    have hsq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
      simpa [Complex.normSq_apply, sq] using (Complex.sq_norm z).symm
    rw [h] at hsq
    nlinarith
  apply Complex.ext
  · simp [h]
  · simp [him]

theorem ae_eq_norm_mul_fourier {f : AddCircle T → ℂ} (hf : Integrable f haarAddCircle)
    (hnorm : ∫ x, ‖f x‖ ∂haarAddCircle = 1) {k : ℤ} (hk : fourierCoeff f k = 1) :
    ∀ᵐ x ∂haarAddCircle, f x = (‖f x‖ : ℂ) * @fourier T k x := by
  let g : AddCircle T → ℂ := fun x => @fourier T (-k) x * f x
  have hg_int : Integrable g haarAddCircle := by
    simpa [g, smul_eq_mul] using hf.fourier_smul (-k)
  have hg_norm : ∀ x, ‖g x‖ = ‖f x‖ := by
    intro x
    simp [g, Circle.norm_coe]
  have hre_int : ∫ x, (g x).re ∂haarAddCircle = 1 := by
    have h1 : (∫ x, g x ∂haarAddCircle).re = 1 := by
      have : ∫ x, g x ∂haarAddCircle = fourierCoeff f k := by
        simp [fourierCoeff, g, smul_eq_mul]
      rw [this, hk, Complex.one_re]
    rw [← h1]
    simpa using integral_re hg_int
  have h1 : Integrable (fun x => ‖g x‖) haarAddCircle := by
    simpa [hg_norm] using hf.norm
  have h2 : Integrable (fun x => (g x).re) haarAddCircle := Complex.reCLM.integrable_comp hg_int
  have hdiff_zero : ∫ x, (‖g x‖ - (g x).re) ∂haarAddCircle = 0 := by
    rw [integral_sub h1 h2, hre_int]
    simp_rw [hg_norm]
    rw [hnorm, sub_self]
  have hdiff_nonneg : ∀ᵐ x ∂haarAddCircle, 0 ≤ ‖g x‖ - (g x).re :=
    ae_of_all _ fun x => sub_nonneg.mpr (Complex.re_le_norm (g x))
  have hdiff_int : Integrable (fun x => ‖g x‖ - (g x).re) haarAddCircle := h1.sub h2
  have hdiff_ae : ∀ᵐ x ∂haarAddCircle, ‖g x‖ - (g x).re = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hdiff_nonneg hdiff_int).mp hdiff_zero
  filter_upwards [hdiff_ae] with x hx
  have hre : (g x).re = ‖g x‖ := by linarith
  have hgx : g x = (‖f x‖ : ℂ) := by
    simpa [hg_norm x] using complex_eq_ofReal_norm_of_re_eq_norm hre
  calc f x = @fourier T k x * (@fourier T (-k) x * f x) := by
        rw [← mul_assoc, ← fourier_add, add_neg_cancel, fourier_zero, one_mul]
    _ = @fourier T k x * g x := rfl
    _ = (‖f x‖ : ℂ) * @fourier T k x := by rw [hgx, mul_comm]

theorem clause1 (F : Set ℤ) :
    (∃ f : AddCircle T → ℂ, Integrable f haarAddCircle ∧
      (∫ x, ‖f x‖ ∂haarAddCircle) = 1 ∧ ∀ k ∈ F, fourierCoeff f k = 1) ↔ F.Subsingleton := by
  constructor
  · rintro ⟨f, hf, hnorm, hF⟩ k₁ hk₁ k₂ hk₂
    by_contra hne
    have h1 := ae_eq_norm_mul_fourier hf hnorm (hF k₁ hk₁)
    have h2 := ae_eq_norm_mul_fourier hf hnorm (hF k₂ hk₂)
    have h3 : ∀ᵐ x ∂haarAddCircle, @fourier T (k₁ - k₂) x ≠ 1 := by
      rw [ae_iff]
      simpa using measure_fourier_eq_one_eq_zero (T := T) (sub_ne_zero.mpr hne)
    have hzero : ∀ᵐ x ∂haarAddCircle, ‖f x‖ = 0 := by
      filter_upwards [h1, h2, h3] with x hx1 hx2 hne1
      have heq : (‖f x‖ : ℂ) * (@fourier T k₁ x - @fourier T k₂ x) = 0 := by
        calc (‖f x‖ : ℂ) * (@fourier T k₁ x - @fourier T k₂ x)
            = (‖f x‖ : ℂ) * @fourier T k₁ x - (‖f x‖ : ℂ) * @fourier T k₂ x := by ring
          _ = f x - f x := by rw [← hx1, ← hx2]
          _ = 0 := sub_self _
      have hdiff : @fourier T k₁ x - @fourier T k₂ x ≠ 0 := by
        intro hd
        have hfac : @fourier T k₁ x = @fourier T (k₁ - k₂) x * @fourier T k₂ x := by
          rw [← fourier_add, sub_add_cancel]
        have heq12 : @fourier T k₁ x = @fourier T k₂ x := sub_eq_zero.mp hd
        have hmul1 : @fourier T (k₁ - k₂) x * @fourier T k₂ x = 1 * @fourier T k₂ x := by
          rw [← hfac, heq12, one_mul]
        have hne0 : @fourier T k₂ x ≠ 0 := by
          intro h0
          have := norm_fourier_apply (T := T) k₂ x
          rw [h0, norm_zero] at this
          norm_num at this
        exact hne1 (mul_right_cancel₀ hne0 hmul1)
      have hnormC : (‖f x‖ : ℂ) = 0 := (mul_eq_zero.mp heq).resolve_right hdiff
      exact Complex.ofReal_eq_zero.mp hnormC
    have hint0 : ∫ x, ‖f x‖ ∂haarAddCircle = 0 := by
      rw [integral_congr_ae hzero]
      simp
    linarith
  · intro hsub
    by_cases hne : F.Nonempty
    · rcases hne with ⟨k₀, hk₀⟩
      refine ⟨@fourier T k₀, ?_, ?_, ?_⟩
      · exact (map_continuous (@fourier T k₀)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      · simp [Circle.norm_coe]
      · intro k hk
        rw [hsub hk hk₀, fourierCoeff_fourier]
        simp
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      subst hne
      refine ⟨fun _ => 1, integrable_const 1, by simp, fun k hk => by simp at hk⟩

/-!
## Clauses 2, 3, and 4: Distance and attainability
-/

theorem clause2 : Metric.infDist (sumChars (T := T) ∅) (outside (T := T) ∅) = 0 := by
  have hsum : sumChars (T := T) ∅ = 0 := by simp [sumChars]
  rw [hsum]
  exact Metric.infDist_zero_of_mem (Submodule.zero_mem _)

omit hT in
theorem norm_exp_I_mul_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 ≤ θ ^ 2 := by
    let z : ℂ := Complex.exp ((θ : ℂ) * Complex.I) - 1
    have hexp : z = ((Real.cos θ - 1 : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I := by
      dsimp [z]
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      push_cast
      ring
    have hnormSq : ‖z‖ ^ 2 = (Real.cos θ - 1) ^ 2 + (Real.sin θ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, hexp]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, sub_zero, add_zero, zero_add, sq]
    have htrig : (Real.cos θ - 1) ^ 2 + (Real.sin θ) ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := by
      have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
        have h1 : Real.cos (2 * (θ / 2)) = 2 * Real.cos (θ / 2) ^ 2 - 1 :=
          Real.cos_two_mul (θ / 2)
        have h2 : Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2 = 1 :=
          Real.sin_sq_add_cos_sq (θ / 2)
        have h3 : 2 * (θ / 2) = θ := by ring
        rw [h3] at h1
        linarith
      have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
      nlinarith
    have hsin : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      have habs : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
      have hsq' : |Real.sin (θ / 2)| ^ 2 ≤ |θ / 2| ^ 2 :=
        sq_le_sq' (by linarith [abs_nonneg (Real.sin (θ / 2)), abs_nonneg (θ / 2)]) habs
      simpa [sq_abs] using hsq'
    rw [hnormSq, htrig]
    linarith
  nlinarith [norm_nonneg (Complex.exp ((θ : ℂ) * Complex.I) - 1), abs_nonneg θ, sq_abs θ]

theorem clause3 (F : Finset ℤ) (hF : F.Nonempty) :
    Metric.infDist (sumChars (T := T) F) (outside (T := T) F) = 1 := by
  have hTp : 0 < T := hT.out
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    let M : ℝ := (∑ k ∈ F, 2 * Real.pi * |(k : ℝ)| / T) + 1
    have hMpos : 0 < M := by
      have hsum_nn : 0 ≤ ∑ k ∈ F, 2 * Real.pi * |(k : ℝ)| / T :=
        Finset.sum_nonneg fun k _ => by positivity
      linarith
    let δ : ℝ := min (T / 2) (ε / M)
    have hδpos : 0 < δ := lt_min (by linarith) (div_pos hε hMpos)
    have hδ_lt_T : δ < T := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hδ_le_T : δ ≤ T := hδ_lt_T.le
    have hδ_le_eps : δ ≤ ε / M := min_le_right _ _
    let hδ : ℝ → ℂ := Set.indicator (Set.Ioc 0 δ) (fun _ => ((T / δ : ℝ) : ℂ))
    have h_int_Ioc : IntegrableOn hδ (Set.Ioc 0 (0 + T)) volume := by
      have hc : IntegrableOn (fun _ : ℝ => ((T / δ : ℝ) : ℂ)) (Set.Ioc 0 (0 + T)) volume :=
        integrableOn_const (hs := measure_Ioc_lt_top.ne)
      exact hc.indicator measurableSet_Ioc
    have h_mem0 : MemLp hδ 1 (volume.restrict (Set.Ioc 0 (0 + T))) :=
      memLp_one_iff_integrable.mpr h_int_Ioc
    have h_mem : MemLp (AddCircle.liftIoc T 0 hδ) 1 (@haarAddCircle T hT) :=
      h_mem0.memLp_liftIoc.haarAddCircle
    let φ : CircleL1 T := h_mem.toLp (AddCircle.liftIoc T 0 hδ)
    have hφ_norm : ‖φ‖ = 1 := by
      rw [L1.norm_eq_integral_norm]
      have hcongr : (fun x => ‖(φ : AddCircle T → ℂ) x‖) =ᵐ[haarAddCircle]
          fun x => ‖AddCircle.liftIoc T 0 hδ x‖ := by
        filter_upwards [h_mem.coeFn_toLp] with x hx
        rw [hx]
      rw [integral_congr_ae hcongr, AddCircle.integral_haarAddCircle, smul_eq_mul]
      have hcomp : (fun x => ‖AddCircle.liftIoc T 0 hδ x‖) =
          AddCircle.liftIoc T 0 (fun t => ‖hδ t‖) := by
        ext x
        rfl
      rw [hcomp, AddCircle.integral_liftIoc_eq_intervalIntegral, zero_add]
      rw [intervalIntegral.integral_of_le hTp.le]
      have hsub : Set.Ioc 0 δ ⊆ Set.Ioc 0 T := Set.Ioc_subset_Ioc_right hδ_le_T
      have hind : (fun t => ‖hδ t‖) = Set.indicator (Set.Ioc 0 δ) (fun _ => T / δ) := by
        ext t
        by_cases ht : t ∈ Set.Ioc 0 δ <;> simp [hδ, ht, abs_of_pos hTp, abs_of_pos hδpos]
      rw [hind, setIntegral_indicator measurableSet_Ioc, Set.inter_eq_self_of_subset_right hsub,
        setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hδpos.le, sub_zero]
      field_simp [hTp.ne', hδpos.ne']
    have hφ_coeff : ∀ k : ℤ,
        ‖fourierCoeffCLM (T := T) k φ - 1‖ ≤ 2 * Real.pi * |(k : ℝ)| * δ / T := by
      intro k
      have hcoeff_eq : fourierCoeffCLM (T := T) k φ =
          (1 / T : ℝ) • ∫ t in (0 : ℝ)..T,
            fourier (-k) (t : AddCircle T) • hδ t := by
        rw [fourierCoeffCLM_apply, fourierCoeff_congr_ae h_mem.coeFn_toLp,
          fourierCoeff_liftIoc_eq, fourierCoeffOn_eq_integral, zero_add, sub_zero]
      have h_int_eq : ∫ t in (0 : ℝ)..T, fourier (-k) (t : AddCircle T) • hδ t =
          ((T / δ : ℝ) : ℂ) * ∫ t in (0 : ℝ)..δ,
            Complex.exp (((-(2 * Real.pi * (k : ℝ) * t / T) : ℝ) : ℂ) * Complex.I) := by
        rw [intervalIntegral.integral_of_le hTp.le,
          intervalIntegral.integral_of_le hδpos.le]
        have hsub : Set.Ioc 0 δ ⊆ Set.Ioc 0 T := Set.Ioc_subset_Ioc_right hδ_le_T
        have hfn1 : (fun t : ℝ => fourier (-k) (t : AddCircle T) • hδ t) =
            Set.indicator (Set.Ioc 0 δ)
              (fun t => ((T / δ : ℝ) : ℂ) *
                Complex.exp (((-(2 * Real.pi * (k : ℝ) * t / T) : ℝ) : ℂ) * Complex.I)) := by
          ext t
          by_cases ht : t ∈ Set.Ioc 0 δ
          · simp only [Set.indicator_of_mem ht, hδ, smul_eq_mul, fourier_coe_apply]
            rw [mul_comm]
            congr 2
            push_cast
            ring
          · simp [Set.indicator_of_notMem ht, hδ]
        rw [hfn1, setIntegral_indicator measurableSet_Ioc,
          Set.inter_eq_self_of_subset_right hsub, integral_const_mul]
      have h_one_eq : (1 / δ : ℝ) • ∫ _t in (0 : ℝ)..δ, (1 : ℂ) = (1 : ℂ) := by
        simp [hδpos.ne', Complex.real_smul]
      have h_diff_eq : fourierCoeffCLM (T := T) k φ - 1 =
          (1 / δ : ℝ) • ∫ t in (0 : ℝ)..δ,
            (Complex.exp (((-(2 * Real.pi * (k : ℝ) * t / T) : ℝ) : ℂ) * Complex.I) - 1) := by
        rw [hcoeff_eq, h_int_eq]
        have hcomb : ((1 / T : ℝ) : ℂ) * (((T / δ : ℝ) : ℂ) *
            ∫ t in (0 : ℝ)..δ,
              Complex.exp (((-(2 * Real.pi * (k : ℝ) * t / T) : ℝ) : ℂ) * Complex.I)) =
            ((1 / δ : ℝ) : ℂ) * ∫ t in (0 : ℝ)..δ,
              Complex.exp (((-(2 * Real.pi * (k : ℝ) * t / T) : ℝ) : ℂ) * Complex.I) := by
          rw [← mul_assoc]
          congr 1
          push_cast
          field_simp [hTp.ne', hδpos.ne']
        simp only [Complex.real_smul]
        rw [hcomb, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
          intervalIntegrable_const, mul_sub]
        have h_one_eq' : ((1 / δ : ℝ) : ℂ) * ∫ _t in (0 : ℝ)..δ, (1 : ℂ) = 1 := by
          simpa [Complex.real_smul] using h_one_eq
        rw [h_one_eq']
      rw [h_diff_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hbound : ∀ t ∈ Set.Icc (0 : ℝ) δ,
          ‖Complex.exp (((-(2 * Real.pi * (k : ℝ) * t / T) : ℝ) : ℂ) * Complex.I) - 1‖ ≤
            2 * Real.pi * |(k : ℝ)| * δ / T := by
        intro t ht
        refine (norm_exp_I_mul_sub_one_le _).trans ?_
        rw [abs_neg, abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos Real.pi_pos, abs_of_nonneg ht.1, abs_of_pos hTp]
        have ht2 : t ≤ δ := ht.2
        gcongr
      have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := δ) (C := 2 * Real.pi * |(k : ℝ)| * δ / T)
        (fun t ht => hbound t (by
          rw [Set.uIoc_of_le hδpos.le] at ht
          exact ⟨ht.1.le, ht.2⟩))
      rw [sub_zero, abs_of_pos hδpos] at hint_le
      calc (1 / δ) * ‖∫ t in (0 : ℝ)..δ,
              (Complex.exp (((-(2 * Real.pi * (k : ℝ) * t / T) : ℝ) : ℂ) * Complex.I) - 1)‖
          ≤ (1 / δ) * (2 * Real.pi * |(k : ℝ)| * δ / T * δ) := by gcongr
        _ = 2 * Real.pi * |(k : ℝ)| * δ / T := by field_simp [hδpos.ne']
    let g : CircleL1 T := φ + ∑ k ∈ F, (1 - fourierCoeffCLM (T := T) k φ) • fourierLp 1 k
    let v : CircleL1 T := sumChars F - g
    have hv_mem : v ∈ outside (T := T) F := by
      rw [mem_outside_iff]
      intro k hkF
      change fourierCoeffCLM (T := T) k (sumChars F - g) = 0
      rw [map_sub, fourierCoeffCLM_apply, fourierCoeff_sumChars, if_pos hkF]
      have hg_coeff : fourierCoeffCLM (T := T) k g = 1 := by
        change fourierCoeffCLM (T := T) k
          (φ + ∑ k ∈ F, (1 - fourierCoeffCLM (T := T) k φ) • fourierLp 1 k) = 1
        rw [map_add, map_sum]
        simp only [map_smul, fourierCoeffCLM_apply, fourierCoeff_fourierLp, smul_eq_mul, mul_ite,
          mul_one, mul_zero]
        classical
        rw [Finset.sum_ite_eq', if_pos hkF]
        ring
      rw [hg_coeff, sub_self]
    have hdist_le : dist (sumChars (T := T) F) v ≤ 1 + ε := by
      rw [dist_eq_norm]
      have hsub_eq : sumChars (T := T) F - v = g := by simp [v]
      rw [hsub_eq]
      have hgnorm : ‖g‖ ≤ ‖φ‖ + ∑ k ∈ F, ‖(1 - fourierCoeffCLM (T := T) k φ) •
          (@fourierLp T hT 1 _ k : CircleL1 T)‖ :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
      have hsum_le : ∑ k ∈ F, ‖(1 - fourierCoeffCLM (T := T) k φ) •
          (@fourierLp T hT 1 _ k : CircleL1 T)‖ ≤ ε := by
        calc ∑ k ∈ F, ‖(1 - fourierCoeffCLM (T := T) k φ) •
                (@fourierLp T hT 1 _ k : CircleL1 T)‖
            = ∑ k ∈ F, ‖fourierCoeffCLM (T := T) k φ - 1‖ := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [norm_smul, norm_fourierLp_one, mul_one, norm_sub_rev]
          _ ≤ ∑ k ∈ F, (2 * Real.pi * |(k : ℝ)| * δ / T) := Finset.sum_le_sum fun k _ => hφ_coeff k
          _ = δ * ∑ k ∈ F, (2 * Real.pi * |(k : ℝ)| / T) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by ring
          _ ≤ (ε / M) * M := by
              gcongr
              linarith
          _ = ε := by field_simp [hMpos.ne']
      linarith [hφ_norm, hgnorm, hsum_le]
    exact (Metric.infDist_le_dist_of_mem hv_mem).trans hdist_le
  · rcases hF with ⟨k₀, hk₀⟩
    refine (Metric.le_infDist ⟨0, Submodule.zero_mem _⟩).mpr fun v hv => ?_
    have hv0 := (mem_outside_iff F v).mp hv k₀ hk₀
    have hdiff : fourierCoeffCLM (T := T) k₀ (sumChars (T := T) F - v) = 1 := by
      rw [map_sub, fourierCoeffCLM_apply, fourierCoeff_sumChars, if_pos hk₀,
        fourierCoeffCLM_apply, hv0, sub_zero]
    calc (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
      _ = ‖fourierCoeff ((sumChars (T := T) F - v : CircleL1 T) : AddCircle T → ℂ) k₀‖ := by
          rw [← fourierCoeffCLM_apply, hdiff]
      _ ≤ ‖sumChars (T := T) F - v‖ := norm_fourierCoeff_le _ _
      _ = dist (sumChars (T := T) F) v := (dist_eq_norm _ _).symm

theorem clause4 (F : Finset ℤ) :
    (∃ v ∈ outside (T := T) F, dist (sumChars F) v = 1) ↔ (F : Set ℤ).Subsingleton := by
  constructor
  · rintro ⟨v, hv, hdist⟩
    rw [← clause1 (T := T)]
    let d : CircleL1 T := sumChars F - v
    refine ⟨(d : AddCircle T → ℂ), L1.integrable_coeFn d, ?_, ?_⟩
    · rw [← L1.norm_eq_integral_norm]
      simpa [d, dist_eq_norm] using hdist
    · intro k hkF
      have hv0 := (mem_outside_iff F v).mp hv k hkF
      change fourierCoeffCLM (T := T) k (sumChars F - v) = 1
      rw [map_sub, fourierCoeffCLM_apply, fourierCoeff_sumChars,
        if_pos (Finset.mem_coe.mp hkF), fourierCoeffCLM_apply, hv0, sub_zero]
  · intro hsub
    by_cases hne : F.Nonempty
    · rcases hne with ⟨k₀, hk₀⟩
      have hF : F = {k₀} := by
        ext k
        simp only [Finset.mem_singleton]
        exact ⟨fun hk => hsub hk hk₀, fun hk => hk ▸ hk₀⟩
      refine ⟨0, Submodule.zero_mem _, ?_⟩
      rw [hF]
      simp [sumChars, dist_zero_right, norm_fourierLp_one]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      refine ⟨fourierLp 1 0, ?_, ?_⟩
      · rw [mem_outside_iff]
        intro k hk
        simp at hk
      · simp [sumChars, dist_zero_left, norm_fourierLp_one]

end Helpers

end OMA.Proof_mo_56032

theorem OMA.solution : type_of% @OMA.S_mo_56032.main := by
  intro T hT
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact OMA.Proof_mo_56032.clause1
  · exact OMA.Proof_mo_56032.clause2
  · exact OMA.Proof_mo_56032.clause3
  · exact OMA.Proof_mo_56032.clause4
