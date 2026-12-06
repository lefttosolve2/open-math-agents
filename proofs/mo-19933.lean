import OMAStatements.S_mo_19933

namespace OMA.S_mo_19933

noncomputable section

open scoped unitInterval



theorem base_covering : IsCoveringMap base := Complex.isCoveringMap_exp

theorem base_fiber (w v : ℂ) : base v = base w ↔ ∃ n : ℤ, v = w + (n : ℂ) * period := by
  rw [Subtype.ext_iff]
  exact Complex.exp_eq_exp_iff_exists_int

theorem exp_period_shift (w : ℂ) (n : ℤ) : Complex.exp (w + (n : ℂ) * period) = Complex.exp w :=
  congrArg Subtype.val ((base_fiber w _).2 ⟨n, rfl⟩)

theorem solution_ne_zero (a α w : ℂ) : solution a α w ≠ 0 := Complex.exp_ne_zero _

theorem solution_shift (a α w : ℂ) (n : ℤ) :
    solution a α (w + (n : ℂ) * period) = solution a α w * multiplier α n := by
  unfold solution multiplier
  rw [exp_period_shift, mul_add, ← add_assoc, Complex.exp_add]

theorem solution_deriv (a α w : ℂ) :
    HasDerivAt (solution a α) ((a * Complex.exp w + α) * solution a α w) w := by
  change HasDerivAt (fun z : ℂ => Complex.exp (a * Complex.exp z + α * z))
    ((a * Complex.exp w + α) * Complex.exp (a * Complex.exp w + α * w)) w
  simpa only [Pi.add_apply, id_eq, mul_one, mul_comm (Complex.exp (a * Complex.exp w + α * w))] using
    (((Complex.hasDerivAt_exp w).const_mul a).add ((hasDerivAt_id w).const_mul α)).cexp

theorem solution_connection (a α w : ℂ) :
    deriv (solution a α) w / (base w : ℂ) =
      (a + α / (base w : ℂ)) * solution a α w := by
  change deriv (solution a α) w / Complex.exp w =
    (a + α / Complex.exp w) * solution a α w
  rw [(solution_deriv a α w).deriv]
  field_simp [Complex.exp_ne_zero w]

def periodPath (w : ℂ) (n : ℤ) : Path w (w + (n : ℂ) * period) where
  toFun t := w + ((t : ℝ) : ℂ) * ((n : ℂ) * period)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

def periodLoop (w : ℂ) (n : ℤ) : Path (base w) (base w) where
  toFun t := base (periodPath w n t)
  continuous_toFun := base_covering.continuous.comp (periodPath w n).continuous
  source' := by rw [(periodPath w n).source]
  target' := by rw [(periodPath w n).target]; exact (base_fiber w _).2 ⟨n, rfl⟩



theorem liftedEndpoint_fiber (w : ℂ) (γ : Path (base w) (base w)) :
    base (liftedEndpoint w γ) = base w := by
  exact (congrFun (base_covering.liftPath_lifts γ w γ.source) 1).trans γ.target

theorem liftedEndpoint_periodLoop (w : ℂ) (n : ℤ) :
    liftedEndpoint w (periodLoop w n) = w + (n : ℂ) * period := by
  have heq := (base_covering.eq_liftPath_iff
    (γ := (periodLoop w n).toContinuousMap)
    (e := w) (periodLoop w n).source (Γ := (periodPath w n : I → ℂ))).2
      ⟨(periodPath w n).continuous, rfl, (periodPath w n).source⟩
  exact (congrFun heq 1).symm.trans (periodPath w n).target



theorem continuationScalars_eq (a α w : ℂ) :
    Set.range (continuationScalar a α w) = Set.range (multiplier α) := by
  ext z
  constructor
  · rintro ⟨γ, rfl⟩
    obtain ⟨n, hn⟩ := (base_fiber w _).1 (liftedEndpoint_fiber w γ)
    refine ⟨n, ?_⟩
    rw [continuationScalar, hn, solution_shift, mul_div_cancel_left₀ _ (solution_ne_zero _ _ _)]
  · rintro ⟨n, rfl⟩
    refine ⟨periodLoop w n, ?_⟩
    rw [continuationScalar, liftedEndpoint_periodLoop, solution_shift,
      mul_div_cancel_left₀ _ (solution_ne_zero _ _ _)]



theorem localCoordinate_center (w : ℂ) :
    localCoordinate w (Complex.exp w) = w := by
  simp [localCoordinate, Complex.exp_ne_zero]

theorem exp_localCoordinate {w z : ℂ} (hz : z ≠ 0) :
    Complex.exp (localCoordinate w z) = z := by
  rw [localCoordinate, Complex.exp_add, Complex.exp_log (div_ne_zero hz (Complex.exp_ne_zero _))]
  field_simp [Complex.exp_ne_zero w]

theorem localCoordinate_deriv {w z : ℂ}
    (h : z / Complex.exp w ∈ Complex.slitPlane) :
    HasDerivAt (localCoordinate w) z⁻¹ z := by
  have hz : z ≠ 0 := by
    intro hz
    exact Complex.slitPlane_ne_zero h (by simp [hz])
  have hdiv := (hasDerivAt_id z).div_const (Complex.exp w)
  have hlog := ((Complex.hasDerivAt_log h).comp z hdiv).const_add w
  change HasDerivAt (localCoordinate w) ((z / Complex.exp w)⁻¹ * (1 / Complex.exp w)) z at hlog
  have heq : (z / Complex.exp w)⁻¹ * (1 / Complex.exp w) = z⁻¹ := by
    field_simp [hz, Complex.exp_ne_zero w]
  rw [heq] at hlog
  exact hlog

theorem branch_solution_connection (a α : ℂ) {w z : ℂ}
    (h : z / Complex.exp w ∈ Complex.slitPlane) :
    HasDerivAt (fun u => solution a α (localCoordinate w u))
      ((a + α / z) * solution a α (localCoordinate w z)) z := by
  have hz : z ≠ 0 := by
    intro hz
    exact Complex.slitPlane_ne_zero h (by simp [hz])
  have hs := (solution_deriv a α (localCoordinate w z)).comp z (localCoordinate_deriv h)
  have heq : (a * Complex.exp (localCoordinate w z) + α) * solution a α (localCoordinate w z) * z⁻¹ =
      (a + α / z) * solution a α (localCoordinate w z) := by
    rw [exp_localCoordinate hz]
    field_simp [hz]
  rw [heq] at hs
  exact hs



theorem infinityCoefficient_inversion (a α u : ℂ) (hu : u ≠ 0) :
    deriv (fun v : ℂ => v⁻¹) u * (a + α / u⁻¹) = infinityCoefficient a α u := by
  have hd : HasDerivAt (fun v : ℂ => v⁻¹) (-(u ^ 2)⁻¹) u := hasDerivAt_inv hu
  rw [hd.deriv, infinityCoefficient, mul_comm]

theorem infinityCoefficient_scaled (a α u : ℂ) (hu : u ≠ 0) :
    u * (u * infinityCoefficient a α u) = -a - α * u := by
  unfold infinityCoefficient
  field_simp [hu]
  ring

open Filter Topology in
/-- Multiplying by u does not remove the pole. In rank one this is the
standard failure of the regular-singular condition in the coordinate u. -/
theorem irregular_infinity (a α : ℂ) (ha : a ≠ 0) :
    ¬ ∃ b : ℂ, Tendsto (fun u : ℂ => u * infinityCoefficient a α u)
        (𝓝[≠] (0 : ℂ)) (𝓝 b) := by
  rintro ⟨b, hb⟩
  have hId : Tendsto (fun u : ℂ => u) (𝓝[≠] (0 : ℂ)) (𝓝 0) :=
    nhdsWithin_le_nhds
  have h0 : Tendsto (fun u : ℂ => u * (u * infinityCoefficient a α u))
      (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    simpa only [zero_mul] using hId.mul hb
  have hPoly : Continuous (fun u : ℂ => -a - α * u) := by fun_prop
  have haLim : Tendsto (fun u : ℂ => -a - α * u)
      (𝓝[≠] (0 : ℂ)) (𝓝 (-a)) := by
    simpa only [mul_zero, sub_zero] using (hPoly.continuousAt.mono_left
      (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℂ) ≤ 𝓝 0))
  have heq : (fun u : ℂ => u * (u * infinityCoefficient a α u)) =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun u : ℂ => -a - α * u) := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact infinityCoefficient_scaled a α u hu
  exact ha (neg_eq_zero.mp ((tendsto_nhds_unique_of_eventuallyEq h0 haLim heq).symm))

theorem continuationScalar_homotopic (a α w : ℂ)
    {γ η : Path (base w) (base w)} (h : γ.Homotopic η) :
    continuationScalar a α w γ = continuationScalar a α w η := by
  have he : liftedEndpoint w γ = liftedEndpoint w η :=
    base_covering.liftPath_apply_one_eq_of_homotopicRel h w γ.source η.source
  rw [continuationScalar, continuationScalar, he]

theorem localCoordinate_exp {w v : ℂ} (hlo : -Real.pi < (v - w).im)
    (hhi : (v - w).im ≤ Real.pi) : localCoordinate w (Complex.exp v) = v := by
  rw [localCoordinate, ← Complex.exp_sub, Complex.log_exp hlo hhi]
  ring

/-- The deck translation acts on the entire local branch, so its scalar also
acts on the corresponding germ at the base point. -/
theorem branch_solution_shift (a α w z : ℂ) (n : ℤ) :
    solution a α (localCoordinate (w + (n : ℂ) * period) z) =
      solution a α (localCoordinate w z) * multiplier α n := by
  have he : localCoordinate (w + (n : ℂ) * period) z =
      localCoordinate w z + (n : ℂ) * period := by
    simp only [localCoordinate, exp_period_shift]
    ring
  rw [he, solution_shift]

end

end OMA.S_mo_19933

namespace OMA.S_mo_19933

/-- The scalar of monodromy on one counterclockwise turn. -/
noncomputable def monodromyScalar (α : ℂ) : ℂ :=
  Complex.exp (α * (2 * (Real.pi : ℂ) * Complex.I))

theorem monodromyScalar_ne_zero (α : ℂ) : monodromyScalar α ≠ 0 :=
  Complex.exp_ne_zero _

theorem monodromyScalar_norm_ne_one (α : ℂ) (hα : α.im ≠ 0) :
    ‖monodromyScalar α‖ ≠ 1 := by
  have hre : (α * (2 * (Real.pi : ℂ) * Complex.I)).re = -(α.im * (2 * Real.pi)) := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [monodromyScalar, Complex.norm_exp, hre]
  intro h
  exact (neg_ne_zero.mpr (mul_ne_zero hα (mul_ne_zero (by norm_num) Real.pi_ne_zero)))
    (Real.exp_injective (h.trans Real.exp_zero.symm))

theorem monodromyScalar_powers_injective (α : ℂ) (hα : α.im ≠ 0) :
    Function.Injective (fun n : ℕ => monodromyScalar α ^ n) := by
  intro n m h
  apply pow_right_injective₀ (norm_pos_iff.mpr (monodromyScalar_ne_zero α))
    (monodromyScalar_norm_ne_one α hα)
  simpa only [norm_pow] using congrArg (fun z : ℂ => ‖z‖) h

theorem monodromyScalar_distinct_multiple_roots (α : ℂ) (hα : α.im ≠ 0)
    (u : ℂ) (hu : u ≠ 0) (p : Polynomial ℂ)
    (h : ∀ n : ℕ, p.eval (u * monodromyScalar α ^ n) = 0) : p = 0 := by
  let f : Fin (p.natDegree + 1) → ℂ := fun i => u * (monodromyScalar α) ^ i.val
  have hf : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    exact monodromyScalar_powers_injective α hα ((mul_left_cancel₀ hu) hij)
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p hf
  · intro i
    exact h i.val
  · simp

noncomputable def monodromyScalarUnit (α : ℂ) : ℂˣ :=
  Units.mk0 (monodromyScalar α) (monodromyScalar_ne_zero α)

theorem scalarMonodromy_polynomial_dense (α : ℂ) (hα : α.im ≠ 0)
    (p : Polynomial ℂ)
    (h : ∀ c ∈ Subgroup.zpowers (monodromyScalarUnit α), p.eval (c : ℂ) = 0) :
    p = 0 := by
  apply monodromyScalar_distinct_multiple_roots α hα 1 one_ne_zero p
  intro n
  simpa [monodromyScalarUnit] using
    h (monodromyScalarUnit α ^ n)
      (pow_mem (Subgroup.mem_zpowers (monodromyScalarUnit α)) n)

/-- Specializing the coefficients at a point leaves a zero polynomial if the
specialized polynomial vanishes on every lifted branch at that point. -/
theorem coeff_specialization_eq_zero_of_branch_roots {A : Type*} [Semiring A]
    (ev : A →+* ℂ) (α : ℂ) (hα : α.im ≠ 0) (u : ℂ) (hu : u ≠ 0)
    (p : Polynomial A) (h : ∀ n : ℕ, p.eval₂ ev (u * monodromyScalar α ^ n) = 0)
    (i : ℕ) : ev (p.coeff i) = 0 := by
  have hz : p.map ev = 0 := by
    apply monodromyScalar_distinct_multiple_roots α hα u hu
    intro n
    rw [Polynomial.eval_map]
    exact h n
  simpa only [Polynomial.coeff_map, Polynomial.coeff_zero] using
    congrArg (fun q : Polynomial ℂ => q.coeff i) hz

theorem transcendental_of_infinite_orbit_family {K E : Type*} [Field K] [Field E]
    [Algebra K E] (y : E) (hy : y ≠ 0) (c : K)
    (hinj : Function.Injective (fun n : ℕ => algebraMap K E c ^ n))
    (σ : ℕ → E ≃ₐ[K] E) (hσ : ∀ n, σ n y = algebraMap K E c ^ n * y) :
    Transcendental K y := by
  refine transcendental_iff.mpr ?_
  intro p hp
  let P := p.map (algebraMap K E)
  have hroot (n : ℕ) : P.eval (algebraMap K E c ^ n * y) = 0 := by
    change (p.map (algebraMap K E)).eval _ = 0
    rw [Polynomial.eval_map, ← Polynomial.aeval_def, ← hσ n,
      Polynomial.aeval_algHom_apply, hp, map_zero]
  let f : Fin (P.natDegree + 1) → E := fun i => algebraMap K E c ^ i.val * y
  have hf : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    exact hinj (mul_right_cancel₀ hy hij)
  have hP := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P hf
    (fun i => hroot i.val) (by simp)
  exact (Polynomial.map_eq_zero_iff (algebraMap K E).injective).mp hP

theorem transcendental_of_infinite_orbit {K E : Type*} [Field K] [Field E]
    [Algebra K E] (y : E) (hy : y ≠ 0) (c : K)
    (hinj : Function.Injective (fun n : ℕ => algebraMap K E c ^ n))
    (σ : E ≃ₐ[K] E) (hσ : σ y = algebraMap K E c * y) :
    Transcendental K y := by
  refine transcendental_iff.mpr ?_
  intro p hp
  let a : E := algebraMap K E c
  have hroot (n : ℕ) : Polynomial.aeval (a ^ n * y) p = 0 := by
    induction n with
    | zero => simpa using hp
    | succ n ih =>
      have hstep : σ (a ^ n * y) = a ^ (n + 1) * y := by
        have hfix : σ a = a := σ.commutes c
        rw [map_mul, map_pow, hfix, hσ]
        change a ^ n * (a * y) = a ^ (n + 1) * y
        rw [pow_succ, mul_assoc]
      rw [← hstep, Polynomial.aeval_algHom_apply, ih, map_zero]
  let P := p.map (algebraMap K E)
  let f : Fin (P.natDegree + 1) → E := fun i => a ^ i.val * y
  have hf : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    exact hinj (mul_right_cancel₀ hy hij)
  have heval (i : Fin (P.natDegree + 1)) : P.eval (f i) = 0 := by
    change (p.map (algebraMap K E)).eval (a ^ i.val * y) = 0
    rw [Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hroot i.val
  have hP := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P hf heval (by simp)
  exact (Polynomial.map_eq_zero_iff (algebraMap K E).injective).mp hP

noncomputable def ratFuncScaling {K : Type*} [Field K] (c : K) (hc : c ≠ 0) :
    RatFunc K ≃ₐ[K] RatFunc K :=
  letI := invertibleOfNonzero hc
  IsFractionRing.algEquivOfAlgEquiv (Polynomial.algEquivCMulXAddC c 0)

theorem ratFuncScaling_X {K : Type*} [Field K] (c : K) (hc : c ≠ 0) :
    ratFuncScaling c hc (RatFunc.X : RatFunc K) = algebraMap K (RatFunc K) c * RatFunc.X := by
  letI := invertibleOfNonzero hc
  change IsFractionRing.algEquivOfAlgEquiv (Polynomial.algEquivCMulXAddC c 0)
    (algebraMap (Polynomial K) (RatFunc K) Polynomial.X) = _
  rw [IsFractionRing.algEquivOfAlgEquiv_algebraMap, Polynomial.algEquivCMulXAddC_apply]
  simp [RatFunc.algebraMap_eq_C]

theorem derivation_equiv_commute_on_adjoin {R K E : Type*} [CommRing R] [Field K]
    [Field E] [Algebra R E] [Algebra K E] (D : Derivation R E E) (σ : E ≃ₐ[K] E)
    (s : Set E) (hgen : ∀ x ∈ s, D (σ x) = σ (D x))
    (hbase : ∀ x : K, D (σ (algebraMap K E x)) = σ (D (algebraMap K E x)))
    {x : E} (hx : x ∈ IntermediateField.adjoin K s) :
    D (σ x) = σ (D x) := by
  induction hx using IntermediateField.adjoin_induction with
  | mem y hy => exact hgen y hy
  | algebraMap y => exact hbase y
  | add y z hy hz hdy hdz => rw [map_add, D.map_add, D.map_add, map_add, hdy, hdz]
  | inv y hy hdy =>
    simp only [map_inv₀, D.leibniz_inv, smul_eq_mul, map_mul, map_neg, map_pow, hdy]
  | mul y z hy hz hdy hdz =>
    simp only [map_mul, D.leibniz, smul_eq_mul, map_add, hdy, hdz]

end OMA.S_mo_19933

namespace OMA.S_mo_19933

open Set

noncomputable section

section Generated

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- A field generated by elements on which a scalar-linear derivation is
known is stable once the derivatives of the generators belong to the field. -/
theorem derivation_mem_adjoin (D : Derivation F E E) (s : Set E)
    (hs : ∀ x ∈ s, D x ∈ IntermediateField.adjoin F s)
    {x : E} (hx : x ∈ IntermediateField.adjoin F s) :
    D x ∈ IntermediateField.adjoin F s := by
  induction hx using IntermediateField.adjoin_induction with
  | mem y hy => exact hs y hy
  | algebraMap y =>
    rw [D.map_algebraMap]
    exact zero_mem _
  | add y z hy hz hdy hdz =>
    rw [D.map_add]
    exact add_mem hdy hdz
  | inv y hy hdy =>
    rw [D.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem hy) _)) hdy
  | mul y z hy hz hdy hdz =>
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hy hdz) (mul_mem hz hdy)

theorem equiv_preserves_adjoin (f : E ≃ₐ[F] E) (s : Set E)
    (hs : ∀ x ∈ s, f x ∈ IntermediateField.adjoin F s)
    {x : E} (hx : x ∈ IntermediateField.adjoin F s) :
    f x ∈ IntermediateField.adjoin F s := by
  induction hx using IntermediateField.adjoin_induction with
  | mem y hy => exact hs y hy
  | algebraMap y =>
    rw [f.commutes]
    exact IntermediateField.algebraMap_mem _ _
  | add y z hy hz hfy hfz =>
    rw [map_add]
    exact add_mem hfy hfz
  | inv y hy hfy =>
    rw [map_inv₀]
    exact inv_mem hfy
  | mul y z hy hz hfy hfz =>
    rw [map_mul]
    exact mul_mem hfy hfz

theorem equiv_fixes_adjoin (f : E ≃ₐ[F] E) (s : Set E)
    (hs : ∀ x ∈ s, f x = x) {x : E} (hx : x ∈ IntermediateField.adjoin F s) :
    f x = x := by
  induction hx using IntermediateField.adjoin_induction with
  | mem y hy => exact hs y hy
  | algebraMap y => exact f.commutes _
  | add y z hy hz hfy hfz => rw [map_add, hfy, hfz]
  | inv y hy hfy => rw [map_inv₀, hfy]
  | mul y z hy hz hfy hfz => rw [map_mul, hfy, hfz]

/-- Restrict an actual field automorphism to a subextension stable under it
and its inverse. -/
def restrictEquiv (S : IntermediateField F E) (f : E ≃ₐ[F] E)
    (h : ∀ x ∈ S, f x ∈ S) (hi : ∀ x ∈ S, f.symm x ∈ S) : S ≃ₐ[F] S where
  toFun x := ⟨f x, h x x.property⟩
  invFun x := ⟨f.symm x, hi x x.property⟩
  left_inv x := Subtype.ext (f.symm_apply_apply x)
  right_inv x := Subtype.ext (f.apply_symm_apply x)
  map_add' x y := Subtype.ext (f.map_add x y)
  map_mul' x y := Subtype.ext (f.map_mul x y)
  commutes' r := Subtype.ext (f.commutes r)

end Generated

end

end OMA.S_mo_19933

namespace OMA.S_mo_19933

open Set Filter Polynomial
open scoped Topology IntermediateField nonZeroDivisors

noncomputable section

theorem entire_ext {f g : Entire} (h : ∀ z, f.val z = g.val z) : f = g :=
  Subtype.ext (funext h)

theorem entire_eq_of_eventuallyEq {f g : Entire} {a : ℂ}
    (h : f.val =ᶠ[𝓝 a] g.val) : f = g := by
  refine Subtype.ext (AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) ?_ ?_ h)
  · exact fun w _ => (show Differentiable ℂ f.val from f.property).analyticAt w
  · exact fun w _ => (show Differentiable ℂ g.val from g.property).analyticAt w

theorem exists_entire_nonzero {f : Entire} (hf : f ≠ 0) : ∃ z, f.val z ≠ 0 := by
  by_contra! h
  exact hf (entire_ext h)

theorem entire_prop (f : Entire) : Differentiable ℂ f.val := f.property

section
local instance proofOppositeModule : Module Meromorphicᵐᵒᵖ Meromorphic := Semiring.toOppositeModule
set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 1000000 in
local instance proofCentralScalar : IsCentralScalar Meromorphic Meromorphic := CommSemigroup.isCentralScalar

set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 1000000 in
private theorem meromorphicDual_efrac (a : Entire) :
    meromorphicDual (efrac a) = meromorphicDualOnEntire a :=
  IsLocalization.lift_eq _ a

set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 1000000 in
private theorem meromorphicDual_fst (u : Meromorphic) : (meromorphicDual u).fst = u := by
  let h := (TrivSqZeroExt.fstHom Meromorphic Meromorphic Meromorphic).toRingHom
  have he : h.comp meromorphicDual = RingHom.id Meromorphic :=
    IsFractionRing.ringHom_ext (A := Entire) (by
      intro a
      change (meromorphicDual (efrac a)).fst = efrac a
      rw [meromorphicDual_efrac] <;> rfl)
  exact DFunLike.congr_fun he u



set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 1000000 in
@[simp]
theorem meromorphicD_efrac (a : Entire) : meromorphicD (efrac a) = efrac (entireD a) := by
  rw [meromorphicD, meromorphicDual_efrac]
  rfl

set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 1000000 in
@[simp]
theorem meromorphicD_complexScalar (a : ℂ) : meromorphicD (complexScalar a) = 0 := by
  change meromorphicD (efrac (algebraMap ℂ Entire a)) = 0
  rw [meromorphicD_efrac, entireD.map_algebraMap, map_zero]

set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 1000000 in
theorem meromorphicD_add (u v : Meromorphic) :
    meromorphicD (u + v) = meromorphicD u + meromorphicD v := by
  simp [meromorphicD]

set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 1000000 in
theorem meromorphicD_mul (u v : Meromorphic) :
    meromorphicD (u * v) = u * meromorphicD v + v * meromorphicD u := by
  simp [meromorphicD, meromorphicDual_fst, smul_eq_mul, mul_comm]

set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 1000000 in
@[simp]
theorem meromorphicD_zero : meromorphicD 0 = 0 := by simp [meromorphicD]

set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 1000000 in
@[simp]
theorem meromorphicD_one : meromorphicD 1 = 0 := by simp [meromorphicD]

end

@[simp]
theorem deckOnField_efrac (a : ℂ) (f : Entire) :
    deckOnField a (efrac f) = efrac (deckOnEntire a f) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _


theorem meromorphicD_inv (u : Meromorphic) :
    meromorphicD u⁻¹ = -(u⁻¹)^2 * meromorphicD u := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have hh := meromorphicD_mul u u⁻¹
  rw [mul_inv_cancel₀ hu, meromorphicD_one] at hh
  apply (mul_left_cancel₀ hu)
  calc
    u * meromorphicD u⁻¹ = -(u⁻¹ * meromorphicD u) := by
      linear_combination -hh
    _ = u * (-(u⁻¹)^2 * meromorphicD u) := by
      field_simp <;> ring

theorem meromorphicD_div (u v : Meromorphic) :
    meromorphicD (u / v) = (meromorphicD u * v - u * meromorphicD v) / v^2 := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  rw [div_eq_mul_inv u v, meromorphicD_mul, meromorphicD_inv]
  field_simp <;> ring

theorem complexScalar_eq_algebraMap (c : ℂ) : complexScalar c = algebraMap ℂ Meromorphic c :=
  (IsScalarTower.algebraMap_apply ℂ Entire Meromorphic c).symm



@[simp]
theorem deckOnField_complexScalar (a c : ℂ) :
    deckOnField a (complexScalar c) = complexScalar c := by
  change deckOnField a (efrac (algebraMap ℂ Entire c)) = efrac (algebraMap ℂ Entire c)
  rw [deckOnField_efrac]
  exact congrArg efrac (entire_ext (fun _ => rfl))

theorem entireD_deckOnEntire (a : ℂ) (ha : Complex.exp a = 1) (f : Entire) :
    entireD (deckOnEntire a f) = deckOnEntire a (entireD f) := by
  apply entire_ext
  intro z
  change Complex.exp (-z) * deriv (fun w => f.val (w + a)) z =
    Complex.exp (-(z + a)) * deriv f.val (z + a)
  rw [deriv_comp_add_const, neg_add, Complex.exp_add, Complex.exp_neg a, ha, inv_one, mul_one]

theorem deckOnField_commutes (a : ℂ) (ha : Complex.exp a = 1) (u : Meromorphic) :
    deckOnField a (meromorphicD u) = meromorphicD (deckOnField a u) := by
  obtain ⟨f, g, _, rfl⟩ := IsFractionRing.div_surjective Entire u
  simp only [meromorphicD_div, map_div₀, map_sub, map_mul, map_pow,
    deckOnField_efrac, meromorphicD_efrac, entireD_deckOnEntire a ha]

theorem meromorphicD_eq_zero_iff (u : Meromorphic) :
    meromorphicD u = 0 ↔ ∃ c : ℂ, u = complexScalar c := by
  constructor
  · intro hu
    obtain ⟨f, g, hg, rfl⟩ := IsFractionRing.div_surjective Entire u
    have hg0 : g ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hg
    have hg1 : efrac g ≠ 0 := fun hg' =>
      hg0 (IsFractionRing.injective Entire Meromorphic (hg'.trans efrac.map_zero.symm))
    have hfged : entireD f * g - f * entireD g = 0 := by
      rw [meromorphicD_div, meromorphicD_efrac, meromorphicD_efrac] at hu
      apply (IsFractionRing.injective Entire Meromorphic)
      simpa only [map_sub, map_mul, map_zero] using
        (div_eq_zero_iff.mp hu).resolve_right (pow_ne_zero _ hg1)
    have hw (z : ℂ) : deriv f.val z * g.val z - f.val z * deriv g.val z = 0 := by
      have hz := congrArg (fun a : Entire => a.val z) hfged
      change Complex.exp (-z) * deriv f.val z * g.val z -
        f.val z * (Complex.exp (-z) * deriv g.val z) = 0 at hz
      have hz' : Complex.exp (-z) * (deriv f.val z * g.val z - f.val z * deriv g.val z) = 0 := by
        linear_combination hz
      exact (mul_eq_zero.mp hz').resolve_left (Complex.exp_ne_zero _)
    obtain ⟨a, ha⟩ := exists_entire_nonzero hg0
    have hn : ∀ᶠ z in 𝓝 a, g.val z ≠ 0 :=
      (entire_prop g).continuous.continuousAt (compl_singleton_mem_nhds_iff.mpr ha)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hn
    have hn' (z : ℂ) (hz : z ∈ Metric.ball a ε) : g.val z ≠ 0 := hball hz
    obtain ⟨c, hc⟩ := Metric.isOpen_ball.exists_is_const_of_deriv_eq_zero
      (convex_ball a ε).isPreconnected
      ((entire_prop f).differentiableOn.div (entire_prop g).differentiableOn hn') (by
        intro z hz
        change deriv (fun w => f.val w / g.val w) z = 0
        rw [deriv_fun_div (entire_prop f z) (entire_prop g z) (hn' z hz), hw, zero_div])
    have hfg : f = algebraMap ℂ Entire c * g := by
      apply entire_eq_of_eventuallyEq (a := a)
      filter_upwards [Metric.ball_mem_nhds a hε] with z hz
      exact (div_eq_iff (hn' z hz)).mp (hc z hz)
    refine ⟨c, ?_⟩
    rw [hfg, map_mul, mul_div_cancel_right₀ _ hg1] <;> rfl
  · rintro ⟨c, rfl⟩
    exact meromorphicD_complexScalar c

end

end OMA.S_mo_19933

namespace OMA.S_mo_19933

open Set Polynomial
open scoped IntermediateField

noncomputable section

theorem scalar_algebraMap (c : ℂ) : complexScalar c = algebraMap ℂ Meromorphic c := by
  change efrac (algebraMap ℂ Entire c) = _
  rw [IsScalarTower.algebraMap_apply ℂ Entire Meromorphic]

set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 1000000 in
def analyticDerivation : Derivation ℂ Meromorphic Meromorphic where
  toFun := meromorphicD
  map_add' := meromorphicD_add
  map_smul' c x := by
    rw [Algebra.smul_def, Algebra.smul_def, meromorphicD_mul, ← scalar_algebraMap,
      meromorphicD_complexScalar, mul_zero, add_zero, RingHom.id_apply, scalar_algebraMap]
  map_one_eq_zero' := meromorphicD_one
  leibniz' x y := by
    change meromorphicD (x * y) = x * meromorphicD y + y * meromorphicD x
    exact meromorphicD_mul x y



theorem entireCoordinate_nonzero : entireCoordinate ≠ 0 := by
  intro h
  have hn := congrArg (fun t : Entire => t.val 0) h
  change Complex.exp 0 = 0 at hn
  simp at hn

theorem coordinate_nonzero : meromorphicCoordinate ≠ 0 := by
  intro h
  exact entireCoordinate_nonzero ((IsFractionRing.injective Entire Meromorphic)
    (h.trans efrac.map_zero.symm))

theorem meromorphicSolution_nonzero (a α : ℂ) : meromorphicSolution a α ≠ 0 := by
  intro hz
  have h := (IsFractionRing.injective Entire Meromorphic) (hz.trans efrac.map_zero.symm)
  have hn := congrArg (fun t : Entire => t.val 0) h
  exact solution_ne_zero a α 0 hn

theorem derivation_coordinate : analyticDerivation meromorphicCoordinate = 1 := by
  change meromorphicD (efrac entireCoordinate) = 1
  rw [meromorphicD_efrac, ← map_one efrac]
  congr 1
  apply entire_ext
  intro w
  change Complex.exp (-w) * deriv Complex.exp w = 1
  rw [(Complex.hasDerivAt_exp w).deriv, ← Complex.exp_add]
  simp



theorem derivation_solution (a α : ℂ) :
    analyticDerivation (meromorphicSolution a α) =
      coefficientElement a α * meromorphicSolution a α := by
  have hmul : meromorphicCoordinate * analyticDerivation (meromorphicSolution a α) =
      (algebraMap ℂ Meromorphic a * meromorphicCoordinate + algebraMap ℂ Meromorphic α) *
        meromorphicSolution a α := by
    change efrac entireCoordinate * meromorphicD (efrac (entireSolution a α)) = _
    rw [meromorphicD_efrac, ← scalar_algebraMap, ← scalar_algebraMap]
    simp only [complexScalar, meromorphicCoordinate, meromorphicSolution, RingHom.comp_apply,
      ← map_mul, ← map_add]
    congr 1
    apply entire_ext
    intro w
    change Complex.exp w * (Complex.exp (-w) * deriv (solution a α) w) =
      (a * Complex.exp w + α) * solution a α w
    rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul,
      (solution_deriv a α w).deriv]
  apply mul_left_cancel₀ coordinate_nonzero
  rw [hmul, coefficientElement, ← mul_assoc, mul_add, mul_div_cancel₀ _ coordinate_nonzero,
    mul_comm meromorphicCoordinate (algebraMap ℂ Meromorphic a)]



theorem baseCoefficient_val (a α : ℂ) :
    ((baseCoefficient a α : ↥baseField) : Meromorphic) = coefficientElement a α := rfl

theorem analyticDerivation_base {x : Meromorphic} (hx : x ∈ baseField) :
    analyticDerivation x ∈ baseField := by
  apply derivation_mem_adjoin analyticDerivation ({meromorphicCoordinate} : Set Meromorphic) _ hx
  intro z hz
  rw [Set.mem_singleton_iff.mp hz, derivation_coordinate]
  exact one_mem _

set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 1000000 in
theorem analyticDerivation_pv (a α : ℂ) {x : Meromorphic} (hx : x ∈ pvField a α) :
    analyticDerivation x ∈ pvField a α := by
  induction hx using IntermediateField.adjoin_induction with
  | mem z hz =>
    rw [Set.mem_singleton_iff.mp hz, derivation_solution, ← baseCoefficient_val]
    exact mul_mem ((pvField a α).algebraMap_mem (baseCoefficient a α))
      (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _))
  | algebraMap z =>
    exact (pvField a α).algebraMap_mem
      (⟨analyticDerivation z.val, analyticDerivation_base z.property⟩ : ↥baseField)
  | add y z hy hz hdy hdz =>
    rw [analyticDerivation.map_add]
    exact add_mem hdy hdz
  | inv y hy hdy =>
    rw [analyticDerivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem hy) _)) hdy
  | mul y z hy hz hdy hdz =>
    rw [analyticDerivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hy hdz) (mul_mem hz hdy)

def pvDerivative (a α : ℂ) (x : ↥(pvField a α)) : ↥(pvField a α) :=
  ⟨analyticDerivation x, analyticDerivation_pv a α x.property⟩

theorem pv_constants (a α : ℂ) (x : ↥(pvField a α)) :
    pvDerivative a α x = 0 ↔ ∃ c : ℂ, x = algebraMap ℂ ↥(pvField a α) c := by
  constructor
  · intro h
    have h' : meromorphicD x.val = 0 := congrArg Subtype.val h
    obtain ⟨c, hc⟩ := (meromorphicD_eq_zero_iff (x : Meromorphic)).1 h'
    exact ⟨c, Subtype.ext (hc.trans (scalar_algebraMap c))⟩
  · rintro ⟨c, rfl⟩
    apply Subtype.ext
    change meromorphicD (algebraMap ℂ Meromorphic c) = _
    rw [← scalar_algebraMap, meromorphicD_complexScalar]
    rfl

theorem pvGenerator_derivative (a α : ℂ) :
    pvDerivative a α (pvGenerator a α) =
      algebraMap ↥baseField ↥(pvField a α) (baseCoefficient a α) * pvGenerator a α :=
  Subtype.ext (derivation_solution a α)

/-- The complex-linear automorphism of the meromorphic function field
induced by a translation of the logarithm coordinate. -/
def deckComplex (b : ℂ) : Meromorphic ≃ₐ[ℂ] Meromorphic where
  __ := deckOnField b
  commutes' c := by
    rw [← scalar_algebraMap]
    exact deckOnField_complexScalar b c

theorem deck_coordinate (b : ℂ) :
    deckComplex b meromorphicCoordinate =
      algebraMap ℂ Meromorphic (Complex.exp b) * meromorphicCoordinate := by
  change deckOnField b (efrac entireCoordinate) = _
  rw [deckOnField_efrac, ← scalar_algebraMap]
  simp only [complexScalar, RingHom.comp_apply, meromorphicCoordinate, ← map_mul]
  congr 1
  apply entire_ext
  intro w
  change Complex.exp (w + b) = Complex.exp b * Complex.exp w
  rw [Complex.exp_add, mul_comm]

theorem deck_period_coordinate (n : ℤ) :
    deckComplex ((n : ℂ) * period) meromorphicCoordinate = meromorphicCoordinate := by
  have he : Complex.exp ((n : ℂ) * period) = 1 := by
    simpa using exp_period_shift 0 n
  rw [deck_coordinate, he, map_one, one_mul]

theorem deck_period_solution (a α : ℂ) (n : ℤ) :
    deckComplex ((n : ℂ) * period) (meromorphicSolution a α) =
      algebraMap ℂ Meromorphic (multiplier α n) * meromorphicSolution a α := by
  change deckOnField _ (efrac (entireSolution a α)) = _
  rw [deckOnField_efrac, ← scalar_algebraMap]
  simp only [complexScalar, RingHom.comp_apply, meromorphicSolution, ← map_mul]
  congr 1
  apply entire_ext
  intro w
  change solution a α (w + (n : ℂ) * period) = multiplier α n * solution a α w
  rw [solution_shift, mul_comm]

def deckOverBase (n : ℤ) : Meromorphic ≃ₐ[↥baseField] Meromorphic where
  __ := (deckComplex ((n : ℂ) * period)).toRingEquiv
  commutes' x := by
    apply equiv_fixes_adjoin (deckComplex ((n : ℂ) * period)) {meromorphicCoordinate} _
      x.property
    intro z hz
    rw [Set.mem_singleton_iff.mp hz, deck_period_coordinate]

end

end OMA.S_mo_19933

namespace OMA.S_mo_19933

open Set Filter Polynomial
open scoped Topology IntermediateField nonZeroDivisors

noncomputable section

theorem differentialGalois_iff (a α : ℂ)
    (σ : ↥(pvField a α) ≃ₐ[↥baseField] ↥(pvField a α)) :
    differentialGalois a α σ ↔ ∀ x, pvDerivative a α (σ x) = σ (pvDerivative a α x) := by
  constructor
  · intro h x
    exact Subtype.ext (h x (pvDerivative a α x) rfl).symm
  · intro h x y hy
    have he : y = pvDerivative a α x := Subtype.ext hy
    subst y
    exact congrArg Subtype.val (h x).symm

theorem pvGenerator_ne_zero (a α : ℂ) : pvGenerator a α ≠ 0 := by
  intro h
  exact meromorphicSolution_nonzero a α (congrArg Subtype.val h)

theorem pvDerivative_mul (a α : ℂ) (x y : ↥(pvField a α)) :
    pvDerivative a α (x * y) = x * pvDerivative a α y + y * pvDerivative a α x := by
  apply Subtype.ext
  change analyticDerivation (x.val * y.val) =
    x.val * analyticDerivation y.val + y.val * analyticDerivation x.val
  simpa only [smul_eq_mul] using analyticDerivation.leibniz x.val y.val

/-- The image of a fundamental solution under a differential base automorphism
is a nonzero constant multiple of the solution. -/
theorem differentialGalois_generator (a α : ℂ)
    (σ : ↥(pvField a α) ≃ₐ[↥baseField] ↥(pvField a α))
    (hσ : differentialGalois a α σ) :
    ∃ c : ℂ, c ≠ 0 ∧
      σ (pvGenerator a α) = algebraMap ℂ ↥(pvField a α) c * pvGenerator a α := by
  let E := ↥(pvField a α)
  let y : E := pvGenerator a α
  let D : E → E := pvDerivative a α
  let A : E := algebraMap ↥baseField E (baseCoefficient a α)
  have hy : y ≠ 0 := pvGenerator_ne_zero a α
  have hDy : D y = A * y := pvGenerator_derivative a α
  have hDσy : D (σ y) = A * σ y := by
    change pvDerivative a α (σ y) = _
    rw [(differentialGalois_iff a α σ).1 hσ y]
    change σ (D y) = _
    rw [hDy, map_mul, σ.commutes]
  let q : E := σ y / y
  have hqy : q * y = σ y := div_mul_cancel₀ _ hy
  have hsum : A * σ y = A * σ y + y * D q := calc
    A * σ y = D (σ y) := hDσy.symm
    _ = D (q * y) := congrArg D hqy.symm
    _ = q * D y + y * D q := pvDerivative_mul a α q y
    _ = A * σ y + y * D q := by rw [hDy, mul_left_comm q A y, hqy]
  have hmul : y * D q = 0 := by
    have hcancel : A * σ y + y * D q = A * σ y + 0 := by
      simpa only [add_zero] using hsum.symm
    exact add_left_cancel hcancel
  have hDq : D q = 0 := (mul_eq_zero.mp hmul).resolve_left hy
  obtain ⟨c, hc⟩ := (pv_constants a α q).mp hDq
  refine ⟨c, ?_, ?_⟩
  · intro hzero
    have hσzero : σ y = 0 := by simpa only [hc, hzero, map_zero, zero_mul] using hqy.symm
    exact hy (σ.injective (by simpa only [map_zero] using hσzero))
  · change σ y = algebraMap ℂ E c * y
    rw [← hc, hqy]

theorem mem_galoisScalars_ne_zero {a α c : ℂ} (hc : c ∈ galoisScalars a α) : c ≠ 0 := by
  rcases hc with ⟨σ, _, hσ⟩
  intro hzero
  have hy0 : σ (pvGenerator a α) = σ 0 := by
    simpa only [hzero, map_zero, zero_mul] using hσ
  exact pvGenerator_ne_zero a α (σ.injective hy0)

/-- A base-field automorphism on the Picard–Vessiot field is determined by its
value on the fundamental solution. -/
theorem pvEquiv_ext (a α : ℂ)
    (σ τ : ↥(pvField a α) ≃ₐ[↥baseField] ↥(pvField a α))
    (h : σ (pvGenerator a α) = τ (pvGenerator a α)) : σ = τ := by
  apply AlgEquiv.ext
  rintro ⟨x, hx⟩
  induction hx using IntermediateField.adjoin_induction with
  | mem z hz =>
    rw [Set.mem_singleton_iff] at hz
    subst z
    exact h
  | algebraMap b =>
    change σ (algebraMap ↥baseField ↥(pvField a α) b) =
      τ (algebraMap ↥baseField ↥(pvField a α) b)
    rw [σ.commutes, τ.commutes]
  | add y z hy hz ihy ihz =>
    change σ (⟨y, hy⟩ + ⟨z, hz⟩) = τ (⟨y, hy⟩ + ⟨z, hz⟩)
    rw [map_add, map_add, ihy, ihz]
  | inv y hy ihy =>
    change σ ((⟨y, hy⟩ : ↥(pvField a α))⁻¹) = τ ((⟨y, hy⟩ : ↥(pvField a α))⁻¹)
    rw [map_inv₀, map_inv₀, ihy]
  | mul y z hy hz ihy ihz =>
    change σ (⟨y, hy⟩ * ⟨z, hz⟩) = τ (⟨y, hy⟩ * ⟨z, hz⟩)
    rw [map_mul, map_mul, ihy, ihz]

end

end OMA.S_mo_19933

namespace OMA.S_mo_19933

open Set Polynomial
open scoped IntermediateField

noncomputable section


theorem coordinate_transcendental : Transcendental ℂ meromorphicCoordinate := by
  apply transcendental_of_infinite_orbit meromorphicCoordinate coordinate_nonzero (Complex.exp 1)
    _ (deckComplex 1) (deck_coordinate 1)
  intro i j h
  have hc : Complex.exp (1 : ℂ) ^ i = Complex.exp (1 : ℂ) ^ j :=
    (algebraMap ℂ Meromorphic).injective (by simpa only [map_pow] using h)
  have hnorm : ‖Complex.exp (1 : ℂ)‖ ^ i = ‖Complex.exp (1 : ℂ)‖ ^ j := by
    simpa only [norm_pow] using congrArg norm hc
  have hlt : 1 < ‖Complex.exp (1 : ℂ)‖ := by
    rw [Complex.norm_exp, Complex.one_re]
    simpa only [Real.exp_zero] using Real.exp_strictMono (show (0 : ℝ) < 1 from zero_lt_one)
  exact (pow_right_strictMono₀ hlt).injective hnorm

def rationalBase : RatFunc ℂ ≃ₐ[ℂ] ↥baseField :=
  RatFunc.algEquivOfTranscendental meromorphicCoordinate coordinate_transcendental

theorem rationalBase_X : rationalBase RatFunc.X = baseCoordinate := by
  apply Subtype.ext
  exact RatFunc.algEquivOfTranscendental_X _ _

theorem generator_transcendental (a α : ℂ) (hα : α.im ≠ 0) :
    Transcendental ↥baseField (meromorphicSolution a α) := by
  let q := monodromyScalar α
  have hscale : deckOverBase 1 (meromorphicSolution a α) =
      algebraMap ↥baseField Meromorphic (algebraMap ℂ ↥baseField q) *
        meromorphicSolution a α := by
    change deckComplex (((1 : ℤ) : ℂ) * period) (meromorphicSolution a α) =
      algebraMap ℂ Meromorphic q * meromorphicSolution a α
    rw [deck_period_solution]
    simp [q, multiplier, monodromyScalar, period]
  apply transcendental_of_infinite_orbit (meromorphicSolution a α)
    (meromorphicSolution_nonzero a α) (algebraMap ℂ ↥baseField q) _ (deckOverBase 1) hscale
  intro i j h
  change algebraMap ℂ Meromorphic q ^ i = algebraMap ℂ Meromorphic q ^ j at h
  have hc : q ^ i = q ^ j :=
    (algebraMap ℂ Meromorphic).injective (by simpa only [map_pow] using h)
  exact monodromyScalar_powers_injective α hα hc

set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 1000000 in
def rationalPV (a α : ℂ) (hα : α.im ≠ 0) :
    RatFunc ↥baseField ≃ₐ[↥baseField] ↥(pvField a α) :=
  RatFunc.algEquivOfTranscendental _ (generator_transcendental a α hα)

set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 1000000 in
theorem rationalPV_X (a α : ℂ) (hα : α.im ≠ 0) :
    rationalPV a α hα RatFunc.X = pvGenerator a α := by
  apply Subtype.ext
  exact RatFunc.algEquivOfTranscendental_X _ _

set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 1000000 in
def scalePV (a α : ℂ) (hα : α.im ≠ 0) (c : ℂ) (hc : c ≠ 0) :
    ↥(pvField a α) ≃ₐ[↥baseField] ↥(pvField a α) :=
  let e := rationalPV a α hα
  (e.symm.trans
    (ratFuncScaling (algebraMap ℂ ↥baseField c) ((map_ne_zero (algebraMap ℂ ↥baseField)).2 hc))).trans e

set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 1000000 in
theorem scalePV_generator (a α : ℂ) (hα : α.im ≠ 0) (c : ℂ) (hc : c ≠ 0) :
    scalePV a α hα c hc (pvGenerator a α) =
      algebraMap ℂ ↥(pvField a α) c * pvGenerator a α := by
  have he := rationalPV_X a α hα
  have hpre : (rationalPV a α hα).symm (pvGenerator a α) = RatFunc.X := by
    rw [← he, AlgEquiv.symm_apply_apply]
  change rationalPV a α hα
    (ratFuncScaling (algebraMap ℂ ↥baseField c) _
      ((rationalPV a α hα).symm (pvGenerator a α))) = _
  rw [hpre, ratFuncScaling_X, map_mul, AlgEquiv.commutes, he] <;> rfl

theorem pvDerivative_base (a α : ℂ) (b : ↥baseField) :
    pvDerivative a α (algebraMap ↥baseField ↥(pvField a α) b) =
    algebraMap ↥baseField ↥(pvField a α) ⟨analyticDerivation b,
      analyticDerivation_base b.property⟩ := rfl

theorem pvDerivative_add (a α : ℂ) (x y : ↥(pvField a α)) :
    pvDerivative a α (x + y) = pvDerivative a α x + pvDerivative a α y :=
  Subtype.ext (analyticDerivation.map_add x.val y.val)

theorem pvDerivative_inv (a α : ℂ) (x : ↥(pvField a α)) :
    pvDerivative a α x⁻¹ = -(x⁻¹ ^ 2) * pvDerivative a α x :=
  Subtype.ext (by
    change analyticDerivation x.val⁻¹ = -(x.val⁻¹ ^ 2) * analyticDerivation x.val
    simpa only [smul_eq_mul] using analyticDerivation.leibniz_inv x.val)

set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 1000000 in
theorem commute_of_scalar_generator (a α : ℂ) (c : ℂ)
    (σ : ↥(pvField a α) ≃ₐ[↥baseField] ↥(pvField a α))
    (h : σ (pvGenerator a α) = algebraMap ℂ ↥(pvField a α) c * pvGenerator a α) :
    differentialGalois a α σ := by
  apply (differentialGalois_iff a α σ).2
  intro x
  obtain ⟨x, hx⟩ := x
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst x
    change pvDerivative a α (σ (pvGenerator a α)) =
      σ (pvDerivative a α (pvGenerator a α))
    rw [h, pvDerivative_mul, (pv_constants a α _).2 ⟨c, rfl⟩, mul_zero, add_zero,
      pvGenerator_derivative, map_mul, σ.commutes, h]
    ac_rfl
  | algebraMap b =>
    change pvDerivative a α (σ (algebraMap ↥baseField ↥(pvField a α) b)) =
      σ (pvDerivative a α (algebraMap ↥baseField ↥(pvField a α) b))
    rw [σ.commutes, pvDerivative_base, σ.commutes]
  | add y z hy hz hdy hdz =>
    change pvDerivative a α (σ (⟨y,hy⟩ + ⟨z,hz⟩)) =
      σ (pvDerivative a α (⟨y,hy⟩ + ⟨z,hz⟩))
    rw [map_add, pvDerivative_add, pvDerivative_add, map_add, hdy, hdz]
  | inv y hy hdy =>
    change pvDerivative a α (σ ((⟨y,hy⟩ : ↥(pvField a α))⁻¹)) =
      σ (pvDerivative a α ((⟨y,hy⟩ : ↥(pvField a α))⁻¹))
    simp only [map_inv₀, pvDerivative_inv, map_mul, map_neg, map_pow, hdy]
  | mul y z hy hz hdy hdz =>
    change pvDerivative a α (σ (⟨y,hy⟩ * ⟨z,hz⟩)) =
      σ (pvDerivative a α (⟨y,hy⟩ * ⟨z,hz⟩))
    simp only [map_mul, pvDerivative_mul, map_add, hdy, hdz]

set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 1000000 in
theorem galoisScalars_eq (a α : ℂ) (hα : α.im ≠ 0) :
    galoisScalars a α = {c : ℂ | c ≠ 0} := by
  ext c
  constructor
  · exact mem_galoisScalars_ne_zero
  · intro hc
    exact ⟨scalePV a α hα c hc, commute_of_scalar_generator a α c _
      (scalePV_generator a α hα c hc), scalePV_generator a α hα c hc⟩

end

end OMA.S_mo_19933

namespace OMA.S_mo_19933

open Set Polynomial

noncomputable section


theorem multiplier_ne_zero (α : ℂ) (n : ℤ) : multiplier α n ≠ 0 :=
  Complex.exp_ne_zero _

theorem multiplier_nat (α : ℂ) (n : ℕ) :
    multiplier α (n : ℤ) = monodromyScalar α ^ n := by
  unfold multiplier monodromyScalar period
  rw [Int.cast_natCast, show α * ((n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) =
    (n : ℂ) * (α * (2 * (Real.pi : ℂ) * Complex.I)) by ring, Complex.exp_nat_mul]

theorem continuation_polynomial_dense (a α : ℂ) (hα : α.im ≠ 0) (w : ℂ)
    (p : Polynomial ℂ)
    (hp : ∀ c ∈ Set.range (continuationScalar a α w), p.eval c = 0) :
    p = 0 := by
  apply monodromyScalar_distinct_multiple_roots α hα 1 one_ne_zero p
  intro n
  rw [one_mul, ← multiplier_nat]
  apply hp
  rw [continuationScalars_eq]
  exact Set.mem_range_self (n : ℤ)

theorem continuation_mem_galoisScalars (a α : ℂ) (hα : α.im ≠ 0) (w : ℂ) :
    Set.range (continuationScalar a α w) ⊆ galoisScalars a α := by
  rw [continuationScalars_eq, galoisScalars_eq a α hα]
  rintro x ⟨n, rfl⟩
  exact Complex.exp_ne_zero _

set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 1000000 in
theorem period_action_corresponds (a α : ℂ) (hα : α.im ≠ 0) (n : ℤ)
    (x : ↥(pvField a α)) :
    ((scalePV a α hα (multiplier α n) (multiplier_ne_zero α n) x :
      ↥(pvField a α)) : Meromorphic) = deckOverBase n (x : Meromorphic) := by
  let f := (pvField a α).val.comp (scalePV a α hα (multiplier α n)
    (multiplier_ne_zero α n)).toAlgHom
  let g := (deckOverBase n).toAlgHom.comp (pvField a α).val
  have he : f = g := by
    apply IntermediateField.adjoin_algHom_ext ↥baseField
    intro y hy
    change y ∈ ({meromorphicSolution a α} : Set Meromorphic) at hy
    rw [Set.mem_singleton_iff] at hy
    subst y
    change ((scalePV a α hα (multiplier α n) (multiplier_ne_zero α n)
      (pvGenerator a α) : ↥(pvField a α)) : Meromorphic) =
      deckComplex ((n : ℂ) * period) (meromorphicSolution a α)
    rw [scalePV_generator, deck_period_solution]
    rfl
  exact DFunLike.congr_fun he x

end

end OMA.S_mo_19933

open OMA.S_mo_19933

theorem OMA.solution : type_of% @OMA.S_mo_19933.main := by
  intro a α ha hα
  refine ⟨base_covering, fun _ _ hz => exp_localCoordinate hz,
    fun _ _ hlo hhi => localCoordinate_exp hlo hhi, fun _ _ h => branch_solution_connection a α h,
    infinityCoefficient_inversion a α, irregular_infinity a α ha,
    ⟨rationalBase, rationalBase_X⟩, derivation_coordinate,
    fun x => analyticDerivation_base x.property,
    fun x => analyticDerivation_pv a α x.property, pvGenerator_ne_zero a α,
    derivation_solution a α, ?_, galoisScalars_eq a α hα,
    differentialGalois_generator a α, pvEquiv_ext a α, continuationScalars_eq a α,
    fun w _ _ h => continuationScalar_homotopic a α w h,
    branch_solution_shift a α, ?_, continuation_mem_galoisScalars a α hα,
    continuation_polynomial_dense a α hα⟩
  · intro x
    exact (show meromorphicD x.val = 0 ↔ pvDerivative a α x = 0 from
      ⟨fun h => Subtype.ext h, congrArg Subtype.val⟩).trans (pv_constants a α x)
  · intro n
    let σ := scalePV a α hα (multiplier α n) (multiplier_ne_zero α n)
    have hσ := scalePV_generator a α hα (multiplier α n) (multiplier_ne_zero α n)
    exact ⟨σ, commute_of_scalar_generator a α _ σ hσ, hσ,
      period_action_corresponds a α hα n⟩
