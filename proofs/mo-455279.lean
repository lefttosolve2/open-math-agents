import OMAStatements.S_mo_455279

/-!
# Rayleigh–Ritz convergence and Courant–Fischer

Project the exact ground vector in the form norm, then normalize in the
ambient norm. The error estimate applies to those approximants, so there is
no need to assume convergence of a chosen sequence of Ritz eigenvectors.
The finite-dimensional argument uses all i-dimensional constraint spaces.
-/

open Filter Set Module OMA.S_mo_455279
open scoped Topology InnerProductSpace ComplexConjugate

namespace Ritz455279

section Energy

variable {𝕜 V H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Inequality (1) does not require the trial vector to be a Ritz minimizer. -/
theorem energy_error (J : V →L[𝕜] H) {β : ℝ} (hβ : 0 < β)
    (hco : ∀ x, β * ‖J x‖ ^ 2 ≤ ‖x‖ ^ 2)
    {u : V} {E : ℝ} (hu : ‖J u‖ = 1) (he : ‖u‖ ^ 2 = E) (v : V) :
    ‖v‖ ^ 2 - E ≤ 2 * (E / Real.sqrt β) * ‖v - u‖ + ‖v - u‖ ^ 2 := by
  have hb := hco u
  rw [hu, one_pow, mul_one] at hb
  have hs : Real.sqrt β ≤ ‖u‖ := (Real.sqrt_le_iff).2 ⟨norm_nonneg _, hb⟩
  have hn : ‖u‖ ≤ E / Real.sqrt β := by
    rw [le_div_iff₀ (Real.sqrt_pos.2 hβ), ← he, sq]
    exact mul_le_mul_of_nonneg_left hs (norm_nonneg _)
  have hv : ‖v‖ ≤ ‖v - u‖ + ‖u‖ := by simpa using norm_add_le (v-u) u
  nlinarith [pow_le_pow_left₀ (norm_nonneg v) hv 2,
    mul_le_mul_of_nonneg_right hn (norm_nonneg (v-u))]

theorem trial_mono (φ : ℕ → V) : Monotone (trialSpace (𝕜 := 𝕜) φ) :=
  fun _ _ h => Submodule.span_mono (image_mono (Iic_subset_Iic.2 h))

theorem trial_fd (φ : ℕ → V) (m : ℕ) :
    FiniteDimensional 𝕜 (trialSpace (𝕜 := 𝕜) φ m) :=
  FiniteDimensional.span_of_finite 𝕜 ((finite_Iic m).image φ)

noncomputable def unitAt (J : V →L[𝕜] H) (x : V) : V :=
  ((‖J x‖⁻¹ : ℝ) : 𝕜) • x

theorem unitAt_norm (J : V →L[𝕜] H) {x : V} (hx : J x ≠ 0) :
    ‖J (unitAt J x)‖ = 1 := by
  rw [unitAt, map_smul, norm_smul, RCLike.norm_ofReal,
    abs_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]

theorem unitAt_tendsto (J : V →L[𝕜] H) {u : V} (hu : ‖J u‖ = 1)
    {x : ℕ → V} (hx : Tendsto x atTop (𝓝 u)) :
    Tendsto (fun n => unitAt J (x n)) atTop (𝓝 u) := by
  have hJ := (J.continuous.continuousAt.tendsto.comp hx).norm
  have ha : Tendsto (fun n => ((‖J (x n)‖⁻¹ : ℝ) : 𝕜)) atTop (𝓝 1) := by
    have hi := hJ.inv₀ (by rw [hu]; exact one_ne_zero)
    simpa only [Function.comp_def, hu, inv_one, RCLike.ofReal_one] using
      (RCLike.continuous_ofReal (K := 𝕜)).continuousAt.tendsto.comp hi
  simpa only [one_smul, unitAt] using ha.smul hx

theorem approx_unit (J : V →L[𝕜] H) (hJ : Function.Injective J) (φ : ℕ → V)
    (hφ : φ 0 ≠ 0) (hd : Dense (⋃ m, (trialSpace (𝕜 := 𝕜) φ m : Set V)))
    {u : V} (hu : ‖J u‖ = 1) :
    ∃ v : ℕ → V, (∀ m, v m ∈ trialSpace (𝕜 := 𝕜) φ m ∧ ‖J (v m)‖ = 1) ∧
      Tendsto v atTop (𝓝 u) := by
  let D := trialSpace (𝕜 := 𝕜) φ
  have : ∀ m, FiniteDimensional 𝕜 (D m) := trial_fd φ
  have htop : ⊤ ≤ (⨆ m, D m).topologicalClosure := by
    intro x _
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    refine closure_mono ?_ (hd x)
    exact iUnion_subset fun m _ hx => (le_iSup D m) hx
  let p := fun m => (D m).starProjection u
  have hp : Tendsto p atTop (𝓝 u) :=
    Submodule.starProjection_tendsto_self D (trial_mono φ) u htop
  have hu0 : J u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have he : ∀ᶠ m in atTop, J (p m) ≠ 0 :=
    (J.continuous.continuousAt.tendsto.comp hp).eventually (eventually_ne_nhds hu0)
  classical
  let v := fun m => if J (p m) = 0 then unitAt J (φ 0) else unitAt J (p m)
  refine ⟨v, fun m => ?_, (unitAt_tendsto J hu hp).congr' ?_⟩
  · dsimp only [v]
    split
    · exact ⟨(D m).smul_mem _ (Submodule.subset_span ⟨0, Nat.zero_le m, rfl⟩),
        unitAt_norm J (fun h => hφ (hJ (h.trans (map_zero J).symm)))⟩
    · rename_i h
      exact ⟨(D m).smul_mem _ ((D m).starProjection_apply_mem u), unitAt_norm J h⟩
  · filter_upwards [he] with m hm
    simp only [v, if_neg hm]

/-- Existence of a minimizing vector follows from finite dimensionality.
Intersect with the energy ball through one feasible point to obtain a compact set. -/
theorem attain (J : V →L[𝕜] H) (D : Submodule 𝕜 V) [FiniteDimensional 𝕜 D]
    {v : V} (hv : v ∈ D) (hunit : ‖J v‖ = 1) :
    IsLeast (energies J D) (sInf (energies J D)) := by
  let : ProperSpace D := FiniteDimensional.proper_rclike 𝕜 D
  let S := Metric.closedBall (0 : D) ‖v‖ ∩ {x : D | ‖J x‖ = 1}
  have hs : IsCompact S := (isCompact_closedBall _ _).inter_right
    (isClosed_eq (J.continuous.comp continuous_subtype_val).norm continuous_const)
  have hv' : (⟨v, hv⟩ : D) ∈ S :=
    ⟨by simp [Metric.mem_closedBall], hunit⟩
  obtain ⟨x, hx, hmin⟩ := hs.exists_isMinOn ⟨_, hv'⟩ continuous_norm.continuousOn
  have hleast : IsLeast (energies J D) (‖(x : V)‖ ^ 2) := by
    refine ⟨⟨x, x.property, hx.2, rfl⟩, ?_⟩
    rintro r ⟨y, hy, hJy, rfl⟩
    have hxy : ‖x‖ ≤ ‖y‖ := by
      by_cases h : ‖y‖ ≤ ‖v‖
      · exact hmin (show (⟨y,hy⟩ : D) ∈ S from
          ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact h, hJy⟩)
      · exact le_trans (hmin hv') (le_of_not_ge h)
    exact pow_le_pow_left₀ (norm_nonneg _) hxy 2
  rwa [hleast.csInf_eq]

theorem ground (J : V →L[𝕜] H) (hJ : Function.Injective J)
    {β : ℝ} (hβ : 0 < β) (hco : ∀ x, β * ‖J x‖ ^ 2 ≤ ‖x‖ ^ 2)
    (φ : ℕ → V) (hφ : φ 0 ≠ 0) (hd : Dense (⋃ m, (trialSpace (𝕜 := 𝕜) φ m : Set V)))
    (u : V) (E : ℝ) (hu : ‖J u‖ = 1) (he : ‖u‖ ^ 2 = E)
    (hl : ∀ x, ‖J x‖ = 1 → E ≤ ‖x‖ ^ 2) :
    let D := trialSpace (𝕜 := 𝕜) φ
    let r := fun m => sInf (energies J (D m))
    (∀ m, IsLeast (energies J (D m)) (r m)) ∧ Antitone r ∧
    (∃ v : ℕ → V, (∀ m, v m ∈ D m ∧ ‖J (v m)‖ = 1) ∧
      Tendsto v atTop (𝓝 u) ∧ Tendsto (fun m => ‖v m‖ ^ 2) atTop (𝓝 E)) ∧
    (∀ w : ℕ → V, (∀ m, w m ∈ D m ∧ ‖J (w m)‖ = 1) →
      Tendsto (fun m => ‖w m‖ ^ 2) atTop (𝓝 E) → Tendsto r atTop (𝓝 E)) ∧
    Tendsto r atTop (𝓝 E) := by
  intro D r
  obtain ⟨v,hv,ht⟩ := approx_unit J hJ φ hφ hd hu
  have hmin : ∀ m, IsLeast (energies J (D m)) (r m) := by
    intro m
    have : FiniteDimensional 𝕜 (D m) := trial_fd φ m
    exact attain J (D m) (hv m).1 (hv m).2
  have hlo : ∀ m, E ≤ r m := by
    intro m
    obtain ⟨x,_,hx,heq⟩ := (hmin m).1
    exact heq ▸ hl x hx
  have hanti : Antitone r := by
    intro m n hmn
    obtain ⟨x,hx,hux,heq⟩ := (hmin m).1
    exact (hmin n).2 ⟨x, trial_mono φ hmn hx, hux, heq⟩
  have hvE : Tendsto (fun m => ‖v m‖ ^ 2) atTop (𝓝 E) := by
    have hδ : Tendsto (fun m => ‖v m - u‖) atTop (𝓝 0) := by
      simpa using (ht.sub (tendsto_const_nhds (x := u))).norm
    have ht' : Tendsto (fun m => E + 2 * (E / Real.sqrt β) * ‖v m-u‖ + ‖v m-u‖^2)
        atTop (𝓝 E) := by
      simpa using (tendsto_const_nhds (x := E) |>.add
        (hδ.const_mul (2 * (E / Real.sqrt β)))).add (hδ.pow 2)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
      (fun m => hl (v m) (hv m).2) (fun m => by linarith [energy_error J hβ hco hu he (v m)])
  have squeeze : ∀ w : ℕ → V, (∀ m, w m ∈ D m ∧ ‖J (w m)‖ = 1) →
      Tendsto (fun m => ‖w m‖ ^ 2) atTop (𝓝 E) → Tendsto r atTop (𝓝 E) := by
    intro w hw hwE
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hwE hlo
      (fun m => (hmin m).2 ⟨w m, (hw m).1, (hw m).2, rfl⟩)
  exact ⟨hmin,hanti,⟨v,hv,ht,hvE⟩,squeeze,squeeze v hv hvE⟩

end Energy

section Spectrum

variable {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  {n : ℕ}

theorem rank_span (b : OrthonormalBasis (Fin n) 𝕜 F) (s : Set (Fin n)) [Fintype s] :
    finrank 𝕜 (Submodule.span 𝕜 (b '' s)) = Fintype.card s := by
  rw [Set.image_eq_range]
  exact finrank_span_eq_card (b.orthonormal.linearIndependent.comp
    (fun i : s => i.val) Subtype.val_injective)

theorem orth_outside (b : OrthonormalBasis (Fin n) 𝕜 F) {s : Set (Fin n)}
    {j : Fin n} (hj : j ∉ s) : b j ∈ (Submodule.span 𝕜 (b '' s))ᗮ := by
  have hs : Submodule.span 𝕜 (b '' s) ≤ (𝕜 ∙ b j)ᗮ := by
    apply Submodule.span_le.2
    rintro _ ⟨k,hk,rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.2
      (b.inner_eq_zero (fun h => hj (h.symm ▸ hk)))
  exact (Submodule.mem_orthogonal' _ _).2
    (fun _ hx => Submodule.mem_orthogonal_singleton_iff_inner_right.1 (hs hx))

/-- In the Ritz eigenbasis the expectation is a weighted sum of eigenvalues. -/
theorem spectral_sum (b : OrthonormalBasis (Fin n) 𝕜 F) (A : F →ₗ[𝕜] F)
    (e : Fin n → ℝ) (hA : ∀ j, A (b j) = (e j : 𝕜) • b j) (x : F) :
    RCLike.re ⟪x, A x⟫_𝕜 = ∑ j, e j * ‖⟪b j, x⟫_𝕜‖ ^ 2 := by
  have hex : A x = ∑ j, ⟪b j, x⟫_𝕜 • ((e j : 𝕜) • b j) := by
    conv_lhs => rw [← b.sum_repr' x]
    rw [map_sum]
    simp_rw [map_smul, hA]
  rw [hex, inner_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_right, inner_smul_right, ← inner_conj_symm x (b j), mul_left_comm,
    RCLike.mul_conj, RCLike.re_ofReal_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]

theorem lower_min (b : OrthonormalBasis (Fin n) 𝕜 F) (A : F →ₗ[𝕜] F)
    (e : Fin n → ℝ) (he : Monotone e) (hA : ∀ j, A (b j) = (e j : 𝕜) • b j)
    (i : Fin n) : IsLeast (constrained A (earlier b i)) (e i) := by
  constructor
  · refine ⟨b i, orth_outside b (show i ∉ Iio i by simp), b.norm_eq_one i, ?_⟩
    rw [hA, inner_smul_right, b.inner_eq_one, mul_one, RCLike.ofReal_re]
  · rintro _ ⟨x,hx,hunit,rfl⟩
    rw [spectral_sum b A e hA]
    calc
      e i = ∑ j, e i * ‖⟪b j, x⟫_𝕜‖ ^ 2 := by
        rw [← Finset.mul_sum, b.sum_sq_norm_inner_right, hunit, one_pow, mul_one]
      _ ≤ _ := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases h : j < i
        · have hz := (Submodule.mem_orthogonal _ _).1 hx (b j)
            (Submodule.subset_span ⟨j, h, rfl⟩)
          simp [hz]
        · exact mul_le_mul_of_nonneg_right (he (le_of_not_gt h)) (sq_nonneg _)

variable [FiniteDimensional 𝕜 F]

/-- The span through index i has dimension i+1. One nonzero vector survives
any i orthogonality constraints, even when eigenvalues are repeated. -/
theorem common_unit (b : OrthonormalBasis (Fin n) 𝕜 F) (i : Fin n)
    (W : Submodule 𝕜 F) (hw : finrank 𝕜 W = i.val) :
    ∃ x ∈ Wᗮ, ‖x‖ = 1 ∧ x ∈ Submodule.span 𝕜 (b '' Iic i) := by
  let L := Submodule.span 𝕜 (b '' Iic i)
  have hr : finrank 𝕜 L = i.val + 1 := by
    unfold L
    rw [rank_span b (Iic i), Fintype.card_Iic, Fin.card_Iic]
  have hi : Wᗮ ⊓ L ≠ ⊥ := by
    intro h
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq Wᗮ L
    rw [h, finrank_bot] at hsum
    have hw' := W.finrank_add_finrank_orthogonal
    have hle := (Wᗮ ⊔ L).finrank_le
    omega
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hi
  refine ⟨((‖x‖⁻¹ : ℝ) : 𝕜) • x, Wᗮ.smul_mem _ hx.1, ?_, L.smul_mem _ hx.2⟩
  rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hne)]

theorem upper_witness (b : OrthonormalBasis (Fin n) 𝕜 F) (A : F →ₗ[𝕜] F)
    (e : Fin n → ℝ) (he : Monotone e) (hA : ∀ j, A (b j) = (e j : 𝕜) • b j)
    (i : Fin n) (W : Submodule 𝕜 F) (hw : finrank 𝕜 W = i.val) :
    ∃ x ∈ Wᗮ, ‖x‖ = 1 ∧ RCLike.re ⟪x, A x⟫_𝕜 ≤ e i := by
  obtain ⟨x,hx,h1,hl⟩ := common_unit b i W hw
  refine ⟨x,hx,h1,?_⟩
  rw [spectral_sum b A e hA]
  calc
    _ ≤ ∑ j, e i * ‖⟪b j, x⟫_𝕜‖ ^ 2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases h : j ≤ i
      · exact mul_le_mul_of_nonneg_right (he h) (sq_nonneg _)
      · have hb := orth_outside b (s := Iic i) (j := j) (by simpa using h)
        have hz := (Submodule.mem_orthogonal' _ _).1 hb x hl
        simp [hz]
    _ = e i := by rw [← Finset.mul_sum, b.sum_sq_norm_inner_right, h1, one_pow, mul_one]

theorem constrained_min (A : F →ₗ[𝕜] F) (W : Submodule 𝕜 F)
    {x : F} (hx : x ∈ Wᗮ) (hx1 : ‖x‖ = 1) :
    IsLeast (constrained A W) (sInf (constrained A W)) := by
  let : ProperSpace F := FiniteDimensional.proper_rclike 𝕜 F
  let S := Metric.sphere (0 : F) 1 ∩ (Wᗮ : Set F)
  have hs : IsCompact S := (isCompact_sphere _ _).inter_right W.isClosed_orthogonal
  have hx' : x ∈ S := ⟨by simpa [Metric.mem_sphere] using hx1, hx⟩
  have hc : Continuous (fun y => RCLike.re ⟪y, A y⟫_𝕜) :=
    RCLike.continuous_re.comp (continuous_id.inner A.continuous_of_finiteDimensional)
  obtain ⟨y,hy,hmin⟩ := hs.exists_isMinOn ⟨x,hx'⟩ hc.continuousOn
  have hh : IsLeast (constrained A W) (RCLike.re ⟪y, A y⟫_𝕜) := by
    refine ⟨⟨y, hy.2, by simpa [Metric.mem_sphere] using hy.1, rfl⟩, ?_⟩
    rintro _ ⟨z,hz,h1,rfl⟩
    exact hmin (show z ∈ S from ⟨by simpa [Metric.mem_sphere] using h1, hz⟩)
  rwa [hh.csInf_eq]

theorem courant_fischer (b : OrthonormalBasis (Fin n) 𝕜 F) (A : F →ₗ[𝕜] F)
    (e : Fin n → ℝ) (he : Monotone e) (hA : ∀ j, A (b j) = (e j : 𝕜) • b j)
    (i : Fin n) :
    finrank 𝕜 (earlier b i) = i.val ∧
    IsLeast (constrained A (earlier b i)) (e i) ∧
    (∀ W : Submodule 𝕜 F, finrank 𝕜 W = i.val →
      IsLeast (constrained A W) (sInf (constrained A W))) ∧
    IsGreatest {r | ∃ W : Submodule 𝕜 F, finrank 𝕜 W = i.val ∧
      sInf (constrained A W) = r} (e i) := by
  have hr : finrank 𝕜 (earlier b i) = i.val := by
    rw [earlier, rank_span b (Iio i), Fintype.card_Iio, Fin.card_Iio]
  have hmin := lower_min b A e he hA i
  have hwmin : ∀ W : Submodule 𝕜 F, finrank 𝕜 W = i.val →
      IsLeast (constrained A W) (sInf (constrained A W)) := by
    intro W hW
    obtain ⟨x,hx,h1,_⟩ := common_unit b i W hW
    exact constrained_min A W hx h1
  refine ⟨hr,hmin,hwmin,⟨earlier b i,hr,hmin.csInf_eq⟩,?_⟩
  rintro _ ⟨W,hW,rfl⟩
  obtain ⟨x,hx,h1,hle⟩ := upper_witness b A e he hA i W hW
  exact le_trans ((hwmin W hW).2 ⟨x,hx,h1,rfl⟩) hle

end Spectrum

end Ritz455279

open Ritz455279

theorem OMA.solution : type_of% @OMA.S_mo_455279.main := by
  constructor
  · intro 𝕜 V H _ _ _ _ _ _ _ J hJ β hβ hco u E hu he
    refine ⟨energy_error J hβ hco hu he, ?_⟩
    intro hl φ hφ hd
    exact ground J hJ hβ hco φ hφ hd u E hu he hl
  · intro 𝕜 F _ _ _ _ n b A e he hA i
    exact courant_fischer b A e he hA i
