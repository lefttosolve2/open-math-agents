import OMAReductions.R_wp_spectral_gap_conjecture_R1

namespace OMA.R_wp_spectral_gap_conjecture_R1_H1_R1

open MeasureTheory OMA.S_wp_spectral_gap_conjecture

noncomputable section

local instance : MeasurableSpace SU2 := borel SU2

local instance : BorelSpace SU2 := ⟨rfl⟩

-- Compactness follows the argument in the parent reduction by @perturbedmuffin.
private theorem compact_su2 : CompactSpace SU2 := by
  apply isCompact_iff_compactSpace.mp
  have hclosed : IsClosed (SU2 : Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
    change IsClosed ((Matrix.unitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ)) ∩
      (fun A : Matrix (Fin 2) (Fin 2) ℂ => A.det) ⁻¹' {1})
    exact isClosed_unitary.inter (isClosed_singleton.preimage (by fun_prop))
  apply (isCompact_closedBall (0 : ℂ) 1).matrix.of_isClosed_subset hclosed
  intro A hA i j
  rw [Metric.mem_closedBall, dist_zero_right]
  have hu := Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp hA).1
  have hrow := congrArg (fun B : Matrix (Fin 2) (Fin 2) ℂ => B i i) hu
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.one_apply_eq, Fin.sum_univ_two] at hrow
  have hnorm : ‖A i 0‖ ^ 2 + ‖A i 1‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    apply Complex.ofReal_inj.mp
    simpa only [Complex.ofReal_add, Complex.ofReal_one, ← Complex.mul_conj, starRingEnd_apply]
      using hrow
  fin_cases j
  · change ‖A i 0‖ ≤ 1
    nlinarith [sq_nonneg ‖A i 1‖, norm_nonneg (A i 0)]
  · change ‖A i 1‖ ≤ 1
    nlinarith [sq_nonneg ‖A i 0‖, norm_nonneg (A i 1)]

local instance : CompactSpace SU2 := compact_su2

private theorem continuous_integral (μ : Measure SU2) [IsFiniteMeasure μ] :
    Continuous (fun f : ContinuousMap SU2 ℝ => ∫ x, f x ∂μ) := by
  let I : ContinuousMap SU2 ℝ →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun := fun f => ∫ x, f x ∂μ
      map_add' := fun f g => integral_add
        (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f))
        (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g))
      map_smul' := fun r f => by simpa using integral_smul r (⇑f) }
    (μ.real Set.univ) (fun f => by
      rw [mul_comm]
      exact norm_integral_le_of_norm_le_const (.of_forall f.norm_coe_le_norm))
  exact I.continuous

private theorem bound_mono {μ : Measure SU2} {U : Fin 2 → SU2} {a b : ℝ}
    {f : ContinuousMap SU2 ℝ} (hab : a ≤ b)
    (hb : b * (∫ x, (f x) ^ 2 ∂μ) ≤ ∑ j, ∫ x, (f (U j * x) - f x) ^ 2 ∂μ) :
    a * (∫ x, (f x) ^ 2 ∂μ) ≤ ∑ j, ∫ x, (f (U j * x) - f x) ^ 2 ∂μ :=
  (mul_le_mul_of_nonneg_right hab (integral_nonneg fun x => sq_nonneg (f x))).trans hb

private theorem continuous_energy (μ : Measure SU2) [IsFiniteMeasure μ] (U : Fin 2 → SU2) :
    Continuous (fun f : ContinuousMap SU2 ℝ =>
      ∑ j, ∫ x, (f (U j * x) - f x) ^ 2 ∂μ) := by
  let T (j : Fin 2) : ContinuousMap SU2 SU2 := ⟨fun x => U j * x, by fun_prop⟩
  apply continuous_finsetSum
  intro j _
  change Continuous (fun f : ContinuousMap SU2 ℝ => ∫ x, ((f.comp (T j) - f) ^ 2) x ∂μ)
  exact (continuous_integral μ).comp
    (((ContinuousMap.compCLM ℝ ℝ (T j)).continuous.sub continuous_id).pow 2)

private theorem energy_smul (μ : Measure SU2) (U : Fin 2 → SU2) (c : ℝ)
    (f : ContinuousMap SU2 ℝ) :
    let E (g : ContinuousMap SU2 ℝ) := ∑ j, ∫ x, (g (U j * x) - g x) ^ 2 ∂μ
    E (c • f) = c ^ 2 * E f := by
  dsimp only
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← integral_const_mul]
  congr 1
  funext x
  simp only [ContinuousMap.smul_apply, smul_eq_mul]
  ring

private theorem energy_pos_of_dense (μ : Measure SU2) [IsProbabilityMeasure μ]
    [μ.IsOpenPosMeasure] (U : Fin 2 → SU2) (hU : Dense (Subgroup.closure (Set.range U) : Set SU2))
    (f : ContinuousMap SU2 ℝ) (hf : (∫ x, f x ∂μ) = 0) (hne : f ≠ 0) :
    0 < ∑ j, ∫ x, (f (U j * x) - f x) ^ 2 ∂μ := by
  let stabilizer : Subgroup SU2 := {
    carrier := {u | ∀ x, f (u * x) = f x}
    one_mem' := fun x => by simp
    mul_mem' := fun ha hb x => by rw [mul_assoc, ha, hb]
    inv_mem' := fun {u} hu x => by simpa using (hu (u⁻¹ * x)).symm }
  have hclosed : IsClosed (stabilizer : Set SU2) := by
    change IsClosed {u | ∀ x : SU2, f (u * x) = f x}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_eq
      (f.continuous.comp (continuous_id.mul continuous_const)) continuous_const
  by_contra! hE
  have hnonneg (j : Fin 2) : 0 ≤ ∫ x, (f (U j * x) - f x) ^ 2 ∂μ :=
    integral_nonneg fun _ => sq_nonneg _
  have hgen : Set.range U ⊆ stabilizer := by
    rintro _ ⟨j, rfl⟩ x
    let g : SU2 → ℝ := fun y => (f (U j * y) - f y) ^ 2
    have hg : Continuous g := by dsimp [g]; fun_prop
    by_contra hnx
    have hpos : 0 < ∫ x, g x ∂μ :=
      integral_pos_of_integrable_nonneg_nonzero hg
        (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g))
        (fun _ => sq_nonneg _) (pow_ne_zero _ (sub_ne_zero.mpr hnx))
    exact hpos.not_ge ((Finset.single_le_sum (fun i _ => hnonneg i)
      (Finset.mem_univ j)).trans hE)
  have hsub : Subgroup.closure (Set.range U) ≤ stabilizer := by
    rwa [Subgroup.closure_le]
  have hclosure := closure_minimal hsub hclosed
  rw [hU.closure_eq] at hclosure
  have hconst (x : SU2) : f x = f 1 := by
    have hx : x ∈ stabilizer := hclosure (Set.mem_univ x)
    simpa using hx 1
  have hf1 : f 1 = 0 := by
    rw [integral_eq_const (.of_forall hconst)] at hf
    exact hf
  exact hne (ContinuousMap.ext fun x => (hconst x).trans hf1)

private theorem gap_on_finite_block (μ : Measure SU2) [IsProbabilityMeasure μ]
    (U : Fin 2 → SU2) (V : Submodule ℝ (ContinuousMap SU2 ℝ)) [FiniteDimensional ℝ V]
    (hpos : ∀ f ∈ V, f ≠ 0 → 0 < ∑ j, ∫ x, (f (U j * x) - f x) ^ 2 ∂μ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f ∈ V,
      δ * (∫ x, (f x) ^ 2 ∂μ) ≤ ∑ j, ∫ x, (f (U j * x) - f x) ^ 2 ∂μ := by
  obtain ⟨δ, hδ, hunit⟩ := (isCompact_sphere (0 : V) 1).exists_forall_le'
    ((continuous_energy μ U).comp continuous_subtype_val).continuousOn (a := 0) (by
      intro f hf
      have hf1 := mem_sphere_zero_iff_norm.mp hf
      exact hpos f f.property (by
        intro hzero
        have : f = 0 := Subtype.ext hzero
        simp [this] at hf1))
  refine ⟨δ, hδ, fun f hf => ?_⟩
  by_cases hzero : f = 0
  · subst f
    simp
  have hn : 0 < ‖f‖ := norm_pos_iff.mpr hzero
  let g : V := ⟨‖f‖⁻¹ • f, V.smul_mem _ hf⟩
  have hg : g ∈ Metric.sphere (0 : V) 1 := by
    rw [mem_sphere_zero_iff_norm]
    change ‖‖f‖⁻¹ • f‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
  have hδE := hunit g hg
  have hscale := energy_smul μ U ‖f‖⁻¹ f
  dsimp only at hscale
  change δ ≤ ∑ j, ∫ x, ((‖f‖⁻¹ • f) (U j * x) - (‖f‖⁻¹ • f) x) ^ 2 ∂μ at hδE
  rw [hscale] at hδE
  have hQ : (∫ x, (f x) ^ 2 ∂μ) ≤ ‖f‖ ^ 2 := by
    calc
      _ ≤ ∫ _ : SU2, ‖f‖ ^ 2 ∂μ := integral_mono
        ((f.continuous.pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)) (integrable_const _)
        (fun x => by
          change (f x) ^ 2 ≤ ‖f‖ ^ 2
          rw [← sq_abs (f x)]
          exact pow_le_pow_left₀ (abs_nonneg _) (f.norm_coe_le_norm x) 2)
      _ = _ := by simp
  have hδnorm : δ * ‖f‖ ^ 2 ≤ ∑ j, ∫ x, (f (U j * x) - f x) ^ 2 ∂μ := by
    rw [inv_pow, inv_mul_eq_div] at hδE
    exact (le_div_iff₀ (sq_pos_of_pos hn)).mp hδE
  exact (mul_le_mul_of_nonneg_left hQ hδ.le).trans hδnorm

private theorem gap_on_initial_blocks (μ : Measure SU2) [IsProbabilityMeasure μ]
    [μ.IsOpenPosMeasure] (U : Fin 2 → SU2) (hU : Dense (Subgroup.closure (Set.range U) : Set SU2))
    (V : ℕ → Submodule ℝ (ContinuousMap SU2 ℝ)) (N : ℕ)
    (hfin : ∀ k < N, FiniteDimensional ℝ (V k))
    (hmean : ∀ k < N, ∀ f ∈ V k, (∫ x, f x ∂μ) = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k < N, ∀ f ∈ V k,
      δ * (∫ x, (f x) ^ 2 ∂μ) ≤ ∑ j, ∫ x, (f (U j * x) - f x) ^ 2 ∂μ := by
  induction N with
  | zero => exact ⟨1, zero_lt_one, fun k hk => (Nat.not_lt_zero k hk).elim⟩
  | succ n ih =>
      obtain ⟨a, ha, haBound⟩ := ih
        (fun k hk => hfin k (Nat.lt_succ_of_lt hk))
        (fun k hk => hmean k (Nat.lt_succ_of_lt hk))
      let _ : FiniteDimensional ℝ (V n) := hfin n (Nat.lt_succ_self n)
      obtain ⟨b, hb, hbBound⟩ := gap_on_finite_block μ U (V n) fun f hf =>
        energy_pos_of_dense μ U hU f (hmean n (Nat.lt_succ_self n) f hf)
      refine ⟨min a b, lt_min ha hb, fun k hk f hf => ?_⟩
      rcases (Nat.lt_succ_iff.mp hk).lt_or_eq with hkn | rfl
      · exact bound_mono (min_le_left _ _) (haBound k hkn f hf)
      · exact bound_mono (min_le_right _ _) (hbBound f hf)

private theorem bound_of_dense_block_sums (μ : Measure SU2) [IsFiniteMeasure μ]
    (V : ℕ → Submodule ℝ (ContinuousMap SU2 ℝ)) (U : Fin 2 → SU2) (δ : ℝ) :
    let M (f : ContinuousMap SU2 ℝ) := ∫ x, (f x) ^ 2 ∂μ
    let E (f : ContinuousMap SU2 ℝ) := ∑ j, ∫ x, (f (U j * x) - f x) ^ 2 ∂μ
    let S : Set (ContinuousMap SU2 ℝ) := {f | ∃ (s : Finset ℕ) (g : ℕ → ContinuousMap SU2 ℝ),
      (∀ k ∈ s, g k ∈ V k) ∧ f = ∑ k ∈ s, g k}
    (∀ (s : Finset ℕ) (g : ℕ → ContinuousMap SU2 ℝ), (∀ k ∈ s, g k ∈ V k) →
      M (∑ k ∈ s, g k) = ∑ k ∈ s, M (g k)) →
    (∀ (s : Finset ℕ) (g : ℕ → ContinuousMap SU2 ℝ), (∀ k ∈ s, g k ∈ V k) →
      E (∑ k ∈ s, g k) = ∑ k ∈ s, E (g k)) →
    (∀ k f, f ∈ V k → δ * M f ≤ E f) →
    ∀ f ∈ closure S, δ * M f ≤ E f := by
  intro M E S hmassSum henergySum hblock f hf
  have hmass : Continuous M := (continuous_integral μ).comp (continuous_id.pow 2)
  have hclosed : IsClosed {g | δ * M g ≤ E g} :=
    isClosed_le (continuous_const.mul hmass) (continuous_energy μ U)
  have hsum : S ⊆ {g | δ * M g ≤ E g} := by
    rintro _ ⟨s, g, hg, rfl⟩
    change δ * M (∑ k ∈ s, g k) ≤ E (∑ k ∈ s, g k)
    rw [hmassSum s g hg, henergySum s g hg, Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk => hblock k (g k) (hg k hk)
  exact closure_minimal hsum hclosed hf

/-- Almost every pair generates a dense subgroup of `SU(2)`. -/
def H1 : Prop :=
  ∀ μ : Measure SU2, μ.IsHaarMeasure → IsProbabilityMeasure μ →
    ∀ᵐ U ∂(Measure.pi (fun _ : Fin 2 => μ)),
      Dense (Subgroup.closure (Set.range U) : Set SU2)

/-- A resolution into finite-dimensional mean-zero blocks with a uniform gap
on the tail for a positive-measure set of pairs. The two sum identities
express orthogonality for mass and energy. -/
def H2 : Prop :=
  ∀ μ : Measure SU2, μ.IsHaarMeasure → IsProbabilityMeasure μ →
    let M (f : ContinuousMap SU2 ℝ) := ∫ x, (f x) ^ 2 ∂μ
    let E (U : Fin 2 → SU2) (f : ContinuousMap SU2 ℝ) :=
      ∑ j, ∫ x, (f (U j * x) - f x) ^ 2 ∂μ
    ∃ V : ℕ → Submodule ℝ (ContinuousMap SU2 ℝ),
      (∀ k, FiniteDimensional ℝ (V k)) ∧
      (∀ k f, f ∈ V k → (∫ x, f x ∂μ) = 0) ∧
      (∀ (s : Finset ℕ) (g : ℕ → ContinuousMap SU2 ℝ), (∀ k ∈ s, g k ∈ V k) →
        M (∑ k ∈ s, g k) = ∑ k ∈ s, M (g k)) ∧
      (∀ U (s : Finset ℕ) (g : ℕ → ContinuousMap SU2 ℝ), (∀ k ∈ s, g k ∈ V k) →
        E U (∑ k ∈ s, g k) = ∑ k ∈ s, E U (g k)) ∧
      (∀ f : ContinuousMap SU2 ℝ, (∫ x, f x ∂μ) = 0 →
        f ∈ closure {f | ∃ (s : Finset ℕ) (g : ℕ → ContinuousMap SU2 ℝ),
          (∀ k ∈ s, g k ∈ V k) ∧ f = ∑ k ∈ s, g k}) ∧
      ∃ N : ℕ, ∃ δ : ℝ, 0 < δ ∧
        0 < (Measure.pi (fun _ : Fin 2 => μ)) {U | ∀ k ≥ N, ∀ f, f ∈ V k → δ * M f ≤ E U f}

theorem main : H1 → H2 → OMA.R_wp_spectral_gap_conjecture_R1.H1 := by
  intro h1 h2 μ hHaar hProb
  obtain ⟨V, hfin, hmean, hmassSum, henergySum, hdense, N, δ, hδ, hhigh⟩ := h2 μ hHaar hProb
  let _ : μ.IsHaarMeasure := hHaar
  let _ : IsProbabilityMeasure μ := hProb
  let Bound (U : Fin 2 → SU2) (d : ℝ) (f : ContinuousMap SU2 ℝ) :=
    d * (∫ x, (f x) ^ 2 ∂μ) ≤ ∑ j, ∫ x, (f (U j * x) - f x) ^ 2 ∂μ
  have hlow : ∀ᵐ U ∂(Measure.pi (fun _ : Fin 2 => μ)),
      ∃ d : ℝ, 0 < d ∧ ∀ k < N, ∀ f, f ∈ V k → Bound U d f := by
    filter_upwards [h1 μ hHaar hProb] with U hU
    exact gap_on_initial_blocks μ U hU V N (fun k _ => hfin k) (fun k _ => hmean k)
  let P := Measure.pi (fun _ : Fin 2 => μ)
  let High : Set (Fin 2 → SU2) := {U | ∀ k ≥ N, ∀ f, f ∈ V k → Bound U δ f}
  let Low : Set (Fin 2 → SU2) :=
    {U | ∃ d : ℝ, 0 < d ∧ ∀ k < N, ∀ f, f ∈ V k → Bound U d f}
  have heq : (High ∩ Low : Set (Fin 2 → SU2)) =ᵐ[P] High := by
    filter_upwards [hlow] with U hU
    exact propext ⟨And.left, fun h => ⟨h, hU⟩⟩
  have hsubset : High ∩ Low ⊆ {U | HasSpectralGap μ U} := by
    rintro U ⟨hUhigh, hUlow⟩
    obtain ⟨d, hd, hUlow⟩ := hUlow
    refine ⟨min δ d, lt_min hδ hd, fun f hf =>
      bound_of_dense_block_sums μ V U (min δ d) hmassSum (henergySum U) ?_ f (hdense f hf)⟩
    intro k g hg
    rcases lt_or_ge k N with hk | hk
    · exact bound_mono (min_le_right _ _) (hUlow k hk g hg)
    · exact bound_mono (min_le_left _ _) (hUhigh k hk g hg)
  calc
    0 < P High := hhigh
    _ = P (High ∩ Low) := (measure_congr heq).symm
    _ ≤ P {U | HasSpectralGap μ U} := measure_mono hsubset

end

end OMA.R_wp_spectral_gap_conjecture_R1_H1_R1
