import OMAStatements.S_mo_476168

open MeasureTheory ProbabilityTheory Set OMA.S_mo_476168
open scoped ENNReal NNReal

namespace OMA.R_mo_476168_R1

private theorem X_meas {Ω : Type} [MeasurableSpace Ω] (σ : ℝ → ℝ) (hσ : Measurable σ)
    (Y : ℕ → Ω → ℝ) (hY : ∀ j, Measurable (Y j)) (n : ℕ) : Measurable (X σ Y n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact ih.add ((hσ.comp ih).mul (hY _))

theorem X_aemeas {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (σ : ℝ → ℝ) (hσ : Measurable σ)
    (Y : ℕ → Ω → ℝ) (hY : ∀ j, AEMeasurable (Y j) μ) (n : ℕ) : AEMeasurable (X σ Y n) μ := by
  induction n with
  | zero => exact aemeasurable_const
  | succ n ih => exact ih.add ((hσ.comp_aemeasurable ih).mul (hY _))

private theorem X_eval {A B : Type} (σ : ℝ → ℝ) (U : ℕ → A → ℝ) (V : ℕ → B → ℝ)
    (a : A) (b : B) (n : ℕ) (h : ∀ j ≤ n, U j a = V j b) : X σ U n a = X σ V n b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [X, ih (fun j hj => h j (by omega)), h (n + 1) (by omega)]

theorem X_indep_next {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (σ : ℝ → ℝ)
    (hσ : Measurable σ) (Y : ℕ → Ω → ℝ) (hind : iIndepFun Y μ)
    (hY : ∀ j, AEMeasurable (Y j) μ) (n : ℕ) : IndepFun (X σ Y n) (Y (n+1)) μ := by
  let S := Finset.range (n+1)
  let T : Finset ℕ := {n+1}
  let U (j : ℕ) (y : S → ℝ) := if hj : j ∈ S then y ⟨j, hj⟩ else 0
  have hU (j : ℕ) : Measurable (U j) := by
    unfold U
    split <;> first | apply measurable_pi_apply | exact measurable_const
  have hdis : Disjoint S T := by simp [S,T]
  have hv := hind.indepFun_finset₀ S T hdis hY
  let k : T := ⟨n+1, by simp [T]⟩
  have hh := hv.comp (X_meas σ hσ U hU n) (measurable_pi_apply k)
  have hx : (fun ω : Ω => X σ U n (fun i : S => Y i ω)) = X σ Y n := by
    funext ω
    apply X_eval
    intro i hi
    have hi' : i ∈ S := Finset.mem_range.mpr (by omega)
    simp [U,hi']
  change IndepFun (fun ω : Ω => X σ U n (fun i : S => Y i ω)) (Y (n+1)) μ at hh
  simpa only [hx] using hh

private theorem law_iterate {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (σ : ℝ → ℝ) (hσ : Measurable σ)
    (Y : ℕ → Ω → ℝ) (hind : iIndepFun Y μ) (hlaw : ∀ j, μ.map (Y j) = gaussianReal 0 1)
    (n : ℕ) : μ.map (X σ Y n) =
      (fun ν : Measure ℝ => (ν.prod (gaussianReal 0 1)).map
        (fun p : ℝ × ℝ => p.1 + σ p.1 * p.2))^[n] (Measure.dirac 0) := by
  have hY (j : ℕ) : AEMeasurable (Y j) μ := by
    apply AEMeasurable.of_map_ne_zero
    rw [hlaw]
    exact NeZero.ne _
  induction n with
  | zero => simp [X, Measure.map_const]
  | succ n ih =>
    have hpair := (X_indep_next σ hσ Y hind hY n).map_prod_eq_prod_map_map
      (X_aemeas σ hσ Y hY n) (hY _)
    rw [Function.iterate_succ_apply', ← ih, ← hlaw (n+1), ← hpair]
    let step (p : ℝ × ℝ) := p.1 + σ p.1 * p.2
    have hstep : Measurable step := measurable_fst.add ((hσ.comp measurable_fst).mul measurable_snd)
    exact (AEMeasurable.map_map_of_aemeasurable hstep.aemeasurable
      ((X_aemeas σ hσ Y hY n).prodMk (hY _))).symm

/-- Uniform comparability of an invariant measure with Lebesgue measure. -/
def H1 : Prop :=
  ∃ L : ℝ≥0, 0 < L ∧ ∀ σ : ℝ → ℝ, Measurable σ → (∀ x, σ x ∈ Icc (1 : ℝ) 2) →
    ∃ π : Measure ℝ, π ≤ (L : ℝ≥0∞) • volume ∧ volume ≤ (L : ℝ≥0∞) • π ∧
      (π.prod (gaussianReal 0 1)).map (fun p : ℝ × ℝ => p.1 + σ p.1 * p.2) = π

/-- Gaussian smoothing with any uniformly comparable invariant measure, from every starting point. -/
def H2 : Prop :=
  ∀ L : ℝ≥0, 0 < L → ∃ C : ℝ, ∀ σ : ℝ → ℝ, Measurable σ →
    (∀ x, σ x ∈ Icc (1 : ℝ) 2) → ∀ π : Measure ℝ,
    let T := fun ν : Measure ℝ => (ν.prod (gaussianReal 0 1)).map
      (fun p : ℝ × ℝ => p.1 + σ p.1 * p.2)
    π ≤ (L : ℝ≥0∞) • volume → volume ≤ (L : ℝ≥0∞) • π → T π = π →
    ∀ (a y r : ℝ) (n : ℕ), 0 < r → 1 ≤ n →
      T^[n] (Measure.dirac a) (Icc (y-r) (y+r)) ≤ ENNReal.ofReal (C*r / Real.sqrt n)

theorem main : H1 → H2 → type_of% @OMA.S_mo_476168.main := by
  intro hinv hnash
  obtain ⟨L, hL, hpi⟩ := hinv
  obtain ⟨C, hC⟩ := hnash L hL
  refine ⟨C, ?_⟩
  intro Ω _ _ Y hi hy σ hσ hr n hn
  obtain ⟨π, hu, hl, hstat⟩ := hpi σ hσ hr
  have hb := hC σ hσ hr π hu hl hstat 0 0 1 n zero_lt_one hn
  rw [← law_iterate volume σ hσ Y hi hy n] at hb
  have hY (j : ℕ) : AEMeasurable (Y j) volume := by
    apply AEMeasurable.of_map_ne_zero
    rw [hy]
    exact NeZero.ne _
  rw [Measure.map_apply_of_aemeasurable (X_aemeas σ hσ Y hY n) measurableSet_Icc] at hb
  simpa [Set.preimage, Set.Icc] using hb

end OMA.R_mo_476168_R1
