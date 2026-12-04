import OMAStatements.S_mo_492357

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter Set
open scoped ProbabilityTheory unitInterval

set_option maxHeartbeats 1000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_492357.main) := by
  intro h
  let Ω := ℕ → Bool
  let p : I := ⟨1 / 2, by constructor <;> norm_num⟩
  let ν := bernoulliMeasure true false p
  let μ : Measure Ω := Measure.infinitePi (fun _ : ℕ => ν)
  let b (x : Bool) : ℝ := if x then 1 else 0
  have hb : Measurable b := by intro s hs; trivial
  let Y (i : ℕ) (ω : Ω) : ℝ := b (ω i)
  have hYm (i : ℕ) : Measurable (Y i) := hb.comp (measurable_pi_apply i)
  have hYs (i : ℕ) : StronglyMeasurable (Y i) := (hYm i).stronglyMeasurable
  let ℱ := Filtration.natural Y hYs
  have hYind : iIndepFun Y μ :=
    iIndepFun_infinitePi (Ω := fun _ : ℕ => Bool)
      (P := fun _ => ν) (X := fun _ => b) (fun _ => hb)
  let X (n : ℕ) (ω : Ω) := ∑ i ∈ Finset.range n, Y (i + 1) ω
  have hinc (n : ℕ) : X (n + 1) - X n = Y (n + 1) := by
    funext ω
    simp [X, Finset.sum_range_succ]
  have hmap (n : ℕ) : μ.map (fun ω : Ω => ω n) = ν := Measure.infinitePi_map_eval _ _
  have hmean (n : ℕ) : ∫ ω, Y n ω ∂μ = 1 / 2 := by
    have hmapped := integral_map (μ := μ) (measurable_pi_apply n).aemeasurable
      (f := b) hb.aestronglyMeasurable
    change (∫ x, b x ∂μ.map (fun ω : Ω => ω n)) = ∫ ω, Y n ω ∂μ at hmapped
    rw [hmap, integral_bernoulliMeasure] at hmapped
    norm_num [p, b] at hmapped
    exact hmapped.symm
  have hcond (n : ℕ) : μ[Y (n + 1) | ℱ n] =ᵐ[μ] fun _ => (1 / 2 : ℝ) := by
    simpa only [hmean] using hYind.condExp_natural_ae_eq_of_lt hYs (Nat.lt_succ_self n)
  have hYbound (n : ℕ) (ω : Ω) : ‖Y n ω‖ ≤ 1 := by
    cases he : ω n <;> simp [Y, b, he]
  have hYint (n : ℕ) : Integrable (Y n) μ :=
    Integrable.of_bound (hYs n).aestronglyMeasurable 1 (ae_of_all _ (hYbound n))
  have hXad : StronglyAdapted ℱ X := by
    intro n
    apply Finset.stronglyMeasurable_fun_sum
    intro i hi
    have hn : i + 1 ≤ n := by simpa using Nat.succ_le_of_lt (Finset.mem_range.mp hi)
    exact (Filtration.stronglyAdapted_natural hYs (i + 1)).mono (ℱ.mono hn)
  have hXint (n : ℕ) : Integrable (X n) μ :=
    integrable_finsetSum _ fun i _ => hYint (i + 1)
  have hsub : Submartingale X ℱ μ := by
    apply submartingale_of_condExp_sub_nonneg_nat hXad hXint
    intro n
    rw [hinc n]
    filter_upwards [hcond n] with ω hω
    rw [hω]
    norm_num
  have hnonneg (n : ℕ) : ∀ᵐ ω ∂μ, 0 ≤ X n ω := by
    refine ae_of_all _ fun ω => Finset.sum_nonneg fun i _ => ?_
    cases he : ω (i + 1) <;> simp [Y, b, he]
  have hjump : ∃ K : ℝ, ∀ n, ∀ᵐ ω ∂μ, |X (n + 1) ω - X n ω| ≤ K := by
    refine ⟨1, fun n => ?_⟩
    have hi (ω : Ω) := congrFun (hinc n) ω
    exact ae_of_all _ fun ω => by simpa [Real.norm_eq_abs, ← hi ω] using hYbound (n + 1) ω
  have hvar : ∃ v > (0 : ℝ), ∀ n, ∀ᵐ ω ∂μ,
      v ≤ condVar (ℱ n) (X (n + 1) - X n) μ ω := by
    refine ⟨1 / 4, by norm_num, fun n => ?_⟩
    rw [hinc n]
    have hLp : MemLp (Y (n + 1)) 2 μ :=
      MemLp.of_bound (hYs (n + 1)).aestronglyMeasurable 1 (ae_of_all _ (hYbound (n + 1)))
    have hs : Y (n + 1) ^ 2 = Y (n + 1) := by
      funext ω
      cases he : ω (n + 1) <;> simp [Y, b, he]
    have hv := condVar_ae_eq_condExp_sq_sub_sq_condExp (ℱ.le n) hLp
    rw [hs] at hv
    filter_upwards [hv, hcond n] with ω hω hc
    rw [hω]
    change (1 / 4 : ℝ) ≤ (μ[Y (n + 1) | ℱ n]) ω - ((μ[Y (n + 1) | ℱ n]) ω) ^ 2
    rw [hc]
    norm_num
  obtain ⟨C, hC, hbound⟩ := h μ ℱ X hsub hnonneg hjump hvar
  let a := 1 / (4 * C)
  have ha : 0 < a := by dsimp [a]; positivity
  have hmass : μ.real ((fun ω : Ω => ω 1) ⁻¹' {false}) = 1 / 2 := by
    rw [← map_measureReal_apply (measurable_pi_apply 1) (measurableSet_singleton false),
      hmap, bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton false)
        (by simp) (by simp)]
    norm_num [p]
  have hlow : 1 / 2 ≤ μ.real {ω | X 1 ω < a} := by
    rw [← hmass]
    refine measureReal_mono ?_ (measure_ne_top μ _)
    intro ω hω
    have hfalse : ω 1 = false := hω
    have hX1 : X 1 ω = Y 1 ω := by simp only [X, Finset.sum_range_one, zero_add]
    change X 1 ω < a
    simpa only [hX1, Y, b, hfalse, Bool.false_eq_true, if_false] using ha
  have hsmall := hbound 1 (by decide) a ha
  have hCa : C * a = 1 / 4 := by dsimp [a]; field_simp
  norm_num at hsmall
  linarith
