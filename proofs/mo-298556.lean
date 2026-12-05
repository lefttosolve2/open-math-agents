import OMAStatements.S_mo_298556

open Filter MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_298556.main := by
  intro Ω m μ _ ℱ X hX hInt hBound
  dsimp only
  let gap : ℕ → Ω → ℝ := fun i =>
    μ[(fun ω => |X (i + 1) ω|) | ℱ i] - |μ[X (i + 1) | ℱ i]|
  let A : ℕ → Ω → ℝ := fun n => ∑ i ∈ Finset.range n, gap i
  have hAbsMeas (i : ℕ) : StronglyMeasurable[ℱ i] (fun ω => |X i ω|) := by
    simpa only [Real.norm_eq_abs] using (hX i).norm
  have hGapMeas (i : ℕ) : StronglyMeasurable[ℱ i] (gap i) := by
    apply stronglyMeasurable_condExp.sub
    change StronglyMeasurable[ℱ i] (fun ω => |μ[X (i + 1) | ℱ i] ω|)
    simpa only [Real.norm_eq_abs] using
      (stronglyMeasurable_condExp (μ := μ) (m := ℱ i) (f := X (i + 1))).norm
  have hGapInt (i : ℕ) : Integrable (gap i) μ :=
    integrable_condExp.sub integrable_condExp.abs
  have hAMeas (n t : ℕ) (hnt : n ≤ t + 1) : StronglyMeasurable[ℱ t] (A n) :=
    Finset.stronglyMeasurable_sum _ fun i hi =>
      (hGapMeas i).mono (ℱ.mono (by have := Finset.mem_range.mp hi; omega))
  have hAInt (n : ℕ) : Integrable (A n) μ := by
    have he : A n = (fun ω => ∑ i ∈ Finset.range n, gap i ω) := by
      funext ω
      exact Finset.sum_apply ω _ _
    rw [he]
    exact integrable_finsetSum (Finset.range n) (fun i _ => hGapInt i)
  have hStep (n : ℕ) : A (n + 1) = A n + gap n := Finset.sum_range_succ gap n
  refine ⟨?_, ?_, martingale_martingalePart hX hInt⟩
  · change Supermartingale (fun n => |X n| - A n) ℱ μ
    apply supermartingale_nat (fun n => (hAbsMeas n).sub (hAMeas n n (by omega)))
      (fun n => (hInt n).abs.sub (hAInt n))
    intro n
    have hce := condExp_sub ((hInt (n + 1)).abs) (hAInt (n + 1)) (ℱ n)
    rw [condExp_of_stronglyMeasurable (ℱ.le n) (hAMeas (n + 1) n le_rfl)
      (hAInt (n + 1))] at hce
    filter_upwards [hce, hBound n] with ω h hc
    change |μ[X (n + 1) | ℱ n] ω| ≤ |X n ω| at hc
    change _ ≤ |X n ω| - A n ω
    rw [h, hStep]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.abs_apply, gap]
    linarith
  · change ∀ᵐ ω ∂μ, Monotone (fun n => A n ω)
    have hn (i : ℕ) : ∀ᵐ ω ∂μ, 0 ≤ gap i ω := by
      filter_upwards [abs_condExp_ae_le_condExp_abs (μ := μ) (m := ℱ i)
        (X (i + 1))] with ω hω
      exact sub_nonneg.mpr hω
    filter_upwards [ae_all_iff.mpr hn] with ω hω
    apply monotone_nat_of_le_succ
    intro n
    rw [hStep, Pi.add_apply]
    exact le_add_of_nonneg_right (hω n)
