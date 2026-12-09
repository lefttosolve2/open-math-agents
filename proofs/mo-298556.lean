import OMAStatements.S_mo_298556

open MeasureTheory ProbabilityTheory

private lemma condExp_abs_le {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m) (f : Ω → ℝ) (hf : Integrable f μ) (i : ℕ) :
    |μ[f | ℱ i]| ≤ᵐ[μ] μ[(fun ω => |f ω|) | ℱ i] := by
  have h1 : μ[f | ℱ i] ≤ᵐ[μ] μ[(fun ω => |f ω|) | ℱ i] :=
    condExp_mono hf hf.abs (ae_of_all μ fun ω => le_abs_self (f ω))
  have hneg : μ[-f | ℱ i] ≤ᵐ[μ] μ[(fun ω => |f ω|) | ℱ i] :=
    condExp_mono hf.neg hf.abs (ae_of_all μ fun ω => neg_le_abs (f ω))
  have h2 : -μ[f | ℱ i] ≤ᵐ[μ] μ[(fun ω => |f ω|) | ℱ i] := by
    filter_upwards [condExp_neg f (ℱ i), hneg] with ω heq hle
    dsimp only [Pi.neg_apply] at heq ⊢
    linarith
  filter_upwards [h1, h2] with ω hω1 hω2
  dsimp only [Pi.abs_apply, Pi.neg_apply] at hω2 ⊢
  exact abs_le.mpr ⟨by linarith, hω1⟩

theorem OMA.solution : type_of% @OMA.S_mo_298556.main := by
  intro Ω m μ _ ℱ X hX hInt hBound
  let A : ℕ → Ω → ℝ := fun n =>
    ∑ i ∈ Finset.range n, (μ[(fun ω => |X (i + 1) ω|) | ℱ i] - |μ[X (i + 1) | ℱ i]|)
  have hGap : ∀ i : ℕ, 0 ≤ᵐ[μ] (μ[(fun ω => |X (i + 1) ω|) | ℱ i] - |μ[X (i + 1) | ℱ i]|) := by
    intro i
    filter_upwards [condExp_abs_le ℱ (X (i + 1)) (hInt (i + 1)) i] with ω hω
    dsimp only [Pi.zero_apply, Pi.sub_apply, Pi.abs_apply] at hω ⊢
    linarith
  have hGapAll : ∀ᵐ ω ∂μ, ∀ i : ℕ,
      0 ≤ (μ[(fun ω => |X (i + 1) ω|) | ℱ i] ω - |μ[X (i + 1) | ℱ i] ω|) :=
    ae_all_iff.mpr hGap
  have hMono : ∀ᵐ ω ∂μ, Monotone (fun n => A n ω) := by
    filter_upwards [hGapAll] with ω hω
    refine monotone_nat_of_le_succ fun n => ?_
    simp only [A, Finset.sum_apply, Finset.sum_range_succ, Pi.sub_apply, Pi.abs_apply]
    linarith [hω n]
  have hA_adapt : StronglyAdapted ℱ A := by
    intro n
    simp only [A]
    refine Finset.stronglyMeasurable_sum (Finset.range n) fun i hi => ?_
    have hi_lt : i < n := Finset.mem_range.mp hi
    have h1 : StronglyMeasurable[ℱ i] (μ[(fun ω => |X (i + 1) ω|) | ℱ i]) :=
      stronglyMeasurable_condExp
    have h2 : StronglyMeasurable[ℱ i] (|μ[X (i + 1) | ℱ i]|) :=
      continuous_abs.comp_stronglyMeasurable stronglyMeasurable_condExp
    exact (h1.sub h2).mono (ℱ.mono hi_lt.le)
  have hA_int : ∀ n, Integrable (A n) μ := by
    intro n
    have hfun : A n = fun ω =>
        ∑ i ∈ Finset.range n, (μ[(fun ω => |X (i + 1) ω|) | ℱ i] - |μ[X (i + 1) | ℱ i]|) ω := by
      ext ω; simp only [A, Finset.sum_apply]
    rw [hfun]
    refine integrable_finsetSum _ fun i _ => ?_
    exact integrable_condExp.sub integrable_condExp.abs
  have hSub_super : Supermartingale (fun n => (fun ω => |X n ω|) - A n) ℱ μ := by
    refine supermartingale_nat ?_ ?_ ?_
    · intro n
      exact (continuous_abs.comp_stronglyMeasurable (hX n)).sub (hA_adapt n)
    · intro n
      exact (hInt n).abs.sub (hA_int n)
    · intro n
      have hAn_sm : StronglyMeasurable[ℱ n] (A (n + 1)) := by
        simp only [A]
        refine Finset.stronglyMeasurable_sum (Finset.range (n + 1)) fun i hi => ?_
        have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        exact (stronglyMeasurable_condExp.sub
          (continuous_abs.comp_stronglyMeasurable stronglyMeasurable_condExp)).mono (ℱ.mono hi_le)
      filter_upwards [condExp_sub ((hInt (n + 1)).abs) (hA_int (n + 1)) (ℱ n),
        hBound n] with ω hsub hb
      have hAeq : μ[A (n + 1) | ℱ n] ω = A (n + 1) ω :=
        congrFun (condExp_of_stronglyMeasurable (ℱ.le n) hAn_sm (hA_int (n + 1))) ω
      dsimp only [Pi.sub_apply, Pi.abs_apply] at hsub hAeq hb ⊢
      have hAn : A (n + 1) ω = A n ω +
          (μ[(fun ω => |X (n + 1) ω|) | ℱ n] ω - |μ[X (n + 1) | ℱ n] ω|) := by
        simp only [A, Finset.sum_apply, Finset.sum_range_succ, Pi.sub_apply, Pi.abs_apply]
      linarith
  exact ⟨hSub_super, hMono, martingale_martingalePart hX hInt⟩
