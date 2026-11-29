import OMAStatements.S_mo_285932

/-!
# mo-285932: the expected number of hits is `n / k`

Each `Xᵢ` and `Yₘ` is the indicator of an event of probability `1/k`, so `E Xᵢ = E Yₘ = 1/k`. By
linearity, the expectation is `∑ᵢ ∑_{j<k} E[Xᵢ Y_{i+j}]`. `Xᵢ` and `Y_{i+j}` are distinct coordinates of
the independent family, so each term is `(1/k)(1/k)`. The total is `n · k · (1/k²) = n/k`.
-/

-- Problem: MathOverflow 285932
-- Credit: @SulkBash

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_285932.main := by
  intro Ω _ P _ n k _ hk hkn X Y hXm hYm hX01 hY01 hXp hYp hind
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  -- indicator representations
  have hXind : ∀ i, X i = (X i ⁻¹' {1}).indicator 1 := by
    intro i; funext ω
    rcases hX01 i ω with h | h <;> simp [Set.indicator, h]
  have hYind : ∀ i, Y i = (Y i ⁻¹' {1}).indicator 1 := by
    intro i; funext ω
    rcases hY01 i ω with h | h <;> simp [Set.indicator, h]
  have hXs : ∀ i, MeasurableSet (X i ⁻¹' {1}) := fun i => hXm i (measurableSet_singleton 1)
  have hYs : ∀ i, MeasurableSet (Y i ⁻¹' {1}) := fun i => hYm i (measurableSet_singleton 1)
  have hXint : ∀ i, Integrable (X i) P := by
    intro i; rw [hXind i]; exact (integrable_const (1 : ℝ)).indicator (hXs i)
  have hYint : ∀ i, Integrable (Y i) P := by
    intro i; rw [hYind i]; exact (integrable_const (1 : ℝ)).indicator (hYs i)
  have hEX : ∀ i, ∫ ω, X i ω ∂P = 1 / k := by
    intro i
    rw [hXind i, integral_indicator_one (hXs i), measureReal_def, hXp i,
      ENNReal.toReal_ofReal (by positivity)]
  have hEY : ∀ i, ∫ ω, Y i ω ∂P = 1 / k := by
    intro i
    rw [hYind i, integral_indicator_one (hYs i), measureReal_def, hYp i,
      ENNReal.toReal_ofReal (by positivity)]
  have hpair : ∀ i m, IndepFun (X i) (Y m) P := fun i m =>
    hind.indepFun (show (Sum.inl i : ZMod n ⊕ ZMod n) ≠ Sum.inr m from Sum.inl_ne_inr)
  have hterm : ∀ i m, ∫ ω, X i ω * Y m ω ∂P = 1 / k * (1 / k) := by
    intro i m
    rw [(hpair i m).integral_fun_mul_eq_mul_integral (hXint i).aestronglyMeasurable
      (hYint m).aestronglyMeasurable, hEX, hEY]
  have hprodint : ∀ i m, Integrable (fun ω => X i ω * Y m ω) P := fun i m =>
    (hpair i m).integrable_mul (hXint i) (hYint m)
  simp_rw [Finset.mul_sum]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hprodint i _))]
  simp_rw [integral_finset_sum _ (fun j _ => hprodint _ _), hterm]
  simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  field_simp
