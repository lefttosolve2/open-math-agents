import OMAStatements.S_mo_285932

open MeasureTheory ProbabilityTheory Finset Set

theorem OMA.solution : type_of% @OMA.S_mo_285932.main := by
  classical
  intro Ω _ P _ n k _ hk _ X Y hX hY hvX hvY hpX hpY hind
  have mean (W : Ω → ℝ) (hm : Measurable W) (hv : ∀ ω, W ω = 0 ∨ W ω = 1)
      (hp : P (W ⁻¹' {1}) = ENNReal.ofReal (1 / k)) : ∫ ω, W ω ∂P = 1 / k := by
    let A := W ⁻¹' ({1} : Set ℝ)
    have hA : MeasurableSet A := hm (measurableSet_singleton 1)
    have he : W = A.indicator (fun _ => (1 : ℝ)) := by
      funext ω
      rcases hv ω with h | h <;> simp [A, h]
    rw [he, integral_indicator hA]
    have hPA : P A = ENNReal.ofReal (1 / k) := hp
    simp [Measure.real, hPA]
  have hint (i j : ZMod n) : Integrable (fun ω => X i ω * Y j ω) P := by
    apply memLp_one_iff_integrable.mp
    refine MemLp.of_bound ((hX i).mul (hY j)).aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
    rcases hvX i ω with h | h <;> rcases hvY j ω with h' | h' <;> simp [h, h']
  have hterm (i j : ZMod n) : ∫ ω, X i ω * Y j ω ∂P = (1 / k : ℝ) * (1 / k : ℝ) := by
    have hi : IndepFun (X i) (Y j) P :=
      hind.indepFun (i := Sum.inl i) (j := Sum.inr j) (by simp)
    rw [hi.integral_fun_mul_eq_mul_integral (hX i).aestronglyMeasurable (hY j).aestronglyMeasurable,
      mean (X i) (hX i) (hvX i) (hpX i), mean (Y j) (hY j) (hvY j) (hpY j)]
  simp_rw [mul_sum]
  have hin (i : ZMod n) :
      Integrable (fun ω => ∑ j ∈ range k, X i ω * Y (i + (j : ZMod n)) ω) P :=
    integrable_finsetSum _ fun j _ => hint i (i + j)
  rw [integral_finsetSum univ (fun i _ => hin i)]
  have he (i : ZMod n) : (∫ ω, ∑ j ∈ range k, X i ω * Y (i + (j : ZMod n)) ω ∂P) =
      ∑ j ∈ range k, (1 / k : ℝ) * (1 / k) := by
    rw [integral_finsetSum (range k) (fun j _ => hint i (i + j))]
    simp_rw [hterm]
  simp_rw [he]
  simp only [sum_const, card_range, card_univ, ZMod.card, nsmul_eq_mul]
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp
