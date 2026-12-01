import OMAStatements.S_mo_63225

namespace TruncatedGaussian
open MeasureTheory OMA.S_mo_63225
open scoped BigOperators
variable {E : Type*} [MeasurableSpace E] {d : ℕ}

private theorem exponential (z : ℝ) :
    HasSum (fun k : ℕ => z ^ k / k.factorial) (Real.exp z) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp z

private theorem factor (x y : Fin d → ℝ) :
    weight x * weight y * Real.exp (dot x y) = gaussian x y := by
  unfold weight gaussian dot
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc,
    ← Finset.mul_sum, sq]
  ring

private theorem expansion (μ : Measure E) (v : E → Fin d → ℝ)
    (hv : ∀ i, Measurable (fun x => v x i)) (S : Set E) (hS : MeasurableSet S)
    (R : ℝ) (hb : ∀ x ∈ S, ∀ i, |v x i| ≤ R)
    (g : E → ℝ) (hg : IntegrableOn g S μ) (y : E) :
    HasSum (fun k => term μ v S g k y) (∫ x in S, gaussian (v x) (v y) * g x ∂μ) := by
  let c : E → ℝ := fun x => weight (v x) * weight (v y) * g x
  let D : ℝ := ∑ i, |R| * |v y i|
  have hD (x) (hx : x ∈ S) : |dot (v x) (v y)| ≤ D := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ((hb x hx i).trans (le_abs_self R)) (abs_nonneg _)
  have hw (z : Fin d → ℝ) : |weight z| ≤ 1 := by
    rw [weight, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    have : 0 ≤ dot z z := Finset.sum_nonneg fun i _ => mul_self_nonneg (z i)
    linarith
  have hc (x) : |c x| ≤ |g x| := by
    dsimp [c]
    rw [abs_mul, abs_mul]
    have hprod := mul_le_mul (hw (v x)) (hw (v y)) (abs_nonneg _) zero_le_one
    simpa using mul_le_mul_of_nonneg_right hprod (abs_nonneg (g x))
  have hm (z : Fin d → ℝ) : Measurable (fun x => dot (v x) z) :=
    Finset.measurable_sum _ fun i _ => (hv i).mul measurable_const
  have hwm : Measurable (fun x => weight (v x)) := by
    unfold weight dot
    exact ((Finset.measurable_sum _ fun i _ => (hv i).mul (hv i)).neg.div_const _).exp
  have hcm : AEStronglyMeasurable c (μ.restrict S) :=
    (hwm.mul_const _).aestronglyMeasurable.mul hg.aestronglyMeasurable
  have hmaj (x) : HasSum (fun k : ℕ => |g x| * (D ^ k / k.factorial))
      (|g x| * Real.exp D) := (exponential D).mul_left _
  unfold term
  apply hasSum_integral_of_dominated_convergence
    (fun k x => |g x| * (D ^ k / k.factorial))
  · intro k
    simp only [div_eq_mul_inv]
    exact (hcm.mul ((hm (v y)).pow_const k).aestronglyMeasurable).mul_const _
  · intro k
    filter_upwards [ae_restrict_mem hS] with x hx
    change ‖c x * dot (v x) (v y) ^ k / _‖ ≤ _
    simp only [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_nonneg (show 0 ≤ (k.factorial : ℝ) by positivity),
      ← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul (hc x) (pow_le_pow_left₀ (abs_nonneg _) (hD x hx) _) (by positivity)
        (abs_nonneg _)) (Nat.cast_nonneg _)
  · exact Filter.Eventually.of_forall (fun x => (hmaj x).summable)
  · simp_rw [(hmaj _).tsum_eq]
    exact hg.abs.mul_const _
  · apply Filter.Eventually.of_forall
    intro x
    have e := (exponential (dot (v x) (v y))).mul_left (c x)
    have heq : c x * Real.exp (dot (v x) (v y)) = gaussian (v x) (v y) * g x := by
      rw [← factor]
      dsimp [c]
      ring
    rw [heq] at e
    simpa only [c, mul_div_assoc] using e

private theorem restrictInput (μ : Measure E) (A B : Set E) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (K f g : E → ℝ) (h : ∀ᵐ x ∂μ, x ∈ A → f x = B.indicator g x) :
    (∫ x in A, K x * f x ∂μ) = ∫ x in A ∩ B, K x * g x ∂μ := by
  rw [← setIntegral_indicator hB]
  apply integral_congr_ae
  apply (ae_restrict_iff' hA).2
  filter_upwards [h] with x hx hxA
  rw [hx hxA]
  by_cases hxB : x ∈ B <;> simp [hxB]

theorem result : type_of% @OMA.S_mo_63225.main := by
  intro E _ d μ v hv A B hA hB R hb f hf hfin l hl
  classical
  let C := A ∩ B
  have hC : MeasurableSet C := hA.inter hB
  have hbound : ∀ x ∈ C, ∀ i, |v x i| ≤ R := fun x hx => hb x hx.1
  constructor
  · intro he
    let g := C.indicator f
    have hfA : IntegrableOn f A μ := by
      let : IsFiniteMeasure (μ.restrict A) := ⟨by simpa using hfin.lt_top⟩
      exact ((hf.restrict A).integrable (by norm_num))
    have hg : IntegrableOn g C μ := (hfA.mono_set Set.inter_subset_left).congr_fun
      (fun x hx => (Set.indicator_of_mem hx f).symm) hC
    have off : ∀ᵐ x ∂μ, x ∉ B → f x = 0 := by
      filter_upwards [he] with x hx hxb
      simpa [applyKernel, masked, hxb, hl] using hx.symm
    have hfg : ∀ᵐ x ∂μ, x ∈ A → f x = B.indicator g x := by
      filter_upwards [off] with x hx hxa
      by_cases hxb : x ∈ B <;> simp [g, C, hxa, hxb, hx]
    have hi (y) := restrictInput μ A B hA hB (fun x => gaussian (v x) (v y)) f g hfg
    refine ⟨g, hg, ?_, ?_, off⟩
    · filter_upwards [he] with y hy
      by_cases hyC : y ∈ C
      · have hyB := hyC.2
        simpa [applyKernel, masked, g, show y ∈ A ∩ B from hyC, hyC, hyB, hi] using hy
      · simp [applyKernel, masked, g, show y ∉ A ∩ B from hyC, hyC]
    · filter_upwards [he] with y hy hyB
      have eqn : (∫ x in C, gaussian (v x) (v y) * g x ∂μ) = l * f y := by
        simpa [applyKernel, masked, hyB, hi] using hy
      rw [← eqn]
      exact expansion μ v hv C hC R hbound g hg y
  · rintro ⟨g, hg, he, hs, off⟩
    have integralValue : ∀ᵐ y ∂μ, y ∈ B →
        (∫ x in C, gaussian (v x) (v y) * g x ∂μ) = l * f y := by
      filter_upwards [hs] with y hy hyB
      exact (expansion μ v hv C hC R hbound g hg y).unique (hy hyB)
    have hfg : ∀ᵐ x ∂μ, x ∈ A → f x = B.indicator g x := by
      filter_upwards [he, off, integralValue] with x hx hxoff hxv hxA
      by_cases hxB : x ∈ B
      · have hxC : x ∈ C := ⟨hxA, hxB⟩
        have h1 : (∫ z in C, gaussian (v z) (v x) * g z ∂μ) = l * g x := by
          simpa [applyKernel, masked, show x ∈ A ∩ B from hxC, hxC] using hx
        simpa [hxB] using (mul_left_cancel₀ hl ((hxv hxB).symm.trans h1))
      · simp [hxB, hxoff hxB]
    filter_upwards [integralValue, off] with y hy hyoff
    by_cases hyB : y ∈ B
    · simpa [applyKernel, masked, hyB,
        restrictInput μ A B hA hB (fun x => gaussian (v x) (v y)) f g hfg] using hy hyB
    · simp [applyKernel, masked, hyB, hyoff hyB]

end TruncatedGaussian

theorem OMA.solution : type_of% @OMA.S_mo_63225.main := TruncatedGaussian.result
