import OMAStatements.S_arxiv_2412_20094

-- Reduction arxiv-2412.20094.R1 of Spectral convergence for the Reissner-Mindlin system in arbitrary dimension
-- Credit: @para1lel
-- Test the thin variational residual against the error from an admissible recovery field.

namespace OMA.R_arxiv_2412_20094_R1

open MeasureTheory OMA.S_arxiv_2412_20094

private theorem pairSquares_integrable {I : Type} [Fintype I]
    {μ : Measure (Coordinates I)} {f : Coordinates I → Coordinates I × ℝ}
    (hf : MemLp f 2 μ) : Integrable (fun x => dot (f x).1 (f x).1 + (f x).2 ^ 2) μ := by
  have hsum : Integrable (fun x => ∑ i, ((f x).1 i) ^ 2) μ :=
    integrable_finsetSum Finset.univ fun i _ => (hf.fst.eval i).integrable_sq
  rw [show (fun x => dot (f x).1 (f x).1 + (f x).2 ^ 2) =
      (fun x => ∑ i, ((f x).1 i) ^ 2) + (fun x => (f x).2 ^ 2) by
    funext x
    simp only [dot, sq, Pi.add_apply]]
  exact hsum.add hf.snd.integrable_sq

private theorem pairL2Norm_add_bound {I : Type} [Fintype I]
    {μ : Measure (Coordinates I)} {f g : Coordinates I → Coordinates I × ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    pairL2Norm μ (f + g) ≤ 2 * (pairL2Norm μ f + pairL2Norm μ g) := by
  let F := fun x => dot (f x).1 (f x).1 + (f x).2 ^ 2
  let G := fun x => dot (g x).1 (g x).1 + (g x).2 ^ 2
  have hF : Integrable F μ := pairSquares_integrable hf
  have hG : Integrable G μ := pairSquares_integrable hg
  have hF0 : 0 ≤ ∫ x, F x ∂μ := by
    apply integral_nonneg
    intro x
    exact add_nonneg (Finset.sum_nonneg fun i _ => mul_self_nonneg ((f x).1 i)) (sq_nonneg _)
  have hG0 : 0 ≤ ∫ x, G x ∂μ := by
    apply integral_nonneg
    intro x
    exact add_nonneg (Finset.sum_nonneg fun i _ => mul_self_nonneg ((g x).1 i)) (sq_nonneg _)
  have hpoint (x : Coordinates I) :
      dot ((f + g) x).1 ((f + g) x).1 + ((f + g) x).2 ^ 2 ≤ 2 * (F x + G x) := by
    have hc (a b : ℝ) : (a + b) * (a + b) ≤ 2 * (a * a + b * b) := by
      nlinarith [sq_nonneg (a - b)]
    have hfirst : dot ((f + g) x).1 ((f + g) x).1 ≤
        2 * (dot (f x).1 (f x).1 + dot (g x).1 (g x).1) := by
      simp only [dot, Pi.add_apply, Prod.fst_add, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => hc ((f x).1 i) ((g x).1 i)
    have hsecond : ((f + g) x).2 ^ 2 ≤ 2 * ((f x).2 ^ 2 + (g x).2 ^ 2) := by
      simpa only [Pi.add_apply, Prod.snd_add, sq] using hc (f x).2 (g x).2
    calc
      _ ≤ 2 * (dot (f x).1 (f x).1 + dot (g x).1 (g x).1) +
          2 * ((f x).2 ^ 2 + (g x).2 ^ 2) := add_le_add hfirst hsecond
      _ = _ := by dsimp [F, G]; ring
  have hbound := integral_mono (pairSquares_integrable (hf.add hg))
    ((hF.add hG).const_mul 2) hpoint
  have hbound' : (∫ x, dot ((f + g) x).1 ((f + g) x).1 + ((f + g) x).2 ^ 2 ∂μ) ≤
      2 * ((∫ x, F x ∂μ) + (∫ x, G x ∂μ)) := by
    simpa only [integral_const_mul, integral_add' hF hG] using hbound
  change √(∫ x, dot ((f + g) x).1 ((f + g) x).1 + ((f + g) x).2 ^ 2 ∂μ) ≤
    2 * (√(∫ x, F x ∂μ) + √(∫ x, G x ∂μ))
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, hbound'.trans ?_⟩
  nlinarith [Real.sq_sqrt hF0, Real.sq_sqrt hG0,
    mul_nonneg (Real.sqrt_nonneg (∫ x, F x ∂μ)) (Real.sqrt_nonneg (∫ x, G x ∂μ))]

/-- Solvability of the thin variational problem with the zero-mean constraint. -/
def H1 : Prop :=
  ∀ (m d : ℕ) (U : Set (Horizontal (m + 1)))
    (slices : Horizontal (m + 1) → Set (Vertical d)) (E k t σ : ℝ),
    0 < d → IsOpen U → U.Nonempty → Bornology.IsBounded U → SmoothBoundary U →
    HasSliceCharts (m + 1) d U slices →
    0 < E → 0 < k → 0 < t → -(1 / ((m : ℝ) + d)) < σ → σ < 1 →
    let stiffness := E / (12 * (1 - σ ^ 2))
    let shear := E * k / (2 * (1 - σ) * t ^ 2)
    let mass := t ^ 2 / 12
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ f : Horizontal (m + 1) → Horizontal (m + 1) × ℝ,
        MemLp f 2 (limitMeasure (m + 1) d U slices) →
        ∃ u : PlateField (Fin (m + 1) ⊕ Fin d),
          SolvesPlate (thinDomain (m + 1) d U slices δ) (thinMeasure (m + 1) d U slices δ)
            (stiffness * (1 - σ)) (stiffness * σ) shear mass
            (HasZeroTransverseMean U slices δ) (extendData f) u

/-- The difference of admissible fields is an admissible test, with uniform mass coercivity. -/
def H2 : Prop :=
  ∀ (m d : ℕ) (U : Set (Horizontal (m + 1)))
    (slices : Horizontal (m + 1) → Set (Vertical d)) (E k t σ : ℝ),
    0 < d → IsOpen U → U.Nonempty → Bornology.IsBounded U → SmoothBoundary U →
    HasSliceCharts (m + 1) d U slices →
    0 < E → 0 < k → 0 < t → -(1 / ((m : ℝ) + d)) < σ → σ < 1 →
    let stiffness := E / (12 * (1 - σ ^ 2))
    let shear := E * k / (2 * (1 - σ) * t ^ 2)
    let mass := t ^ 2 / 12
    ∃ K : ℝ, 0 < K ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      let Ω := thinDomain (m + 1) d U slices δ
      let μ := thinMeasure (m + 1) d U slices δ
      let B := plateForm μ (stiffness * (1 - σ)) (stiffness * σ) shear mass
      ∀ u w : PlateField (Fin (m + 1) ⊕ Fin d),
        IsH1Field Ω u → HasZeroTransverseMean U slices δ u →
        IsH1Field Ω w → HasZeroTransverseMean U slices δ w →
        ∃ e : PlateField (Fin (m + 1) ⊕ Fin d),
          IsH1Field Ω e ∧ HasZeroTransverseMean U slices δ e ∧
          (∀ x, (e.rotation x, e.displacement x) =
            (u.rotation x, u.displacement x) - (w.rotation x, w.displacement x)) ∧
          B e e = B u e - B w e ∧ 0 ≤ B e e ∧
          pairL2Norm μ (fun x => (e.rotation x, e.displacement x)) ≤ K * Real.sqrt (B e e)

/-- An admissible recovery field is close to the lifted limit solution and has small dual residual. -/
def H3 : Prop :=
  ∀ (m d : ℕ) (U : Set (Horizontal (m + 1)))
    (slices : Horizontal (m + 1) → Set (Vertical d)) (E k t σ : ℝ),
    0 < d → IsOpen U → U.Nonempty → Bornology.IsBounded U → SmoothBoundary U →
    HasSliceCharts (m + 1) d U slices →
    0 < E → 0 < k → 0 < t → -(1 / ((m : ℝ) + d)) < σ → σ < 1 →
    let μ₀ := limitMeasure (m + 1) d U slices
    let stiffness := E / (12 * (1 - σ ^ 2))
    let shear := E * k / (2 * (1 - σ) * t ^ 2)
    let mass := t ^ 2 / 12
    ∃ A δ₀ : ℝ, 0 < A ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        ∀ f : Horizontal (m + 1) → Horizontal (m + 1) × ℝ, MemLp f 2 μ₀ →
          let Ω := thinDomain (m + 1) d U slices δ
          let μ := thinMeasure (m + 1) d U slices δ
          let B := plateForm μ (stiffness * (1 - σ)) (stiffness * σ) shear mass
          let rate := A * Real.sqrt δ * pairL2Norm μ₀ f
          ∃ (u₀ : PlateField (Fin (m + 1))) (w : PlateField (Fin (m + 1) ⊕ Fin d)),
            SolvesPlate U μ₀ (stiffness * (1 - σ))
              (stiffness * ((1 - σ) * σ / ((1 - σ) + d * σ))) shear mass
              (fun _ => True) f u₀ ∧
            IsH1Field Ω w ∧ HasZeroTransverseMean U slices δ w ∧
            let err := fun x => (w.rotation x, w.displacement x) -
              extendData (fun y => (u₀.rotation y, u₀.displacement y)) x
            MemLp err 2 μ ∧ pairL2Norm μ err ≤ rate ∧
            ∀ v : PlateField (Fin (m + 1) ⊕ Fin d),
              IsH1Field Ω v → HasZeroTransverseMean U slices δ v →
              |(∫ x, mass * dot (extendData f x).1 (v.rotation x) +
                (extendData f x).2 * v.displacement x ∂μ) - B w v| ≤
                rate * Real.sqrt (B v v)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2412_20094.main := by
  intro hexist hcoercive hrecovery m d U slices E k t σ hd hopen hne hbounded hsmooth hcharts
    hE hk ht hσlo hσhi
  obtain ⟨K, hK, hdiff⟩ :=
    hcoercive m d U slices E k t σ hd hopen hne hbounded hsmooth hcharts hE hk ht hσlo hσhi
  obtain ⟨A, δ₀, hA, hδ₀, hδ₀le, hrecover⟩ :=
    hrecovery m d U slices E k t σ hd hopen hne hbounded hsmooth hcharts hE hk ht hσlo hσhi
  refine ⟨2 * (K * A + A), δ₀, by positivity, hδ₀, hδ₀le, ?_⟩
  intro δ hδ hδle f hf
  let μ₀ := limitMeasure (m + 1) d U slices
  let μ := thinMeasure (m + 1) d U slices δ
  let stiffness := E / (12 * (1 - σ ^ 2))
  let shear := E * k / (2 * (1 - σ) * t ^ 2)
  let mass := t ^ 2 / 12
  let B := plateForm μ (stiffness * (1 - σ)) (stiffness * σ) shear mass
  let rate := A * Real.sqrt δ * pairL2Norm μ₀ f
  have hδone := hδle.trans hδ₀le
  obtain ⟨u, hu⟩ := hexist m d U slices E k t σ hd hopen hne hbounded hsmooth hcharts
    hE hk ht hσlo hσhi δ hδ hδone f hf
  obtain ⟨u₀, w, hu₀, hw, hwmean, herrMem, herr, hresidual⟩ := hrecover δ hδ hδle f hf
  obtain ⟨e, he, hemean, hevalues, heB, heB0, heNorm⟩ :=
    hdiff δ hδ hδone u w hu.1 hu.2.1 hw hwmean
  have henergy : B e e ≤ rate * Real.sqrt (B e e) := by
    have hres := hresidual e he hemean
    rw [← hu.2.2 e he hemean, ← heB, abs_of_nonneg heB0] at hres
    exact hres
  have hsqrt : Real.sqrt (B e e) ≤ rate := by
    have hrate : 0 ≤ rate := by
      exact mul_nonneg (mul_nonneg hA.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    by_cases hzero : Real.sqrt (B e e) = 0
    · rwa [hzero]
    · have hpos := lt_of_le_of_ne (Real.sqrt_nonneg (B e e)) (Ne.symm hzero)
      apply le_of_mul_le_mul_right _ hpos
      rwa [← sq, Real.sq_sqrt (show 0 ≤ B e e from heB0)]
  let ePair := fun x => (e.rotation x, e.displacement x)
  let wErr := fun x => (w.rotation x, w.displacement x) -
    extendData (fun y => (u₀.rotation y, u₀.displacement y)) x
  have heMem : MemLp ePair 2 μ :=
    (memLp_prod_iff).2 ⟨MemLp.of_eval (fun i => (he.2 i).1.smul_measure ENNReal.ofReal_ne_top),
      he.1.1.smul_measure ENNReal.ofReal_ne_top⟩
  have hpair : (fun x => (u.rotation x, u.displacement x) -
      extendData (fun y => (u₀.rotation y, u₀.displacement y)) x) = ePair + wErr := by
    funext x
    change _ = (e.rotation x, e.displacement x) + ((w.rotation x, w.displacement x) - _)
    rw [hevalues]
    abel
  refine ⟨u₀, u, hu₀, hu, ?_⟩
  rw [hpair]
  calc
    _ ≤ 2 * (pairL2Norm μ ePair + pairL2Norm μ wErr) := pairL2Norm_add_bound heMem herrMem
    _ ≤ 2 * (K * rate + rate) := mul_le_mul_of_nonneg_left
      (add_le_add (heNorm.trans (mul_le_mul_of_nonneg_left hsqrt hK.le)) herr) (by norm_num)
    _ = _ := by dsimp [rate, μ₀]; ring

end OMA.R_arxiv_2412_20094_R1
