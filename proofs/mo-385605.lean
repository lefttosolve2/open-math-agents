import OMAStatements.S_mo_385605

namespace OMA.X_mo_385605

open MeasureTheory

/-- The error of the conditional expectation is orthogonal to every square-integrable
`m`-measurable function. -/
theorem orth {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (m : MeasurableSpace Ω) (hm : m ≤ mΩ) (f h : Ω → ℝ) (hf : MemLp f 2 P) (hh : MemLp h 2 P)
    (hhm : StronglyMeasurable[m] h) :
    ∫ ω, (f ω - (P[f | m]) ω) * h ω ∂P = 0 := by
  have hc : MemLp (P[f | m]) 2 P := hf.condExp (by norm_num)
  have i1 : Integrable (h * f) P := hh.integrable_mul hf
  have i2 : Integrable (fun ω => (P[f | m]) ω * h ω) P := hc.integrable_mul hh
  have i3 : Integrable (fun ω => f ω * h ω) P := hf.integrable_mul hh
  have key : ∫ ω, (h * f) ω ∂P = ∫ ω, h ω * (P[f | m]) ω ∂P := by
    rw [← integral_condExp hm]
    apply integral_congr_ae
    exact condExp_mul_of_stronglyMeasurable_left hhm i1 (hf.integrable one_le_two)
  have e1 : (fun ω => (f ω - (P[f | m]) ω) * h ω) =
      fun ω => f ω * h ω - (P[f | m]) ω * h ω := by
    funext ω; ring
  rw [e1, integral_sub i3 i2]
  have e2 : ∫ ω, f ω * h ω ∂P = ∫ ω, (h * f) ω ∂P := by
    congr 1; funext ω; simp [mul_comm]
  have e3 : ∫ ω, (P[f | m]) ω * h ω ∂P = ∫ ω, h ω * (P[f | m]) ω ∂P := by
    congr 1; funext ω; ring
  rw [e2, e3, key, sub_self]

end OMA.X_mo_385605

open MeasureTheory OMA.X_mo_385605 in
theorem OMA.solution : type_of% @OMA.S_mo_385605.main := by
  intro n p Ω mΩ P _ x Y g hx hY hg hgY
  have hm : MeasurableSpace.comap Y inferInstance ≤ mΩ := hY.comap_le
  have hcL : ∀ i, MemLp (P[x i | MeasurableSpace.comap Y inferInstance]) 2 P := fun i => (hx i).condExp (by norm_num)
  have hcm : ∀ i, StronglyMeasurable[MeasurableSpace.comap Y inferInstance] (P[x i | MeasurableSpace.comap Y inferInstance]) := fun i => stronglyMeasurable_condExp
  have hgm : ∀ i, StronglyMeasurable[MeasurableSpace.comap Y inferInstance] (fun ω => g i (Y ω)) := fun i =>
    ((hg i).comp (comap_measurable Y)).stronglyMeasurable
  let d : Fin n → Ω → ℝ := fun i ω => (P[x i | MeasurableSpace.comap Y inferInstance]) ω - g i (Y ω)
  have hdL : ∀ i, MemLp (d i) 2 P := fun i => (hcL i).sub (hgY i)
  have hdm : ∀ i, StronglyMeasurable[MeasurableSpace.comap Y inferInstance] (d i) := fun i => (hcm i).sub (hgm i)
  let e : Fin n → Ω → ℝ := fun i ω => x i ω - (P[x i | MeasurableSpace.comap Y inferInstance]) ω
  have heL : ∀ i, MemLp (e i) 2 P := fun i => (hx i).sub (hcL i)
  have hgram : (Matrix.of fun i j => ∫ ω, (x i ω - g i (Y ω)) * (x j ω - g j (Y ω)) ∂P)
      - (Matrix.of fun i j => ∫ ω,
          (x i ω - (P[x i | MeasurableSpace.comap Y inferInstance]) ω) * (x j ω - (P[x j | MeasurableSpace.comap Y inferInstance]) ω) ∂P) =
      Matrix.gram ℝ (fun i => (hdL i).toLp (d i)) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.gram_apply]
    rw [L2.inner_def]
    have hr : ∫ ω, inner ℝ (((hdL i).toLp (d i)) ω) (((hdL j).toLp (d j)) ω) ∂P =
        ∫ ω, d i ω * d j ω ∂P := by
      apply integral_congr_ae
      filter_upwards [(hdL i).coeFn_toLp, (hdL j).coeFn_toLp] with ω h1 h2
      rw [h1, h2]
      simp [mul_comm]
    rw [hr]
    have hsplit : (fun ω => (x i ω - g i (Y ω)) * (x j ω - g j (Y ω))) =
        fun ω => e i ω * e j ω + (e i ω * d j ω + (e j ω * d i ω + d i ω * d j ω)) := by
      funext ω; simp only [e, d]; ring
    have o1 : ∫ ω, e i ω * d j ω ∂P = 0 := orth P _ hm (x i) (d j) (hx i) (hdL j) (hdm j)
    have o2 : ∫ ω, e j ω * d i ω ∂P = 0 := orth P _ hm (x j) (d i) (hx j) (hdL i) (hdm i)
    have I1 : Integrable (fun ω => e i ω * e j ω) P := (heL i).integrable_mul (heL j)
    have I2 : Integrable (fun ω => e i ω * d j ω) P := (heL i).integrable_mul (hdL j)
    have I3 : Integrable (fun ω => e j ω * d i ω) P := (heL j).integrable_mul (hdL i)
    have I4 : Integrable (fun ω => d i ω * d j ω) P := (hdL i).integrable_mul (hdL j)
    have I34 : Integrable (fun ω => e j ω * d i ω + d i ω * d j ω) P := I3.add I4
    have I234 : Integrable (fun ω => e i ω * d j ω + (e j ω * d i ω + d i ω * d j ω)) P :=
      I2.add I34
    rw [hsplit, integral_add I1 I234, integral_add I2 I34, integral_add I3 I4, o1, o2]
    simp only [e]
    ring
  rw [hgram]
  exact Matrix.posSemidef_gram ℝ _
