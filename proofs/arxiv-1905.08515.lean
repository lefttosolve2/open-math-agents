import OMAStatements.S_arxiv_1905_08515
import Mathlib

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

private lemma dens (s : ℝ≥0) (hs : s ≠ 0) (x a t : ℝ) (hx : 0 ≤ x) (ha : 0 ≤ a) (ht : (s : ℝ) * t^2 ≤ a^2) :
    gaussianPDFReal 0 s (x+a) ≤ Real.exp (-(t^2)/2) * gaussianPDFReal 0 s x := by
  unfold gaussianPDFReal
  simp only [sub_zero]
  rw [mul_left_comm, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have hp : 0 < (s : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hs
  field_simp
  nlinarith [mul_nonneg hx ha]

private lemma shiftBd (s : ℝ≥0) (hs : s ≠ 0) (A : Set ℝ) (a t : ℝ)
    (h : ∀ x ∈ A, gaussianPDFReal 0 s (x+a) ≤ Real.exp (-(t^2)/2) * gaussianPDFReal 0 s x) :
    gaussianReal 0 s ((fun x => x+a) '' A) ≤ ENNReal.ofReal (Real.exp (-(t^2)/2)) * gaussianReal 0 s A := by
  simp only [gaussianReal_apply 0 hs]
  rw [← (measurePreserving_add_right volume a).setLIntegral_comp_emb (MeasurableEquiv.addRight a).measurableEmbedding, ← lintegral_const_mul'' _ (measurable_gaussianPDF 0 s).aemeasurable]
  apply setLIntegral_mono (measurable_const.mul (measurable_gaussianPDF 0 s))
  intro x hx
  simpa [gaussianPDF, ENNReal.ofReal_mul (Real.exp_pos _).le] using ENNReal.ofReal_le_ofReal (h x hx)

private lemma tailBd (s : ℝ≥0) (a t : ℝ) (ha : 0 < a) (h : (s : ℝ)*t^2 ≤ a^2) :
    gaussianReal 0 s {x | a ≤ |x|} ≤ ENNReal.ofReal (Real.exp (-(t^2)/2)) := by
  by_cases hs : s = 0
  · subst s
    simp [gaussianReal_zero_var, Measure.dirac_apply' _ (measurableSet_le measurable_const measurable_id.abs), not_le.mpr ha]
  have hp := shiftBd s hs (Ici 0) a t (fun x hx => dens s hs x a t hx ha.le h)
  have evenF (x : ℝ) : gaussianPDFReal 0 s (-x) = gaussianPDFReal 0 s x := by simp [gaussianPDFReal]
  have hn := shiftBd s hs (Iic 0) (-a) t (by
    intro x hx
    have hd := dens s hs (-x) a t (neg_nonneg.mpr hx) ha.le h
    rw [← evenF (x + -a), ← evenF x, neg_add, neg_neg]
    exact hd)
  have sub : {x : ℝ | a ≤ |x|} ⊆ ((fun x => x+a) '' Ici 0) ∪ ((fun x => x+ -a) '' Iic 0) := by
    intro x hx
    change a ≤ |x| at hx
    rcases le_abs.mp hx with hh | hh
    · exact Or.inl ⟨x-a, sub_nonneg.mpr hh, by ring⟩
    · exact Or.inr ⟨x+a, show x+a ≤ 0 by linarith, by ring⟩
  apply (measure_mono sub).trans
  apply (measure_union_le _ _).trans
  apply (add_le_add hp hn).trans
  rw [← mul_add]
  have eqm : gaussianReal 0 s (Ici 0) = gaussianReal 0 s (Ioi 0) := by
    simp only [gaussianReal_apply 0 hs, Measure.restrict_congr_set Ioi_ae_eq_Ici]
  rw [eqm, ← measure_union (by exact Set.disjoint_left.mpr (fun x hx hy => (not_lt_of_ge (show x ≤ 0 from hy)) (show 0 < x from hx))) measurableSet_Iic]
  simp

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_08515.main := by
  intro Ω X ι _ _ _ P _ ν u Z c t hc ht hu hm hl
  classical
  rw [show {ω | ∃ i, c*t ≤ |Z i ω|} = ⋃ i, {ω | c*t ≤ |Z i ω|} by ext; simp]
  apply (measure_iUnion_le _).trans
  rw [tsum_fintype, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro i _
  change P ((Z i) ⁻¹' {x : ℝ | c*t ≤ |x|}) ≤ _
  have hm' : MeasurableSet {x : ℝ | c*t ≤ |x|} := measurableSet_le measurable_const measurable_id.abs
  rw [← Measure.map_apply (hm i) hm', hl]
  rcases ht.eq_or_lt with ht | ht
  · subst t; simp
  apply tailBd _ _ _ (mul_pos hc ht)
  simp only [NNReal.coe_pow, coe_nnnorm, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hu i) _) (sq_nonneg _)
