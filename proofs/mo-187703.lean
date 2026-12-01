import OMAStatements.S_mo_187703
import Mathlib
open MeasureTheory ProbabilityTheory Filter OMA.S_mo_187703

namespace OMA.S_mo_187703.sol

lemma smooth : SmoothLaw (gaussianReal 0 1) := by
  refine ⟨gaussianPDFReal 0 1, ?_, fun x => gaussianPDFReal_nonneg _ _ _, ?_⟩
  · unfold gaussianPDFReal
    fun_prop
  · rw [gaussianReal_of_var_ne_zero _ one_ne_zero]
    rfl

lemma half : (gaussianReal 0 1 (Set.Iic 0)).toReal = 1/2 := by
  have hn : (gaussianReal 0 1).map Neg.neg = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have h1 : gaussianReal 0 1 (Set.Iic 0) = gaussianReal 0 1 (Set.Ici 0) := by
    conv_lhs => rw [← hn]
    rw [Measure.map_apply measurable_neg measurableSet_Iic]
    congr 1
    ext x; simp
  haveI : NullSingletonClass (gaussianReal 0 1) :=
    ⟨fun x => (gaussianReal_absolutelyContinuous 0 one_ne_zero) (Real.volume_singleton)⟩
  have h2 : gaussianReal 0 1 (Set.Ici 0) = gaussianReal 0 1 (Set.Ioi 0) :=
    (measure_congr Ioi_ae_eq_Ici).symm
  have h3 : gaussianReal 0 1 (Set.Iic 0) + gaussianReal 0 1 (Set.Ioi 0) = 1 := by
    have := measure_add_measure_compl (μ := gaussianReal 0 1) (measurableSet_Iic (a := (0:ℝ)))
    simpa [Set.compl_Iic] using this
  rw [← h2, ← h1] at h3
  have h4 : gaussianReal 0 1 (Set.Iic 0) = 1/2 := by
    have : (2:ENNReal) * gaussianReal 0 1 (Set.Iic 0) = 1 := by rw [two_mul]; exact h3
    rw [one_div]
    exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact this)
  rw [h4]; simp

lemma big (n : ℕ) (hn : Odd n) (x : Fin n → ℝ) :
    (1:ℝ)/2 ≤ |empirical n 1 0 (gaussianReal 0 1) x| := by
  unfold empirical
  simp only [zero_mul]
  rw [half]
  rw [Finset.sum_boole]
  obtain ⟨m, rfl⟩ := hn
  set k := (Finset.univ.filter (fun i : Fin (2*m+1) => x i ≤ 0)).card with hk
  have hnpos : (0:ℝ) < ((2*m+1 : ℕ) : ℝ) := by positivity
  have hodd : (2*(k:ℤ) - (2*m+1)) ≠ 0 := by omega
  have hz : (1:ℝ) ≤ |(2*(k:ℝ) - ((2*m+1 : ℕ) : ℝ))| := by
    have : (1:ℤ) ≤ |2*(k:ℤ) - (2*m+1)| := Int.one_le_abs hodd
    have h' : ((1:ℤ):ℝ) ≤ ((|2*(k:ℤ) - (2*m+1)| : ℤ) : ℝ) := by exact_mod_cast this
    push_cast at h'
    simpa using h'
  have e : ((2*m+1 : ℕ) : ℝ) ^ (2*(1:ℝ)) * ((k:ℝ) / ((2*m+1 : ℕ) : ℝ) - 1/2)
      = ((2*m+1 : ℕ) : ℝ) * (2*(k:ℝ) - ((2*m+1 : ℕ) : ℝ)) / 2 := by
    rw [show (2*(1:ℝ)) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    field_simp
  rw [e, abs_div, abs_mul, abs_of_pos hnpos]
  have : (1:ℝ) ≤ ((2*m+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  rw [abs_of_pos (by norm_num : (0:ℝ) < 2)]
  nlinarith

end OMA.S_mo_187703.sol

open OMA.S_mo_187703.sol in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_187703.main) := by
  intro H
  have h := H (gaussianReal 0 1) smooth 1 one_pos 0 le_rfl
  have hc := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h
    (F := {x : ℝ | 1/2 ≤ |x|}) (isClosed_le continuous_const continuous_abs)
  have h1 : (1:ENNReal) ≤ limsup (fun n : ℕ => ((empiricalLaw (gaussianReal 0 1) n 1 0 : ProbabilityMeasure ℝ) : Measure ℝ) {x : ℝ | 1/2 ≤ |x|}) atTop := by
    apply Filter.le_limsup_of_frequently_le'
    rw [Filter.frequently_atTop]
    intro a
    refine ⟨2*a+1, by omega, ?_⟩
    have hm : MeasurableSet {x : ℝ | 1/2 ≤ |x|} :=
      (isClosed_le continuous_const continuous_abs).measurableSet
    show 1 ≤ ((Measure.pi (fun _ : Fin (2*a+1) => gaussianReal 0 1)).map (empirical (2*a+1) 1 0 (gaussianReal 0 1))) _
    have hmeas : AEMeasurable (empirical (2*a+1) 1 0 (gaussianReal 0 1)) (Measure.pi (fun _ : Fin (2*a+1) => gaussianReal 0 1)) := by
      apply Measurable.aemeasurable
      unfold empirical
      have hsum : Measurable (fun x : Fin (2*a+1) → ℝ =>
          ∑ i : Fin (2*a+1), if x i ≤ 0 * ((2*a+1:ℕ):ℝ)^(-(1:ℝ)) then (1:ℝ) else 0) := by
        apply Finset.measurable_sum
        intro i hi
        exact Measurable.ite
          (measurableSet_le (measurable_pi_apply i) measurable_const)
          measurable_const measurable_const
      exact (hsum.div_const _ |>.sub measurable_const).const_mul _
    rw [Measure.map_apply_of_aemeasurable hmeas hm]
    have : (empirical (2*a+1) 1 0 (gaussianReal 0 1)) ⁻¹' {x : ℝ | 1/2 ≤ |x|} = Set.univ := by
      ext x; simpa using big (2*a+1) ⟨a, rfl⟩ x
    rw [this, measure_univ]
  have h2 : ((brownianMarginal 0 : ProbabilityMeasure ℝ) : Measure ℝ) {x : ℝ | 1/2 ≤ |x|} = 0 := by
    show gaussianReal 0 (Real.toNNReal 0) _ = 0
    rw [Real.toNNReal_zero, gaussianReal_zero_var, Measure.dirac_apply' _ (isClosed_le continuous_const continuous_abs).measurableSet]
    simp
  rw [h2] at hc
  have := h1.trans hc
  simp at this
