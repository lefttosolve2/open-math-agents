import OMAStatements.S_mo_254059
import Mathlib

open MeasureTheory Set Metric

namespace OMA.P_mo_254059

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

lemma eval_smul_hom {n d : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F.IsHomogeneous d)
    (r : ℝ) (x : E n) :
    MvPolynomial.eval (fun i => (r • x) i) F = r ^ d * MvPolynomial.eval (fun i => x i) F := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hdeg : ∑ i ∈ m.support, m i = d := by
    have := hF (MvPolynomial.mem_support_iff.mp hm)
    rw [Finsupp.weight_apply, Finsupp.sum] at this
    simpa using this
  simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  rw [hdeg]
  ring

lemma ioipow_univ (k : ℕ) : Measure.volumeIoiPow k univ = ⊤ := by
  apply ENNReal.eq_top_of_forall_nnreal_le
  intro r
  set x : ℝ := (k + 1) * r + 1 with hx
  have hxpos : 0 < x := by positivity
  have h := Measure.volumeIoiPow_apply_Iio k ⟨x, hxpos⟩
  refine le_trans ?_ (h.symm.le.trans (measure_mono (subset_univ _)))
  simp only
  rw [← ENNReal.ofReal_coe_nnreal]
  apply ENNReal.ofReal_le_ofReal
  have hx1 : 1 ≤ x := by rw [hx]; have := r.2; nlinarith
  have hk : (0 : ℝ) < k + 1 := by positivity
  rw [le_div_iff₀ hk]
  have : x ≤ x ^ (k + 1) := by
    calc x = x ^ 1 := (pow_one x).symm
      _ ≤ x ^ (k + 1) := pow_le_pow_right₀ hx1 (by omega)
  have hr := r.2
  nlinarith

lemma ioipow_singleton (k : ℕ) (R : Ioi (0 : ℝ)) : Measure.volumeIoiPow k {R} = 0 := by
  rw [Measure.volumeIoiPow, withDensity_apply _ (measurableSet_singleton _)]
  apply setLIntegral_measure_zero
  rw [comap_subtype_coe_apply measurableSet_Ioi, image_singleton]
  exact measure_singleton _

lemma ioipow_Iic (k : ℕ) (R : Ioi (0 : ℝ)) :
    Measure.volumeIoiPow k (Iic R) = Measure.volumeIoiPow k (Iio R) := by
  apply le_antisymm
  · rw [← Iio_insert, insert_eq]
    calc Measure.volumeIoiPow k ({R} ∪ Iio R)
        ≤ Measure.volumeIoiPow k {R} + Measure.volumeIoiPow k (Iio R) := measure_union_le _ _
      _ = Measure.volumeIoiPow k (Iio R) := by rw [ioipow_singleton, zero_add]
  · exact measure_mono Iio_subset_Iic_self

end OMA.P_mo_254059

open OMA.P_mo_254059 in

theorem OMA.solution : type_of% @OMA.S_mo_254059.main := by
  intro n d F hn hd hF μ
  have hdim : Module.finrank ℝ (E n) = n := finrank_euclideanSpace_fin
  haveI : Nontrivial (E n) := Module.nontrivial_of_finrank_pos (by rw [hdim]; exact hn)
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  set c : sphere (0 : E n) 1 → ℝ := fun θ => |MvPolynomial.eval (fun i => θ.val i) F| with hc
  set S : Set (E n) := {x | |MvPolynomial.eval (fun i => x i) F| ≤ 1} with hS
  set T : Set (sphere (0 : E n) 1 × Ioi (0 : ℝ)) :=
    {p | |MvPolynomial.eval (fun i => (p.2.1 • p.1.1) i) F| ≤ 1} with hT
  have hTm : MeasurableSet T := by
    apply measurableSet_le _ measurable_const
    apply Continuous.measurable
    apply continuous_abs.comp
    apply (MvPolynomial.continuous_eval F).comp
    fun_prop
  -- polar decomposition
  have hpre : (Subtype.val ⁻¹' S : Set ({0}ᶜ : Set (E n))) = homeomorphUnitSphereProd (E n) ⁻¹' T := by
    ext x
    simp only [hS, hT, mem_preimage, mem_setOf_eq, homeomorphUnitSphereProd_apply_snd_coe,
      homeomorphUnitSphereProd_apply_fst_coe]
    have hx0 : ‖(x : E n)‖ ≠ 0 := norm_ne_zero_iff.mpr x.2
    rw [smul_smul, mul_inv_cancel₀ hx0, one_smul]
  have hstep : μ S = (μ.toSphere.prod (Measure.volumeIoiPow (n - 1))) T := by
    have hmp := Measure.measurePreserving_homeomorphUnitSphereProd μ
    rw [hdim] at hmp
    rw [← hmp.measure_preimage hTm.nullMeasurableSet, ← hpre,
      comap_subtype_coe_apply (measurableSet_singleton _).compl, Subtype.image_preimage_coe]
    rw [← measure_diff_null (measure_singleton (0 : E n)), diff_eq, inter_comm]
  have hslice : ∀ θ : sphere (0 : E n) 1,
      Measure.volumeIoiPow (n - 1) (Prod.mk θ ⁻¹' T) =
        ENNReal.rpow (ENNReal.ofReal (c θ)) (-(n : ℝ) / (d : ℝ)) / n := by
    intro θ
    have hset : Prod.mk θ ⁻¹' T = {r : Ioi (0 : ℝ) | r.1 ^ d * c θ ≤ 1} := by
      ext r
      simp only [hT, hc, mem_preimage, mem_setOf_eq]
      rw [eval_smul_hom hF, abs_mul, abs_of_pos (pow_pos r.2 d)]
    rw [hset]
    rcases (abs_nonneg (MvPolynomial.eval (fun i => θ.val i) F)).lt_or_eq with hcp | hc0
    · -- positive case
      have hcθ : 0 < c θ := hcp
      set R : ℝ := c θ ^ (-(1 : ℝ) / d) with hR
      have hRpos : 0 < R := Real.rpow_pos_of_pos hcθ _
      have hRd : R ^ d = (c θ)⁻¹ := by
        rw [hR, ← Real.rpow_natCast, ← Real.rpow_mul hcθ.le]
        rw [show -(1 : ℝ) / d * d = -1 by field_simp, Real.rpow_neg_one]
      have hset2 : {r : Ioi (0 : ℝ) | r.1 ^ d * c θ ≤ 1} = Iic ⟨R, hRpos⟩ := by
        ext r
        simp only [mem_setOf_eq, mem_Iic, Subtype.mk_le_mk]
        rw [← le_div_iff₀ hcθ, one_div, ← hRd]
        exact pow_le_pow_iff_left₀ (le_of_lt r.2) hRpos.le (by omega)
      rw [hset2, ioipow_Iic, Measure.volumeIoiPow_apply_Iio, Nat.sub_add_cancel hn]
      simp only
      have hcast : ((n - 1 : ℕ) : ℝ) + 1 = n := by
        rw [Nat.cast_sub hn]; push_cast; ring
      rw [hcast, ENNReal.rpow_eq_pow, ENNReal.ofReal_rpow_of_pos hcθ,
        ENNReal.ofReal_div_of_pos hnpos, ENNReal.ofReal_natCast]
      congr 2
      rw [hR, ← Real.rpow_natCast, ← Real.rpow_mul hcθ.le]
      congr 1; ring
    · -- zero case
      have hcθ : c θ = 0 := hc0.symm
      have hset2 : {r : Ioi (0 : ℝ) | r.1 ^ d * c θ ≤ 1} = univ := by
        ext r; simp [hcθ]
      rw [hset2, ioipow_univ, hcθ, ENNReal.ofReal_zero, ENNReal.rpow_eq_pow,
        ENNReal.zero_rpow_of_neg (by
          apply div_neg_of_neg_of_pos (by linarith) hdpos),
        ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top n)]
  have hmain : μ S = ∫⁻ θ, ENNReal.rpow (ENNReal.ofReal (c θ)) (-(n : ℝ) / (d : ℝ)) / n
      ∂μ.toSphere := by
    rw [hstep, Measure.prod_apply hTm]
    exact lintegral_congr fun θ => hslice θ
  show μ S < ⊤ ↔ _
  have hn0 : (n : ENNReal) ≠ 0 := by exact_mod_cast hn.ne'
  have hinv : (n : ENNReal)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hn0
  have hinv0 : (n : ENNReal)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top n)
  rw [hmain]
  simp_rw [div_eq_mul_inv]
  rw [lintegral_mul_const' _ _ hinv]
  constructor
  · intro h
    by_contra hc
    rw [not_lt, top_le_iff] at hc
    rw [hc, ENNReal.top_mul hinv0] at h
    exact lt_irrefl _ h
  · intro h
    exact ENNReal.mul_lt_top h (lt_top_iff_ne_top.mpr hinv)
