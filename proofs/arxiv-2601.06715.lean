import OMAStatements.S_arxiv_2601_06715
import Mathlib

open MeasureTheory

namespace OMA.X_arxiv_2601_06715
open OMA.S_arxiv_2601_06715
open ProbabilityTheory

lemma Z_pos (d : ℕ) {t : ℝ} (ht : 0 < t) : 0 < gaussianNormalizer d t := by
  unfold gaussianNormalizer; positivity

lemma K_nonneg (d : ℕ) {t : ℝ} (ht : 0 < t) (z : EuclideanSpace ℝ (Fin d)) :
    0 ≤ gaussianKernel d t z := by
  unfold gaussianKernel; exact div_nonneg (Real.exp_pos _).le (Z_pos d ht).le

lemma K_le (d : ℕ) {t : ℝ} (ht : 0 < t) (z : EuclideanSpace ℝ (Fin d)) :
    gaussianKernel d t z ≤ (gaussianNormalizer d t)⁻¹ := by
  unfold gaussianKernel
  rw [div_eq_mul_inv]
  have h1 : Real.exp (-‖z‖ ^ 2 / (2 * t)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    apply div_nonpos_of_nonpos_of_nonneg
    · nlinarith [sq_nonneg ‖z‖]
    · linarith
  have := Z_pos d ht
  calc Real.exp (-‖z‖ ^ 2 / (2 * t)) * (gaussianNormalizer d t)⁻¹
      ≤ 1 * (gaussianNormalizer d t)⁻¹ := by gcongr
    _ = _ := one_mul _

lemma K_cont (d : ℕ) (t : ℝ) : Continuous (gaussianKernel d t) := by
  unfold gaussianKernel; fun_prop

end OMA.X_arxiv_2601_06715

open OMA.S_arxiv_2601_06715 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2601_06715.main := by
  intro d n hn t ht μ _ x
  intro p estimate
  set Z := gaussianNormalizer d t with hZ
  have hZpos : 0 < Z := OMA.X_arxiv_2601_06715.Z_pos d ht
  set k : EuclideanSpace ℝ (Fin d) → ℝ := fun y => gaussianKernel d t (y - x) with hk
  have kmeas : Measurable k :=
    ((OMA.X_arxiv_2601_06715.K_cont d t).comp (continuous_id.sub continuous_const)).measurable
  have k0 : ∀ y, 0 ≤ k y := fun y => OMA.X_arxiv_2601_06715.K_nonneg d ht _
  have k1 : ∀ y, k y ≤ Z⁻¹ := fun y => OMA.X_arxiv_2601_06715.K_le d ht _
  have kL : MemLp k 2 μ := by
    refine MemLp.of_bound kmeas.aestronglyMeasurable Z⁻¹ (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (k0 y)]; exact k1 y
  have kint : Integrable k μ := kL.integrable (by norm_num)
  have hp : p = ∫ y, k y ∂μ := rfl
  set P := Measure.pi fun _ : Fin n => μ with hP
  set Y : Fin n → (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ := fun i s => k (s i) with hY
  have hind : ProbabilityTheory.iIndepFun Y P :=
    ProbabilityTheory.iIndepFun_pi (X := fun _ => k) (fun _ => kmeas.aemeasurable)
  have hYL : ∀ i, MemLp (Y i) 2 P := fun i =>
    kL.comp_measurePreserving (measurePreserving_eval _ i)
  have hYmeas : ∀ i, Measurable (Y i) := fun i => kmeas.comp (measurable_pi_apply i)
  have hEY : ∀ i, ∫ s, Y i s ∂P = p := by
    intro i
    have := integral_map (μ := P) (measurable_pi_apply i).aemeasurable
      (f := k) kmeas.aestronglyMeasurable
    rw [(measurePreserving_eval _ i).map_eq] at this
    exact this.symm
  have hVY : ∀ i, ProbabilityTheory.variance (Y i) P = ProbabilityTheory.variance k μ := by
    intro i
    have := ProbabilityTheory.variance_map (μ := P) (X := k) kmeas.aemeasurable
      (measurable_pi_apply i).aemeasurable
    rw [(measurePreserving_eval _ i).map_eq] at this
    exact this.symm
  have hest : estimate = fun s => (n : ℝ)⁻¹ * (∑ i, Y i) s := by
    funext s; simp [estimate, Y, k, Finset.sum_apply]
  have hSmeas : Measurable (∑ i, Y i) := by
    have h := Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun i _ => hYmeas i
    convert h using 1; funext s; simp [Finset.sum_apply]
  have hEest : ∫ s, estimate s ∂P = p := by
    rw [hest, integral_const_mul]
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ => (hYL i).integrable (by norm_num)]
    simp only [hEY, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  have hVar : ∫ s, (estimate s - p) ^ 2 ∂P = ProbabilityTheory.variance estimate P := by
    rw [ProbabilityTheory.variance_eq_integral, hEest]
    rw [hest]; exact (hSmeas.const_mul _).aemeasurable
  have hVsum : ProbabilityTheory.variance (∑ i, Y i) P = n * ProbabilityTheory.variance k μ := by
    rw [ProbabilityTheory.IndepFun.variance_sum (fun i _ => hYL i)
      (fun i _ j _ hij => hind.indepFun hij)]
    simp [hVY]
  have hVk : ProbabilityTheory.variance k μ ≤ p * Z⁻¹ := by
    refine (ProbabilityTheory.variance_le_expectation_sq kmeas.aestronglyMeasurable).trans ?_
    rw [hp, ← integral_mul_const]
    apply integral_mono_of_nonneg (ae_of_all _ fun y => sq_nonneg (k y)) (kint.mul_const _)
    refine ae_of_all _ fun y => ?_
    nlinarith [k0 y, k1 y]
  rw [hVar, hest, ProbabilityTheory.variance_const_mul, hVsum]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_eq_mul_inv, mul_inv]
  calc ((n : ℝ)⁻¹) ^ 2 * (n * ProbabilityTheory.variance k μ)
      = (n : ℝ)⁻¹ * ProbabilityTheory.variance k μ := by field_simp
    _ ≤ (n : ℝ)⁻¹ * (p * Z⁻¹) := by gcongr
    _ = p * ((n : ℝ)⁻¹ * Z⁻¹) := by ring

