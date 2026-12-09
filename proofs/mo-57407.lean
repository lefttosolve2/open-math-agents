import OMAStatements.S_mo_57407
import Mathlib

open OMA.S_mo_57407

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_57407.main := by
  intro Ω _ P _ m n hm hn X hX b d K hb hd hK R hR
  have hXi : ∀ i, HasGaussianLaw (fun ω => X ω i) P := fun i =>
    hX.map_fun (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Obs m n => ℝ) i)
  have hL2 : ∀ i, MemLp (fun ω => w i * X ω i) 2 P := fun i =>
    (hXi i).memLp_two.const_mul _
  let L : (Obs m n → ℝ) →L[ℝ] ℝ :=
    ∑ i, w i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Obs m n => ℝ) i
  have hZeq : (fun ω => ∑ i, w i * X ω i) = fun ω => L (X ω) := by
    funext ω; simp [L]
  have hZ : HasGaussianLaw (fun ω => ∑ i, w i * X ω i) P := by
    rw [hZeq]; exact hX.map_fun L
  have hmean : (∫ ω, (∑ i, w i * X ω i) ∂P) = d := by
    rw [integral_finset_sum _ (fun i _ => (hL2 i).integrable one_le_two)]
    simp only [integral_const_mul, Fintype.sum_sum_type, hb, hd, w, Sum.elim_inl,
      Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (m : ℝ) ≠ 0 := by positivity
    have : (n : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have hvar : variance (fun ω => ∑ i, w i * X ω i) P =
      ∑ i, ∑ j, w i * (w j * K i j) := by
    rw [variance_fun_sum hL2]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [covariance_const_mul_left, covariance_const_mul_right, hK]
  have hmap := hZ.map_eq_gaussianReal
  rw [hmean, hvar] at hmap
  rw [show {ω | (∑ i, w i * X ω i) ∈ R} =
    (fun ω => ∑ i, w i * X ω i) ⁻¹' R from rfl,
    ← Measure.map_apply_of_aemeasurable hZ.aemeasurable hR, hmap]
