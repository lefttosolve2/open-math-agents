import OMAStatements.S_mo_179708
import Mathlib

open scoped NNReal
open OMA.S_mo_179708 ProbabilityTheory MeasureTheory

private lemma tilt (c : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (x : ℝ) :
    likelihood c v x * gaussianPDFReal 0 v x = gaussianPDFReal 0 v (x + c*v) := by
  have h : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  unfold likelihood gaussianPDFReal
  simp only [sub_zero]
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  field_simp
  ring

private lemma advance (c t z s x : ℝ) :
    likelihood c (t+s) (z+x) = likelihood c t z * likelihood c s x := by
  unfold likelihood
  rw [← Real.exp_add]
  congr 1
  ring

private lemma partition (c : ℝ) (n : ℕ) (v : Fin n → ℝ≥0) (x : Fin n → ℝ) :
    likelihood c (∑ i, (v i : ℝ)) (∑ i, x i) = ∏ i, likelihood c (v i) (x i) := by
  unfold likelihood
  rw [← Real.exp_sum]
  congr 1
  simp_rw [sub_eq_add_neg, div_eq_mul_inv]
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.sum_mul]

private lemma price_shift (t z c : ℝ) :
    asset t (z+c*t) = asset t z * Real.exp (c*t) := by
  unfold asset
  rw [← Real.exp_add]
  congr 1
  ring

theorem OMA.solution : type_of% @OMA.S_mo_179708.main := by
  intro c
  refine ⟨fun t z => Real.exp_pos _, ?_, ?_, ?_, ?_, ?_⟩
  · intro Ω _ P T Z hZ
    let f := fun ω => likelihood c T (Z ω)
    have hm : AEMeasurable (fun ω => ENNReal.ofReal (f ω)) P := by
      have h := hZ.aemeasurable
      dsimp [f, likelihood]
      fun_prop
    have hf (ω : Ω) : 0 < f ω := Real.exp_pos _
    have hn : (∫ ω, f ω ∂P) = 1 := by
      have hmg := mgf_gaussianReal hZ.map_eq (-c)
      have he (ω : Ω) : f ω = Real.exp (-(c^2*(T:ℝ)/2)) * Real.exp (-c * Z ω) := by
        dsimp [f, likelihood]
        rw [← Real.exp_add]
        congr 1
        ring
      simp_rw [he]
      rw [integral_const_mul]
      change Real.exp _ * mgf Z P (-c) = 1
      rw [hmg, ← Real.exp_add, ← Real.exp_zero]
      congr 1
      ring
    have hi : Integrable f P := by
      by_contra h
      rw [integral_undef h] at hn
      exact zero_ne_one hn
    refine ⟨⟨?_⟩, withDensity_absolutelyContinuous _ _, withDensity_absolutelyContinuous' hm ?_⟩
    · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      change (∫⁻ ω, ENNReal.ofReal (f ω) ∂P) = 1
      rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun ω => (hf ω).le),
        hn, ENNReal.ofReal_one]
    · exact Filter.Eventually.of_forall fun ω => (ENNReal.ofReal_pos.mpr (hf ω)).ne'
  · intro t z v hv
    have h (x : ℝ) : likelihood c (t+v) (z+x) * gaussianPDFReal 0 v x =
        likelihood c t z * gaussianPDFReal (-c*v) v x := by
      rw [advance, mul_assoc, tilt c v hv]
      simp only [gaussianPDFReal, sub_zero, neg_mul, sub_neg_eq_add]
    simp_rw [h]
    rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ hv, mul_one]
  · intro n v x hv
    rw [partition, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => tilt c (v i) (hv i) (x i)
  · intro t z θ θ' α β
    have hp : asset t z ≠ 0 := (Real.exp_pos _).ne'
    have he : Real.exp (c*t) ≠ 0 := (Real.exp_pos _).ne'
    rw [price_shift, neg_mul, Real.exp_neg]
    constructor
    · rintro ⟨hd, hb⟩
      refine ⟨?_, by rwa [← hd] at hb⟩
      field_simp
      apply mul_right_cancel₀ hp
      linear_combination -hd
    · rintro ⟨rfl, hb⟩
      constructor
      · field_simp
      · field_simp
        linear_combination hb
  · intro t z
    simp only [asset, Real.log_exp, inv_inj, ne_eq, Real.exp_injective.eq_iff]
    refine ⟨by ring, by ring, ?_⟩
    intro h heq
    apply h
    linarith
