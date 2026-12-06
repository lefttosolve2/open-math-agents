import OMAStatements.S_mo_147288
import Mathlib

namespace OMA.P147288

open OMA.S_mo_147288 MeasureTheory Set

theorem norm_cis (u : ℝ) : ‖cis u‖ = 1 := by
  unfold cis
  exact Complex.norm_exp_ofReal_mul_I u

theorem norm_cis_sub (a b : ℝ) : ‖cis a - cis b‖ ≤ |a - b| := by
  have h : cis a - cis b = cis b * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    unfold cis
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, norm_cis, one_mul]
  exact (Real.norm_exp_I_mul_ofReal_sub_one_le).trans (le_of_eq (Real.norm_eq_abs _))

theorem wave_sub (k x y : Point) :
    ‖wave k x - wave k y‖ ≤ 2 * Real.pi * ‖k‖ * ‖x - y‖ := by
  unfold wave
  refine (norm_cis_sub _ _).trans ?_
  rw [← mul_sub, ← inner_sub_right k x y, abs_mul, abs_of_pos (by positivity)]
  calc 2 * Real.pi * |inner ℝ k (x - y)| ≤ 2 * Real.pi * (‖k‖ * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm k (x - y)) (by positivity)
    _ = _ := by ring

theorem pt_bound (k x n : Point) (fx s : ℂ) (r e : ℝ) (hr : ‖x - n‖ ≤ r) (he : ‖fx - s‖ ≤ e) :
    ‖fx * wave k x - s * wave k n‖ ≤ e + ‖s‖ * (2 * Real.pi * ‖k‖ * r) := by
  have h : fx * wave k x - s * wave k n = (fx - s) * wave k x + s * (wave k x - wave k n) := by
    ring
  rw [h]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have h1 : ‖wave k x‖ = 1 := norm_cis _
  rw [h1, mul_one]
  have h2 := wave_sub k x n
  have h3 : 2 * Real.pi * ‖k‖ * ‖x - n‖ ≤ 2 * Real.pi * ‖k‖ * r := by
    gcongr
  have h4 : ‖s‖ * ‖wave k x - wave k n‖ ≤ ‖s‖ * (2 * Real.pi * ‖k‖ * r) :=
    mul_le_mul_of_nonneg_left (h2.trans h3) (norm_nonneg _)
  linarith

end OMA.P147288

open OMA.P147288 OMA.S_mo_147288 MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_147288.main := by
  intro n cells _ nodes samples radius err f k value tolerance hcover hint hdata hcompute
  have hsplit : field f k = ∑ i, ∫ x, f x * wave k x ∂(cells i) := by
    unfold field
    rw [hcover, integral_finset_sum_measure (fun i _ => hint i)]
  have hterm : ∀ i, ‖(∫ x, f x * wave k x ∂(cells i)) -
      (cells i).real univ • (samples i * wave k (nodes i))‖ ≤
      (err i + ‖samples i‖ * (2 * Real.pi * ‖k‖ * radius i)) * (cells i).real univ := by
    intro i
    rw [← integral_const, ← integral_sub (hint i) (integrable_const _)]
    apply norm_integral_le_of_norm_le_const
    filter_upwards [hdata i] with x hx
    exact pt_bound k x (nodes i) (f x) (samples i) (radius i) (err i) hx.1 hx.2
  have hdec : field f k - value = (∑ i, ((∫ x, f x * wave k x ∂(cells i)) -
      (cells i).real univ • (samples i * wave k (nodes i)))) +
      (rule cells nodes samples k - value) := by
    rw [hsplit, Finset.sum_sub_distrib]
    unfold rule
    ring
  rw [hdec]
  calc _ ≤ ‖∑ i, ((∫ x, f x * wave k x ∂(cells i)) -
        (cells i).real univ • (samples i * wave k (nodes i)))‖ +
        ‖rule cells nodes samples k - value‖ := norm_add_le _ _
    _ ≤ (∑ i, ‖(∫ x, f x * wave k x ∂(cells i)) -
        (cells i).real univ • (samples i * wave k (nodes i))‖) + tolerance :=
        add_le_add (norm_sum_le _ _) hcompute
    _ ≤ _ := by
        gcongr with i
        exact hterm i
