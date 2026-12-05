import OMAStatements.S_mo_147288
import Mathlib

open MeasureTheory

namespace OMA.Aux147288
open OMA.S_mo_147288

theorem norm_cis (u : ℝ) : ‖cis u‖ = 1 := by
  unfold cis
  exact Complex.norm_exp_ofReal_mul_I u

theorem cis_sub_le (u v : ℝ) : ‖cis u - cis v‖ ≤ |u - v| := by
  have h0 : ((u : ℂ) * Complex.I) = (v : ℂ) * Complex.I + Complex.I * ((u - v : ℝ) : ℂ) := by
    push_cast
    ring
  have h1 : cis u - cis v = cis v * (Complex.exp (Complex.I * ((u - v : ℝ) : ℂ)) - 1) := by
    unfold cis
    rw [mul_sub, mul_one, ← Complex.exp_add, ← h0]
  rw [h1, norm_mul, norm_cis, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem wave_sub_le (k x y : Point) :
    ‖wave k x - wave k y‖ ≤ 2 * Real.pi * ‖k‖ * ‖x - y‖ := by
  unfold wave
  refine (cis_sub_le _ _).trans ?_
  have h1 : 2 * Real.pi * inner ℝ k x - 2 * Real.pi * inner ℝ k y =
      2 * Real.pi * inner ℝ k (x - y) := by
    rw [inner_sub_right]
    ring
  have h3 : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [h1, abs_mul, abs_of_pos h3, mul_assoc (2 * Real.pi)]
  exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm k (x - y)) h3.le

end OMA.Aux147288

theorem OMA.solution : type_of% @OMA.S_mo_147288.main := by
  intro n cells _ nodes samples radius err f k value tolerance hcover hint hdata hcompute
  have hfield : OMA.S_mo_147288.field f k =
      ∑ i, ∫ x, f x * OMA.S_mo_147288.wave k x ∂(cells i) := by
    unfold OMA.S_mo_147288.field
    rw [hcover]
    exact integral_finsetSum_measure (fun i _ => hint i)
  have hrule : OMA.S_mo_147288.rule cells nodes samples k =
      ∑ i, ∫ _x, samples i * OMA.S_mo_147288.wave k (nodes i) ∂(cells i) := by
    unfold OMA.S_mo_147288.rule
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const]
  have hdiff : ‖OMA.S_mo_147288.field f k - OMA.S_mo_147288.rule cells nodes samples k‖ ≤
      ∑ i, (err i + ‖samples i‖ * (2 * Real.pi * ‖k‖ * radius i)) *
        (cells i).real Set.univ := by
    rw [hfield, hrule, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← integral_sub (hint i)
      (integrable_const (samples i * OMA.S_mo_147288.wave k (nodes i)))]
    refine norm_integral_le_of_norm_le_const ?_
    filter_upwards [hdata i] with x hx
    have e : f x * OMA.S_mo_147288.wave k x - samples i * OMA.S_mo_147288.wave k (nodes i) =
        (f x - samples i) * OMA.S_mo_147288.wave k x +
          samples i * (OMA.S_mo_147288.wave k x - OMA.S_mo_147288.wave k (nodes i)) := by
      ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have hw1 : ‖OMA.S_mo_147288.wave k x‖ = 1 := OMA.Aux147288.norm_cis _
    have hw2 := OMA.Aux147288.wave_sub_le k x (nodes i)
    rw [hw1, mul_one]
    have h3 : 2 * Real.pi * ‖k‖ * ‖x - nodes i‖ ≤ 2 * Real.pi * ‖k‖ * radius i :=
      mul_le_mul_of_nonneg_left hx.1 (by positivity)
    have h4 : ‖samples i‖ *
        ‖OMA.S_mo_147288.wave k x - OMA.S_mo_147288.wave k (nodes i)‖ ≤
        ‖samples i‖ * (2 * Real.pi * ‖k‖ * radius i) :=
      mul_le_mul_of_nonneg_left (hw2.trans h3) (norm_nonneg _)
    linarith [hx.2]
  calc ‖OMA.S_mo_147288.field f k - value‖
      = ‖(OMA.S_mo_147288.field f k - OMA.S_mo_147288.rule cells nodes samples k) +
          (OMA.S_mo_147288.rule cells nodes samples k - value)‖ := by
        congr 1
        ring
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hdiff hcompute)
