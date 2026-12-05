import OMAStatements.S_arxiv_1811_05300
import Mathlib

open OMA.S_arxiv_1811_05300

theorem OMA.aux_freq_1811 (n : ℕ) :
    (1 : ℝ) ≤ frequency n ∧ (n : ℝ) ≤ frequency n ∧ frequency n ≤ 2 * (2 * n + 1) := by
  unfold frequency
  have h1 : (1 : ℝ) ≤ Real.pi / 2 := by
    have := Real.pi_gt_three
    linarith
  have h2 : Real.pi / 2 ≤ 2 := by
    have := Real.pi_le_four
    linarith
  have h3 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  push_cast
  refine ⟨?_, ?_, ?_⟩ <;>
    nlinarith [mul_nonneg h3 (sub_nonneg.2 h1), mul_nonneg h3 (sub_nonneg.2 h2)]

theorem OMA.aux_summ_1811 (c : ℝ) (hc : 0 < c) :
    Summable (fun n : ℕ => frequency n * (Real.exp (-c * frequency n ^ 2) / 2)) := by
  have hs : Summable (fun n : ℕ => 2 * ((n : ℝ) ^ 1 * Real.exp (-c * n)) +
      (n : ℝ) ^ 0 * Real.exp (-c * n)) :=
    ((Real.summable_pow_mul_exp_neg_nat_mul 1 hc).mul_left 2).add
      (Real.summable_pow_mul_exp_neg_nat_mul 0 hc)
  refine hs.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
  · obtain ⟨h1, -, -⟩ := OMA.aux_freq_1811 n
    exact mul_nonneg (by linarith) (by positivity)
  · obtain ⟨h1, h2, h3⟩ := OMA.aux_freq_1811 n
    have hF2 : (n : ℝ) ≤ frequency n ^ 2 := by nlinarith
    have hexp : Real.exp (-c * frequency n ^ 2) ≤ Real.exp (-c * n) := by
      apply Real.exp_le_exp.2
      have := mul_le_mul_of_nonneg_left hF2 hc.le
      linarith
    calc frequency n * (Real.exp (-c * frequency n ^ 2) / 2)
        ≤ (2 * (2 * n + 1)) * (Real.exp (-c * n) / 2) :=
          mul_le_mul h3 (by linarith) (by positivity) (by positivity)
      _ = 2 * ((n : ℝ) ^ 1 * Real.exp (-c * n)) + (n : ℝ) ^ 0 * Real.exp (-c * n) := by ring

theorem OMA.aux_deriv_1811 (δ t : ℝ) (hδ : 0 < δ) (ht : 0 < t) (T T' : ℝ → ℝ)
    (hT : ∀ z, HasDerivAt T (T' z) z) (hTb : ∀ z, |T z| ≤ 1) (hT'b : ∀ z, |T' z| ≤ 1)
    (c : ℕ → ℝ) (hc : ∀ n, |c n| ≤ 1) (x : ℝ) :
    deriv (fun z => ∑' n : ℕ, heatWeight δ t n * c n * T (frequency n * z)) x =
      ∑' n : ℕ, heatWeight δ t n * c n * (frequency n * T' (frequency n * x)) := by
  have hpos : 0 < t * δ := mul_pos ht hδ
  have hw : ∀ n, 0 ≤ heatWeight δ t n := fun n => by
    unfold heatWeight
    positivity
  have hF : ∀ n, 0 ≤ frequency n := fun n => by
    have := (OMA.aux_freq_1811 n).1
    linarith
  have hsu : Summable (fun n : ℕ => frequency n * heatWeight δ t n) :=
    OMA.aux_summ_1811 (t * δ) hpos
  have hsw : Summable (fun n : ℕ => heatWeight δ t n) :=
    hsu.of_nonneg_of_le hw (fun n => le_mul_of_one_le_left (hw n) (OMA.aux_freq_1811 n).1)
  refine HasDerivAt.deriv ?_
  refine hasDerivAt_tsum (u := fun n => frequency n * heatWeight δ t n)
    (g := fun n z => heatWeight δ t n * c n * T (frequency n * z))
    (g' := fun n z => heatWeight δ t n * c n * (frequency n * T' (frequency n * z)))
    (y₀ := 0) hsu ?_ ?_ ?_ x
  · intro n y
    have h1 := ((hT (frequency n * y)).comp y
      ((hasDerivAt_id y).const_mul (frequency n))).const_mul (heatWeight δ t n * c n)
    have h2 : HasDerivAt (fun z => heatWeight δ t n * c n * T (frequency n * z))
        (heatWeight δ t n * c n * (T' (frequency n * y) * (frequency n * 1))) y := h1
    have e : heatWeight δ t n * c n * (frequency n * T' (frequency n * y)) =
        heatWeight δ t n * c n * (T' (frequency n * y) * (frequency n * 1)) := by ring
    show HasDerivAt (fun z => heatWeight δ t n * c n * T (frequency n * z))
      (heatWeight δ t n * c n * (frequency n * T' (frequency n * y))) y
    rw [e]
    exact h2
  · intro n y
    show ‖heatWeight δ t n * c n * (frequency n * T' (frequency n * y))‖ ≤
      frequency n * heatWeight δ t n
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hw n), abs_of_nonneg (hF n)]
    calc heatWeight δ t n * |c n| * (frequency n * |T' (frequency n * y)|)
        ≤ heatWeight δ t n * 1 * (frequency n * 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hc n) (hw n))
            (mul_le_mul_of_nonneg_left (hT'b _) (hF n))
            (mul_nonneg (hF n) (abs_nonneg _)) (mul_nonneg (hw n) zero_le_one)
      _ = frequency n * heatWeight δ t n := by ring
  · show Summable (fun n => heatWeight δ t n * c n * T (frequency n * 0))
    refine Summable.of_norm_bounded hsw (fun n => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hw n)]
    calc heatWeight δ t n * |c n| * |T (frequency n * 0)|
        ≤ heatWeight δ t n * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hc n) (hw n)) (hTb _) (abs_nonneg _)
            (mul_nonneg (hw n) zero_le_one)
      _ = heatWeight δ t n := by ring

theorem OMA.solution : type_of% @OMA.S_arxiv_1811_05300.main := by
  intro δ t x y hδ ht _ _
  have hs : ∀ z, |Real.sin z| ≤ 1 := Real.abs_sin_le_one
  have hc : ∀ z, |Real.cos z| ≤ 1 := Real.abs_cos_le_one
  have hns : ∀ z, |(-Real.sin z)| ≤ 1 := fun z => by
    rw [abs_neg]
    exact Real.abs_sin_le_one z
  have e1 : (fun z => kernel Real.sin δ t z y) = fun z => ∑' n : ℕ,
      heatWeight δ t n * Real.sin (frequency n * y) * Real.sin (frequency n * z) := by
    funext z
    unfold kernel
    exact tsum_congr fun n => by ring
  have e3 : (fun z => kernel Real.cos δ t z y) = fun z => ∑' n : ℕ,
      heatWeight δ t n * Real.cos (frequency n * y) * Real.cos (frequency n * z) := by
    funext z
    unfold kernel
    exact tsum_congr fun n => by ring
  have e2 : (fun z => kernel Real.cos δ t x z) = fun z => ∑' n : ℕ,
      heatWeight δ t n * Real.cos (frequency n * x) * Real.cos (frequency n * z) := rfl
  have e4 : (fun z => kernel Real.sin δ t x z) = fun z => ∑' n : ℕ,
      heatWeight δ t n * Real.sin (frequency n * x) * Real.sin (frequency n * z) := rfl
  rw [e1, e2, e3, e4]
  rw [OMA.aux_deriv_1811 δ t hδ ht Real.sin Real.cos Real.hasDerivAt_sin hs hc
      (fun n => Real.sin (frequency n * y)) (fun n => hs _) x,
    OMA.aux_deriv_1811 δ t hδ ht Real.cos (fun z => -Real.sin z) Real.hasDerivAt_cos hc hns
      (fun n => Real.cos (frequency n * x)) (fun n => hc _) y,
    OMA.aux_deriv_1811 δ t hδ ht Real.cos (fun z => -Real.sin z) Real.hasDerivAt_cos hc hns
      (fun n => Real.cos (frequency n * y)) (fun n => hc _) x,
    OMA.aux_deriv_1811 δ t hδ ht Real.sin Real.cos Real.hasDerivAt_sin hs hc
      (fun n => Real.sin (frequency n * x)) (fun n => hs _) y]
  constructor
  · rw [← tsum_neg]
    exact tsum_congr fun n => by ring
  · rw [← tsum_neg]
    exact tsum_congr fun n => by ring
