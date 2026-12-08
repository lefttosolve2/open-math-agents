import OMAStatements.S_mo_431922
import Mathlib

/-!
Reflection symmetry keeps the mean of the uniform density at zero after one step.
A density supported on the left half stays there under iteration, as a continuous test detects.
-/

open OMA.S_mo_431922 Set MeasureTheory Filter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_431922.main) := by
  classical
  let u : ℝ → ℝ := fun _ => 1 / 2
  have hu : Density u := ⟨by intros; norm_num [u], intervalIntegrable_const, by norm_num [u, intervalIntegral.integral_const]⟩
  have heven (g : ℝ → ℝ) (hg : ∀ x, g (-x) = g x) : mean g = 0 := by
    have h := intervalIntegral.integral_comp_neg (fun x : ℝ => x * g x) (a := -1) (b := 1)
    simp only [hg, neg_mul, intervalIntegral.integral_neg, neg_neg] at h
    unfold mean
    linarith
  have hm : mean u = 0 := heven u (fun _ => rfl)
  have hs (β : ℝ) : mean (step β u) = 0 := by
    apply heven
    intro x
    simp only [step, hm, mul_zero, zero_sub, neg_neg]
    rw [min_comm (-x) x, max_comm (-x) x]
  let f : ℝ → ℝ := {x : ℝ | x ≤ -(1 / 2 : ℝ)}.indicator (fun _ => 2)
  have hf : Density f := by
    refine ⟨fun x _ => ?_, ?_, ?_⟩
    · exact Set.indicator_nonneg (fun _ _ => by norm_num) x
    · rw [intervalIntegrable_iff]
      exact (intervalIntegrable_const (c := (2 : ℝ))).def'.indicator measurableSet_Iic
    · change (∫ x in (-1 : ℝ)..1, {x : ℝ | x ≤ -(1 / 2 : ℝ)}.indicator (fun _ => (2 : ℝ)) x) = 1
      rw [intervalIntegral.integral_indicator (show -(1 / 2 : ℝ) ∈ Icc (-1) 1 by constructor <;> norm_num)]
      norm_num [intervalIntegral.integral_const]
  have hw (β a : ℝ) (ha : 0 ≤ a) : ¬ WeakLimit β f a := by
    let φ := fun x : ℝ => max 0 (x + 1 / 2)
    intro w
    have ht := w φ (by dsimp [φ]; fun_prop)
    have hz (n : ℕ) (x : ℝ) (hx : -(1 / 2 : ℝ) < x) : (step β)^[n] f x = 0 := by
      induction n with
      | zero => exact Set.indicator_of_notMem (show x ∉ {t : ℝ | t ≤ -(1 / 2 : ℝ)} from not_le.mpr hx) (fun _ : ℝ => (2 : ℝ))
      | succ n ih => rw [Function.iterate_succ_apply', step, ih, mul_zero]
    have hprod (n : ℕ) (x : ℝ) : φ x * (step β)^[n] f x = 0 := by
      by_cases hx : -(1 / 2 : ℝ) < x
      · rw [hz n x hx, mul_zero]
      · have : x + 1 / 2 ≤ 0 := by linarith [le_of_not_gt hx]
        exact mul_eq_zero_of_left (max_eq_left this) _
    simp only [hprod, intervalIntegral.integral_zero] at ht
    have eq : 0 = φ a := tendsto_nhds_unique tendsto_const_nhds ht
    have : a + 1 / 2 ≤ φ a := le_max_right _ _
    linarith
  rintro (h | h | h | h)
  · have := h (1 / 2) (by norm_num) (by norm_num) u hu
    rw [hm, hs] at this
    exact (lt_irrefl _ this)
  · have := h 2 (by norm_num) u hu
    rw [hm, hs] at this
    exact (lt_irrefl _ this)
  · exact hw _ _ le_rfl (h (1 / 2) (by norm_num) (by norm_num) f hf)
  · exact hw _ _ zero_le_one (h 2 (by norm_num) f hf)
