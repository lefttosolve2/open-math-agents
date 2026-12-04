import OMAStatements.S_mo_296708
import Mathlib

namespace OMA.X_mo_296708

open OMA.S_mo_296708 ArithmeticFunction Finset Set MeasureTheory

lemma grid_character (N n j : ℕ) [NeZero N] :
    ZMod.stdAddChar ((n : ZMod N) * (j : ZMod N)) =
      Complex.exp (Complex.I * ((2 * Real.pi * n * ((j : ℝ) / N) : ℝ) : ℂ)) := by
  have h := ZMod.stdAddChar_coe (N := N) ((n : ℤ) * (j : ℤ))
  push_cast at h ⊢
  rw [h]
  congr 1
  ring

lemma grid_eval (X N j : ℕ) [NeZero N] :
    ZMod.dft (coefficients X N) (-(j : ZMod N)) = expSum X ((j : ℝ) / N) := by
  classical
  simp only [ZMod.dft_apply, coefficients, expSum, mul_neg, neg_neg, smul_eq_mul,
    mul_sum, Finset.sum_comm (s := (univ : Finset (ZMod N))) (t := range (X + 1))]
  apply sum_congr rfl
  intro n _
  simp only [mul_ite, mul_zero, sum_ite_eq]
  rw [if_pos (Finset.mem_univ (n : ZMod N)), grid_character N n j]
  exact mul_comm _ _

noncomputable def frequency (n : ℕ) : ℝ := 2 * Real.pi * n

noncomputable def expTerm (n : ℕ) (t : ℝ) : ℂ :=
  (↑(vonMangoldt n) : ℂ) * Complex.exp (Complex.I * ((frequency n * t : ℝ) : ℂ))

noncomputable def rate (n : ℕ) (t : ℝ) : ℂ :=
  (↑(vonMangoldt n) : ℂ) *
    (Complex.exp (Complex.I * ((frequency n * t : ℝ) : ℂ)) * (Complex.I * frequency n))

lemma term_derivative (n : ℕ) (t : ℝ) : HasDerivAt (expTerm n) (rate n t) t := by
  have h := (Complex.hasDerivAt_exp (Complex.I * (frequency n : ℂ) * (t : ℂ))).comp
    (t : ℂ) ((hasDerivAt_id (t : ℂ)).const_mul (Complex.I * frequency n))
  have hd := (h.const_mul (↑(vonMangoldt n) : ℂ)).comp_ofReal
  change HasDerivAt
    (fun y : ℝ => (↑(vonMangoldt n) : ℂ) * Complex.exp (Complex.I * ((frequency n * y : ℝ) : ℂ)))
    (rate n t) t
  simpa only [rate, Function.comp_apply, id_eq, Complex.ofReal_mul, mul_assoc, mul_one] using hd

lemma rate_norm (n : ℕ) (t : ℝ) : ‖rate n t‖ = |vonMangoldt n| * frequency n := by
  have hfreq : 0 ≤ frequency n := by unfold frequency; positivity
  simp [rate, Complex.norm_exp, Complex.mul_re, Real.norm_eq_abs, abs_of_nonneg hfreq]

lemma sum_derivative (X : ℕ) (x : ℝ) :
    HasDerivAt (expSum X) (∑ n ∈ range (X + 1), rate n x) x := by
  have he : expSum X = ∑ n ∈ range (X + 1), expTerm n := by
    funext t
    simp only [expSum, Finset.sum_apply, expTerm, frequency]
  rw [he]
  exact HasDerivAt.sum (fun n _ => term_derivative n x)

lemma sum_bound (X : ℕ) (x y : ℝ) :
    ‖expSum X y - expSum X x‖ ≤ slopeBound X * |y - x| := by
  have hb (t : ℝ) : ‖∑ n ∈ range (X + 1), rate n t‖ ≤ slopeBound X := by
    refine (norm_sum_le _ _).trans_eq ?_
    simp only [rate_norm, slopeBound, frequency]
  simpa only [Real.norm_eq_abs] using
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (sum_derivative X t).hasDerivWithinAt) (fun t _ => hb t) trivial trivial

lemma integral_grid {f : ℝ → ℝ} (hf : Continuous f) (C : ℝ) (hC : 0 ≤ C)
    (hlip : ∀ x y, |f y - f x| ≤ C * |y - x|) (N : ℕ) (hN : 0 < N) :
    |(∫ t in (0 : ℝ)..1, f t) - (∑ j ∈ range N, f ((j : ℝ) / N)) / N| ≤ C / N := by
  let a (j : ℕ) : ℝ := (j : ℝ) / N
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have ha₀ : a 0 = 0 := by simp [a]
  have haN : a N = 1 := div_self hNr.ne'
  have hd (j : ℕ) : a (j + 1) - a j = 1 / N := by
    simp [a, add_div]
  have hab (j : ℕ) : a j ≤ a (j + 1) := by
    linarith [hd j, show 0 ≤ (1 : ℝ) / N by positivity]
  have hconst (j : ℕ) : (∫ _t in a j..a (j + 1), f (a j)) = f (a j) / N := by
    rw [intervalIntegral.integral_const, hd, smul_eq_mul]
    ring
  have hlocal (j : ℕ) :
      |(∫ t in a j..a (j + 1), f t) - f (a j) / N| ≤ (C / N) * (1 / N) := by
    rw [← hconst, ← intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), ← Real.norm_eq_abs]
    have hbound (t : ℝ) (ht : t ∈ Set.uIoc (a j) (a (j + 1))) :
        ‖f t - f (a j)‖ ≤ C / N := by
      rw [Set.uIoc_of_le (hab j)] at ht
      have ht₁ : 0 ≤ t - a j := sub_nonneg.mpr ht.1.le
      have ht₂ : t - a j ≤ 1 / N := by linarith [ht.2, hd j]
      rw [Real.norm_eq_abs, div_eq_mul_one_div]
      exact (hlip (a j) t).trans (mul_le_mul_of_nonneg_left (by rwa [abs_of_nonneg ht₁]) hC)
    simpa only [hd, abs_of_nonneg (show 0 ≤ (1 : ℝ) / N by positivity)] using
      intervalIntegral.norm_integral_le_of_norm_le_const hbound
  have hint : ∑ j ∈ range N, (∫ t in a j..a (j + 1), f t) = ∫ t in (0 : ℝ)..1, f t := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun j _ => hf.intervalIntegrable _ _),
      ha₀, haN]
  rw [← hint, Finset.sum_div, ← Finset.sum_sub_distrib, ← Real.norm_eq_abs]
  calc
    _ ≤ ∑ j ∈ range N, ‖(∫ t in a j..a (j + 1), f t) - f (a j) / N‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ range N, (C / N) * (1 / N) :=
      Finset.sum_le_sum (fun j _ => by simpa only [Real.norm_eq_abs] using hlocal j)
    _ = C / N := by simp [nsmul_eq_mul]; field_simp

end OMA.X_mo_296708

open OMA.X_mo_296708 OMA.S_mo_296708

theorem OMA.solution : type_of% @OMA.S_mo_296708.main := by
  intro X N _
  refine ⟨fun j => grid_eval X N j, ?_⟩
  have hf : Continuous (expSum X) :=
    continuous_iff_continuousAt.mpr (fun x => (sum_derivative X x).continuousAt)
  have hc : 0 ≤ slopeBound X := Finset.sum_nonneg (fun _ _ => by positivity)
  exact integral_grid hf.norm _ hc
    (fun x y => (abs_norm_sub_norm_le _ _).trans (sum_bound X x y)) N (Nat.pos_of_ne_zero (NeZero.ne N))
