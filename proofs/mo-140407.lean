import OMAStatements.S_mo_140407
import Mathlib

/-!
Proof of the formalised statement for MathOverflow question 140407
(https://mathoverflow.net/questions/140407): an explicit upper bound for the tilted Gaussian
ratio `∫ u e^{-ηu} e^{-λx²/2} / ∫ e^{-ηu} e^{-λx²/2}` over `L`-Lipschitz `u` with `u h = 0`.

Sketch.
* Numerator: `t e^{-ηt} ≤ 1/η` for every real `t`, so the numerator is at most
  `(1/η) ∫ e^{-λx²/2} = sqrt(π/(λ/2)) / η`.
* Denominator: `|u x| ≤ L(|x| + |h|) ≤ L(1 + x² + |h|)`, so the density is at least
  `e^{-ηL(1+|h|)} e^{-(λ/2+ηL)x²}`, whose integral is `e^{-ηL(1+|h|)} sqrt(π/(λ/2+ηL)) > 0`.
* Integrability: both integrands are dominated by `C e^{k|x| - (λ/2)x²}`, and completing the
  square gives `k|x| - a x² ≤ k²/(2a) - (a/2) x²`.

AI-assisted (Claude). Credit @timlantin.
-/

namespace OMA.P140407

open MeasureTheory Real

lemma abs_u_le {L : NNReal} {u : ℝ → ℝ} {h : ℝ} (hu : u h = 0) (hL : LipschitzWith L u)
    (x : ℝ) : |u x| ≤ L * (|x| + |h|) := by
  have key := hL.dist_le_mul x h
  rw [Real.dist_eq, Real.dist_eq, hu, sub_zero] at key
  have h2 : |x - h| ≤ |x| + |h| := by
    rcases abs_cases x with h1 | h1 <;> rcases abs_cases h with h2 | h2 <;>
      rcases abs_cases (x - h) with h3 | h3 <;> linarith
  have hL0 : (0 : ℝ) ≤ L := L.coe_nonneg
  exact key.trans (mul_le_mul_of_nonneg_left h2 hL0)

lemma sq_bd {a k : ℝ} (ha : 0 < a) (x : ℝ) :
    k * |x| - a * x ^ 2 ≤ k ^ 2 / (2 * a) - (a / 2) * x ^ 2 := by
  have h2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  have h3 : k ^ 2 / (2 * a) - (a / 2) * |x| ^ 2 - (k * |x| - a * |x| ^ 2)
      = (k - a * |x|) ^ 2 / (2 * a) := by
    field_simp; ring
  have h4 : 0 ≤ (k - a * |x|) ^ 2 / (2 * a) := by positivity
  rw [h2]; linarith

lemma integrable_of_bd {a k C : ℝ} (ha : 0 < a) (hC : 0 ≤ C) {f : ℝ → ℝ} (hf : Continuous f)
    (hb : ∀ x, |f x| ≤ C * exp (k * |x| - a * x ^ 2)) : Integrable f := by
  have hg : Integrable (fun x : ℝ => C * exp (k ^ 2 / (2 * a)) * exp (-(a / 2) * x ^ 2)) :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < a / 2)).const_mul _
  refine hg.mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  refine (hb x).trans ?_
  rw [mul_assoc, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ hC
  apply exp_le_exp.mpr
  have := sq_bd (k := k) ha x
  linarith

lemma final {N D Z η Dl : ℝ} (hN : N ≤ Z / η) (hZ : 0 ≤ Z / η) (hDl : 0 < Dl) (hD : Dl ≤ D) :
    N / D ≤ Z / (η * Dl) := by
  have hDp : 0 < D := hDl.trans_le hD
  calc N / D ≤ (Z / η) / D := by gcongr
    _ ≤ (Z / η) / Dl := by gcongr
    _ = _ := by rw [div_div]

theorem main_aux (lam η : ℝ) (hlam : 0 < lam) (hη : 0 < η) (h : ℝ) (L : NNReal) (u : ℝ → ℝ)
    (hu : u h = 0) (hL : LipschitzWith L u) :
    Integrable (fun x => exp (-η * u x) * exp (-(lam / 2) * x ^ 2)) ∧
    Integrable (fun x => u x * (exp (-η * u x) * exp (-(lam / 2) * x ^ 2))) ∧
    0 < (∫ x, exp (-η * u x) * exp (-(lam / 2) * x ^ 2)) ∧
    (∫ x, u x * (exp (-η * u x) * exp (-(lam / 2) * x ^ 2))) /
        (∫ x, exp (-η * u x) * exp (-(lam / 2) * x ^ 2)) ≤
      sqrt (π / (lam / 2)) /
        (η * (exp (-η * L * (1 + |h|)) * sqrt (π / (lam / 2 + η * L)))) := by
  have hL0 : (0 : ℝ) ≤ L := L.coe_nonneg
  have ha : 0 < lam / 2 := by positivity
  have hc : 0 ≤ η * L := by positivity
  have hcont : Continuous u := hL.continuous
  have hub := abs_u_le hu hL
  have hηu : ∀ x, η * |u x| ≤ η * L * |x| + η * L * |h| := fun x => by
    have := mul_le_mul_of_nonneg_left (hub x) hη.le
    linarith
  have h3 : ∀ x, -η * u x ≤ η * |u x| := fun x => by
    have := mul_le_mul_of_nonneg_left (neg_le_abs (u x)) hη.le
    linarith
  have hI1 : Integrable (fun x => exp (-η * u x) * exp (-(lam / 2) * x ^ 2)) := by
    refine integrable_of_bd (k := η * L) (C := exp (η * L * |h|)) ha (exp_pos _).le
      (by fun_prop) fun x => ?_
    rw [abs_of_pos (by positivity), ← exp_add, ← exp_add]
    apply exp_le_exp.mpr
    have := hηu x
    have := h3 x
    linarith
  have hI2 : Integrable (fun x => u x * (exp (-η * u x) * exp (-(lam / 2) * x ^ 2))) := by
    refine integrable_of_bd (k := 2 * (η * L)) (C := 1 / η * exp (2 * (η * L * |h|))) ha
      (by positivity) (by fun_prop) fun x => ?_
    rw [abs_mul, abs_of_pos (show 0 < exp (-η * u x) * exp (-(lam / 2) * x ^ 2) by positivity)]
    have h4 : |u x| ≤ 1 / η * exp (η * |u x|) := by
      have := add_one_le_exp (η * |u x|)
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hη]
      linarith
    have h5 : exp (-η * u x) ≤ exp (η * |u x|) := exp_le_exp.mpr (h3 x)
    calc |u x| * (exp (-η * u x) * exp (-(lam / 2) * x ^ 2))
        ≤ (1 / η * exp (η * |u x|)) * (exp (η * |u x|) * exp (-(lam / 2) * x ^ 2)) := by
          gcongr
      _ = 1 / η * exp (η * |u x| + η * |u x| + -(lam / 2) * x ^ 2) := by
          rw [exp_add, exp_add]; ring
      _ ≤ 1 / η * exp (2 * (η * L * |h|) + (2 * (η * L) * |x| - lam / 2 * x ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
          have := hηu x
          linarith
      _ = _ := by rw [exp_add]; ring
  have h6 : ∀ x, u x * exp (-η * u x) ≤ 1 / η := fun x => by
    have h := add_one_le_exp (η * u x)
    have hp := exp_pos (-η * u x)
    have he : exp (η * u x) * exp (-η * u x) = 1 := by
      rw [← exp_add]
      have : η * u x + -η * u x = 0 := by ring
      rw [this, exp_zero]
    rw [le_div_iff₀ hη]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) hp.le]
  have hN : (∫ x, u x * (exp (-η * u x) * exp (-(lam / 2) * x ^ 2))) ≤
      sqrt (π / (lam / 2)) / η := by
    have key : (∫ x, 1 / η * exp (-(lam / 2) * x ^ 2)) = sqrt (π / (lam / 2)) / η := by
      rw [integral_const_mul, integral_gaussian]; ring
    rw [← key]
    refine integral_mono hI2 ((integrable_exp_neg_mul_sq ha).const_mul _) fun x => ?_
    show u x * (exp (-η * u x) * exp (-(lam / 2) * x ^ 2)) ≤ 1 / η * exp (-(lam / 2) * x ^ 2)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h6 x) (exp_pos _).le
  have hD : exp (-η * L * (1 + |h|)) * sqrt (π / (lam / 2 + η * L)) ≤
      ∫ x, exp (-η * u x) * exp (-(lam / 2) * x ^ 2) := by
    have hb : 0 < lam / 2 + η * L := by positivity
    have key : (∫ x, exp (-η * L * (1 + |h|)) * exp (-(lam / 2 + η * L) * x ^ 2)) =
        exp (-η * L * (1 + |h|)) * sqrt (π / (lam / 2 + η * L)) := by
      rw [integral_const_mul, integral_gaussian]
    rw [← key]
    refine integral_mono ((integrable_exp_neg_mul_sq hb).const_mul _) hI1 fun x => ?_
    show exp (-η * L * (1 + |h|)) * exp (-(lam / 2 + η * L) * x ^ 2) ≤
      exp (-η * u x) * exp (-(lam / 2) * x ^ 2)
    rw [← exp_add, ← exp_add]
    apply exp_le_exp.mpr
    have h7 : η * u x ≤ η * |u x| := mul_le_mul_of_nonneg_left (le_abs_self _) hη.le
    have h8 : |x| ≤ 1 + x ^ 2 := by
      have := sq_abs x
      nlinarith [sq_nonneg (|x| - 1), abs_nonneg x]
    have h9 : η * L * |x| ≤ η * L * (1 + x ^ 2) := mul_le_mul_of_nonneg_left h8 hc
    have := hηu x
    linarith
  have hDpos : 0 < exp (-η * L * (1 + |h|)) * sqrt (π / (lam / 2 + η * L)) := by positivity
  have hZ : 0 ≤ sqrt (π / (lam / 2)) / η := by positivity
  exact ⟨hI1, hI2, hDpos.trans_le hD, final hN hZ hDpos hD⟩

end OMA.P140407

theorem OMA.solution : type_of% @OMA.S_mo_140407.main :=
  fun lam η hlam hη h L u hu hL => OMA.P140407.main_aux lam η hlam hη h L u hu hL
