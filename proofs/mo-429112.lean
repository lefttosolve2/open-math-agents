import OMAStatements.S_mo_429112
import Mathlib

-- Credit: @hooplajoop (thanking @davidNbreslauer for formalizing the problem statement)
--
-- Proof outline.
-- 1. Perimeter: pointwise convexity of the speed integrand gives a subgradient inequality
--    for the perimeter, and a chain inequality comparing an ellipse with the axis-aligned
--    ellipse having the same diagonal of its shape matrix (strict unless aligned).
-- 2. Matrix parametrization (p, q, r, d): containment constraints are convex quadratics,
--    every positive definite shape matrix comes from an ellipse.
-- 3. Lagrangian duality (Hahn-Banach separation in R^4) gives multipliers for a minimizer;
--    translations, dilations and rotations then yield the five certificate equations.
-- 4. Certificate plus enclosure implies optimality (subgradient inequality in the frame of
--    the ellipse); equality analysis gives uniqueness of the filled region.
-- 5. A determinant (Cauchy-Binet) argument shows all multipliers are positive, so all three
--    vertices lie on the boundary. Existence follows from compactness.

namespace MO429112
open OMA.S_mo_429112 Real

noncomputable section

lemma speed_sq (a b t : ℝ) : speed a b t ^ 2 = (a * cos t) ^ 2 + (b * sin t) ^ 2 := by
  unfold speed; rw [sq_sqrt (by positivity)]

lemma speed_nonneg (a b t : ℝ) : 0 ≤ speed a b t := sqrt_nonneg _

lemma speed_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) : 0 < speed a b t := by
  unfold speed
  apply sqrt_pos.2
  have h1 := sin_sq_add_cos_sq t
  set m := min a b with hm
  have h2 : 0 < m := lt_min ha hb
  have ha2 : m ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ h2.le (min_le_left _ _) 2
  have hb2 : m ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ h2.le (min_le_right _ _) 2
  have e1 : m ^ 2 * cos t ^ 2 ≤ (a * cos t) ^ 2 := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right ha2 (sq_nonneg _)
  have e2 : m ^ 2 * sin t ^ 2 ≤ (b * sin t) ^ 2 := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right hb2 (sq_nonneg _)
  have e3 : m ^ 2 * cos t ^ 2 + m ^ 2 * sin t ^ 2 = m ^ 2 := by
    rw [← mul_add, add_comm, h1, mul_one]
  have : 0 < m ^ 2 := by positivity
  linarith

lemma continuous_speed_comp {α : Type*} [TopologicalSpace α] {f g h : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun x => speed (f x) (g x) (h x)) := by
  unfold speed; fun_prop

lemma continuous_speed (a b : ℝ) : Continuous (fun t => speed a b t) :=
  continuous_speed_comp continuous_const continuous_const continuous_id

lemma perimeter_symm (a b : ℝ) : perimeter a b = perimeter b a := by
  unfold perimeter; congr 1; apply intervalIntegral.integral_congr; intro t _; simp only; ring

lemma speed_smul {k : ℝ} (hk : 0 ≤ k) (a b t : ℝ) : speed (k * a) (k * b) t = k * speed a b t := by
  unfold speed
  rw [show (k * a * cos t) ^ 2 + (k * b * sin t) ^ 2 = k ^ 2 * ((a * cos t) ^ 2 + (b * sin t) ^ 2) by ring,
    sqrt_mul (sq_nonneg _), sqrt_sq hk]

lemma perimeter_smul {k : ℝ} (hk : 0 ≤ k) (a b : ℝ) : perimeter (k * a) (k * b) = k * perimeter a b := by
  unfold perimeter
  simp_rw [speed_smul hk, ← mul_add]
  rw [intervalIntegral.integral_const_mul]; ring

lemma perimeter_ge {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 2 * a ≤ perimeter a b := by
  unfold perimeter
  have hint : ∫ t in (0:ℝ)..(π / 2), a * cos t = a := by
    rw [intervalIntegral.integral_const_mul, integral_cos]; simp
  have : ∫ t in (0:ℝ)..(π / 2), a * cos t ≤ ∫ t in (0:ℝ)..(π / 2), (speed a b t + speed b a t) := by
    apply intervalIntegral.integral_mono_on (by positivity)
    · exact (by fun_prop : Continuous (fun t => a * cos t)).intervalIntegrable _ _
    · exact ((continuous_speed a b).add (continuous_speed b a)).intervalIntegrable _ _
    · intro t _
      have h1 : a * cos t ≤ speed a b t := by
        unfold speed
        exact (le_abs_self _).trans (abs_le_sqrt (by nlinarith [sq_nonneg (b * sin t)]))
      linarith [speed_nonneg b a t]
  linarith

lemma perimeter_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < perimeter a b := by
  linarith [perimeter_ge ha hb]

lemma cont_div_speed {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun t => f t / speed a b t) :=
  hf.div (continuous_speed a b) (fun t => (speed_pos ha hb t).ne')

lemma cont_slope_integrand {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Continuous (fun t => a * cos t ^ 2 / speed a b t + a * sin t ^ 2 / speed b a t) :=
  (cont_div_speed ha hb (by fun_prop)).add (cont_div_speed hb ha (by fun_prop))

lemma axisSlope_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < axisSlope a b := by
  unfold axisSlope
  have : 0 < ∫ t in (0:ℝ)..(π / 2), (a * cos t ^ 2 / speed a b t + a * sin t ^ 2 / speed b a t) := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
    · exact (cont_slope_integrand ha hb).intervalIntegrable _ _
    · intro t ht
      have hc : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith [ht.1, pi_pos], ht.2⟩
      have h1 : 0 < a * cos t ^ 2 / speed a b t := by
        have := speed_pos ha hb t; positivity
      have h2 : 0 ≤ a * sin t ^ 2 / speed b a t := by
        have := speed_pos hb ha t; positivity
      linarith
    · linarith [pi_pos]
  linarith

-- pointwise subgradient inequality for the speed
lemma speed_subgrad {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (a' b' t : ℝ) :
    speed a b t + ((a' - a) * a * cos t ^ 2 + (b' - b) * b * sin t ^ 2) / speed a b t
      ≤ speed a' b' t := by
  have hS := speed_pos ha hb t
  have hS2 := speed_sq a b t
  have hS'2 := speed_sq a' b' t
  have hS' := speed_nonneg a' b' t
  set S := speed a b t
  set S' := speed a' b' t
  have e : S + ((a' - a) * a * cos t ^ 2 + (b' - b) * b * sin t ^ 2) / S
      = (a * a' * cos t ^ 2 + b * b' * sin t ^ 2) / S := by
    field_simp; rw [hS2]; ring
  rw [e, div_le_iff₀ hS]
  have hY2 : (S' * S) ^ 2 = ((a' * cos t) ^ 2 + (b' * sin t) ^ 2) * ((a * cos t) ^ 2 + (b * sin t) ^ 2) := by
    rw [mul_pow, hS'2, hS2]
  have hCS : (a * a' * cos t ^ 2 + b * b' * sin t ^ 2) ^ 2 ≤ (S' * S) ^ 2 := by
    rw [hY2]; nlinarith [sq_nonneg (a * cos t * (b' * sin t) - b * sin t * (a' * cos t))]
  exact le_of_sq_le_sq hCS (by positivity)

lemma perimeter_subgrad {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (a' b' : ℝ) :
    perimeter a b + (a' - a) * axisSlope a b + (b' - b) * axisSlope b a ≤ perimeter a' b' := by
  unfold perimeter axisSlope
  have cf : Continuous (fun t => speed a b t + speed b a t) := (continuous_speed a b).add (continuous_speed b a)
  have cg := cont_slope_integrand ha hb
  have ch := cont_slope_integrand hb ha
  have key : ∫ t in (0:ℝ)..(π / 2), ((speed a b t + speed b a t)
      + (a' - a) * (a * cos t ^ 2 / speed a b t + a * sin t ^ 2 / speed b a t)
      + (b' - b) * (b * cos t ^ 2 / speed b a t + b * sin t ^ 2 / speed a b t))
      ≤ ∫ t in (0:ℝ)..(π / 2), (speed a' b' t + speed b' a' t) := by
    apply intervalIntegral.integral_mono_on (by positivity)
    · exact (cf.add ((continuous_const.mul cg)) |>.add (continuous_const.mul ch)).intervalIntegrable _ _
    · exact ((continuous_speed a' b').add (continuous_speed b' a')).intervalIntegrable _ _
    · intro t _
      have h1 := speed_subgrad ha hb a' b' t
      have h2 := speed_subgrad hb ha b' a' t
      have e1 : ((a' - a) * a * cos t ^ 2 + (b' - b) * b * sin t ^ 2) / speed a b t
          = (a' - a) * (a * cos t ^ 2 / speed a b t) + (b' - b) * (b * sin t ^ 2 / speed a b t) := by ring
      have e2 : ((b' - b) * b * cos t ^ 2 + (a' - a) * a * sin t ^ 2) / speed b a t
          = (b' - b) * (b * cos t ^ 2 / speed b a t) + (a' - a) * (a * sin t ^ 2 / speed b a t) := by ring
      rw [e1] at h1; rw [e2] at h2
      nlinarith
  have split : ∫ t in (0:ℝ)..(π / 2), ((speed a b t + speed b a t)
      + (a' - a) * (a * cos t ^ 2 / speed a b t + a * sin t ^ 2 / speed b a t)
      + (b' - b) * (b * cos t ^ 2 / speed b a t + b * sin t ^ 2 / speed a b t))
      = (∫ t in (0:ℝ)..(π / 2), (speed a b t + speed b a t))
        + (a' - a) * (∫ t in (0:ℝ)..(π / 2), (a * cos t ^ 2 / speed a b t + a * sin t ^ 2 / speed b a t))
        + (b' - b) * (∫ t in (0:ℝ)..(π / 2), (b * cos t ^ 2 / speed b a t + b * sin t ^ 2 / speed a b t)) := by
    rw [intervalIntegral.integral_add, intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    all_goals (apply Continuous.intervalIntegrable; first | exact cf | exact continuous_const.mul cg | exact continuous_const.mul ch | exact cf.add (continuous_const.mul cg))
  rw [split] at key
  linarith

lemma sqrt_le_aux {S X : ℝ} (hS : 0 < S) (hX : 0 ≤ X) : sqrt X ≤ S + (X - S ^ 2) / (2 * S) := by
  rw [show S + (X - S ^ 2) / (2 * S) = (S ^ 2 + X) / (2 * S) by field_simp; ring]
  apply sqrt_le_iff.mpr ⟨by positivity, _⟩
  rw [div_pow, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (X - S ^ 2)]

lemma perimeter_upper {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ Q : ℝ, ∀ t : ℝ, perimeter (a + t) b ≤ perimeter a b + t * axisSlope a b + t ^ 2 * Q := by
  refine ⟨∫ τ in (0:ℝ)..(π / 2), (cos τ ^ 2 / speed a b τ + sin τ ^ 2 / speed b a τ), fun t => ?_⟩
  unfold perimeter axisSlope
  have cf : Continuous (fun t => speed a b t + speed b a t) := (continuous_speed a b).add (continuous_speed b a)
  have cg := cont_slope_integrand ha hb
  have ch : Continuous (fun τ => cos τ ^ 2 / speed a b τ + sin τ ^ 2 / speed b a τ) :=
    (cont_div_speed ha hb (by fun_prop)).add (cont_div_speed hb ha (by fun_prop))
  have key : ∫ τ in (0:ℝ)..(π / 2), (speed (a + t) b τ + speed b (a + t) τ)
      ≤ ∫ τ in (0:ℝ)..(π / 2), ((speed a b τ + speed b a τ)
        + t * (a * cos τ ^ 2 / speed a b τ + a * sin τ ^ 2 / speed b a τ)
        + (t ^ 2 / 2) * (cos τ ^ 2 / speed a b τ + sin τ ^ 2 / speed b a τ)) := by
    apply intervalIntegral.integral_mono_on (by positivity)
    · exact ((continuous_speed (a + t) b).add (continuous_speed b (a + t))).intervalIntegrable _ _
    · exact ((cf.add (continuous_const.mul cg)).add (continuous_const.mul ch)).intervalIntegrable _ _
    · intro τ _
      have hS := speed_pos ha hb τ
      have hS' := speed_pos hb ha τ
      have h1 : speed (a + t) b τ ≤ speed a b τ + (((a + t) * cos τ) ^ 2 + (b * sin τ) ^ 2 - speed a b τ ^ 2)
          / (2 * speed a b τ) := sqrt_le_aux hS (by positivity)
      have h2 : speed b (a + t) τ ≤ speed b a τ + ((b * cos τ) ^ 2 + ((a + t) * sin τ) ^ 2 - speed b a τ ^ 2)
          / (2 * speed b a τ) := sqrt_le_aux hS' (by positivity)
      rw [speed_sq] at h1 h2
      have e1 : (((a + t) * cos τ) ^ 2 + (b * sin τ) ^ 2 - ((a * cos τ) ^ 2 + (b * sin τ) ^ 2)) / (2 * speed a b τ)
          = t * (a * cos τ ^ 2 / speed a b τ) + (t ^ 2 / 2) * (cos τ ^ 2 / speed a b τ) := by
        field_simp; ring
      have e2 : ((b * cos τ) ^ 2 + ((a + t) * sin τ) ^ 2 - ((b * cos τ) ^ 2 + (a * sin τ) ^ 2)) / (2 * speed b a τ)
          = t * (a * sin τ ^ 2 / speed b a τ) + (t ^ 2 / 2) * (sin τ ^ 2 / speed b a τ) := by
        field_simp; ring
      rw [e1] at h1; rw [e2] at h2
      nlinarith
  have split : ∫ τ in (0:ℝ)..(π / 2), ((speed a b τ + speed b a τ)
        + t * (a * cos τ ^ 2 / speed a b τ + a * sin τ ^ 2 / speed b a τ)
        + (t ^ 2 / 2) * (cos τ ^ 2 / speed a b τ + sin τ ^ 2 / speed b a τ))
      = (∫ τ in (0:ℝ)..(π / 2), (speed a b τ + speed b a τ))
        + t * (∫ τ in (0:ℝ)..(π / 2), (a * cos τ ^ 2 / speed a b τ + a * sin τ ^ 2 / speed b a τ))
        + (t ^ 2 / 2) * (∫ τ in (0:ℝ)..(π / 2), (cos τ ^ 2 / speed a b τ + sin τ ^ 2 / speed b a τ)) := by
    rw [intervalIntegral.integral_add, intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    all_goals (apply Continuous.intervalIntegrable; first | exact cf | exact continuous_const.mul cg | exact continuous_const.mul ch | exact cf.add (continuous_const.mul cg))
  rw [split] at key
  nlinarith

lemma inv_conv {x1 x2 α β : ℝ} (hx1 : 0 < x1) (hx2 : 0 < x2) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hαβ : α + β = 1) : 1 / (α * x1 + β * x2) ≤ α / x1 + β / x2 := by
  have hm : 0 < α * x1 + β * x2 := by rcases le_total x1 x2 with h | h <;> nlinarith
  rw [div_add_div _ _ hx1.ne' hx2.ne', div_le_div_iff₀ hm (mul_pos hx1 hx2)]
  obtain rfl : β = 1 - α := by linarith
  nlinarith [mul_nonneg (mul_nonneg hα hβ) (sq_nonneg (x1 - x2))]

lemma inv_conv_strict {x1 x2 α β : ℝ} (hx1 : 0 < x1) (hx2 : 0 < x2) (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α + β = 1) (hne : x1 ≠ x2) : 1 / (α * x1 + β * x2) < α / x1 + β / x2 := by
  have hm : 0 < α * x1 + β * x2 := by positivity
  rw [div_add_div _ _ hx1.ne' hx2.ne', div_lt_div_iff₀ hm (mul_pos hx1 hx2)]
  obtain rfl : β = 1 - α := by linarith
  have h2 : 0 < (x1 - x2) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 hne)))
  nlinarith [mul_pos (mul_pos hα hβ) h2]

lemma mink {A1 B1 A2 B2 α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    sqrt ((α * A1 + β * A2) ^ 2 + (α * B1 + β * B2) ^ 2)
      ≤ α * sqrt (A1 ^ 2 + B1 ^ 2) + β * sqrt (A2 ^ 2 + B2 ^ 2) := by
  have hN1 := sq_sqrt (by positivity : 0 ≤ A1 ^ 2 + B1 ^ 2)
  have hN2 := sq_sqrt (by positivity : 0 ≤ A2 ^ 2 + B2 ^ 2)
  have n1 := sqrt_nonneg (A1 ^ 2 + B1 ^ 2)
  have n2 := sqrt_nonneg (A2 ^ 2 + B2 ^ 2)
  have hCS : A1 * A2 + B1 * B2 ≤ sqrt (A1 ^ 2 + B1 ^ 2) * sqrt (A2 ^ 2 + B2 ^ 2) := by
    rw [← sqrt_mul (by positivity)]
    exact (le_abs_self _).trans (abs_le_sqrt (by nlinarith [sq_nonneg (A1 * B2 - A2 * B1)]))
  apply sqrt_le_iff.mpr ⟨by positivity, _⟩
  have e : (α * sqrt (A1 ^ 2 + B1 ^ 2) + β * sqrt (A2 ^ 2 + B2 ^ 2)) ^ 2
      = α ^ 2 * sqrt (A1 ^ 2 + B1 ^ 2) ^ 2 + β ^ 2 * sqrt (A2 ^ 2 + B2 ^ 2) ^ 2
        + 2 * (α * β) * (sqrt (A1 ^ 2 + B1 ^ 2) * sqrt (A2 ^ 2 + B2 ^ 2)) := by ring
  rw [e, hN1, hN2]
  nlinarith [mul_le_mul_of_nonneg_left hCS (mul_nonneg hα hβ)]

lemma speed_inv_eq (x y t : ℝ) :
    speed (1 / x) (1 / y) t = sqrt ((|cos t| / x) ^ 2 + (|sin t| / y) ^ 2) := by
  unfold speed; congr 1; rw [div_pow, div_pow, sq_abs, sq_abs]; ring

lemma speed_conv {x1 y1 x2 y2 α β : ℝ} (hx1 : 0 < x1) (hy1 : 0 < y1) (hx2 : 0 < x2) (hy2 : 0 < y2)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) (t : ℝ) :
    speed (1 / (α * x1 + β * x2)) (1 / (α * y1 + β * y2)) t
      ≤ α * speed (1 / x1) (1 / y1) t + β * speed (1 / x2) (1 / y2) t := by
  rw [speed_inv_eq, speed_inv_eq, speed_inv_eq]
  have hC : 0 ≤ |cos t| := abs_nonneg _
  have hS : 0 ≤ |sin t| := abs_nonneg _
  have h1 : |cos t| / (α * x1 + β * x2) ≤ α * (|cos t| / x1) + β * (|cos t| / x2) := by
    have := mul_le_mul_of_nonneg_left (inv_conv hx1 hx2 hα hβ hαβ) hC
    calc _ = |cos t| * (1 / (α * x1 + β * x2)) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have h2 : |sin t| / (α * y1 + β * y2) ≤ α * (|sin t| / y1) + β * (|sin t| / y2) := by
    have := mul_le_mul_of_nonneg_left (inv_conv hy1 hy2 hα hβ hαβ) hS
    calc _ = |sin t| * (1 / (α * y1 + β * y2)) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have hm1 : 0 ≤ |cos t| / (α * x1 + β * x2) :=
    div_nonneg hC (add_nonneg (mul_nonneg hα hx1.le) (mul_nonneg hβ hx2.le))
  have hm2 : 0 ≤ |sin t| / (α * y1 + β * y2) :=
    div_nonneg hS (add_nonneg (mul_nonneg hα hy1.le) (mul_nonneg hβ hy2.le))
  calc sqrt ((|cos t| / (α * x1 + β * x2)) ^ 2 + (|sin t| / (α * y1 + β * y2)) ^ 2)
      ≤ sqrt ((α * (|cos t| / x1) + β * (|cos t| / x2)) ^ 2
          + (α * (|sin t| / y1) + β * (|sin t| / y2)) ^ 2) :=
        sqrt_le_sqrt (add_le_add (pow_le_pow_left₀ hm1 h1 2) (pow_le_pow_left₀ hm2 h2 2))
    _ ≤ _ := mink hα hβ

lemma speed_conv_strict {x1 y1 x2 y2 α β : ℝ} (hx1 : 0 < x1) (hy1 : 0 < y1) (hx2 : 0 < x2)
    (hy2 : 0 < y2) (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β = 1) (hne : x1 ≠ x2) (t : ℝ)
    (hc : cos t ≠ 0) :
    speed (1 / (α * x1 + β * x2)) (1 / (α * y1 + β * y2)) t
      < α * speed (1 / x1) (1 / y1) t + β * speed (1 / x2) (1 / y2) t := by
  rw [speed_inv_eq, speed_inv_eq, speed_inv_eq]
  have hC : 0 < |cos t| := abs_pos.2 hc
  have hS : 0 ≤ |sin t| := abs_nonneg _
  have h1 : |cos t| / (α * x1 + β * x2) < α * (|cos t| / x1) + β * (|cos t| / x2) := by
    have := mul_lt_mul_of_pos_left (inv_conv_strict hx1 hx2 hα hβ hαβ hne) hC
    calc _ = |cos t| * (1 / (α * x1 + β * x2)) := by ring
      _ < _ := this
      _ = _ := by ring
  have h2 : |sin t| / (α * y1 + β * y2) ≤ α * (|sin t| / y1) + β * (|sin t| / y2) := by
    have := mul_le_mul_of_nonneg_left (inv_conv hy1 hy2 hα.le hβ.le hαβ) hS
    calc _ = |sin t| * (1 / (α * y1 + β * y2)) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have hm1 : 0 ≤ |cos t| / (α * x1 + β * x2) := by positivity
  have hm2 : 0 ≤ |sin t| / (α * y1 + β * y2) := by positivity
  calc sqrt ((|cos t| / (α * x1 + β * x2)) ^ 2 + (|sin t| / (α * y1 + β * y2)) ^ 2)
      < sqrt ((α * (|cos t| / x1) + β * (|cos t| / x2)) ^ 2
          + (α * (|sin t| / y1) + β * (|sin t| / y2)) ^ 2) :=
        sqrt_lt_sqrt (by positivity)
          (add_lt_add_of_lt_of_le (pow_lt_pow_left₀ h1 hm1 two_ne_zero) (pow_le_pow_left₀ hm2 h2 2))
    _ ≤ _ := mink hα.le hβ.le

lemma zpos {a' b' : ℝ} (ha' : 0 < a') (hb' : 0 < b') (φ : ℝ) : 0 < cos φ ^ 2 / a' + sin φ ^ 2 / b' := by
  have h1 : cos φ ^ 2 / (a' + b') ≤ cos φ ^ 2 / a' :=
    div_le_div_of_nonneg_left (sq_nonneg _) ha' (by linarith)
  have h2 : sin φ ^ 2 / (a' + b') ≤ sin φ ^ 2 / b' :=
    div_le_div_of_nonneg_left (sq_nonneg _) hb' (by linarith)
  have h3 : cos φ ^ 2 / (a' + b') + sin φ ^ 2 / (a' + b') = 1 / (a' + b') := by
    rw [← add_div, cos_sq_add_sin_sq]
  have h4 : 0 < 1 / (a' + b') := by positivity
  linarith

lemma zpos' {a' b' : ℝ} (ha' : 0 < a') (hb' : 0 < b') (φ : ℝ) : 0 < sin φ ^ 2 / a' + cos φ ^ 2 / b' := by
  rw [add_comm]; exact zpos hb' ha' φ

lemma chain_pointwise {a' b' : ℝ} (ha' : 0 < a') (hb' : 0 < b') (φ τ : ℝ) :
    speed (1 / (cos φ ^ 2 * (1 / a') + sin φ ^ 2 * (1 / b'))) (1 / (cos φ ^ 2 * (1 / b') + sin φ ^ 2 * (1 / a'))) τ
      + speed (1 / (cos φ ^ 2 * (1 / b') + sin φ ^ 2 * (1 / a'))) (1 / (cos φ ^ 2 * (1 / a') + sin φ ^ 2 * (1 / b'))) τ
      ≤ speed a' b' τ + speed b' a' τ := by
  have hαβ : cos φ ^ 2 + sin φ ^ 2 = 1 := cos_sq_add_sin_sq φ
  have hX : 0 < 1 / a' := by positivity
  have hY : 0 < 1 / b' := by positivity
  have h1 := speed_conv hX hY hY hX (sq_nonneg (cos φ)) (sq_nonneg (sin φ)) hαβ τ
  have h2 := speed_conv hY hX hX hY (sq_nonneg (cos φ)) (sq_nonneg (sin φ)) hαβ τ
  simp only [one_div_one_div] at h1 h2
  have : (cos φ ^ 2 + sin φ ^ 2) * (speed a' b' τ + speed b' a' τ) = speed a' b' τ + speed b' a' τ := by
    rw [hαβ, one_mul]
  nlinarith

lemma perimeter_chain {a' b' : ℝ} (ha' : 0 < a') (hb' : 0 < b') (φ : ℝ) :
    perimeter (1 / (cos φ ^ 2 / a' + sin φ ^ 2 / b')) (1 / (sin φ ^ 2 / a' + cos φ ^ 2 / b'))
      ≤ perimeter a' b' := by
  have e1 : cos φ ^ 2 / a' + sin φ ^ 2 / b' = cos φ ^ 2 * (1 / a') + sin φ ^ 2 * (1 / b') := by ring
  have e2 : sin φ ^ 2 / a' + cos φ ^ 2 / b' = cos φ ^ 2 * (1 / b') + sin φ ^ 2 * (1 / a') := by ring
  rw [e1, e2]
  unfold perimeter
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply intervalIntegral.integral_mono_on (by positivity)
  · exact ((continuous_speed _ _).add (continuous_speed _ _)).intervalIntegrable _ _
  · exact ((continuous_speed a' b').add (continuous_speed b' a')).intervalIntegrable _ _
  · intro τ _; exact chain_pointwise ha' hb' φ τ

lemma perimeter_chain_strict {a' b' : ℝ} (ha' : 0 < a') (hb' : 0 < b') (φ : ℝ)
    (h : cos φ * sin φ * (1 / a' - 1 / b') ≠ 0) :
    perimeter (1 / (cos φ ^ 2 / a' + sin φ ^ 2 / b')) (1 / (sin φ ^ 2 / a' + cos φ ^ 2 / b'))
      < perimeter a' b' := by
  have hc : cos φ ≠ 0 := by intro h'; apply h; rw [h']; ring
  have hs : sin φ ≠ 0 := by intro h'; apply h; rw [h']; ring
  have hne : 1 / a' ≠ 1 / b' := by intro h'; apply h; rw [h']; ring
  have hα : 0 < cos φ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hc))
  have hβ : 0 < sin φ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hs))
  have hαβ : cos φ ^ 2 + sin φ ^ 2 = 1 := cos_sq_add_sin_sq φ
  have hX : 0 < 1 / a' := by positivity
  have hY : 0 < 1 / b' := by positivity
  have e1 : cos φ ^ 2 / a' + sin φ ^ 2 / b' = cos φ ^ 2 * (1 / a') + sin φ ^ 2 * (1 / b') := by ring
  have e2 : sin φ ^ 2 / a' + cos φ ^ 2 / b' = cos φ ^ 2 * (1 / b') + sin φ ^ 2 * (1 / a') := by ring
  rw [e1, e2]
  unfold perimeter
  set P := cos φ ^ 2 * (1 / a') + sin φ ^ 2 * (1 / b')
  set Q := cos φ ^ 2 * (1 / b') + sin φ ^ 2 * (1 / a')
  have hpos : 0 < ∫ τ in (0:ℝ)..(π / 2), ((speed a' b' τ + speed b' a' τ) - (speed (1 / P) (1 / Q) τ + speed (1 / Q) (1 / P) τ)) := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
    · exact (((continuous_speed a' b').add (continuous_speed b' a')).sub
        ((continuous_speed (1 / P) (1 / Q)).add (continuous_speed (1 / Q) (1 / P)))).intervalIntegrable _ _
    · intro τ hτ
      have hcτ : cos τ ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith [hτ.1, pi_pos], hτ.2⟩).ne'
      have h1 := speed_conv_strict hX hY hY hX hα hβ hαβ hne τ hcτ
      have h2 := speed_conv hY hX hX hY hα.le hβ.le hαβ τ
      simp only [one_div_one_div] at h1 h2
      have : (cos φ ^ 2 + sin φ ^ 2) * (speed a' b' τ + speed b' a' τ) = speed a' b' τ + speed b' a' τ := by
        rw [hαβ, one_mul]
      nlinarith
    · linarith [pi_pos]
  rw [intervalIntegral.integral_sub] at hpos
  · linarith
  · exact ((continuous_speed a' b').add (continuous_speed b' a')).intervalIntegrable _ _
  · exact ((continuous_speed (1 / P) (1 / Q)).add (continuous_speed (1 / Q) (1 / P))).intervalIntegrable _ _

lemma inv_sub_identity {a P : ℝ} (ha : 0 < a) (hP : 0 < P) :
    1 / P - a = -(a ^ 2 * (P - 1 / a)) + (1 - a * P) ^ 2 / P := by
  field_simp; ring

lemma perimeter_subgrad_full {a b a' b' : ℝ} (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a') (hb' : 0 < b')
    (φ P Q : ℝ) (hP : P = cos φ ^ 2 / a' + sin φ ^ 2 / b') (hQ : Q = sin φ ^ 2 / a' + cos φ ^ 2 / b') :
    perimeter a b - a ^ 2 * axisSlope a b * (P - 1 / a) - b ^ 2 * axisSlope b a * (Q - 1 / b)
      + axisSlope a b * ((1 - a * P) ^ 2 / P) + axisSlope b a * ((1 - b * Q) ^ 2 / Q)
      ≤ perimeter a' b' := by
  have hP0 : 0 < P := hP ▸ zpos ha' hb' φ
  have hQ0 : 0 < Q := hQ ▸ zpos' ha' hb' φ
  have h1 := perimeter_subgrad ha hb (1 / P) (1 / Q)
  have h2 := perimeter_chain ha' hb' φ
  rw [← hP, ← hQ] at h2
  rw [inv_sub_identity ha hP0, inv_sub_identity hb hQ0] at h1
  linarith

lemma perimeter_subgrad_full_strict {a b a' b' : ℝ} (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a')
    (hb' : 0 < b') (φ P Q : ℝ) (hP : P = cos φ ^ 2 / a' + sin φ ^ 2 / b')
    (hQ : Q = sin φ ^ 2 / a' + cos φ ^ 2 / b') (h : cos φ * sin φ * (1 / a' - 1 / b') ≠ 0) :
    perimeter a b - a ^ 2 * axisSlope a b * (P - 1 / a) - b ^ 2 * axisSlope b a * (Q - 1 / b)
      + axisSlope a b * ((1 - a * P) ^ 2 / P) + axisSlope b a * ((1 - b * Q) ^ 2 / Q)
      < perimeter a' b' := by
  have hP0 : 0 < P := hP ▸ zpos ha' hb' φ
  have hQ0 : 0 < Q := hQ ▸ zpos' ha' hb' φ
  have h1 := perimeter_subgrad ha hb (1 / P) (1 / Q)
  have h2 := perimeter_chain_strict ha' hb' φ h
  rw [← hP, ← hQ] at h2
  rw [inv_sub_identity ha hP0, inv_sub_identity hb hQ0] at h1
  linarith

-- Part B: matrix parametrization

def zp (E : Ellipse) : ℝ := cos E.angle ^ 2 / E.a + sin E.angle ^ 2 / E.b
def zq (E : Ellipse) : ℝ := sin E.angle ^ 2 / E.a + cos E.angle ^ 2 / E.b
def zr (E : Ellipse) : ℝ := cos E.angle * sin E.angle * (1 / E.a - 1 / E.b)
def zd1 (E : Ellipse) : ℝ := zp E * E.center.1 + zr E * E.center.2
def zd2 (E : Ellipse) : ℝ := zr E * E.center.1 + zq E * E.center.2

lemma radiusSq_coord (E : Ellipse) (x : Point) :
    radiusSq (coord E x) = (zp E * x.1 + zr E * x.2 - zd1 E) ^ 2 + (zr E * x.1 + zq E * x.2 - zd2 E) ^ 2 := by
  have h := sin_sq_add_cos_sq E.angle
  simp only [radiusSq, coord, zp, zq, zr, zd1, zd2]
  linear_combination (-((cos E.angle * (x.1 - E.center.1) + sin E.angle * (x.2 - E.center.2)) ^ 2 / E.a ^ 2
    + (-sin E.angle * (x.1 - E.center.1) + cos E.angle * (x.2 - E.center.2)) ^ 2 / E.b ^ 2)) * h

lemma zp_pos (E : Ellipse) : 0 < zp E := zpos E.a_pos E.b_pos E.angle
lemma zq_pos (E : Ellipse) : 0 < zq E := zpos' E.a_pos E.b_pos E.angle

lemma zdet (E : Ellipse) : zp E * zq E - zr E ^ 2 = 1 / E.a * (1 / E.b) := by
  have h := sin_sq_add_cos_sq E.angle
  simp only [zp, zq, zr]
  linear_combination (1 / E.a * (1 / E.b) * (cos E.angle ^ 2 + sin E.angle ^ 2 + 1)) * h

lemma zdet_pos (E : Ellipse) : 0 < zp E * zq E - zr E ^ 2 := by
  rw [zdet]; have := E.a_pos; have := E.b_pos; positivity

lemma exists_ellipse (p q r d1 d2 : ℝ) (hp : 0 < p) (hdet : 0 < p * q - r ^ 2) :
    ∃ G : Ellipse, zp G = p ∧ zq G = q ∧ zr G = r ∧ zd1 G = d1 ∧ zd2 G = d2 := by
  obtain ⟨φ, ρ, hρ0, hρc, hρs⟩ : ∃ φ ρ : ℝ, 0 ≤ ρ ∧ ρ * cos φ = (p - q) / 2 ∧ ρ * sin φ = r :=
    ⟨Complex.arg ⟨(p - q) / 2, r⟩, ‖(⟨(p - q) / 2, r⟩ : ℂ)‖, norm_nonneg _,
      Complex.norm_mul_cos_arg _, Complex.norm_mul_sin_arg _⟩
  have hsc := sin_sq_add_cos_sq φ
  have hρsq : ρ ^ 2 = ((p - q) / 2) ^ 2 + r ^ 2 := by
    linear_combination (-ρ ^ 2) * hsc + (ρ * cos φ + (p - q) / 2) * hρc + (ρ * sin φ + r) * hρs
  have hq : 0 < q := pos_of_mul_pos_right (by nlinarith [sq_nonneg r] : 0 < p * q) hp.le
  have hlt : ρ < (p + q) / 2 := by nlinarith
  have hl1 : 0 < (p + q) / 2 + ρ := by linarith
  have hl2 : 0 < (p + q) / 2 - ρ := by linarith
  have hc2 : cos (φ / 2) ^ 2 = 1 / 2 + cos φ / 2 := by
    rw [cos_sq, show 2 * (φ / 2) = φ by ring]
  have hs2 : sin (φ / 2) ^ 2 = 1 / 2 - cos φ / 2 := by rw [sin_sq, hc2]; ring
  have hcs : cos (φ / 2) * sin (φ / 2) = sin φ / 2 := by
    have := sin_two_mul (φ / 2); rw [show 2 * (φ / 2) = φ by ring] at this; linarith
  have hd : p * q - r ^ 2 ≠ 0 := hdet.ne'
  have hdiv : ∀ x y : ℝ, x / (1 / y) = x * y := by intro x y; rw [div_div_eq_mul_div, div_one]
  let G : Ellipse := ⟨((q * d1 - r * d2) / (p * q - r ^ 2), (p * d2 - r * d1) / (p * q - r ^ 2)), φ / 2,
    1 / ((p + q) / 2 + ρ), 1 / ((p + q) / 2 - ρ), by positivity, by positivity⟩
  have hzp : zp G = p := by
    simp only [zp, G, hdiv]; rw [hc2, hs2]; linear_combination hρc
  have hzq : zq G = q := by
    simp only [zq, G, hdiv]; rw [hc2, hs2]; linear_combination -hρc
  have hzr : zr G = r := by
    simp only [zr, G, one_div_one_div]; rw [hcs]; linear_combination hρs
  refine ⟨G, hzp, hzq, hzr, ?_, ?_⟩
  · simp only [zd1, hzp, hzr]
    show p * ((q * d1 - r * d2) / (p * q - r ^ 2)) + r * ((p * d2 - r * d1) / (p * q - r ^ 2)) = d1
    rw [show p * ((q * d1 - r * d2) / (p * q - r ^ 2)) + r * ((p * d2 - r * d1) / (p * q - r ^ 2))
      = (p * q - r ^ 2) * d1 / (p * q - r ^ 2) by ring, mul_div_cancel_left₀ _ hd]
  · simp only [zd2, hzq, hzr]
    show r * ((q * d1 - r * d2) / (p * q - r ^ 2)) + q * ((p * d2 - r * d1) / (p * q - r ^ 2)) = d2
    rw [show r * ((q * d1 - r * d2) / (p * q - r ^ 2)) + q * ((p * d2 - r * d1) / (p * q - r ^ 2))
      = (p * q - r ^ 2) * d2 / (p * q - r ^ 2) by ring, mul_div_cancel_left₀ _ hd]

lemma PFG (F G : Ellipse) : cos (F.angle - G.angle) ^ 2 / F.a + sin (F.angle - G.angle) ^ 2 / F.b
    = zp F * cos G.angle ^ 2 + 2 * zr F * cos G.angle * sin G.angle + zq F * sin G.angle ^ 2 := by
  simp only [zp, zq, zr, cos_sub, sin_sub]; ring

lemma QFG (F G : Ellipse) : sin (F.angle - G.angle) ^ 2 / F.a + cos (F.angle - G.angle) ^ 2 / F.b
    = zp F * sin G.angle ^ 2 - 2 * zr F * cos G.angle * sin G.angle + zq F * cos G.angle ^ 2 := by
  simp only [zp, zq, zr, cos_sub, sin_sub]; ring

lemma PGG (G : Ellipse) :
    zp G * cos G.angle ^ 2 + 2 * zr G * cos G.angle * sin G.angle + zq G * sin G.angle ^ 2 = 1 / G.a := by
  rw [← PFG G G]; simp

lemma QGG (G : Ellipse) :
    zp G * sin G.angle ^ 2 - 2 * zr G * cos G.angle * sin G.angle + zq G * cos G.angle ^ 2 = 1 / G.b := by
  rw [← QFG G G]; simp

lemma subgrad_GF (G F : Ellipse) :
    perimeter G.a G.b - G.a ^ 2 * axisSlope G.a G.b
        * ((zp F * cos G.angle ^ 2 + 2 * zr F * cos G.angle * sin G.angle + zq F * sin G.angle ^ 2) - 1 / G.a)
      - G.b ^ 2 * axisSlope G.b G.a
        * ((zp F * sin G.angle ^ 2 - 2 * zr F * cos G.angle * sin G.angle + zq F * cos G.angle ^ 2) - 1 / G.b)
      ≤ perimeter F.a F.b := by
  have h := perimeter_subgrad_full G.a_pos G.b_pos F.a_pos F.b_pos (F.angle - G.angle) _ _ rfl rfl
  have hP : 0 < cos (F.angle - G.angle) ^ 2 / F.a + sin (F.angle - G.angle) ^ 2 / F.b :=
    zpos F.a_pos F.b_pos _
  have hQ : 0 < sin (F.angle - G.angle) ^ 2 / F.a + cos (F.angle - G.angle) ^ 2 / F.b :=
    zpos' F.a_pos F.b_pos _
  rw [PFG] at h hP; rw [QFG] at h hQ
  have s1 := (axisSlope_pos G.a_pos G.b_pos).le
  have s2 := (axisSlope_pos G.b_pos G.a_pos).le
  have t1 := mul_nonneg s1 (div_nonneg (sq_nonneg (1 - G.a *
    (zp F * cos G.angle ^ 2 + 2 * zr F * cos G.angle * sin G.angle + zq F * sin G.angle ^ 2))) hP.le)
  have t2 := mul_nonneg s2 (div_nonneg (sq_nonneg (1 - G.b *
    (zp F * sin G.angle ^ 2 - 2 * zr F * cos G.angle * sin G.angle + zq F * cos G.angle ^ 2))) hQ.le)
  linarith

lemma comb_pos {x y α β : ℝ} (hx : 0 < x) (hy : 0 < y) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) :
    0 < α * x + β * y := by
  rcases le_total x y with h | h <;> nlinarith

lemma comb_lt {x y X Y α β : ℝ} (hx : x < X) (hy : y < Y) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hαβ : α + β = 1) : α * x + β * y < α * X + β * Y := by
  have := comb_pos (sub_pos.2 hx) (sub_pos.2 hy) hα hβ hαβ
  linarith

lemma perim_conv (F F' G : Ellipse) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1)
    (hp : zp G = α * zp F + β * zp F') (hq : zq G = α * zq F + β * zq F')
    (hr : zr G = α * zr F + β * zr F') :
    perimeter G.a G.b ≤ α * perimeter F.a F.b + β * perimeter F'.a F'.b := by
  have h1 := subgrad_GF G F
  have h2 := subgrad_GF G F'
  have eP := PGG G
  have eQ := QGG G
  rw [hp, hq, hr] at eP eQ
  have h3 := add_le_add (mul_le_mul_of_nonneg_left h1 hα) (mul_le_mul_of_nonneg_left h2 hβ)
  have e : α * (perimeter G.a G.b - G.a ^ 2 * axisSlope G.a G.b
        * ((zp F * cos G.angle ^ 2 + 2 * zr F * cos G.angle * sin G.angle + zq F * sin G.angle ^ 2) - 1 / G.a)
      - G.b ^ 2 * axisSlope G.b G.a
        * ((zp F * sin G.angle ^ 2 - 2 * zr F * cos G.angle * sin G.angle + zq F * cos G.angle ^ 2) - 1 / G.b))
      + β * (perimeter G.a G.b - G.a ^ 2 * axisSlope G.a G.b
        * ((zp F' * cos G.angle ^ 2 + 2 * zr F' * cos G.angle * sin G.angle + zq F' * sin G.angle ^ 2) - 1 / G.a)
      - G.b ^ 2 * axisSlope G.b G.a
        * ((zp F' * sin G.angle ^ 2 - 2 * zr F' * cos G.angle * sin G.angle + zq F' * cos G.angle ^ 2) - 1 / G.b))
      = perimeter G.a G.b := by
    linear_combination (perimeter G.a G.b + G.a ^ 2 * axisSlope G.a G.b / G.a
      + G.b ^ 2 * axisSlope G.b G.a / G.b) * hαβ - G.a ^ 2 * axisSlope G.a G.b * eP
      - G.b ^ 2 * axisSlope G.b G.a * eQ
  linarith

lemma g_conv (F F' G : Ellipse) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1)
    (hp : zp G = α * zp F + β * zp F') (hq : zq G = α * zq F + β * zq F')
    (hr : zr G = α * zr F + β * zr F') (hd1 : zd1 G = α * zd1 F + β * zd1 F')
    (hd2 : zd2 G = α * zd2 F + β * zd2 F') (x : Point) :
    radiusSq (coord G x) ≤ α * radiusSq (coord F x) + β * radiusSq (coord F' x) := by
  rw [radiusSq_coord, radiusSq_coord, radiusSq_coord, hp, hq, hr, hd1, hd2]
  have key : ∀ A A' : ℝ, (α * A + β * A') ^ 2 ≤ α * A ^ 2 + β * A' ^ 2 := by
    intro A A'
    obtain rfl : β = 1 - α := by linarith
    nlinarith [mul_nonneg (mul_nonneg hα hβ) (sq_nonneg (A - A'))]
  have k1 := key (zp F * x.1 + zr F * x.2 - zd1 F) (zp F' * x.1 + zr F' * x.2 - zd1 F')
  have k2 := key (zr F * x.1 + zq F * x.2 - zd2 F) (zr F' * x.1 + zq F' * x.2 - zd2 F')
  have e1 : (α * zp F + β * zp F') * x.1 + (α * zr F + β * zr F') * x.2 - (α * zd1 F + β * zd1 F')
      = α * (zp F * x.1 + zr F * x.2 - zd1 F) + β * (zp F' * x.1 + zr F' * x.2 - zd1 F') := by
    linear_combination (x.1 * zp F + x.2 * zr F - zd1 F) * hαβ - (x.1 * zp F + x.2 * zr F - zd1 F) * hαβ
  have e2 : (α * zr F + β * zr F') * x.1 + (α * zq F + β * zq F') * x.2 - (α * zd2 F + β * zd2 F')
      = α * (zr F * x.1 + zq F * x.2 - zd2 F) + β * (zr F' * x.1 + zq F' * x.2 - zd2 F') := by ring
  rw [e1, e2]; linarith

lemma pd_form {p q r x y : ℝ} (hp : 0 < p) (hd : 0 < p * q - r ^ 2) (hy : y ≠ 0) :
    0 < p * x ^ 2 + 2 * r * x * y + q * y ^ 2 := by
  have hy2 : 0 < y ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hy))
  have e : p * (p * x ^ 2 + 2 * r * x * y + q * y ^ 2) = (p * x + r * y) ^ 2 + (p * q - r ^ 2) * y ^ 2 := by
    ring
  have : 0 < p * (p * x ^ 2 + 2 * r * x * y + q * y ^ 2) := by
    rw [e]; exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hd hy2)
  exact pos_of_mul_pos_right this hp.le

lemma det_conv {p q r p' q' r' α β : ℝ} (hp : 0 < p) (hd : 0 < p * q - r ^ 2) (hp' : 0 < p')
    (hd' : 0 < p' * q' - r' ^ 2) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) :
    0 < (α * p + β * p') * (α * q + β * q') - (α * r + β * r') ^ 2 := by
  have hpm : 0 < α * p + β * p' := comb_pos hp hp' hα hβ hαβ
  have hy : -(α * p + β * p') ≠ 0 := by linarith
  have hQ1 := pd_form (x := α * r + β * r') hp hd hy
  have hQ2 := pd_form (x := α * r + β * r') hp' hd' hy
  have h := comb_pos hQ1 hQ2 hα hβ hαβ
  have e : α * (p * (α * r + β * r') ^ 2 + 2 * r * (α * r + β * r') * -(α * p + β * p') + q * (-(α * p + β * p')) ^ 2)
      + β * (p' * (α * r + β * r') ^ 2 + 2 * r' * (α * r + β * r') * -(α * p + β * p') + q' * (-(α * p + β * p')) ^ 2)
      = (α * p + β * p') * ((α * p + β * p') * (α * q + β * q') - (α * r + β * r') ^ 2) := by ring
  rw [e] at h
  exact pos_of_mul_pos_right h hpm.le

-- perturbation families

lemma coord_dil_a (E : Ellipse) (t : ℝ) (h : 0 < E.a + t) (x : Point) :
    coord ⟨E.center, E.angle, E.a + t, E.b, h, E.b_pos⟩ x
      = ((coord E x).1 * E.a / (E.a + t), (coord E x).2) := by
  have := E.a_pos.ne'
  simp only [coord]; ext
  · simp only; field_simp
  · rfl

lemma coord_dil_b (E : Ellipse) (t : ℝ) (h : 0 < E.b + t) (x : Point) :
    coord ⟨E.center, E.angle, E.a, E.b + t, E.a_pos, h⟩ x
      = ((coord E x).1, (coord E x).2 * E.b / (E.b + t)) := by
  have := E.b_pos.ne'
  simp only [coord]; ext
  · rfl
  · simp only; field_simp

lemma coord_rot (E : Ellipse) (t : ℝ) (x : Point) :
    coord ⟨E.center, E.angle + t, E.a, E.b, E.a_pos, E.b_pos⟩ x
      = (cos t * (coord E x).1 + sin t * (E.b / E.a) * (coord E x).2,
         -sin t * (E.a / E.b) * (coord E x).1 + cos t * (coord E x).2) := by
  have := E.a_pos.ne'
  have := E.b_pos.ne'
  simp only [coord, cos_add, sin_add]; ext
  · simp only; field_simp; ring
  · simp only; field_simp; ring

lemma coord_tr1 (E : Ellipse) (t : ℝ) (x : Point) :
    coord ⟨(E.center.1 + t * E.a * cos E.angle, E.center.2 + t * E.a * sin E.angle), E.angle, E.a, E.b,
      E.a_pos, E.b_pos⟩ x = ((coord E x).1 - t, (coord E x).2) := by
  have := E.a_pos.ne'
  have h := sin_sq_add_cos_sq E.angle
  simp only [coord]; ext
  · simp only; field_simp; linear_combination (-t * E.a) * h
  · simp only; ring

lemma coord_tr2 (E : Ellipse) (t : ℝ) (x : Point) :
    coord ⟨(E.center.1 - t * E.b * sin E.angle, E.center.2 + t * E.b * cos E.angle), E.angle, E.a, E.b,
      E.a_pos, E.b_pos⟩ x = ((coord E x).1, (coord E x).2 - t) := by
  have := E.b_pos.ne'
  have h := sin_sq_add_cos_sq E.angle
  simp only [coord]; ext
  · simp only; ring
  · simp only; field_simp; linear_combination (-t * E.b) * h

-- frame transport

def T (E : Ellipse) (x : Point) : Point :=
  (cos E.angle * (x.1 - E.center.1) + sin E.angle * (x.2 - E.center.2),
   -sin E.angle * (x.1 - E.center.1) + cos E.angle * (x.2 - E.center.2))

def rel (E F : Ellipse) : Ellipse := ⟨T E F.center, F.angle - E.angle, F.a, F.b, F.a_pos, F.b_pos⟩

lemma coord_rel (E F : Ellipse) (x : Point) : coord (rel E F) (T E x) = coord F x := by
  have h := sin_sq_add_cos_sq E.angle
  simp only [coord, rel, T, cos_sub, sin_sub]; ext
  · simp only
    linear_combination ((cos F.angle * (x.1 - F.center.1) + sin F.angle * (x.2 - F.center.2)) / F.a) * h
  · simp only
    linear_combination ((-sin F.angle * (x.1 - F.center.1) + cos F.angle * (x.2 - F.center.2)) / F.b) * h

def std (E : Ellipse) : Ellipse := ⟨(0, 0), 0, E.a, E.b, E.a_pos, E.b_pos⟩

lemma coord_std (E : Ellipse) (x : Point) : coord (std E) (T E x) = coord E x := by
  simp [coord, std, T]

lemma coord_std' (E : Ellipse) (w : Point) : coord (std E) w = (w.1 / E.a, w.2 / E.b) := by
  simp [coord, std]

-- Part D: Lagrangian duality

def Lag (v : Triangle) (l : Fin 3 → ℝ) (F : Ellipse) : ℝ :=
  perimeter F.a F.b + ∑ i, l i * (radiusSq (coord F (v i)) - 1)

lemma slater (v : Triangle) : ∃ F : Ellipse, ∀ i, radiusSq (coord F (v i)) < 1 := by
  let S := ∑ i, (((v i).1 - (v 0).1) ^ 2 + ((v i).2 - (v 0).2) ^ 2)
  have hS : 0 ≤ S := Finset.sum_nonneg (fun i _ => by positivity)
  refine ⟨⟨v 0, 0, S + 1, S + 1, by linarith, by linarith⟩, fun i => ?_⟩
  have hi : ((v i).1 - (v 0).1) ^ 2 + ((v i).2 - (v 0).2) ^ 2 ≤ S :=
    Finset.single_le_sum (f := fun i => ((v i).1 - (v 0).1) ^ 2 + ((v i).2 - (v 0).2) ^ 2)
      (fun j _ => by positivity) (Finset.mem_univ i)
  simp only [radiusSq, coord, cos_zero, sin_zero, one_mul, zero_mul, add_zero, neg_zero, zero_add]
  rw [div_pow, div_pow, ← add_div, div_lt_one (by positivity)]
  nlinarith

lemma duality (v : Triangle) (E : Ellipse) (hE : Least v E) :
    ∃ l : Fin 3 → ℝ, (∀ i, 0 ≤ l i) ∧ (∀ i, l i * (radiusSq (coord E (v i)) - 1) = 0) ∧
      ∀ F : Ellipse, Lag v l E ≤ Lag v l F := by
  let g : Ellipse → Fin 3 → ℝ := fun F i => radiusSq (coord F (v i)) - 1
  let U : Set (ℝ × ℝ × ℝ × ℝ) := {w | ∃ F : Ellipse, g F 0 < w.1 ∧ g F 1 < w.2.1 ∧ g F 2 < w.2.2.1 ∧
    perimeter F.a F.b < w.2.2.2}
  have hUopen : IsOpen U := by
    have : U = ⋃ F : Ellipse, {w : ℝ × ℝ × ℝ × ℝ | g F 0 < w.1 ∧ g F 1 < w.2.1 ∧ g F 2 < w.2.2.1 ∧
        perimeter F.a F.b < w.2.2.2} := by
      ext w; simp only [U, Set.mem_iUnion, Set.mem_setOf_eq]
    rw [this]
    refine isOpen_iUnion (fun F => ?_)
    simp only [Set.setOf_and]
    exact (isOpen_lt continuous_const (by fun_prop)).inter ((isOpen_lt continuous_const (by fun_prop)).inter
      ((isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt continuous_const (by fun_prop))))
  have hUconv : Convex ℝ U := by
    rintro w ⟨F, h0, h1, h2, h3⟩ w' ⟨F', h0', h1', h2', h3'⟩ α β hα hβ hαβ
    obtain ⟨G, hp, hq, hr, hd1, hd2⟩ := exists_ellipse (α * zp F + β * zp F') (α * zq F + β * zq F')
      (α * zr F + β * zr F') (α * zd1 F + β * zd1 F') (α * zd2 F + β * zd2 F')
      (comb_pos (zp_pos F) (zp_pos F') hα hβ hαβ)
      (det_conv (zp_pos F) (zdet_pos F) (zp_pos F') (zdet_pos F') hα hβ hαβ)
    have hg : ∀ i, g G i ≤ α * g F i + β * g F' i := by
      intro i
      have := g_conv F F' G hα hβ hαβ hp hq hr hd1 hd2 (v i)
      simp only [g]
      linear_combination this + hαβ
    have hper := perim_conv F F' G hα hβ hαβ hp hq hr
    refine ⟨G, ?_, ?_, ?_, ?_⟩ <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    · exact (hg 0).trans_lt (comb_lt h0 h0' hα hβ hαβ)
    · exact (hg 1).trans_lt (comb_lt h1 h1' hα hβ hαβ)
    · exact (hg 2).trans_lt (comb_lt h2 h2' hα hβ hαβ)
    · exact hper.trans_lt (comb_lt h3 h3' hα hβ hαβ)
  have hx0 : ((0:ℝ), (0:ℝ), (0:ℝ), perimeter E.a E.b) ∉ U := by
    rintro ⟨F, h0, h1, h2, h3⟩
    have hFenc : Encloses v F := by
      intro i
      show radiusSq (coord F (v i)) ≤ 1
      fin_cases i
      · simp only [g] at h0; simp; linarith
      · simp only [g] at h1; simp; linarith
      · simp only [g] at h2; simp; linarith
    have := hE.2 F hFenc
    simp only at h3
    linarith
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hUconv hUopen hx0
  have hlin : ∀ w : ℝ × ℝ × ℝ × ℝ, f w = w.1 * f (1, 0, 0, 0) + w.2.1 * f (0, 1, 0, 0)
      + w.2.2.1 * f (0, 0, 1, 0) + w.2.2.2 * f (0, 0, 0, 1) := by
    intro w
    have : w = w.1 • ((1:ℝ), (0:ℝ), (0:ℝ), (0:ℝ)) + w.2.1 • ((0:ℝ), (1:ℝ), (0:ℝ), (0:ℝ))
        + w.2.2.1 • ((0:ℝ), (0:ℝ), (1:ℝ), (0:ℝ)) + w.2.2.2 • ((0:ℝ), (0:ℝ), (0:ℝ), (1:ℝ)) := by
      ext <;> simp
    conv_lhs => rw [this]
    simp only [map_add, map_smul, smul_eq_mul]
  have hmono : ∀ w ∈ U, ∀ w' : ℝ × ℝ × ℝ × ℝ, w.1 ≤ w'.1 → w.2.1 ≤ w'.2.1 → w.2.2.1 ≤ w'.2.2.1 →
      w.2.2.2 ≤ w'.2.2.2 → w' ∈ U := by
    rintro w ⟨F, h0, h1, h2, h3⟩ w' e0 e1 e2 e3
    exact ⟨F, by linarith, by linarith, by linarith, by linarith⟩
  have hw0 : (g E 0 + 1, g E 1 + 1, g E 2 + 1, perimeter E.a E.b + 1) ∈ U :=
    ⟨E, by simp, by simp, by simp, by simp⟩
  have hneg : ∀ e : ℝ × ℝ × ℝ × ℝ, 0 ≤ e.1 → 0 ≤ e.2.1 → 0 ≤ e.2.2.1 → 0 ≤ e.2.2.2 → f e ≤ 0 := by
    intro e e0 e1 e2 e3
    by_contra hpos; push_neg at hpos
    have hlt := hf _ hw0
    have hs : 0 ≤ (f ((0:ℝ), (0:ℝ), (0:ℝ), perimeter E.a E.b) - f (g E 0 + 1, g E 1 + 1, g E 2 + 1,
        perimeter E.a E.b + 1)) / f e := div_nonneg (by linarith) hpos.le
    have hmem := hmono _ hw0 ((g E 0 + 1, g E 1 + 1, g E 2 + 1, perimeter E.a E.b + 1) +
      ((f ((0:ℝ), (0:ℝ), (0:ℝ), perimeter E.a E.b) - f (g E 0 + 1, g E 1 + 1, g E 2 + 1,
        perimeter E.a E.b + 1)) / f e) • e)
      (by simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; nlinarith)
      (by simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul]; nlinarith)
      (by simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul]; nlinarith)
      (by simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; nlinarith)
    have := hf _ hmem
    rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at this
    linarith
  have hA0 := hneg (1, 0, 0, 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hA1 := hneg (0, 1, 0, 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hA2 := hneg (0, 0, 1, 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hA3 := hneg (0, 0, 0, 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have key : ∀ w ∈ U, w.1 * f (1, 0, 0, 0) + w.2.1 * f (0, 1, 0, 0)
      + w.2.2.1 * f (0, 0, 1, 0) + w.2.2.2 * f (0, 0, 0, 1) < perimeter E.a E.b * f (0, 0, 0, 1) := by
    intro w hw
    have := hf w hw
    rw [hlin w, hlin ((0:ℝ), (0:ℝ), (0:ℝ), perimeter E.a E.b)] at this
    simpa using this
  clear hlin hneg hf
  generalize f (1, 0, 0, 0) = A0 at *
  generalize f (0, 1, 0, 0) = A1 at *
  generalize f (0, 0, 1, 0) = A2 at *
  generalize f (0, 0, 0, 1) = A3 at *
  -- A3 < 0
  have hA3' : A3 < 0 := by
    rcases eq_or_lt_of_le hA3 with h | h
    · exfalso
      obtain ⟨F, hF⟩ := slater v
      have hmem : (g F 0 / 2, g F 1 / 2, g F 2 / 2, perimeter F.a F.b + 1) ∈ U := by
        refine ⟨F, ?_, ?_, ?_, ?_⟩ <;> simp only [g] <;> [linarith [hF 0]; linarith [hF 1];
          linarith [hF 2]; linarith]
      have := key _ hmem
      subst h
      simp only [g] at this
      have := hF 0; have := hF 1; have := hF 2
      nlinarith
    · exact h
  have main : ∀ F : Ellipse, A3 * perimeter E.a E.b ≥
      A0 * g F 0 + A1 * g F 1 + A2 * g F 2 + A3 * perimeter F.a F.b := by
    intro F
    by_contra hc
    push_neg at hc
    set D := (A0 * g F 0 + A1 * g F 1 + A2 * g F 2 + A3 * perimeter F.a F.b) - A3 * perimeter E.a E.b
    have hD : 0 < D := by linarith
    set B := -A0 - A1 - A2 - A3
    have hB : 0 < B := by linarith
    have hmem : (g F 0 + D / B, g F 1 + D / B, g F 2 + D / B, perimeter F.a F.b + D / B) ∈ U := by
      have hε : 0 < D / B := div_pos hD hB
      exact ⟨F, by simp only; linarith, by simp only; linarith, by simp only; linarith,
        by simp only; linarith⟩
    have := key _ hmem
    have e : (g F 0 + D / B) * A0 + (g F 1 + D / B) * A1 + (g F 2 + D / B) * A2 +
        (perimeter F.a F.b + D / B) * A3 = A3 * perimeter E.a E.b := by
      have : D / B * B = D := div_mul_cancel₀ _ hB.ne'
      simp only [B, D] at this ⊢
      linear_combination -this
    simp only at this
    linarith
  have hgE : ∀ i, g E i ≤ 0 := fun i => sub_nonpos.2 (hE.1 i)
  have hl0 : 0 ≤ A0 / A3 := div_nonneg_of_nonpos hA0 hA3'.le
  have hl1 : 0 ≤ A1 / A3 := div_nonneg_of_nonpos hA1 hA3'.le
  have hl2 : 0 ≤ A2 / A3 := div_nonneg_of_nonpos hA2 hA3'.le
  have hF : ∀ F : Ellipse, perimeter E.a E.b ≤
      perimeter F.a F.b + (A0 / A3) * g F 0 + (A1 / A3) * g F 1 + (A2 / A3) * g F 2 := by
    intro F
    have h := main F
    have e : A3 * (perimeter F.a F.b + (A0 / A3) * g F 0 + (A1 / A3) * g F 1 + (A2 / A3) * g F 2)
        = A0 * g F 0 + A1 * g F 1 + A2 * g F 2 + A3 * perimeter F.a F.b := by
      have : A3 ≠ 0 := hA3'.ne
      field_simp; ring
    nlinarith
  have hEE := hF E
  have m0 := mul_nonpos_of_nonneg_of_nonpos hl0 (hgE 0)
  have m1 := mul_nonpos_of_nonneg_of_nonpos hl1 (hgE 1)
  have m2 := mul_nonpos_of_nonneg_of_nonpos hl2 (hgE 2)
  have t0 : (A0 / A3) * g E 0 = 0 := by linarith
  have t1 : (A1 / A3) * g E 1 = 0 := by linarith
  have t2 : (A2 / A3) * g E 2 = 0 := by linarith
  refine ⟨![A0 / A3, A1 / A3, A2 / A3], ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact hl0
    · exact hl1
    · exact hl2
  · intro i; fin_cases i
    · exact t0
    · exact t1
    · exact t2
  · intro F
    have := hF F
    simp only [Lag, Fin.sum_univ_three]
    change perimeter E.a E.b + ((A0 / A3) * g E 0 + (A1 / A3) * g E 1 + (A2 / A3) * g E 2) ≤
      perimeter F.a F.b + ((A0 / A3) * g F 0 + (A1 / A3) * g F 1 + (A2 / A3) * g F 2)
    linarith

-- Part E: first-order conditions

lemma quad_min {c0 B L : ℝ} (h : ∀ t : ℝ, c0 ≤ c0 + t * B + t ^ 2 * L) : B = 0 := by
  have hmin : IsLocalMin (fun t : ℝ => c0 + t * B + t ^ 2 * L) 0 :=
    Filter.Eventually.of_forall (fun t => by simpa using h t)
  have hd : HasDerivAt (fun t : ℝ => c0 + t * B + t ^ 2 * L) B 0 := by
    have h1 := (((hasDerivAt_id (0:ℝ)).mul_const B).const_add c0).add ((hasDerivAt_pow 2 (0:ℝ)).mul_const L)
    refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
    · simp only [Pi.add_apply, id]
    · simp
  exact hmin.hasDerivAt_eq_zero hd

lemma dil_min {a S Q K c0 : ℝ} (ha : 0 < a)
    (h : ∀ t : ℝ, -a < t → c0 + K ≤ c0 + t * S + t ^ 2 * Q + K * a ^ 2 * (a + t)⁻¹ ^ 2) :
    K = a * S / 2 := by
  have hmin : IsLocalMin (fun t : ℝ => c0 + t * S + t ^ 2 * Q + K * a ^ 2 * (a + t)⁻¹ ^ 2) 0 := by
    have hmem : Set.Ioi (-a) ∈ nhds (0:ℝ) := Ioi_mem_nhds (by linarith)
    filter_upwards [hmem] with t ht
    have h0 : c0 + 0 * S + 0 ^ 2 * Q + K * a ^ 2 * (a + 0)⁻¹ ^ 2 = c0 + K := by
      have : a ≠ 0 := ha.ne'
      field_simp; ring
    rw [h0]; exact h t ht
  have hd : HasDerivAt (fun t : ℝ => c0 + t * S + t ^ 2 * Q + K * a ^ 2 * (a + t)⁻¹ ^ 2)
      (S - 2 * K / a) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => a + t) 1 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).const_add a
    have h2 := (h1.inv (by simp; exact ha.ne')).pow 2
    have h3 := ((((hasDerivAt_id (0:ℝ)).mul_const S).const_add c0).add
      ((hasDerivAt_pow 2 (0:ℝ)).mul_const Q)).add (h2.const_mul (K * a ^ 2))
    refine (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
    · simp only [Pi.add_apply, Pi.pow_apply, Pi.inv_apply, id]
    · have : a ≠ 0 := ha.ne'
      simp; field_simp; ring
  have h3 := hmin.hasDerivAt_eq_zero hd
  rw [sub_eq_zero, eq_div_iff ha.ne'] at h3
  linarith

lemma trig_min {A K B : ℝ}
    (h : ∀ t : ℝ, A ≤ cos t ^ 2 * A + 2 * (sin t * cos t) * K + sin t ^ 2 * B) : K = 0 := by
  have hmin : IsLocalMin (fun t : ℝ => cos t ^ 2 * A + 2 * (sin t * cos t) * K + sin t ^ 2 * B) 0 :=
    Filter.Eventually.of_forall (fun t => by simpa using h t)
  have hd : HasDerivAt (fun t : ℝ => cos t ^ 2 * A + 2 * (sin t * cos t) * K + sin t ^ 2 * B) (2 * K) 0 := by
    have h1 := ((((hasDerivAt_cos (0:ℝ)).pow 2).mul_const A).add
      ((((hasDerivAt_sin (0:ℝ)).mul (hasDerivAt_cos (0:ℝ))).const_mul 2).mul_const K)).add
      (((hasDerivAt_sin (0:ℝ)).pow 2).mul_const B)
    refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
    · simp only [Pi.add_apply, Pi.pow_apply, Pi.mul_apply]
    · simp
  have := hmin.hasDerivAt_eq_zero hd
  linarith

section FOC
variable (v : Triangle) (l : Fin 3 → ℝ) (E : Ellipse)

lemma eq_dil_a (hLM : ∀ F, Lag v l E ≤ Lag v l F) :
    ∑ i, l i * (coord E (v i)).1 ^ 2 = E.a * axisSlope E.a E.b / 2 := by
  obtain ⟨Q, hQ⟩ := perimeter_upper E.a_pos E.b_pos
  apply dil_min E.a_pos (S := axisSlope E.a E.b) (Q := Q)
    (c0 := perimeter E.a E.b + ∑ i, l i * ((coord E (v i)).2 ^ 2 - 1))
  intro t ht
  have h1 := hLM ⟨E.center, E.angle, E.a + t, E.b, by linarith, E.b_pos⟩
  have h2 := hQ t
  have e : ∀ x : ℝ, (x * E.a / (E.a + t)) ^ 2 = x ^ 2 * E.a ^ 2 * (E.a + t)⁻¹ ^ 2 := by intro x; ring
  simp only [Lag, coord_dil_a, radiusSq, Fin.sum_univ_three, e] at h1 ⊢
  linarith

lemma eq_dil_b (hLM : ∀ F, Lag v l E ≤ Lag v l F) :
    ∑ i, l i * (coord E (v i)).2 ^ 2 = E.b * axisSlope E.b E.a / 2 := by
  obtain ⟨Q, hQ⟩ := perimeter_upper E.b_pos E.a_pos
  apply dil_min E.b_pos (S := axisSlope E.b E.a) (Q := Q)
    (c0 := perimeter E.a E.b + ∑ i, l i * ((coord E (v i)).1 ^ 2 - 1))
  intro t ht
  have h1 := hLM ⟨E.center, E.angle, E.a, E.b + t, E.a_pos, by linarith⟩
  have h2 := hQ t
  rw [perimeter_symm (E.b + t), perimeter_symm E.b] at h2
  have e : ∀ x : ℝ, (x * E.b / (E.b + t)) ^ 2 = x ^ 2 * E.b ^ 2 * (E.b + t)⁻¹ ^ 2 := by intro x; ring
  simp only [Lag, coord_dil_b, radiusSq, Fin.sum_univ_three, e] at h1 ⊢
  linarith

lemma eq_tr1 (hLM : ∀ F, Lag v l E ≤ Lag v l F) : ∑ i, l i * (coord E (v i)).1 = 0 := by
  have := quad_min (c0 := Lag v l E) (B := -2 * ∑ i, l i * (coord E (v i)).1) (L := ∑ i, l i)
    (fun t => by
      have h1 := hLM ⟨(E.center.1 + t * E.a * cos E.angle, E.center.2 + t * E.a * sin E.angle), E.angle,
        E.a, E.b, E.a_pos, E.b_pos⟩
      simp only [Lag, coord_tr1, radiusSq, Fin.sum_univ_three] at h1 ⊢
      linarith)
  linarith

lemma eq_tr2 (hLM : ∀ F, Lag v l E ≤ Lag v l F) : ∑ i, l i * (coord E (v i)).2 = 0 := by
  have := quad_min (c0 := Lag v l E) (B := -2 * ∑ i, l i * (coord E (v i)).2) (L := ∑ i, l i)
    (fun t => by
      have h1 := hLM ⟨(E.center.1 - t * E.b * sin E.angle, E.center.2 + t * E.b * cos E.angle), E.angle,
        E.a, E.b, E.a_pos, E.b_pos⟩
      simp only [Lag, coord_tr2, radiusSq, Fin.sum_univ_three] at h1 ⊢
      linarith)
  linarith

lemma eq_rot (hLM : ∀ F, Lag v l E ≤ Lag v l F) (hab : E.a ≠ E.b) :
    ∑ i, l i * (coord E (v i)).1 * (coord E (v i)).2 = 0 := by
  have := trig_min (A := ∑ i, l i * ((coord E (v i)).1 ^ 2 + (coord E (v i)).2 ^ 2))
    (K := (E.b / E.a - E.a / E.b) * ∑ i, l i * (coord E (v i)).1 * (coord E (v i)).2)
    (B := ∑ i, l i * ((E.b / E.a) ^ 2 * (coord E (v i)).2 ^ 2 + (E.a / E.b) ^ 2 * (coord E (v i)).1 ^ 2))
    (fun t => by
      have h1 := hLM ⟨E.center, E.angle + t, E.a, E.b, E.a_pos, E.b_pos⟩
      simp only [Lag, coord_rot, radiusSq, Fin.sum_univ_three] at h1 ⊢
      linarith)
  rcases mul_eq_zero.1 this with h | h
  · exfalso; apply hab
    have ha := E.a_pos; have hb := E.b_pos
    field_simp at h
    nlinarith [sq_nonneg (E.a - E.b), sq_nonneg (E.a + E.b)]
  · exact h

lemma eq_rot_circle (hLM : ∀ F, Lag v l E ≤ Lag v l F) (hab : E.a = E.b) :
    ∑ i, l i * (coord E (v i)).1 * (coord E (v i)).2 = 0 := by
  let E' : Ellipse := ⟨E.center, E.angle + π / 4, E.a, E.b, E.a_pos, E.b_pos⟩
  have hc' : ∀ x, coord E' x = (cos (π / 4) * (coord E x).1 + sin (π / 4) * (E.b / E.a) * (coord E x).2,
      -sin (π / 4) * (E.a / E.b) * (coord E x).1 + cos (π / 4) * (coord E x).2) := coord_rot E (π / 4)
  have hba : E.b / E.a = 1 := by rw [hab]; exact div_self E.b_pos.ne'
  have hab' : E.a / E.b = 1 := by rw [hab]; exact div_self E.b_pos.ne'
  have hsc := sin_sq_add_cos_sq (π / 4)
  have hr : ∀ x, radiusSq (coord E' x) = radiusSq (coord E x) := by
    intro x; rw [hc', hba, hab']; simp only [radiusSq]
    linear_combination ((coord E x).1 ^ 2 + (coord E x).2 ^ 2) * hsc
  have hLM' : ∀ F, Lag v l E' ≤ Lag v l F := by
    intro F
    have hL : Lag v l E' = Lag v l E := by simp only [Lag, hr]; rfl
    rw [hL]; exact hLM F
  have d' := eq_dil_a v l E' hLM'
  have d1 := eq_dil_a v l E hLM
  have d2 := eq_dil_b v l E hLM
  simp only [hc', hba, Fin.sum_univ_three] at d'
  simp only [Fin.sum_univ_three] at d1 d2 ⊢
  have hE'a : E'.a = E.a := rfl
  have hE'b : E'.b = E.b := rfl
  rw [hE'a, hE'b] at d'
  rw [← hab] at d2 d1
  rw [← hab] at d'
  rw [sin_pi_div_four] at d'
  rw [cos_pi_div_four] at d'
  have hs : (√2 / 2) ^ 2 = 1 / 2 := by rw [div_pow, sq_sqrt (by norm_num)]; norm_num
  set y01 := (coord E (v 0)).1; set y02 := (coord E (v 0)).2
  set y11 := (coord E (v 1)).1; set y12 := (coord E (v 1)).2
  set y21 := (coord E (v 2)).1; set y22 := (coord E (v 2)).2
  linear_combination d' - (1 / 2) * d1 - (1 / 2) * d2
    - (l 0 * (y01 + y02) ^ 2 + l 1 * (y11 + y12) ^ 2 + l 2 * (y21 + y22) ^ 2) * hs

end FOC

lemma forward (v : Triangle) (E : Ellipse) (hE : Least v E) : Certificate v E := by
  obtain ⟨l, hl, hcs, hLM⟩ := duality v E hE
  have d1 := eq_dil_a v l E hLM
  have d2 := eq_dil_b v l E hLM
  have t1 := eq_tr1 v l E hLM
  have t2 := eq_tr2 v l E hLM
  have r : ∑ i, l i * (coord E (v i)).1 * (coord E (v i)).2 = 0 := by
    by_cases hab : E.a = E.b
    · exact eq_rot_circle v l E hLM hab
    · exact eq_rot v l E hLM hab
  refine ⟨fun i => 2 * l i, fun i => by linarith [hl i], fun i => by rw [mul_assoc, hcs i, mul_zero],
    ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Fin.sum_univ_three] at t1 ⊢; linarith
  · simp only [Fin.sum_univ_three] at t2 ⊢; linarith
  · simp only [Fin.sum_univ_three] at r ⊢; linarith
  · simp only [Fin.sum_univ_three] at d1 ⊢; linarith
  · simp only [Fin.sum_univ_three] at d2 ⊢; linarith

-- Part F: sufficiency, uniqueness, boundary contact

lemma core_alg (a b zp zq zr d1 d2 y1 y2 : ℝ) :
    y1 ^ 2 + y2 ^ 2 + 2 * ((zp * a - 1) * y1 ^ 2 + zr * (a + b) * y1 * y2 + (zq * b - 1) * y2 ^ 2
      - d1 * y1 - d2 * y2)
      ≤ (zp * (a * y1) + zr * (b * y2) - d1) ^ 2 + (zr * (a * y1) + zq * (b * y2) - d2) ^ 2 := by
  nlinarith [sq_nonneg (zp * (a * y1) + zr * (b * y2) - d1 - y1),
    sq_nonneg (zr * (a * y1) + zq * (b * y2) - d2 - y2)]

lemma core (w : Triangle) (E : Ellipse) (hcert : Certificate w (std E)) (F : Ellipse)
    (hF : Encloses w F) :
    perimeter E.a E.b + axisSlope E.a E.b * ((1 - E.a * zp F) ^ 2 / zp F)
        + axisSlope E.b E.a * ((1 - E.b * zq F) ^ 2 / zq F) ≤ perimeter F.a F.b ∧
      (zr F ≠ 0 → perimeter E.a E.b < perimeter F.a F.b) := by
  obtain ⟨μ, hμ, hcs, h1, h2, h3, h4, h5⟩ := hcert
  have ha := E.a_pos
  have hb := E.b_pos
  simp only [coord_std'] at hcs h1 h2 h3 h4 h5
  dsimp only [std] at h4 h5
  have hi : ∀ i, ((w i).1 / E.a) ^ 2 + ((w i).2 / E.b) ^ 2 + 2 * ((zp F * E.a - 1) * ((w i).1 / E.a) ^ 2
      + zr F * (E.a + E.b) * ((w i).1 / E.a) * ((w i).2 / E.b) + (zq F * E.b - 1) * ((w i).2 / E.b) ^ 2
      - zd1 F * ((w i).1 / E.a) - zd2 F * ((w i).2 / E.b)) ≤ 1 := by
    intro i
    have h := core_alg E.a E.b (zp F) (zq F) (zr F) (zd1 F) (zd2 F) ((w i).1 / E.a) ((w i).2 / E.b)
    rw [mul_div_cancel₀ _ ha.ne', mul_div_cancel₀ _ hb.ne', ← radiusSq_coord] at h
    exact h.trans (hF i)
  have m : ∀ i, μ i * (((w i).1 / E.a) ^ 2 + ((w i).2 / E.b) ^ 2 + 2 * ((zp F * E.a - 1) * ((w i).1 / E.a) ^ 2
      + zr F * (E.a + E.b) * ((w i).1 / E.a) * ((w i).2 / E.b) + (zq F * E.b - 1) * ((w i).2 / E.b) ^ 2
      - zd1 F * ((w i).1 / E.a) - zd2 F * ((w i).2 / E.b))) ≤ μ i * 1 :=
    fun i => mul_le_mul_of_nonneg_left (hi i) (hμ i)
  have c0 := hcs 0; have c1 := hcs 1; have c2 := hcs 2
  have m0 := m 0; have m1 := m 1; have m2 := m 2
  simp only [radiusSq] at c0 c1 c2
  simp only [Fin.sum_univ_three] at h1 h2 h3 h4 h5
  have hkey : (zp F * E.a - 1) * (E.a * axisSlope E.a E.b) + (zq F * E.b - 1) * (E.b * axisSlope E.b E.a)
      ≤ 0 := by
    have e : (zp F * E.a - 1) * (E.a * axisSlope E.a E.b) + (zq F * E.b - 1) * (E.b * axisSlope E.b E.a)
        = (zp F * E.a - 1) * (μ 0 * ((w 0).1 / E.a) ^ 2 + μ 1 * ((w 1).1 / E.a) ^ 2 + μ 2 * ((w 2).1 / E.a) ^ 2)
          + zr F * (E.a + E.b) * (μ 0 * ((w 0).1 / E.a) * ((w 0).2 / E.b) + μ 1 * ((w 1).1 / E.a) * ((w 1).2 / E.b)
            + μ 2 * ((w 2).1 / E.a) * ((w 2).2 / E.b))
          + (zq F * E.b - 1) * (μ 0 * ((w 0).2 / E.b) ^ 2 + μ 1 * ((w 1).2 / E.b) ^ 2 + μ 2 * ((w 2).2 / E.b) ^ 2)
          - zd1 F * (μ 0 * ((w 0).1 / E.a) + μ 1 * ((w 1).1 / E.a) + μ 2 * ((w 2).1 / E.a))
          - zd2 F * (μ 0 * ((w 0).2 / E.b) + μ 1 * ((w 1).2 / E.b) + μ 2 * ((w 2).2 / E.b)) := by
      rw [h1, h2, h3, h4, h5]; ring
    rw [e]
    nlinarith
  have hP := zp_pos F
  have hQ := zq_pos F
  have e1 : E.a ^ 2 * axisSlope E.a E.b * (zp F - 1 / E.a) = (zp F * E.a - 1) * (E.a * axisSlope E.a E.b) := by
    field_simp
  have e2 : E.b ^ 2 * axisSlope E.b E.a * (zq F - 1 / E.b) = (zq F * E.b - 1) * (E.b * axisSlope E.b E.a) := by
    field_simp
  have hfull := perimeter_subgrad_full ha hb F.a_pos F.b_pos F.angle (zp F) (zq F) rfl rfl
  rw [e1, e2] at hfull
  refine ⟨by linarith, fun hr => ?_⟩
  have hstrict := perimeter_subgrad_full_strict ha hb F.a_pos F.b_pos F.angle (zp F) (zq F) rfl rfl hr
  rw [e1, e2] at hstrict
  have t1 := mul_nonneg (axisSlope_pos ha hb).le (div_nonneg (sq_nonneg (1 - E.a * zp F)) hP.le)
  have t2 := mul_nonneg (axisSlope_pos hb ha).le (div_nonneg (sq_nonneg (1 - E.b * zq F)) hQ.le)
  linarith

lemma cert_std (v : Triangle) (E : Ellipse) (hc : Certificate v E) :
    Certificate (fun i => T E (v i)) (std E) := by
  have h : ∀ i, coord (std E) (T E (v i)) = coord E (v i) := fun i => coord_std E (v i)
  unfold Certificate at hc ⊢
  simp only [h]
  exact hc

lemma encloses_rel (v : Triangle) (E F : Ellipse) (hF : Encloses v F) :
    Encloses (fun i => T E (v i)) (rel E F) := by
  intro i
  show radiusSq (coord (rel E F) (T E (v i))) ≤ 1
  rw [coord_rel]; exact hF i

lemma backward (v : Triangle) (E : Ellipse) (hE : Encloses v E) (hc : Certificate v E) : Least v E := by
  refine ⟨hE, fun F hF => ?_⟩
  have h := (core _ E (cert_std v E hc) (rel E F) (encloses_rel v E F hF)).1
  have t1 := mul_nonneg (axisSlope_pos E.a_pos E.b_pos).le
    (div_nonneg (sq_nonneg (1 - E.a * zp (rel E F))) (zp_pos (rel E F)).le)
  have t2 := mul_nonneg (axisSlope_pos E.b_pos E.a_pos).le
    (div_nonneg (sq_nonneg (1 - E.b * zq (rel E F))) (zq_pos (rel E F)).le)
  have : perimeter (rel E F).a (rel E F).b = perimeter F.a F.b := rfl
  linarith

lemma shrink (v : Triangle) (G : Ellipse) (h : ∀ i, radiusSq (coord G (v i)) < 1) :
    ∃ G' : Ellipse, Encloses v G' ∧ perimeter G'.a G'.b < perimeter G.a G.b := by
  set m := max (max (radiusSq (coord G (v 0))) (radiusSq (coord G (v 1)))) (radiusSq (coord G (v 2)))
  have hm : m < 1 := max_lt (max_lt (h 0) (h 1)) (h 2)
  have hmi : ∀ i, radiusSq (coord G (v i)) ≤ m := by
    intro i; fin_cases i
    · exact le_max_of_le_left (le_max_left _ _)
    · exact le_max_of_le_left (le_max_right _ _)
    · exact le_max_right _ _
  have hM0 : 0 ≤ max m 0 := le_max_right _ _
  have hM1 : max m 0 < 1 := max_lt hm one_pos
  set k := sqrt ((1 + max m 0) / 2)
  have hk2 : k ^ 2 = (1 + max m 0) / 2 := sq_sqrt (by positivity)
  have hk0 : 0 < k := sqrt_pos.2 (by positivity)
  have hk1 : k < 1 := by
    rw [show (1:ℝ) = sqrt 1 by simp]; exact sqrt_lt_sqrt (by positivity) (by linarith)
  refine ⟨⟨G.center, G.angle, k * G.a, k * G.b, mul_pos hk0 G.a_pos, mul_pos hk0 G.b_pos⟩, ?_, ?_⟩
  · intro i
    show radiusSq (coord ⟨G.center, G.angle, k * G.a, k * G.b, mul_pos hk0 G.a_pos, mul_pos hk0 G.b_pos⟩ (v i)) ≤ 1
    have e : radiusSq (coord ⟨G.center, G.angle, k * G.a, k * G.b, mul_pos hk0 G.a_pos,
        mul_pos hk0 G.b_pos⟩ (v i)) = radiusSq (coord G (v i)) / k ^ 2 := by
      have := G.a_pos.ne'; have := G.b_pos.ne'; have := hk0.ne'
      simp only [radiusSq, coord]; field_simp
    rw [e, div_le_one (by positivity), hk2]
    have := hmi i
    have := le_max_left m 0
    linarith
  · show perimeter (k * G.a) (k * G.b) < perimeter G.a G.b
    rw [perimeter_smul hk0.le]
    have := perimeter_pos G.a_pos G.b_pos
    nlinarith

lemma unique_region (v : Triangle) (E F : Ellipse) (hE : Least v E) (hF : Least v F) :
    region F = region E := by
  have hc := forward v E hE
  set F' := rel E F with hF'def
  obtain ⟨hcore, hstrict⟩ := core _ E (cert_std v E hc) F' (encloses_rel v E F hF.1)
  have hle : perimeter F'.a F'.b ≤ perimeter E.a E.b := hF.2 E hE.1
  have ha := E.a_pos
  have hb := E.b_pos
  have hr : zr F' = 0 := by
    by_contra h; have := hstrict h; linarith
  have t1 := mul_nonneg (axisSlope_pos ha hb).le (div_nonneg (sq_nonneg (1 - E.a * zp F')) (zp_pos F').le)
  have t2 := mul_nonneg (axisSlope_pos hb ha).le (div_nonneg (sq_nonneg (1 - E.b * zq F')) (zq_pos F').le)
  have u1 : axisSlope E.a E.b * ((1 - E.a * zp F') ^ 2 / zp F') = 0 := by linarith
  have u2 : axisSlope E.b E.a * ((1 - E.b * zq F') ^ 2 / zq F') = 0 := by linarith
  have hp : zp F' = 1 / E.a := by
    rcases mul_eq_zero.1 u1 with h | h
    · exact absurd h (axisSlope_pos ha hb).ne'
    · rw [div_eq_zero_iff] at h
      rcases h with h | h
      · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
        field_simp; linarith
      · exact absurd h (zp_pos F').ne'
  have hq : zq F' = 1 / E.b := by
    rcases mul_eq_zero.1 u2 with h | h
    · exact absurd h (axisSlope_pos hb ha).ne'
    · rw [div_eq_zero_iff] at h
      rcases h with h | h
      · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
        field_simp; linarith
      · exact absurd h (zq_pos F').ne'
  have hrad : ∀ x, radiusSq (coord F' x) = ((x.1 - F'.center.1) / E.a) ^ 2 + ((x.2 - F'.center.2) / E.b) ^ 2 := by
    intro x
    rw [radiusSq_coord]
    simp only [zd1, zd2, hr, hp, hq]
    ring
  have hradE : ∀ x, radiusSq (coord E x) = ((T E x).1 / E.a) ^ 2 + ((T E x).2 / E.b) ^ 2 := by
    intro x; rw [← coord_std, coord_std']; rfl
  have hradF : ∀ x, radiusSq (coord F x) = (((T E x).1 - F'.center.1) / E.a) ^ 2
      + (((T E x).2 - F'.center.2) / E.b) ^ 2 := by
    intro x; rw [← coord_rel E F x, hrad]
  by_cases hc0 : F'.center = (0, 0)
  · ext x
    show radiusSq (coord F x) ≤ 1 ↔ radiusSq (coord E x) ≤ 1
    rw [hradF, hradE, hc0]; simp
  · exfalso
    let G : Ellipse := ⟨(E.center.1 + (F.center.1 - E.center.1) / 2, E.center.2 + (F.center.2 - E.center.2) / 2),
      E.angle, E.a, E.b, E.a_pos, E.b_pos⟩
    have hcen : F'.center = T E F.center := rfl
    have hradG : ∀ x, radiusSq (coord G x) = (((T E x).1 - F'.center.1 / 2) / E.a) ^ 2
        + (((T E x).2 - F'.center.2 / 2) / E.b) ^ 2 := by
      intro x; rw [hcen]; simp only [radiusSq, coord, T, G]; ring
    have hpos : 0 < (F'.center.1 / E.a) ^ 2 + (F'.center.2 / E.b) ^ 2 := by
      by_contra hneg
      have h1 : (F'.center.1 / E.a) ^ 2 = 0 := by nlinarith [sq_nonneg (F'.center.1 / E.a), sq_nonneg (F'.center.2 / E.b)]
      have h2 : (F'.center.2 / E.b) ^ 2 = 0 := by nlinarith [sq_nonneg (F'.center.1 / E.a), sq_nonneg (F'.center.2 / E.b)]
      apply hc0
      have e1 : F'.center.1 = 0 := by
        have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h1
        rwa [div_eq_zero_iff, or_iff_left ha.ne'] at this
      have e2 : F'.center.2 = 0 := by
        have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
        rwa [div_eq_zero_iff, or_iff_left hb.ne'] at this
      exact Prod.ext e1 e2
    have hGs : ∀ i, radiusSq (coord G (v i)) < 1 := by
      intro i
      have hEi : radiusSq (coord E (v i)) ≤ 1 := hE.1 i
      have hFi : radiusSq (coord F (v i)) ≤ 1 := hF.1 i
      rw [hradE] at hEi; rw [hradF] at hFi; rw [hradG]
      have e : (((T E (v i)).1 - F'.center.1 / 2) / E.a) ^ 2 + (((T E (v i)).2 - F'.center.2 / 2) / E.b) ^ 2
          = ((((T E (v i)).1 / E.a) ^ 2 + ((T E (v i)).2 / E.b) ^ 2)
            + ((((T E (v i)).1 - F'.center.1) / E.a) ^ 2 + (((T E (v i)).2 - F'.center.2) / E.b) ^ 2)) / 2
            - ((F'.center.1 / E.a) ^ 2 + (F'.center.2 / E.b) ^ 2) / 4 := by ring
      rw [e]; linarith
    obtain ⟨G', hG'enc, hG'lt⟩ := shrink v G hGs
    have := hE.2 G' hG'enc
    have : perimeter G.a G.b = perimeter E.a E.b := rfl
    linarith

lemma boundary (v : Triangle) (E : Ellipse) (hE : Least v E) : ∀ i, radiusSq (coord E (v i)) = 1 := by
  obtain ⟨μ, hμ, hcs, h1, h2, h3, h4, h5⟩ := forward v E hE
  have hA : 0 < E.a * axisSlope E.a E.b := mul_pos E.a_pos (axisSlope_pos E.a_pos E.b_pos)
  have hB : 0 < E.b * axisSlope E.b E.a := mul_pos E.b_pos (axisSlope_pos E.b_pos E.a_pos)
  have key : ∀ (m1 m2 x1 y1 x2 y2 : ℝ), m1 * x1 + m2 * x2 = 0 → m1 * y1 + m2 * y2 = 0 →
      (m1 * x1 ^ 2 + m2 * x2 ^ 2) * (m1 * y1 ^ 2 + m2 * y2 ^ 2) - (m1 * x1 * y1 + m2 * x2 * y2) ^ 2 = 0 := by
    intro m1 m2 x1 y1 x2 y2 e1 e2
    linear_combination (m2 * (x1 * y2 - x2 * y1) * y2) * e1 - (m2 * (x1 * y2 - x2 * y1) * x2) * e2
  simp only [Fin.sum_univ_three] at h1 h2 h3 h4 h5
  have hpos : ∀ i, 0 < μ i := by
    intro j
    by_contra hj
    have h0 : μ j = 0 := le_antisymm (not_lt.1 hj) (hμ j)
    fin_cases j
    · simp only [Fin.zero_eta] at h0
      rw [h0] at h1 h2 h3 h4 h5
      simp only [zero_mul, zero_add] at h1 h2 h3 h4 h5
      have := key _ _ _ _ _ _ h1 h2
      rw [h3, h4, h5] at this
      nlinarith
    · simp only [Fin.mk_one] at h0
      rw [h0] at h1 h2 h3 h4 h5
      simp only [zero_mul, add_zero] at h1 h2 h3 h4 h5
      have := key _ _ _ _ _ _ h1 h2
      rw [h3, h4, h5] at this
      nlinarith
    · simp only [Fin.reduceFinMk] at h0
      rw [h0] at h1 h2 h3 h4 h5
      simp only [zero_mul, add_zero] at h1 h2 h3 h4 h5
      have := key _ _ _ _ _ _ h1 h2
      rw [h3, h4, h5] at this
      nlinarith
  intro i
  rcases mul_eq_zero.1 (hcs i) with h | h
  · exact absurd h (hpos i).ne'
  · linarith

-- Part G: existence

lemma continuous_perimeter : Continuous (fun p : ℝ × ℝ => perimeter p.1 p.2) := by
  unfold perimeter
  have : Continuous (fun p : ℝ × ℝ => ∫ t in (0:ℝ)..(π / 2), (speed p.1 p.2 t + speed p.2 p.1 t)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (p : ℝ × ℝ) (t : ℝ) => speed p.1 p.2 t + speed p.2 p.1 t)
      ((continuous_speed_comp (continuous_fst.comp continuous_fst) (continuous_snd.comp continuous_fst) continuous_snd).add
        (continuous_speed_comp (continuous_snd.comp continuous_fst) (continuous_fst.comp continuous_fst) continuous_snd))
      continuous_const
  exact continuous_const.mul this

def detv (v : Triangle) : ℝ :=
  ((v 1).1 - (v 0).1) * ((v 2).2 - (v 0).2) - ((v 1).2 - (v 0).2) * ((v 2).1 - (v 0).1)

lemma coord_T (F : Ellipse) (x : Point) : coord F x = ((T F x).1 / F.a, (T F x).2 / F.b) := rfl

lemma enc_bounds (v : Triangle) (F : Ellipse) (hF : Encloses v F) (i : Fin 3) :
    |(T F (v i)).1| ≤ F.a ∧ |(T F (v i)).2| ≤ F.b := by
  have h : radiusSq (coord F (v i)) ≤ 1 := hF i
  rw [coord_T] at h
  simp only [radiusSq] at h
  have ha := F.a_pos; have hb := F.b_pos
  have h1 : ((T F (v i)).1 / F.a) ^ 2 ≤ 1 := by nlinarith [sq_nonneg ((T F (v i)).2 / F.b)]
  have h2 : ((T F (v i)).2 / F.b) ^ 2 ≤ 1 := by nlinarith [sq_nonneg ((T F (v i)).1 / F.a)]
  have h1' := (sq_le_one_iff_abs_le_one _).1 h1
  have h2' := (sq_le_one_iff_abs_le_one _).1 h2
  rw [abs_div, abs_of_pos ha, div_le_one ha] at h1'
  rw [abs_div, abs_of_pos hb, div_le_one hb] at h2'
  exact ⟨h1', h2'⟩

lemma det_bound (v : Triangle) (F : Ellipse) (hF : Encloses v F) : |detv v| ≤ 8 * F.a * F.b := by
  have hsc := sin_sq_add_cos_sq F.angle
  have e : detv v = ((T F (v 1)).1 - (T F (v 0)).1) * ((T F (v 2)).2 - (T F (v 0)).2)
      - ((T F (v 1)).2 - (T F (v 0)).2) * ((T F (v 2)).1 - (T F (v 0)).1) := by
    simp only [detv, T]
    linear_combination (-(((v 1).1 - (v 0).1) * ((v 2).2 - (v 0).2) - ((v 1).2 - (v 0).2) * ((v 2).1 - (v 0).1))) * hsc
  obtain ⟨a0, b0⟩ := enc_bounds v F hF 0
  obtain ⟨a1, b1⟩ := enc_bounds v F hF 1
  obtain ⟨a2, b2⟩ := enc_bounds v F hF 2
  rw [abs_le] at a0 b0 a1 b1 a2 b2
  have hu : |(T F (v 1)).1 - (T F (v 0)).1| ≤ 2 * F.a := by rw [abs_le]; constructor <;> linarith
  have hv : |(T F (v 2)).2 - (T F (v 0)).2| ≤ 2 * F.b := by rw [abs_le]; constructor <;> linarith
  have hu' : |(T F (v 1)).2 - (T F (v 0)).2| ≤ 2 * F.b := by rw [abs_le]; constructor <;> linarith
  have hv' : |(T F (v 2)).1 - (T F (v 0)).1| ≤ 2 * F.a := by rw [abs_le]; constructor <;> linarith
  have ha := F.a_pos; have hb := F.b_pos
  rw [e]
  calc _ ≤ |((T F (v 1)).1 - (T F (v 0)).1) * ((T F (v 2)).2 - (T F (v 0)).2)|
        + |((T F (v 1)).2 - (T F (v 0)).2) * ((T F (v 2)).1 - (T F (v 0)).1)| := abs_sub _ _
    _ = |(T F (v 1)).1 - (T F (v 0)).1| * |(T F (v 2)).2 - (T F (v 0)).2|
        + |(T F (v 1)).2 - (T F (v 0)).2| * |(T F (v 2)).1 - (T F (v 0)).1| := by rw [abs_mul, abs_mul]
    _ ≤ (2 * F.a) * (2 * F.b) + (2 * F.b) * (2 * F.a) :=
        add_le_add (mul_le_mul hu hv (abs_nonneg _) (by linarith))
          (mul_le_mul hu' hv' (abs_nonneg _) (by linarith))
    _ = 8 * F.a * F.b := by ring

lemma center_bound (v : Triangle) (F : Ellipse) (hF : Encloses v F) :
    (F.center.1 - (v 0).1) ^ 2 + (F.center.2 - (v 0).2) ^ 2 ≤ F.a ^ 2 + F.b ^ 2 := by
  have hsc := sin_sq_add_cos_sq F.angle
  obtain ⟨a0, b0⟩ := enc_bounds v F hF 0
  have h1 : (T F (v 0)).1 ^ 2 ≤ F.a ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) a0 2
  have h2 : (T F (v 0)).2 ^ 2 ≤ F.b ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) b0 2
  have e : (T F (v 0)).1 ^ 2 + (T F (v 0)).2 ^ 2 = (F.center.1 - (v 0).1) ^ 2 + (F.center.2 - (v 0).2) ^ 2 := by
    simp only [T]
    linear_combination ((F.center.1 - (v 0).1) ^ 2 + (F.center.2 - (v 0).2) ^ 2) * hsc
  linarith

def craw (c : Point) (θ a b : ℝ) (p : Point) : Point :=
  ((cos θ * (p.1 - c.1) + sin θ * (p.2 - c.2)) / a, (-sin θ * (p.1 - c.1) + cos θ * (p.2 - c.2)) / b)

lemma coord_eq_craw (E : Ellipse) (p : Point) : coord E p = craw E.center E.angle E.a E.b p := rfl

lemma craw_mod (c : Point) (θ a b : ℝ) (p : Point) :
    craw c (toIcoMod two_pi_pos 0 θ) a b p = craw c θ a b p := by
  have e : toIcoMod two_pi_pos 0 θ = θ - (toIcoDiv two_pi_pos 0 θ : ℝ) * (2 * π) := by
    rw [← zsmul_eq_mul]; rfl
  simp only [craw, e, cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi]

lemma existence (v : Triangle) (hv : Noncollinear v) : ∃ E : Ellipse, Least v E := by
  have hD : 0 < |detv v| := abs_pos.2 (sub_ne_zero.2 hv)
  obtain ⟨F0, hF0⟩ := slater v
  have hF0enc : Encloses v F0 := fun i => (hF0 i).le
  set R := perimeter F0.a F0.b with hRdef
  have hR : 0 < R := perimeter_pos F0.a_pos F0.b_pos
  set ε := |detv v| / (8 * R) with hεdef
  have hε : 0 < ε := by positivity
  -- bounds for good ellipses
  have good : ∀ F : Ellipse, Encloses v F → perimeter F.a F.b ≤ R →
      F.center ∈ Metric.closedBall (v 0) (2 * R) ∧ ε ≤ F.a ∧ F.a ≤ R ∧ ε ≤ F.b ∧ F.b ≤ R := by
    intro F hF hP
    have ha := F.a_pos; have hb := F.b_pos
    have pa := perimeter_ge ha hb
    have pb := perimeter_ge hb ha
    rw [perimeter_symm] at pb
    have haR : F.a ≤ R := by linarith
    have hbR : F.b ≤ R := by linarith
    have hdet := det_bound v F hF
    have hcen := center_bound v F hF
    refine ⟨?_, ?_, haR, ?_, hbR⟩
    · rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      apply max_le
      · apply le_of_sq_le_sq _ (by positivity)
        rw [sq_abs]; nlinarith [sq_nonneg (F.center.2 - (v 0).2)]
      · apply le_of_sq_le_sq _ (by positivity)
        rw [sq_abs]; nlinarith [sq_nonneg (F.center.1 - (v 0).1)]
    · rw [hεdef, div_le_iff₀ (by positivity)]; nlinarith
    · rw [hεdef, div_le_iff₀ (by positivity)]; nlinarith
  let X := (ℝ × ℝ) × ℝ × ℝ × ℝ
  let K : Set X := Metric.closedBall (v 0) (2 * R) ×ˢ (Set.Icc 0 (2 * π) ×ˢ (Set.Icc ε R ×ˢ Set.Icc ε R))
  let f : Fin 3 → X → ℝ := fun i x => radiusSq (craw x.1 x.2.1 (max x.2.2.1 ε) (max x.2.2.2 ε) (v i))
  have hfc : ∀ i, Continuous (f i) := by
    intro i
    simp only [f, radiusSq, craw]
    fun_prop (disch := exact fun x => (lt_of_lt_of_le hε (le_max_right _ _)).ne')
  let S : Set X := K ∩ ({x | f 0 x ≤ 1} ∩ ({x | f 1 x ≤ 1} ∩ {x | f 2 x ≤ 1}))
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have hS : IsCompact S := hK.inter_right ((isClosed_le (hfc 0) continuous_const).inter
    ((isClosed_le (hfc 1) continuous_const).inter (isClosed_le (hfc 2) continuous_const)))
  have memS : ∀ F : Ellipse, Encloses v F → perimeter F.a F.b ≤ R →
      ((F.center, toIcoMod two_pi_pos 0 F.angle, F.a, F.b) : X) ∈ S := by
    intro F hF hP
    obtain ⟨h1, h2, h3, h4, h5⟩ := good F hF hP
    have hm := toIcoMod_mem_Ico two_pi_pos 0 F.angle
    have hfi : ∀ i, f i ((F.center, toIcoMod two_pi_pos 0 F.angle, F.a, F.b) : X) ≤ 1 := by
      intro i
      simp only [f]
      rw [max_eq_left h2, max_eq_left h4, craw_mod, ← coord_eq_craw]
      exact hF i
    refine ⟨⟨h1, ⟨hm.1, by linarith [hm.2]⟩, ⟨h2, h3⟩, ⟨h4, h5⟩⟩, hfi 0, hfi 1, hfi 2⟩
  have hSne : S.Nonempty := ⟨_, memS F0 hF0enc le_rfl⟩
  have hgc : ContinuousOn (fun x : X => perimeter x.2.2.1 x.2.2.2) S :=
    (continuous_perimeter.comp (by fun_prop : Continuous (fun x : X => (x.2.2.1, x.2.2.2)))).continuousOn
  obtain ⟨x, hxS, hxmin⟩ := hS.exists_isMinOn hSne hgc
  obtain ⟨⟨_, _, ⟨hxa, _⟩, ⟨hxb, _⟩⟩, hx0, hx1, hx2⟩ := hxS
  let E : Ellipse := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2, lt_of_lt_of_le hε hxa, lt_of_lt_of_le hε hxb⟩
  have hEenc : Encloses v E := by
    have hfi : ∀ i, f i x ≤ 1 := by intro i; fin_cases i; exact hx0; exact hx1; exact hx2
    intro i
    have := hfi i
    simp only [f] at this
    rw [max_eq_left hxa, max_eq_left hxb] at this
    exact this
  refine ⟨E, hEenc, fun F hF => ?_⟩
  rw [isMinOn_iff] at hxmin
  show perimeter x.2.2.1 x.2.2.2 ≤ perimeter F.a F.b
  by_cases hP : perimeter F.a F.b ≤ R
  · exact hxmin _ (memS F hF hP)
  · have := hxmin _ (memS F0 hF0enc le_rfl)
    simp only at this
    linarith

theorem main' : ∀ v : Triangle, Noncollinear v →
    (∃ E : Ellipse, Least v E ∧ ∀ F : Ellipse, Least v F → region F = region E) ∧
    (∀ E : Ellipse, Least v E ↔ Encloses v E ∧ Certificate v E) ∧
    (∀ E : Ellipse, Least v E → ∀ i, radiusSq (coord E (v i)) = 1) := by
  intro v hv
  obtain ⟨E, hE⟩ := existence v hv
  exact ⟨⟨E, hE, fun F hF => unique_region v E F hE hF⟩,
    fun E => ⟨fun h => ⟨h.1, forward v E h⟩, fun h => backward v E h.1 h.2⟩,
    fun E h => boundary v E h⟩

end

end MO429112

theorem OMA.solution : type_of% @OMA.S_mo_429112.main := MO429112.main'
