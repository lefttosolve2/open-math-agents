import OMAStatements.S_mo_181698
import Mathlib

namespace P_mo_181698

open MeasureTheory Set Filter Real
open OMA.S_mo_181698

private lemma exp_neg_mul_pow_integrableOn {A : ℝ} (hA : 0 < A) (m : ℕ) (s : ℝ) :
    IntegrableOn (fun x : ℝ => x ^ m * Real.exp (-A * x ^ 2)) (Set.Ioi s) volume := by
  have hdom : Integrable (fun x : ℝ => ((m.factorial : ℝ) / (A / 2) ^ (m / 2 + 1) + 1) *
      Real.exp (-(A / 2) * x ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by linarith)).const_mul _
  refine hdom.integrableOn.mono' (by fun_prop) ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Eventually.of_forall fun x _ => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  have hpow : |x| ^ m ≤ ((m.factorial : ℝ) / (A / 2) ^ (m / 2 + 1) + 1) *
      Real.exp ((A / 2) * x ^ 2) := by
    have hu : 0 ≤ (A / 2) * x ^ 2 := by positivity
    have hsum := Real.pow_div_factorial_le_exp ((A / 2) * x ^ 2) hu (m / 2 + 1)
    have h1 : |x| ^ (2 * (m / 2 + 1)) / ((m / 2 + 1).factorial : ℝ) * (A / 2) ^ (m / 2 + 1) ≤
        Real.exp ((A / 2) * x ^ 2) := by
      have heq : ((A / 2) * x ^ 2) ^ (m / 2 + 1) / ((m / 2 + 1).factorial : ℝ) =
          |x| ^ (2 * (m / 2 + 1)) / ((m / 2 + 1).factorial : ℝ) * (A / 2) ^ (m / 2 + 1) := by
        rw [mul_pow, ← sq_abs x, ← pow_mul]
        ring
      linarith
    have hfac : ((m / 2 + 1).factorial : ℝ) ≤ (m.factorial : ℝ) + 1 := by
      rcases le_or_gt (m / 2 + 1) m with hle | hgt
      · have : (m / 2 + 1).factorial ≤ m.factorial := Nat.factorial_le hle
        have : ((m / 2 + 1).factorial : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast this
        linarith
      · have hm : m = 0 ∨ m = 1 := by omega
        rcases hm with rfl | rfl <;> norm_num
    by_cases hx1 : |x| ≤ 1
    · have hle1 : |x| ^ m ≤ 1 := pow_le_one₀ (abs_nonneg x) hx1
      have hexp1 : 1 ≤ Real.exp ((A / 2) * x ^ 2) := Real.one_le_exp hu
      have hterm_nn : 0 ≤ (m.factorial : ℝ) / (A / 2) ^ (m / 2 + 1) := by positivity
      have hc : 1 ≤ (m.factorial : ℝ) / (A / 2) ^ (m / 2 + 1) + 1 := by linarith
      nlinarith
    · push Not at hx1
      have hpow_le : |x| ^ m ≤ |x| ^ (2 * (m / 2 + 1)) :=
        pow_le_pow_right₀ (le_of_lt hx1) (by omega)
      have hden_pos : 0 < (A / 2) ^ (m / 2 + 1) := by positivity
      have hfpos : 0 < ((m / 2 + 1).factorial : ℝ) := by positivity
      have h2 : |x| ^ (2 * (m / 2 + 1)) ≤
          (((m / 2 + 1).factorial : ℝ) / (A / 2) ^ (m / 2 + 1)) * Real.exp ((A / 2) * x ^ 2) := by
        have := mul_le_mul_of_nonneg_left h1 (le_of_lt (div_pos hfpos hden_pos))
        have hcancel : (((m / 2 + 1).factorial : ℝ) / (A / 2) ^ (m / 2 + 1)) *
            (|x| ^ (2 * (m / 2 + 1)) / ((m / 2 + 1).factorial : ℝ) * (A / 2) ^ (m / 2 + 1)) =
            |x| ^ (2 * (m / 2 + 1)) := by
          field_simp [ne_of_gt hfpos, ne_of_gt hden_pos]
        linarith
      have h3 : ((m / 2 + 1).factorial : ℝ) / (A / 2) ^ (m / 2 + 1) ≤
          (m.factorial : ℝ) / (A / 2) ^ (m / 2 + 1) + 1 := by
        have hnum : ((m / 2 + 1).factorial : ℝ) ≤ (m.factorial : ℝ) + (A / 2) ^ (m / 2 + 1) := by
          rcases le_or_gt (m / 2 + 1) m with hle | hgt
          · have : ((m / 2 + 1).factorial : ℝ) ≤ (m.factorial : ℝ) := by
              exact_mod_cast Nat.factorial_le hle
            linarith
          · have hm : m = 0 ∨ m = 1 := by omega
            rcases hm with rfl | rfl <;> norm_num <;> linarith
        rw [div_le_iff₀ hden_pos]
        have hmul : ((m.factorial : ℝ) / (A / 2) ^ (m / 2 + 1) + 1) * (A / 2) ^ (m / 2 + 1) =
            (m.factorial : ℝ) + (A / 2) ^ (m / 2 + 1) := by
          field_simp [ne_of_gt hden_pos]
        linarith
      have hexp_nn : 0 ≤ Real.exp ((A / 2) * x ^ 2) := le_of_lt (Real.exp_pos _)
      have h4 := mul_le_mul_of_nonneg_right h3 hexp_nn
      linarith
  calc |x| ^ m * Real.exp (-A * x ^ 2)
      ≤ ((m.factorial : ℝ) / (A / 2) ^ (m / 2 + 1) + 1) * Real.exp ((A / 2) * x ^ 2) *
          Real.exp (-A * x ^ 2) := mul_le_mul_of_nonneg_right hpow (le_of_lt (Real.exp_pos _))
    _ = ((m.factorial : ℝ) / (A / 2) ^ (m / 2 + 1) + 1) * Real.exp (-(A / 2) * x ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma tendsto_pow_mul_exp_neg_sq {A : ℝ} (hA : 0 < A) (m : ℕ) :
    Tendsto (fun x : ℝ => x ^ m * Real.exp (-A * x ^ 2)) atTop (nhds 0) := by
  have h1 : Tendsto (fun x : ℝ => (A * x ^ 2) ^ m * Real.exp (-(A * x ^ 2))) atTop (nhds 0) := by
    have hsq : Tendsto (fun x : ℝ => A * x ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop hA
    exact (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp hsq
  refine squeeze_zero_norm' ?_ (by simpa using h1.const_mul (A⁻¹ ^ m))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _), abs_of_nonneg (by linarith)]
  have hpow : x ^ m ≤ x ^ (2 * m) := pow_le_pow_right₀ hx (by omega)
  have heq : A⁻¹ ^ m * ((A * x ^ 2) ^ m * Real.exp (-(A * x ^ 2))) =
      x ^ (2 * m) * Real.exp (-A * x ^ 2) := by
    rw [mul_pow, ← pow_mul, ← mul_assoc, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (ne_of_gt hA),
      one_pow, one_mul]
    congr 2; ring
  rw [← inv_pow, heq]
  exact mul_le_mul_of_nonneg_right hpow (le_of_lt (Real.exp_pos _))

private lemma integral_Ioi_t_pow_exp (n : ℕ) (β : ℝ) :
    ∫ t in Set.Ioi β, t * (t ^ 2 / 2) ^ n * Real.exp (-t ^ 2 / 2) =
      (n.factorial : ℝ) * Real.exp (-β ^ 2 / 2) *
        ∑ j ∈ Finset.range (n + 1), (β ^ 2 / 2) ^ j / (j.factorial : ℝ) := by
  let F : ℝ → ℝ := fun t =>
    -((n.factorial : ℝ) * Real.exp (-t ^ 2 / 2) *
      ∑ j ∈ Finset.range (n + 1), (t ^ 2 / 2) ^ j / (j.factorial : ℝ))
  have hS_deriv : ∀ t : ℝ,
      HasDerivAt (fun x : ℝ => ∑ j ∈ Finset.range (n + 1), (x ^ 2 / 2) ^ j / (j.factorial : ℝ))
        (t * ∑ j ∈ Finset.range n, (t ^ 2 / 2) ^ j / (j.factorial : ℝ)) t := by
    intro t
    have hterm : ∀ j ∈ Finset.range (n + 1),
        HasDerivAt (fun x : ℝ => (x ^ 2 / 2) ^ j / (j.factorial : ℝ))
          (if j = 0 then 0 else t * ((t ^ 2 / 2) ^ (j - 1) / ((j - 1).factorial : ℝ))) t := by
      intro j _
      cases j with
      | zero =>
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, ↓reduceIte]
        exact hasDerivAt_const t (1 : ℝ)
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have hu : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
          have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
          exact (hsq.div_const 2).congr_deriv (by ring)
        have hp : HasDerivAt (fun x : ℝ => (x ^ 2 / 2) ^ (k + 1))
            ((k + 1 : ℝ) * (t ^ 2 / 2) ^ k * t) t := by
          simpa using hu.fun_pow (k + 1)
        refine (hp.div_const ((k + 1).factorial : ℝ)).congr_deriv ?_
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hk1]
    have hsum : HasDerivAt
        (fun x : ℝ => ∑ j ∈ Finset.range (n + 1), (x ^ 2 / 2) ^ j / (j.factorial : ℝ))
        (∑ j ∈ Finset.range (n + 1),
          if j = 0 then 0 else t * ((t ^ 2 / 2) ^ (j - 1) / ((j - 1).factorial : ℝ))) t :=
      HasDerivAt.fun_sum hterm
    refine hsum.congr_deriv ?_
    rw [Finset.sum_range_succ']
    simp only [↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel, add_zero, Finset.mul_sum]
  have hderiv : ∀ t ∈ Set.Ici β,
      HasDerivAt F (t * (t ^ 2 / 2) ^ n * Real.exp (-t ^ 2 / 2)) t := by
    intro t _
    have hexp : HasDerivAt (fun x : ℝ => Real.exp (-x ^ 2 / 2)) (-t * Real.exp (-t ^ 2 / 2)) t := by
      have hu : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-t) t := by
        have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
        exact (hsq.neg.div_const 2).congr_deriv (by ring)
      exact hu.exp.congr_deriv (by ring)
    have hprod := (hexp.const_mul (n.factorial : ℝ)).mul (hS_deriv t)
    refine hprod.neg.congr_deriv ?_
    rw [Finset.sum_range_succ (fun j => (t ^ 2 / 2) ^ j / (j.factorial : ℝ)) n]
    have hfne : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp [hfne]
    ring
  have htend : Tendsto F atTop (nhds 0) := by
    have hterm_t : ∀ j ∈ Finset.range (n + 1),
        Tendsto (fun t : ℝ => Real.exp (-t ^ 2 / 2) * ((t ^ 2 / 2) ^ j / (j.factorial : ℝ)))
          atTop (nhds 0) := by
      intro j _
      have h1 := (tendsto_pow_mul_exp_neg_sq (A := 1 / 2) (by norm_num) (2 * j)).const_mul
        ((2 : ℝ)⁻¹ ^ j / (j.factorial : ℝ))
      simp only [mul_zero] at h1
      refine h1.congr fun t => ?_
      rw [div_pow, ← pow_mul, one_div]
      have hexp : -(2 : ℝ)⁻¹ * t ^ 2 = -t ^ 2 / 2 := by ring
      rw [hexp, inv_pow]
      ring
    have hsum_t : Tendsto
        (fun t : ℝ => ∑ j ∈ Finset.range (n + 1),
          Real.exp (-t ^ 2 / 2) * ((t ^ 2 / 2) ^ j / (j.factorial : ℝ)))
        atTop (nhds 0) := by
      simpa using tendsto_finset_sum (Finset.range (n + 1)) hterm_t
    have hfinal := (hsum_t.const_mul (-(n.factorial : ℝ)))
    simp only [mul_zero] at hfinal
    refine hfinal.congr fun t => ?_
    dsimp [F]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hint : IntegrableOn (fun t : ℝ => t * (t ^ 2 / 2) ^ n * Real.exp (-t ^ 2 / 2))
      (Set.Ioi β) volume := by
    have h1 := (exp_neg_mul_pow_integrableOn (A := 1 / 2) (by norm_num) (2 * n + 1) β).const_mul
      ((2 : ℝ)⁻¹ ^ n)
    refine h1.congr (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [div_pow, ← pow_mul, pow_succ, one_div, inv_pow]
    have hexp : -(2 : ℝ)⁻¹ * t ^ 2 = -t ^ 2 / 2 := by ring
    rw [hexp]
    ring
  have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  dsimp [F] at hval
  linarith

private lemma integral_Ioi_even_pow_exp {A : ℝ} (hA : 0 < A) :
    ∀ m : ℕ, ∫ x in Set.Ioi (0 : ℝ), x ^ (2 * m) * Real.exp (-A * x ^ 2) =
      Real.Gamma (1 / 2 + (m : ℝ)) / (2 * A ^ ((1 : ℝ) / 2 + (m : ℝ)))
  | 0 => by
    simp only [mul_zero, pow_zero, one_mul, Nat.cast_zero, add_zero]
    rw [integral_gaussian_Ioi A, Real.Gamma_one_half_eq, Real.sqrt_div (le_of_lt Real.pi_pos),
      Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    ring
  | m + 1 => by
    let G : ℝ → ℝ := fun x => -(1 / (2 * A)) * x ^ (2 * m + 1) * Real.exp (-A * x ^ 2)
    have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
        HasDerivAt G
          (x ^ (2 * (m + 1)) * Real.exp (-A * x ^ 2) -
            ((2 * (m : ℝ) + 1) / (2 * A)) * (x ^ (2 * m) * Real.exp (-A * x ^ 2))) x := by
      intro x _
      have hp : HasDerivAt (fun t : ℝ => -(1 / (2 * A)) * t ^ (2 * m + 1))
          (-(1 / (2 * A)) * ((2 * (m : ℝ) + 1) * x ^ (2 * m))) x := by
        have h1 : HasDerivAt (fun t : ℝ => t ^ (2 * m + 1))
            ((2 * (m : ℝ) + 1) * x ^ (2 * m)) x := by
          simpa [Nat.cast_add, Nat.cast_mul] using hasDerivAt_pow (2 * m + 1) x
        exact h1.const_mul (-(1 / (2 * A)))
      have he : HasDerivAt (fun t : ℝ => Real.exp (-A * t ^ 2))
          (Real.exp (-A * x ^ 2) * (-2 * A * x)) x := by
        have hsq : HasDerivAt (fun t : ℝ => -A * t ^ 2) (-2 * A * x) x :=
          ((hasDerivAt_pow 2 x).const_mul (-A)).congr_deriv (by simp; ring)
        exact hsq.exp
      refine (hp.mul he).congr_deriv ?_
      have hAne : A ≠ 0 := ne_of_gt hA
      have hpow : x ^ (2 * (m + 1)) = x ^ (2 * m + 1) * x := by
        rw [← pow_succ]; congr 1
      rw [hpow]
      field_simp [hAne]
      ring
    have htend : Tendsto G atTop (nhds 0) := by
      have h1 := (tendsto_pow_mul_exp_neg_sq hA (2 * m + 1)).const_mul (-(1 / (2 * A)))
      simp only [mul_zero] at h1
      refine h1.congr fun x => ?_
      dsimp [G]; ring
    have hint1 := exp_neg_mul_pow_integrableOn hA (2 * (m + 1)) 0
    have hint0 := (exp_neg_mul_pow_integrableOn hA (2 * m) 0).const_mul ((2 * (m : ℝ) + 1) / (2 * A))
    have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hint1.sub hint0) htend
    have hG0 : G 0 = 0 := by simp [G]
    rw [hG0, sub_zero] at hval
    rw [integral_sub hint1 hint0, integral_const_mul] at hval
    have hstep : ∫ x in Set.Ioi (0 : ℝ), x ^ (2 * (m + 1)) * Real.exp (-A * x ^ 2) =
        ((2 * (m : ℝ) + 1) / (2 * A)) *
          ∫ x in Set.Ioi (0 : ℝ), x ^ (2 * m) * Real.exp (-A * x ^ 2) := by linarith
    rw [hstep, integral_Ioi_even_pow_exp hA m]
    have hG_add : Real.Gamma (1 / 2 + ((m + 1 : ℕ) : ℝ)) =
        (1 / 2 + (m : ℝ)) * Real.Gamma (1 / 2 + (m : ℝ)) := by
      have heq : (1 : ℝ) / 2 + ((m + 1 : ℕ) : ℝ) = (1 / 2 + (m : ℝ)) + 1 := by push_cast; ring
      rw [heq, Real.Gamma_add_one (by positivity)]
    have hA_add : A ^ ((1 : ℝ) / 2 + ((m + 1 : ℕ) : ℝ)) =
        A ^ ((1 : ℝ) / 2 + (m : ℝ)) * A := by
      have heq : (1 : ℝ) / 2 + ((m + 1 : ℕ) : ℝ) = (1 / 2 + (m : ℝ)) + 1 := by push_cast; ring
      rw [heq, Real.rpow_add hA, Real.rpow_one]
    rw [hG_add, hA_add]
    have hAne : A ≠ 0 := ne_of_gt hA
    have hApow : A ^ ((1 : ℝ) / 2 + (m : ℝ)) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hA _)
    field_simp [hAne, hApow]
    ring

private lemma choose_mul_fac_sq (n : ℕ) :
    ((2 * n).factorial : ℝ) ≤ 4 ^ n * (n.factorial : ℝ) ^ 2 := by
  have h1 : (2 * n).choose n * n.factorial * n.factorial = (2 * n).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n)
    have hsub : 2 * n - n = n := by omega
    rw [hsub] at this
    exact this
  have h2 : (2 * n).choose n ≤ 2 ^ (2 * n) := Nat.choose_le_two_pow (2 * n) n
  have h3 : (2 * n).factorial ≤ 4 ^ n * n.factorial ^ 2 := by
    calc (2 * n).factorial = (2 * n).choose n * n.factorial * n.factorial := h1.symm
      _ ≤ 2 ^ (2 * n) * n.factorial * n.factorial := by gcongr
      _ = 4 ^ n * n.factorial ^ 2 := by
        rw [pow_mul]
        norm_num
        ring
  exact_mod_cast h3

private lemma i0_term_nonneg (z : ℝ) (n : ℕ) :
    0 ≤ (z / 2) ^ (2 * n) / (n.factorial : ℝ) ^ 2 := by
  rw [pow_mul]
  positivity

private lemma i0_le_exp (z : ℝ) (hz : 0 ≤ z) :
    (∑' n : ℕ, (z / 2) ^ (2 * n) / (n.factorial : ℝ) ^ 2) ≤ Real.exp z := by
  have hterm : ∀ n : ℕ, (z / 2) ^ (2 * n) / (n.factorial : ℝ) ^ 2 ≤
      z ^ (2 * n) / ((2 * n).factorial : ℝ) := by
    intro n
    have h4 : (2 : ℝ) ^ (2 * n) = 4 ^ n := by rw [pow_mul]; norm_num
    rw [div_pow, h4, div_div]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact choose_mul_fac_sq n
  have hsum_exp : Summable (fun m : ℕ => z ^ m / (m.factorial : ℝ)) :=
    Real.summable_pow_div_factorial z
  have hsum_even : Summable (fun n : ℕ => z ^ (2 * n) / ((2 * n).factorial : ℝ)) :=
    hsum_exp.comp_injective (fun a b hab => by omega)
  have hsum_i0 : Summable (fun n : ℕ => (z / 2) ^ (2 * n) / (n.factorial : ℝ) ^ 2) :=
    Summable.of_nonneg_of_le (i0_term_nonneg z) hterm hsum_even
  calc ∑' n : ℕ, (z / 2) ^ (2 * n) / (n.factorial : ℝ) ^ 2
      ≤ ∑' n : ℕ, z ^ (2 * n) / ((2 * n).factorial : ℝ) :=
        hsum_i0.tsum_le_tsum hterm hsum_even
    _ ≤ ∑' m : ℕ, z ^ m / (m.factorial : ℝ) := by
        refine le_of_tendsto hsum_even.hasSum (Eventually.of_forall fun s => ?_)
        rw [← Finset.sum_image (f := fun m : ℕ => z ^ m / (m.factorial : ℝ))
          (g := fun n : ℕ => 2 * n) (fun a _ b _ hab => by dsimp only at hab; omega)]
        exact hsum_exp.sum_le_tsum _ (fun m _ => by positivity)
    _ = Real.exp z := by rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private lemma i0_summable (z : ℝ) :
    Summable (fun n : ℕ => (z / 2) ^ (2 * n) / (n.factorial : ℝ) ^ 2) := by
  have hsum_exp : Summable (fun m : ℕ => |z| ^ m / (m.factorial : ℝ)) :=
    Real.summable_pow_div_factorial |z|
  have hsum_even : Summable (fun n : ℕ => |z| ^ (2 * n) / ((2 * n).factorial : ℝ)) :=
    hsum_exp.comp_injective (fun a b hab => by omega)
  refine Summable.of_nonneg_of_le (i0_term_nonneg z) (fun n => ?_) hsum_even
  have h4 : (2 : ℝ) ^ (2 * n) = 4 ^ n := by rw [pow_mul]; norm_num
  have hsq : z ^ (2 * n) = |z| ^ (2 * n) := by rw [pow_mul, pow_mul, sq_abs]
  rw [div_pow, hsq, h4, div_div]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (choose_mul_fac_sq n)

private lemma i0_measurable :
    Measurable (fun z : ℝ => ∑' n : ℕ, (z / 2) ^ (2 * n) / (n.factorial : ℝ) ^ 2) := by
  have heq : (fun z : ℝ => ∑' n : ℕ, (z / 2) ^ (2 * n) / (n.factorial : ℝ) ^ 2) =
      fun z => (∑' n : ℕ, ENNReal.ofReal ((z / 2) ^ (2 * n) / (n.factorial : ℝ) ^ 2)).toReal := by
    funext z
    rw [← ENNReal.ofReal_tsum_of_nonneg (i0_term_nonneg z) (i0_summable z),
      ENNReal.toReal_ofReal (tsum_nonneg (i0_term_nonneg z))]
  rw [heq]
  refine Measurable.ennreal_toReal (Measurable.tsum fun n => ?_)
  exact ENNReal.measurable_ofReal.comp (by fun_prop)

private lemma lintegral_Q1_eq (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    let I₀ : ℝ → ℝ := fun z => ∑' n : ℕ, (z / 2) ^ (2 * n) / (n.factorial : ℝ) ^ 2
    let Q₁ : ℝ → ℝ → ℝ := fun u v =>
      ∫ t in Set.Ioi v, t * Real.exp (-(t ^ 2 + u ^ 2) / 2) * I₀ (u * t)
    ENNReal.ofReal (Q₁ α β) =
      ∑' n : ℕ, ENNReal.ofReal
        (Real.exp (-(α ^ 2 + β ^ 2) / 2) * (α ^ 2 / 2) ^ n / (n.factorial : ℝ) *
          ∑ j ∈ Finset.range (n + 1), (β ^ 2 / 2) ^ j / (j.factorial : ℝ)) := by
  intro I₀ Q₁
  have hI₀_nonneg : ∀ z : ℝ, 0 ≤ I₀ z := fun z => tsum_nonneg (i0_term_nonneg z)
  have hint_Q1 : IntegrableOn (fun t : ℝ => t * Real.exp (-(t ^ 2 + α ^ 2) / 2) * I₀ (α * t))
      (Set.Ioi β) volume := by
    have hdom := (exp_neg_mul_pow_integrableOn (A := 1 / 4) (by norm_num) 1 β).const_mul
      (Real.exp (α ^ 2 / 2))
    refine hdom.mono' ?_ ?_
    · have hm : Measurable (fun t : ℝ => t * Real.exp (-(t ^ 2 + α ^ 2) / 2) * I₀ (α * t)) :=
        ((measurable_id.mul (by fun_prop)).mul (i0_measurable.comp (measurable_const.mul measurable_id)))
      exact hm.aestronglyMeasurable
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine Eventually.of_forall fun t ht => ?_
      have ht0 : 0 ≤ t := le_trans hβ (le_of_lt ht)
      have hnn : 0 ≤ t * Real.exp (-(t ^ 2 + α ^ 2) / 2) * I₀ (α * t) := by
        exact mul_nonneg (mul_nonneg ht0 (le_of_lt (Real.exp_pos _))) (hI₀_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      have hle1 : I₀ (α * t) ≤ Real.exp (α * t) := i0_le_exp (α * t) (mul_nonneg hα ht0)
      have hle2 : Real.exp (-(t ^ 2 + α ^ 2) / 2) * Real.exp (α * t) ≤
          Real.exp (α ^ 2 / 2) * Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith [sq_nonneg (t / 2 - α)]
      calc t * Real.exp (-(t ^ 2 + α ^ 2) / 2) * I₀ (α * t)
          ≤ t * Real.exp (-(t ^ 2 + α ^ 2) / 2) * Real.exp (α * t) :=
            mul_le_mul_of_nonneg_left hle1 (mul_nonneg ht0 (le_of_lt (Real.exp_pos _)))
        _ = t * (Real.exp (-(t ^ 2 + α ^ 2) / 2) * Real.exp (α * t)) := mul_assoc _ _ _
        _ ≤ t * (Real.exp (α ^ 2 / 2) * Real.exp (-(1 / 4 : ℝ) * t ^ 2)) :=
            mul_le_mul_of_nonneg_left hle2 ht0
        _ = Real.exp (α ^ 2 / 2) * (t ^ 1 * Real.exp (-(1 / 4 : ℝ) * t ^ 2)) := by
            rw [pow_one]; ring
  have hnn_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioi β)),
      0 ≤ t * Real.exp (-(t ^ 2 + α ^ 2) / 2) * I₀ (α * t) := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun t ht =>
      mul_nonneg (mul_nonneg (le_trans hβ (le_of_lt ht)) (le_of_lt (Real.exp_pos _))) (hI₀_nonneg _)
  rw [ofReal_integral_eq_lintegral_ofReal hint_Q1 hnn_ae]
  have hrew : ∀ t ∈ Set.Ioi β,
      ENNReal.ofReal (t * Real.exp (-(t ^ 2 + α ^ 2) / 2) * I₀ (α * t)) =
      ∑' n : ℕ, ENNReal.ofReal
        (Real.exp (-α ^ 2 / 2) * (α ^ 2 / 2) ^ n / (n.factorial : ℝ) ^ 2 *
          (t * (t ^ 2 / 2) ^ n * Real.exp (-t ^ 2 / 2))) := by
    intro t ht
    have ht0 : 0 ≤ t := le_trans hβ (le_of_lt ht)
    have hmul : t * Real.exp (-(t ^ 2 + α ^ 2) / 2) * I₀ (α * t) =
        ∑' n : ℕ, Real.exp (-α ^ 2 / 2) * (α ^ 2 / 2) ^ n / (n.factorial : ℝ) ^ 2 *
          (t * (t ^ 2 / 2) ^ n * Real.exp (-t ^ 2 / 2)) := by
      dsimp [I₀]
      rw [← tsum_mul_left]
      refine tsum_congr fun n => ?_
      have hexp : Real.exp (-(t ^ 2 + α ^ 2) / 2) = Real.exp (-α ^ 2 / 2) * Real.exp (-t ^ 2 / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have hpow : (α * t / 2) ^ (2 * n) = (α ^ 2 / 2) ^ n * (t ^ 2 / 2) ^ n := by
        rw [← mul_pow, pow_mul]
        congr 1; ring
      rw [hexp, hpow]
      ring
    rw [hmul, ENNReal.ofReal_tsum_of_nonneg]
    · intro n
      exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg ht0 (by positivity)) (by positivity))
    · have h1 := (i0_summable (α * t)).mul_left (t * Real.exp (-(t ^ 2 + α ^ 2) / 2))
      refine h1.congr fun n => ?_
      have hexp : Real.exp (-(t ^ 2 + α ^ 2) / 2) = Real.exp (-α ^ 2 / 2) * Real.exp (-t ^ 2 / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have hpow : (α * t / 2) ^ (2 * n) = (α ^ 2 / 2) ^ n * (t ^ 2 / 2) ^ n := by
        rw [← mul_pow, pow_mul]; congr 1; ring
      rw [hexp, hpow]; ring
  have hae_rew : (fun t => ENNReal.ofReal (t * Real.exp (-(t ^ 2 + α ^ 2) / 2) * I₀ (α * t))) =ᵐ[
      volume.restrict (Set.Ioi β)]
      (fun t => ∑' n : ℕ, ENNReal.ofReal
        (Real.exp (-α ^ 2 / 2) * (α ^ 2 / 2) ^ n / (n.factorial : ℝ) ^ 2 *
          (t * (t ^ 2 / 2) ^ n * Real.exp (-t ^ 2 / 2)))) := by
    change ∀ᵐ t ∂(volume.restrict (Set.Ioi β)), _
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact Eventually.of_forall hrew
  rw [lintegral_congr_ae hae_rew]
  rw [lintegral_tsum (f := fun (n : ℕ) (t : ℝ) => ENNReal.ofReal
    (Real.exp (-α ^ 2 / 2) * (α ^ 2 / 2) ^ n / (n.factorial : ℝ) ^ 2 *
      (t * (t ^ 2 / 2) ^ n * Real.exp (-t ^ 2 / 2))))
    (fun n => (ENNReal.measurable_ofReal.comp (by fun_prop)).aemeasurable)]
  refine tsum_congr fun n => ?_
  have hint_n : IntegrableOn
      (fun t : ℝ => Real.exp (-α ^ 2 / 2) * (α ^ 2 / 2) ^ n / (n.factorial : ℝ) ^ 2 *
        (t * (t ^ 2 / 2) ^ n * Real.exp (-t ^ 2 / 2)))
      (Set.Ioi β) volume := by
    have h1 := (exp_neg_mul_pow_integrableOn (A := 1 / 2) (by norm_num) (2 * n + 1) β).const_mul
      (Real.exp (-α ^ 2 / 2) * (α ^ 2 / 2) ^ n / (n.factorial : ℝ) ^ 2 * (2 : ℝ)⁻¹ ^ n)
    refine h1.congr (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [div_pow (t ^ 2), ← pow_mul, pow_succ, one_div, inv_pow]
    have hexp : -(2 : ℝ)⁻¹ * t ^ 2 = -t ^ 2 / 2 := by ring
    rw [hexp]; ring
  have hnn_n : ∀ᵐ t ∂(volume.restrict (Set.Ioi β)),
      0 ≤ Real.exp (-α ^ 2 / 2) * (α ^ 2 / 2) ^ n / (n.factorial : ℝ) ^ 2 *
        (t * (t ^ 2 / 2) ^ n * Real.exp (-t ^ 2 / 2)) := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun t ht =>
      mul_nonneg (by positivity)
        (mul_nonneg (mul_nonneg (le_trans hβ (le_of_lt ht)) (by positivity)) (by positivity))
  rw [← ofReal_integral_eq_lintegral_ofReal hint_n hnn_n]
  congr 1
  rw [integral_const_mul, integral_Ioi_t_pow_exp n β]
  have hexp : Real.exp (-α ^ 2 / 2) * Real.exp (-β ^ 2 / 2) = Real.exp (-(α ^ 2 + β ^ 2) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hfne : (n.factorial : ℝ) ≠ 0 := by positivity
  rw [← hexp]
  field_simp [hfne]

private lemma Q1_nonneg_and_le_one (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    let I₀ : ℝ → ℝ := fun z => ∑' n : ℕ, (z / 2) ^ (2 * n) / (n.factorial : ℝ) ^ 2
    let Q₁ : ℝ → ℝ → ℝ := fun u v =>
      ∫ t in Set.Ioi v, t * Real.exp (-(t ^ 2 + u ^ 2) / 2) * I₀ (u * t)
    0 ≤ Q₁ α β ∧ Q₁ α β ≤ 1 := by
  intro I₀ Q₁
  have hnn : 0 ≤ Q₁ α β := by
    refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 ≤ t := le_trans hβ (le_of_lt ht)
    exact mul_nonneg (mul_nonneg ht0 (le_of_lt (Real.exp_pos _)))
      (tsum_nonneg fun n => by positivity)
  refine ⟨hnn, ?_⟩
  have hle_enn : ENNReal.ofReal (Q₁ α β) ≤ ENNReal.ofReal 1 := by
    rw [lintegral_Q1_eq α β hα hβ]
    calc ∑' n : ℕ, ENNReal.ofReal
            (Real.exp (-(α ^ 2 + β ^ 2) / 2) * (α ^ 2 / 2) ^ n / (n.factorial : ℝ) *
              ∑ j ∈ Finset.range (n + 1), (β ^ 2 / 2) ^ j / (j.factorial : ℝ))
        ≤ ∑' n : ℕ, ENNReal.ofReal (Real.exp (-α ^ 2 / 2) * ((α ^ 2 / 2) ^ n / (n.factorial : ℝ))) := by
          refine ENNReal.tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal ?_
          have hsum_le : ∑ j ∈ Finset.range (n + 1), (β ^ 2 / 2) ^ j / (j.factorial : ℝ) ≤
              Real.exp (β ^ 2 / 2) :=
            Real.sum_le_exp_of_nonneg (by positivity) (n + 1)
          have hmul := mul_le_mul_of_nonneg_left hsum_le
            (show 0 ≤ Real.exp (-(α ^ 2 + β ^ 2) / 2) * (α ^ 2 / 2) ^ n / (n.factorial : ℝ) by positivity)
          have heq : Real.exp (-(α ^ 2 + β ^ 2) / 2) * (α ^ 2 / 2) ^ n / (n.factorial : ℝ) *
              Real.exp (β ^ 2 / 2) =
              Real.exp (-α ^ 2 / 2) * ((α ^ 2 / 2) ^ n / (n.factorial : ℝ)) := by
            have hexp : Real.exp (-(α ^ 2 + β ^ 2) / 2) * Real.exp (β ^ 2 / 2) = Real.exp (-α ^ 2 / 2) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [← hexp]; ring
          linarith
      _ = ENNReal.ofReal (∑' n : ℕ, Real.exp (-α ^ 2 / 2) * ((α ^ 2 / 2) ^ n / (n.factorial : ℝ))) := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
            ((Real.summable_pow_div_factorial (α ^ 2 / 2)).mul_left _)]
      _ = ENNReal.ofReal 1 := by
          congr 1
          have hexp_sum : ∑' n : ℕ, (α ^ 2 / 2) ^ n / (n.factorial : ℝ) = Real.exp (α ^ 2 / 2) := by
            rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
          rw [tsum_mul_left, hexp_sum, ← Real.exp_add]
          ring_nf
          exact Real.exp_zero
  exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hle_enn

private def pairToSigma : ℕ × ℕ ≃ Σ n : ℕ, Fin (n + 1) where
  toFun p := ⟨p.1 + p.2, ⟨p.2, by omega⟩⟩
  invFun s := (s.1 - s.2.val, s.2.val)
  left_inv p := by simp
  right_inv s := by
    rcases s with ⟨n, ⟨j, hj⟩⟩
    refine Sigma.ext (by dsimp; omega) ?_
    exact (Fin.heq_ext_iff (by dsimp; omega)).mpr rfl

end P_mo_181698

theorem OMA.solution : type_of% @OMA.S_mo_181698.main := by
  intro a b c ha hb hc
  dsimp only
  let I₀ : ℝ → ℝ := fun z => ∑' n : ℕ, (z / 2) ^ (2 * n) / (n.factorial : ℝ) ^ 2
  let Q₁ : ℝ → ℝ → ℝ := fun α β =>
    ∫ t in Set.Ioi β, t * Real.exp (-(t ^ 2 + α ^ 2) / 2) * I₀ (α * t)
  let A : ℝ := a + (b ^ 2 + c ^ 2) / 2
  have hA : 0 < A := by dsimp [A]; positivity
  let term : ℕ × ℕ → ℝ := fun p =>
    let k := p.1
    let l := p.2
    b ^ (2 * k + 2 * l) * c ^ (2 * l) * Real.Gamma (1 / 2 + (k : ℝ) + 2 * (l : ℝ)) /
      ((2 : ℝ) ^ (k + 2 * l + 1) * (l.factorial : ℝ) * Real.Gamma ((l : ℝ) + (k : ℝ) + 1) *
        A ^ ((1 : ℝ) / 2 + (k : ℝ) + 2 * (l : ℝ)))
  have hterm_nn : ∀ p : ℕ × ℕ, 0 ≤ term p := by
    intro p
    dsimp [term]
    have hG1 : 0 ≤ Real.Gamma (1 / 2 + (p.1 : ℝ) + 2 * (p.2 : ℝ)) :=
      le_of_lt (Real.Gamma_pos_of_pos (by positivity))
    have hG2 : 0 ≤ Real.Gamma ((p.2 : ℝ) + (p.1 : ℝ) + 1) :=
      le_of_lt (Real.Gamma_pos_of_pos (by positivity))
    positivity
  -- Show the outer integrand is integrable on (0, ∞) and nonnegative
  have hQ1_meas : AEMeasurable (fun x : ℝ => Q₁ (b * x) (c * x))
      (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := by
    let g : ℝ → ℝ := fun x =>
      (∑' n : ℕ, ENNReal.ofReal
        (Real.exp (-((b * x) ^ 2 + (c * x) ^ 2) / 2) * ((b * x) ^ 2 / 2) ^ n / (n.factorial : ℝ) *
          ∑ j ∈ Finset.range (n + 1), ((c * x) ^ 2 / 2) ^ j / (j.factorial : ℝ))).toReal
    have hg_meas : Measurable g := by
      refine Measurable.ennreal_toReal (Measurable.ennreal_tsum fun n => ?_)
      exact ENNReal.measurable_ofReal.comp (by fun_prop)
    refine hg_meas.aemeasurable.congr ?_
    change ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))), g x = Q₁ (b * x) (c * x)
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall fun x hx => ?_
    have hbx : 0 ≤ b * x := mul_nonneg (le_of_lt hb) (le_of_lt hx)
    have hcx : 0 ≤ c * x := mul_nonneg (le_of_lt hc) (le_of_lt hx)
    dsimp [g]
    rw [← P_mo_181698.lintegral_Q1_eq (b * x) (c * x) hbx hcx,
      ENNReal.toReal_ofReal (P_mo_181698.Q1_nonneg_and_le_one (b * x) (c * x) hbx hcx).1]
  have hint_outer : MeasureTheory.IntegrableOn
      (fun x : ℝ => Real.exp (-a * x ^ 2) * Q₁ (b * x) (c * x)) (Set.Ioi (0 : ℝ)) MeasureTheory.volume := by
    have hdom := P_mo_181698.exp_neg_mul_pow_integrableOn ha 0 0
    refine hdom.mono' ?_ ?_
    · exact ((by fun_prop : Measurable fun x : ℝ => Real.exp (-a * x ^ 2)).aemeasurable.mul hQ1_meas).aestronglyMeasurable
    · rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioi]
      refine Filter.Eventually.of_forall fun x hx => ?_
      have hbx : 0 ≤ b * x := mul_nonneg (le_of_lt hb) (le_of_lt hx)
      have hcx : 0 ≤ c * x := mul_nonneg (le_of_lt hc) (le_of_lt hx)
      have hQ := P_mo_181698.Q1_nonneg_and_le_one (b * x) (c * x) hbx hcx
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) hQ.1), pow_zero, one_mul]
      exact mul_le_of_le_one_right (le_of_lt (Real.exp_pos _)) hQ.2
  have hnn_outer : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))),
      0 ≤ Real.exp (-a * x ^ 2) * Q₁ (b * x) (c * x) := by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall fun x hx =>
      mul_nonneg (le_of_lt (Real.exp_pos _))
        (P_mo_181698.Q1_nonneg_and_le_one (b * x) (c * x)
          (mul_nonneg (le_of_lt hb) (le_of_lt hx)) (mul_nonneg (le_of_lt hc) (le_of_lt hx))).1
  have h_enn_eq : ENNReal.ofReal (∫ x in Set.Ioi (0 : ℝ), Real.exp (-a * x ^ 2) * Q₁ (b * x) (c * x)) =
      ∑' p : ℕ × ℕ, ENNReal.ofReal (term p) := by
    rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_outer hnn_outer]
    have hae_outer :
        (fun x : ℝ => ENNReal.ofReal (Real.exp (-a * x ^ 2) * Q₁ (b * x) (c * x))) =ᵐ[
          MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))]
        (fun x : ℝ => ∑' p : ℕ × ℕ, ENNReal.ofReal
          ((b ^ 2 / 2) ^ (p.1 + p.2) * (c ^ 2 / 2) ^ p.2 /
            (((p.1 + p.2).factorial : ℝ) * (p.2.factorial : ℝ)) *
            (x ^ (2 * (p.1 + 2 * p.2)) * Real.exp (-A * x ^ 2)))) := by
      change ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))), _
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioi]
      refine Filter.Eventually.of_forall fun x hx => ?_
      dsimp only
      have hbx : 0 ≤ b * x := mul_nonneg (le_of_lt hb) (le_of_lt hx)
      have hcx : 0 ≤ c * x := mul_nonneg (le_of_lt hc) (le_of_lt hx)
      rw [ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _)),
        P_mo_181698.lintegral_Q1_eq (b * x) (c * x) hbx hcx, ← ENNReal.tsum_mul_left]
      -- Expand finite sum over j ≤ n into a tsum over Σ n, Fin (n + 1), then reindex via pairToSigma
      have hstep :
          (∑' n : ℕ, ENNReal.ofReal (Real.exp (-a * x ^ 2)) *
            ENNReal.ofReal (Real.exp (-((b * x) ^ 2 + (c * x) ^ 2) / 2) *
              ((b * x) ^ 2 / 2) ^ n / (n.factorial : ℝ) *
              ∑ j ∈ Finset.range (n + 1), ((c * x) ^ 2 / 2) ^ j / (j.factorial : ℝ))) =
          ∑' s : Σ n : ℕ, Fin (n + 1), ENNReal.ofReal
            ((b ^ 2 / 2) ^ s.1 * (c ^ 2 / 2) ^ s.2.val /
              ((s.1.factorial : ℝ) * (s.2.val.factorial : ℝ)) *
              (x ^ (2 * (s.1 + s.2.val)) * Real.exp (-A * x ^ 2))) := by
        rw [ENNReal.tsum_sigma']
        refine tsum_congr fun n => ?_
        have hx0 : 0 ≤ x := le_of_lt hx
        rw [← ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _)), tsum_fintype,
          ← ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity), Finset.mul_sum,
          ← Fin.sum_univ_eq_sum_range]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hexp : Real.exp (-a * x ^ 2) * Real.exp (-((b * x) ^ 2 + (c * x) ^ 2) / 2) =
            Real.exp (-A * x ^ 2) := by
          rw [← Real.exp_add]; congr 1; dsimp [A]; ring
        have hpow1 : ((b * x) ^ 2 / 2) ^ n = (b ^ 2 / 2) ^ n * x ^ (2 * n) := by
          rw [mul_pow, mul_div_right_comm, mul_pow, ← pow_mul]
        have hpow2 : ((c * x) ^ 2 / 2) ^ j.val = (c ^ 2 / 2) ^ j.val * x ^ (2 * j.val) := by
          rw [mul_pow, mul_div_right_comm, mul_pow, ← pow_mul]
        have hpowx : x ^ (2 * n) * x ^ (2 * j.val) = x ^ (2 * (n + j.val)) := by
          rw [← pow_add]; congr 1; ring
        rw [hpow1, hpow2]
        calc Real.exp (-a * x ^ 2) *
              (Real.exp (-((b * x) ^ 2 + (c * x) ^ 2) / 2) *
                ((b ^ 2 / 2) ^ n * x ^ (2 * n)) / (n.factorial : ℝ) *
                ((c ^ 2 / 2) ^ j.val * x ^ (2 * j.val) / (j.val.factorial : ℝ)))
            = (Real.exp (-a * x ^ 2) * Real.exp (-((b * x) ^ 2 + (c * x) ^ 2) / 2)) *
              ((b ^ 2 / 2) ^ n * (c ^ 2 / 2) ^ j.val / ((n.factorial : ℝ) * (j.val.factorial : ℝ))) *
              (x ^ (2 * n) * x ^ (2 * j.val)) := by ring
          _ = (b ^ 2 / 2) ^ n * (c ^ 2 / 2) ^ j.val / ((n.factorial : ℝ) * (j.val.factorial : ℝ)) *
              (x ^ (2 * (n + j.val)) * Real.exp (-A * x ^ 2)) := by
              rw [hexp, hpowx]; ring
      rw [hstep, ← P_mo_181698.pairToSigma.tsum_eq]
      refine tsum_congr fun p => ?_
      dsimp [P_mo_181698.pairToSigma]
      have hidx : p.1 + p.2 + p.2 = p.1 + 2 * p.2 := by omega
      rw [hidx]
    rw [MeasureTheory.lintegral_congr_ae hae_outer]
    rw [MeasureTheory.lintegral_tsum (f := fun (p : ℕ × ℕ) (x : ℝ) => ENNReal.ofReal
      ((b ^ 2 / 2) ^ (p.1 + p.2) * (c ^ 2 / 2) ^ p.2 /
        (((p.1 + p.2).factorial : ℝ) * (p.2.factorial : ℝ)) *
        (x ^ (2 * (p.1 + 2 * p.2)) * Real.exp (-A * x ^ 2))))
      (fun p => (ENNReal.measurable_ofReal.comp (by fun_prop)).aemeasurable)]
    refine tsum_congr fun p => ?_
    have hint_p := (P_mo_181698.exp_neg_mul_pow_integrableOn hA (2 * (p.1 + 2 * p.2)) 0).const_mul
      ((b ^ 2 / 2) ^ (p.1 + p.2) * (c ^ 2 / 2) ^ p.2 /
        (((p.1 + p.2).factorial : ℝ) * (p.2.factorial : ℝ)))
    have hnn_p : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))),
        0 ≤ (b ^ 2 / 2) ^ (p.1 + p.2) * (c ^ 2 / 2) ^ p.2 /
          (((p.1 + p.2).factorial : ℝ) * (p.2.factorial : ℝ)) *
          (x ^ (2 * (p.1 + 2 * p.2)) * Real.exp (-A * x ^ 2)) := by
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioi]
      refine Filter.Eventually.of_forall fun x hx => by
        have hx0 : 0 ≤ x := le_of_lt hx
        positivity
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_p hnn_p]
    congr 1
    rw [MeasureTheory.integral_const_mul, P_mo_181698.integral_Ioi_even_pow_exp hA (p.1 + 2 * p.2)]
    dsimp [term]
    have hGfac : Real.Gamma ((p.2 : ℝ) + (p.1 : ℝ) + 1) = ((p.1 + p.2).factorial : ℝ) := by
      have : (p.2 : ℝ) + (p.1 : ℝ) + 1 = ((p.1 + p.2 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [this, Real.Gamma_nat_eq_factorial]
    have hcast : (1 : ℝ) / 2 + ((p.1 + 2 * p.2 : ℕ) : ℝ) =
        1 / 2 + (p.1 : ℝ) + 2 * (p.2 : ℝ) := by push_cast; ring
    rw [hGfac, hcast]
    have hbpow : (b ^ 2 / 2) ^ (p.1 + p.2) = b ^ (2 * p.1 + 2 * p.2) / (2 : ℝ) ^ (p.1 + p.2) := by
      rw [div_pow, ← pow_mul]; congr 2; omega
    have hcpow : (c ^ 2 / 2) ^ p.2 = c ^ (2 * p.2) / (2 : ℝ) ^ p.2 := by
      rw [div_pow, ← pow_mul]
    have h2pow : (2 : ℝ) ^ (p.1 + 2 * p.2 + 1) = (2 : ℝ) ^ (p.1 + p.2) * (2 : ℝ) ^ p.2 * 2 := by
      rw [← pow_add, ← pow_succ]; congr 1; omega
    rw [hbpow, hcpow, h2pow]
    have h2ne1 : (2 : ℝ) ^ (p.1 + p.2) ≠ 0 := by positivity
    have h2ne2 : (2 : ℝ) ^ p.2 ≠ 0 := by positivity
    have hf1 : ((p.1 + p.2).factorial : ℝ) ≠ 0 := by positivity
    have hf2 : (p.2.factorial : ℝ) ≠ 0 := by positivity
    have hApow : A ^ ((1 : ℝ) / 2 + (p.1 : ℝ) + 2 * (p.2 : ℝ)) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hA _)
    field_simp [h2ne1, h2ne2, hf1, hf2, hApow]
  have hsummable : Summable term := by
    refine summable_of_sum_le
      (c := ∫ x in Set.Ioi (0 : ℝ), Real.exp (-a * x ^ 2) * Q₁ (b * x) (c * x))
      hterm_nn fun s => ?_
    have h1 : ENNReal.ofReal (∑ p ∈ s, term p) ≤
        ENNReal.ofReal (∫ x in Set.Ioi (0 : ℝ), Real.exp (-a * x ^ 2) * Q₁ (b * x) (c * x)) := by
      rw [h_enn_eq, ENNReal.ofReal_sum_of_nonneg (fun p _ => hterm_nn p)]
      exact ENNReal.sum_le_tsum s
    have hint_nn : 0 ≤ ∫ x in Set.Ioi (0 : ℝ), Real.exp (-a * x ^ 2) * Q₁ (b * x) (c * x) :=
      MeasureTheory.integral_nonneg_of_ae hnn_outer
    exact (ENNReal.ofReal_le_ofReal_iff hint_nn).mp h1
  have htsum_eq : ∑' p : ℕ × ℕ, term p =
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-a * x ^ 2) * Q₁ (b * x) (c * x) := by
    have h1 : ENNReal.ofReal (∑' p : ℕ × ℕ, term p) =
        ENNReal.ofReal (∫ x in Set.Ioi (0 : ℝ), Real.exp (-a * x ^ 2) * Q₁ (b * x) (c * x)) := by
      rw [ENNReal.ofReal_tsum_of_nonneg hterm_nn hsummable, h_enn_eq]
    have hint_nn : 0 ≤ ∫ x in Set.Ioi (0 : ℝ), Real.exp (-a * x ^ 2) * Q₁ (b * x) (c * x) :=
      MeasureTheory.integral_nonneg_of_ae hnn_outer
    exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hterm_nn) hint_nn).mp h1
  rw [← htsum_eq]
  exact hsummable.hasSum
