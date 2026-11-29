import OMAStatements.S_oeis_a273991

namespace OMA.S_oeis_a273991

open MeasureTheory Filter Topology Real

/-! ## Step 1: Derivatives, ODE, and bounds for `I0` -/

private noncomputable def I1 (x : ℝ) : ℝ :=
  ∑' k : ℕ, (x / 2) ^ (2 * k + 1) / ((Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ))

private noncomputable def I2 (x : ℝ) : ℝ :=
  ∑' k : ℕ, (2 * k + 1 : ℝ) * (x / 2) ^ (2 * k) /
    (2 * (Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ))

private lemma factorial_two_mul_le (k : ℕ) : (2 * k).factorial ≤ 4 ^ k * k.factorial ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      ring
    have h2 : 4 ^ (k + 1) * (k + 1).factorial ^ 2 =
        4 * (k + 1) ^ 2 * (4 ^ k * k.factorial ^ 2) := by
      rw [pow_succ, Nat.factorial_succ]; ring
    rw [h1, h2]
    have h3 : (2 * k + 2) * (2 * k + 1) ≤ 4 * (k + 1) ^ 2 := by nlinarith
    exact Nat.mul_le_mul h3 ih

private lemma factorial_two_mul_add_one_le (k : ℕ) :
    (2 * k + 1).factorial ≤ 2 ^ (2 * k + 1) * (k.factorial * (k + 1).factorial) := by
  have h0 := factorial_two_mul_le k
  have h1 : (2 * k + 1).factorial = (2 * k + 1) * (2 * k).factorial := Nat.factorial_succ _
  have h2 : 2 ^ (2 * k + 1) * (k.factorial * (k + 1).factorial) =
      2 * (k + 1) * (4 ^ k * k.factorial ^ 2) := by
    rw [pow_succ, pow_mul, Nat.factorial_succ]; norm_num; ring
  rw [h1, h2]
  exact Nat.mul_le_mul (by omega) h0

private lemma summable_I0_terms (x : ℝ) :
    Summable fun k : ℕ => (x / 2) ^ (2 * k) / ((Nat.factorial k : ℝ) ^ 2) := by
  refine Summable.of_norm_bounded (g := fun k : ℕ => ((x / 2) ^ 2) ^ k / (Nat.factorial k : ℝ))
    (Real.summable_pow_div_factorial _) fun k => ?_
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_pow, sq_abs, pow_mul, sq_abs]
  have hpos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hge : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  rw [div_le_div_iff₀ (sq_pos_of_pos hpos) hpos]
  have hsq : (k.factorial : ℝ) ≤ (k.factorial : ℝ) ^ 2 := by nlinarith
  exact mul_le_mul_of_nonneg_left hsq (pow_nonneg (sq_nonneg (x / 2)) k)

private lemma summable_I1_terms (x : ℝ) :
    Summable fun k : ℕ =>
      (x / 2) ^ (2 * k + 1) / ((Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ)) := by
  refine Summable.of_norm_bounded
    (g := fun k : ℕ => |x / 2| * (((x / 2) ^ 2) ^ k / (Nat.factorial k : ℝ)))
    ((Real.summable_pow_div_factorial _).mul_left _) fun k => ?_
  have h1 : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have h2 : (1 : ℝ) ≤ ((k + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k + 1)
  have ha1 : |(k.factorial : ℝ)| = (k.factorial : ℝ) := abs_of_pos h1
  have ha2 : |((k + 1).factorial : ℝ)| = ((k + 1).factorial : ℝ) := abs_of_pos (by linarith)
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_mul, ha1, ha2,
      pow_succ, pow_mul, sq_abs, mul_comm _ |x / 2|, mul_div_assoc]
  have hle : ((x / 2) ^ 2) ^ k / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ)) ≤
      ((x / 2) ^ 2) ^ k / (k.factorial : ℝ) := by
    rw [div_le_div_iff₀ (mul_pos h1 (by linarith)) h1]
    have hmul : (k.factorial : ℝ) ≤ (k.factorial : ℝ) * ((k + 1).factorial : ℝ) := by nlinarith
    exact mul_le_mul_of_nonneg_left hmul (pow_nonneg (sq_nonneg (x / 2)) k)
  exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)

private lemma summable_I2_terms (x : ℝ) :
    Summable fun k : ℕ =>
      (2 * k + 1 : ℝ) * (x / 2) ^ (2 * k) /
        (2 * (Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ)) := by
  refine Summable.of_norm_bounded (g := fun k : ℕ => ((x / 2) ^ 2) ^ k / (Nat.factorial k : ℝ))
    (Real.summable_pow_div_factorial _) fun k => ?_
  have h1 : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have h2 : (0 : ℝ) < ((k + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (k + 1))
  have hfac : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ k
  have hpos_num : (0 : ℝ) ≤ (2 * (k : ℝ) + 1) := by positivity
  have haden : |2 * (k.factorial : ℝ) * ((k + 1).factorial : ℝ)| =
      2 * (k.factorial : ℝ) * ((k + 1).factorial : ℝ) := abs_of_pos (by positivity)
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hpos_num, abs_pow, pow_mul, sq_abs, haden]
  rw [div_le_div_iff₀ (by positivity) h1, hfac]
  have hk1 : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hbound : (2 * (k : ℝ) + 1) * (k.factorial : ℝ) ≤
      2 * (k.factorial : ℝ) * (((k : ℝ) + 1) * (k.factorial : ℝ)) := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hbound (pow_nonneg (sq_nonneg (x / 2)) k)
  linarith

private lemma hasDerivAt_I0 (x : ℝ) : HasDerivAt I0 (I1 x) x := by
  set R : ℝ := |x| + 1
  have hR : 0 < R := by positivity
  let g : ℕ → ℝ → ℝ := fun k y => (y / 2) ^ (2 * k) / ((k.factorial : ℝ) ^ 2)
  let g' : ℕ → ℝ → ℝ := fun k y =>
    if k = 0 then 0 else
      (y / 2) ^ (2 * (k - 1) + 1) / (((k - 1).factorial : ℝ) * (k.factorial : ℝ))
  let u : ℕ → ℝ := fun k =>
    if k = 0 then 0 else (R / 2) * ((R / 2) ^ 2) ^ (k - 1) / ((k - 1).factorial : ℝ)
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    have hEq : (fun k : ℕ => u (k + 1)) =
        fun k : ℕ => (R / 2) * (((R / 2) ^ 2) ^ k / (k.factorial : ℝ)) := by
      ext k; simp only [u, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; ring
    rw [hEq]
    exact (Real.summable_pow_div_factorial _).mul_left _
  have hderiv : ∀ k : ℕ, ∀ y ∈ Set.Ioo (-R) R, HasDerivAt (g k) (g' k y) y := by
    intro k y _
    cases k with
    | zero =>
      simp only [g, g', ↓reduceIte, mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, one_pow,
          div_one]
      exact hasDerivAt_const y (1 : ℝ)
    | succ m =>
      simp only [g, g', Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hsub : HasDerivAt (fun z : ℝ => z / 2) (1 / 2) y := by
        simpa using (hasDerivAt_id y).div_const (2 : ℝ)
      have hpow := hsub.pow (2 * (m + 1))
      have hdiv := hpow.div_const (((m + 1).factorial : ℝ) ^ 2)
      refine hdiv.congr_deriv ?_
      have hfac : ((m + 1).factorial : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ m
      have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
      have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
      push_cast
      rw [hfac]
      field_simp
  have hbd : ∀ k : ℕ, ∀ y ∈ Set.Ioo (-R) R, ‖g' k y‖ ≤ u k := by
    intro k y hy
    cases k with
    | zero => simp [g', u]
    | succ m =>
      simp only [g', u, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hyR : |y| ≤ R := by rw [abs_le]; exact ⟨le_of_lt hy.1, le_of_lt hy.2⟩
      have hy2 : |y / 2| ≤ R / 2 := by rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]; linarith
      have h1 : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
      have h2 : (1 : ℝ) ≤ ((m + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (m + 1)
      have ha1 : |(m.factorial : ℝ)| = (m.factorial : ℝ) := abs_of_pos h1
      have ha2 : |((m + 1).factorial : ℝ)| = ((m + 1).factorial : ℝ) := abs_of_pos (by linarith)
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_mul, ha1, ha2]
      have hpow_le : |y / 2| ^ (2 * m + 1) ≤ (R / 2) * ((R / 2) ^ 2) ^ m := by
        rw [pow_succ, pow_mul, mul_comm (R / 2) _]
        have h1' : |y / 2| ^ 2 ≤ (R / 2) ^ 2 := by nlinarith [abs_nonneg (y / 2)]
        exact mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) h1' m) hy2 (abs_nonneg _)
          (pow_nonneg (sq_nonneg _) m)
      calc |y / 2| ^ (2 * m + 1) / ((m.factorial : ℝ) * ((m + 1).factorial : ℝ))
          ≤ ((R / 2) * ((R / 2) ^ 2) ^ m) / ((m.factorial : ℝ) * ((m + 1).factorial : ℝ)) :=
            div_le_div_of_nonneg_right hpow_le (by positivity)
        _ ≤ ((R / 2) * ((R / 2) ^ 2) ^ m) / (m.factorial : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) h1]
            have hmul : (m.factorial : ℝ) ≤ (m.factorial : ℝ) * ((m + 1).factorial : ℝ) := by nlinarith
            exact mul_le_mul_of_nonneg_left hmul (by positivity)
  have hmain := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hderiv hbd
    (show (0 : ℝ) ∈ Set.Ioo (-R) R by constructor <;> linarith)
    (summable_I0_terms 0)
    (show x ∈ Set.Ioo (-R) R by constructor <;> linarith [neg_abs_le x, le_abs_self x])
  refine hmain.congr_deriv ?_
  have hsum_g' : Summable fun k : ℕ => g' k x := by
    rw [← summable_nat_add_iff 1]
    simpa only [g', Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] using summable_I1_terms x
  rw [hsum_g'.tsum_eq_zero_add]
  simp only [g', ↓reduceIte, zero_add, Nat.succ_ne_zero, Nat.add_sub_cancel, I1]

private lemma hasDerivAt_I1 (x : ℝ) : HasDerivAt I1 (I2 x) x := by
  set R : ℝ := |x| + 1
  have hR : 0 < R := by positivity
  let g : ℕ → ℝ → ℝ := fun k y =>
    (y / 2) ^ (2 * k + 1) / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ))
  let g' : ℕ → ℝ → ℝ := fun k y =>
    (2 * k + 1 : ℝ) * (y / 2) ^ (2 * k) / (2 * (k.factorial : ℝ) * ((k + 1).factorial : ℝ))
  let u : ℕ → ℝ := fun k => ((R / 2) ^ 2) ^ k / (k.factorial : ℝ)
  have hu : Summable u := Real.summable_pow_div_factorial _
  have hderiv : ∀ k : ℕ, ∀ y ∈ Set.Ioo (-R) R, HasDerivAt (g k) (g' k y) y := by
    intro k y _
    have hsub : HasDerivAt (fun z : ℝ => z / 2) (1 / 2) y := by
      simpa using (hasDerivAt_id y).div_const (2 : ℝ)
    have hdiv := (hsub.pow (2 * k + 1)).div_const ((k.factorial : ℝ) * ((k + 1).factorial : ℝ))
    refine hdiv.congr_deriv ?_
    simp only [g', Nat.add_sub_cancel]
    push_cast
    ring
  have hbd : ∀ k : ℕ, ∀ y ∈ Set.Ioo (-R) R, ‖g' k y‖ ≤ u k := by
    intro k y hy
    have hyR : |y| ≤ R := by rw [abs_le]; exact ⟨le_of_lt hy.1, le_of_lt hy.2⟩
    have hy2 : |y / 2| ≤ R / 2 := by rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]; linarith
    have h1 : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have h2 : (0 : ℝ) < ((k + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (k + 1))
    have hfac : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ k
    have hpos_num : (0 : ℝ) ≤ (2 * (k : ℝ) + 1) := by positivity
    have haden : |2 * (k.factorial : ℝ) * ((k + 1).factorial : ℝ)| =
        2 * (k.factorial : ℝ) * ((k + 1).factorial : ℝ) := abs_of_pos (by positivity)
    simp only [g', u]
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hpos_num, abs_pow, pow_mul, haden]
    have hsq : |y / 2| ^ 2 ≤ (R / 2) ^ 2 := by nlinarith [abs_nonneg (y / 2)]
    have hpow : (|y / 2| ^ 2) ^ k ≤ ((R / 2) ^ 2) ^ k := pow_le_pow_left₀ (sq_nonneg _) hsq k
    rw [div_le_div_iff₀ (by positivity) h1, hfac]
    have hk1 : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hcoef : (2 * (k : ℝ) + 1) ≤ 2 * ((k : ℝ) + 1) * (k.factorial : ℝ) := by nlinarith
    have hstep1 : (2 * (k : ℝ) + 1) * (|y / 2| ^ 2) ^ k ≤
        (2 * ((k : ℝ) + 1) * (k.factorial : ℝ)) * ((R / 2) ^ 2) ^ k :=
      mul_le_mul hcoef hpow (pow_nonneg (sq_nonneg _) k) (by positivity)
    nlinarith
  exact hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hderiv hbd
    (show (0 : ℝ) ∈ Set.Ioo (-R) R by constructor <;> linarith)
    (summable_I1_terms 0)
    (show x ∈ Set.Ioo (-R) R by constructor <;> linarith [neg_abs_le x, le_abs_self x])

private lemma I0_ode (x : ℝ) : x * I2 x + I1 x = x * I0 x := by
  have h1 : x * I2 x = ∑' k : ℕ,
      x * ((2 * k + 1 : ℝ) * (x / 2) ^ (2 * k) /
        (2 * (k.factorial : ℝ) * ((k + 1).factorial : ℝ))) :=
    (tsum_mul_left (a := x)).symm
  have h2 : x * I0 x = ∑' k : ℕ, x * ((x / 2) ^ (2 * k) / ((k.factorial : ℝ) ^ 2)) :=
    (tsum_mul_left (a := x)).symm
  rw [h1, h2, I1, ← ((summable_I2_terms x).mul_left x).tsum_add (summable_I1_terms x)]
  refine tsum_congr fun k => ?_
  have hfac : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ k
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [pow_succ, hfac]
  field_simp
  ring

private lemma I0_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ I0 x :=
  tsum_nonneg fun k => by positivity

private lemma I1_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ I1 x :=
  tsum_nonneg fun k => by positivity

private lemma I0_le_exp {x : ℝ} (hx : 0 ≤ x) : I0 x ≤ Real.exp x := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hle : ∀ k : ℕ, (x / 2) ^ (2 * k) / ((k.factorial : ℝ) ^ 2) ≤
      x ^ (2 * k) / ((2 * k).factorial : ℝ) := fun k => by
    have hfac : ((2 * k).factorial : ℝ) ≤ (4 : ℝ) ^ k * (k.factorial : ℝ) ^ 2 := by
      exact_mod_cast factorial_two_mul_le k
    have hpow : (x / 2) ^ (2 * k) = x ^ (2 * k) / (4 : ℝ) ^ k := by
      rw [div_pow, show (2 : ℝ) ^ (2 * k) = 4 ^ k by rw [pow_mul]; norm_num]
    rw [hpow, div_div]
    exact div_le_div_of_nonneg_left (pow_nonneg hx _) (Nat.cast_pos.mpr (Nat.factorial_pos _)) hfac
  have hinj : Function.Injective (fun k : ℕ => 2 * k) := fun a b h => by dsimp only at h; omega
  have hsum_even : Summable fun k : ℕ => x ^ (2 * k) / ((2 * k).factorial : ℝ) :=
    (Real.summable_pow_div_factorial x).comp_injective hinj
  calc I0 x
      ≤ ∑' k : ℕ, x ^ (2 * k) / ((2 * k).factorial : ℝ) :=
        (summable_I0_terms x).tsum_le_tsum hle hsum_even
    _ ≤ ∑' n : ℕ, x ^ n / (n.factorial : ℝ) := by
        refine le_of_tendsto hsum_even.hasSum (Eventually.of_forall fun s => ?_)
        rw [← Finset.sum_image (f := fun n => x ^ n / (n.factorial : ℝ)) (fun _ _ _ _ h => hinj h)]
        exact (Real.summable_pow_div_factorial x).sum_le_tsum _ (fun n _ => by positivity)

private lemma I1_le_exp {x : ℝ} (hx : 0 ≤ x) : I1 x ≤ Real.exp x := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hle : ∀ k : ℕ,
      (x / 2) ^ (2 * k + 1) / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ)) ≤
      x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) := fun k => by
    have hfac : ((2 * k + 1).factorial : ℝ) ≤
        (2 : ℝ) ^ (2 * k + 1) * ((k.factorial : ℝ) * ((k + 1).factorial : ℝ)) := by
      exact_mod_cast factorial_two_mul_add_one_le k
    rw [div_pow, div_div]
    exact div_le_div_of_nonneg_left (pow_nonneg hx _) (Nat.cast_pos.mpr (Nat.factorial_pos _)) hfac
  have hinj : Function.Injective (fun k : ℕ => 2 * k + 1) := fun a b h => by dsimp only at h; omega
  have hsum_odd : Summable fun k : ℕ => x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) :=
    (Real.summable_pow_div_factorial x).comp_injective hinj
  calc I1 x
      ≤ ∑' k : ℕ, x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) :=
        (summable_I1_terms x).tsum_le_tsum hle hsum_odd
    _ ≤ ∑' n : ℕ, x ^ n / (n.factorial : ℝ) := by
        refine le_of_tendsto hsum_odd.hasSum (Eventually.of_forall fun s => ?_)
        rw [← Finset.sum_image (f := fun n => x ^ n / (n.factorial : ℝ)) (fun _ _ _ _ h => hinj h)]
        exact (Real.summable_pow_div_factorial x).sum_le_tsum _ (fun n _ => by positivity)

/-! ## Step 2: Elementary `exp` / `cosh` integral helpers -/

private lemma cosh_ge_half_exp (t : ℝ) : Real.exp t / 2 ≤ Real.cosh t := by
  rw [Real.cosh_eq]
  linarith [Real.exp_pos (-t)]

private lemma cosh_le_exp {t : ℝ} (ht : 0 ≤ t) : Real.cosh t ≤ Real.exp t := by
  rw [Real.cosh_eq]
  have h : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
  linarith

private lemma tendsto_exp_mul_exp_neg_exp (c : ℝ) (hc : 0 < c) :
    Tendsto (fun t : ℝ => Real.exp (-c * Real.exp t)) atTop (nhds 0) := by
  have h1 : Tendsto (fun t : ℝ => -c * Real.exp t) atTop atBot :=
    (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) Real.tendsto_exp_atTop)
  exact Real.tendsto_exp_atBot.comp h1

private lemma integrableOn_exp_mul_exp_neg_exp {c : ℝ} (hc : 0 < c) (T : ℝ) :
    IntegrableOn (fun t : ℝ => Real.exp t * Real.exp (-c * Real.exp t)) (Set.Ioi T) volume := by
  let g : ℝ → ℝ := fun t => -(1 / c) * Real.exp (-c * Real.exp t)
  refine integrableOn_Ioi_deriv_of_nonneg (g := g) (l := 0) ?_ ?_ ?_ ?_
  · exact (Continuous.continuousWithinAt (by fun_prop))
  · intro t _
    have hd : HasDerivAt (fun u : ℝ => -c * Real.exp u) (-c * Real.exp t) t :=
      (Real.hasDerivAt_exp t).const_mul (-c)
    have h2 : HasDerivAt g (-(1 / c) * (Real.exp (-c * Real.exp t) * (-c * Real.exp t))) t :=
      (hd.exp).const_mul (-(1 / c))
    refine h2.congr_deriv ?_
    field_simp
  · intro t _; positivity
  · simpa [g] using (tendsto_exp_mul_exp_neg_exp c hc).const_mul (-(1 / c))

private lemma integral_Ioi_exp_mul_exp_neg_exp {c : ℝ} (hc : 0 < c) (T : ℝ) :
    ∫ t in Set.Ioi T, Real.exp t * Real.exp (-c * Real.exp t) =
      (1 / c) * Real.exp (-c * Real.exp T) := by
  let g : ℝ → ℝ := fun t => -(1 / c) * Real.exp (-c * Real.exp t)
  have h := integral_Ioi_of_hasDerivAt_of_nonneg (g := g)
    (g' := fun t : ℝ => Real.exp t * Real.exp (-c * Real.exp t)) (a := T) (l := 0)
    (Continuous.continuousWithinAt (by fun_prop))
    (fun t _ => by
      have hd : HasDerivAt (fun u : ℝ => -c * Real.exp u) (-c * Real.exp t) t :=
        (Real.hasDerivAt_exp t).const_mul (-c)
      refine ((hd.exp).const_mul (-(1 / c))).congr_deriv ?_
      field_simp)
    (fun t _ => by positivity)
    (by simpa [g] using (tendsto_exp_mul_exp_neg_exp c hc).const_mul (-(1 / c)))
  simp only [g, zero_sub, neg_mul, neg_neg] at h
  simpa only [neg_mul] using h

private lemma integrableOn_cosh_pow_mul_exp {m : ℕ} {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => Real.cosh t ^ m * Real.exp (-x * Real.cosh t))
      (Set.Ioi (0 : ℝ)) volume := by
  set c : ℝ := x / 4
  have hc : 0 < c := by positivity
  let C : ℝ := (m.factorial : ℝ) / c ^ m
  have hdom : IntegrableOn (fun t : ℝ => C * (Real.exp t * Real.exp (-c * Real.exp t)))
      (Set.Ioi (0 : ℝ)) volume :=
    (integrableOn_exp_mul_exp_neg_exp hc 0).const_mul C
  refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 ≤ t := le_of_lt ht
  have h1 : 0 ≤ Real.cosh t := le_of_lt (Real.cosh_pos t)
  have hexp_ge : 1 ≤ Real.exp t := Real.one_le_exp ht0
  have hpow : Real.cosh t ^ m ≤ Real.exp t ^ m := pow_le_pow_left₀ h1 (cosh_le_exp ht0) m
  have hfac : (c * Real.exp t) ^ m / (m.factorial : ℝ) ≤ Real.exp (c * Real.exp t) :=
    Real.pow_div_factorial_le_exp (c * Real.exp t) (by positivity) m
  have hpow_exp : Real.exp t ^ m ≤ C * Real.exp (c * Real.exp t) := by
    have hcm : 0 < c ^ m := pow_pos hc m
    have hmf : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    rw [mul_pow, div_le_iff₀ hmf] at hfac
    rw [div_mul_eq_mul_div, le_div_iff₀ hcm]
    linarith
  have hneg : Real.exp (-x * Real.cosh t) ≤ Real.exp (-(2 * c) * Real.exp t) := by
    apply Real.exp_le_exp.mpr
    have hcosh := cosh_ge_half_exp t
    have : 2 * c = x / 2 := by ring
    nlinarith
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc Real.cosh t ^ m * Real.exp (-x * Real.cosh t)
      ≤ Real.exp t ^ m * Real.exp (-(2 * c) * Real.exp t) :=
        mul_le_mul hpow hneg (le_of_lt (Real.exp_pos _)) (by positivity)
    _ ≤ (C * Real.exp (c * Real.exp t)) * Real.exp (-(2 * c) * Real.exp t) :=
        mul_le_mul_of_nonneg_right hpow_exp (le_of_lt (Real.exp_pos _))
    _ = C * Real.exp (-c * Real.exp t) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ C * (Real.exp t * Real.exp (-c * Real.exp t)) := by
        have hC : 0 ≤ C := by positivity
        have hstep : Real.exp (-c * Real.exp t) ≤ Real.exp t * Real.exp (-c * Real.exp t) :=
          le_mul_of_one_le_left (le_of_lt (Real.exp_pos _)) hexp_ge
        exact mul_le_mul_of_nonneg_left hstep hC

/-! ## Step 3: Derivatives, ODE, and bounds for `K0` -/

private noncomputable def K1 (x : ℝ) : ℝ :=
  - ∫ t in Set.Ioi (0 : ℝ), Real.cosh t * Real.exp (-x * Real.cosh t)

private noncomputable def K2 (x : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.cosh t ^ 2 * Real.exp (-x * Real.cosh t)

private lemma hasDerivAt_K0 {x : ℝ} (hx : 0 < x) : HasDerivAt K0 (K1 x) x := by
  set a : ℝ := x / 2 with ha_def
  have ha : 0 < a := by positivity
  let μ := volume.restrict (Set.Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℝ := fun y t => Real.exp (-y * Real.cosh t)
  let F' : ℝ → ℝ → ℝ := fun y t => -(Real.cosh t * Real.exp (-y * Real.cosh t))
  let bound : ℝ → ℝ := fun t => Real.cosh t * Real.exp (-a * Real.cosh t)
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := x)
    (s := Set.Ioi a) (F := F) (F' := F') (bound := bound)
    (Ioi_mem_nhds (by linarith))
    (Eventually.of_forall fun y => Continuous.aestronglyMeasurable (by fun_prop))
    (show Integrable (F x) μ by
      simpa only [IntegrableOn, F, μ, pow_zero, one_mul] using integrableOn_cosh_pow_mul_exp (m := 0) hx)
    (Continuous.aestronglyMeasurable (by fun_prop))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ y hy
      simp only [F', bound, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg (by positivity : 0 ≤ Real.cosh t * Real.exp (-y * Real.cosh t))]
      have h1 : Real.exp (-y * Real.cosh t) ≤ Real.exp (-a * Real.cosh t) := by
        apply Real.exp_le_exp.mpr
        have hmem : a < y := hy
        nlinarith [Real.cosh_pos t]
      exact mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.cosh_pos t)))
    (show Integrable bound μ by
      simpa only [IntegrableOn, bound, μ, pow_one] using integrableOn_cosh_pow_mul_exp (m := 1) ha)
    (Eventually.of_forall fun t y _ => by
      have hd : HasDerivAt (fun z : ℝ => -z * Real.cosh t) (-Real.cosh t) y := by
        simpa using ((hasDerivAt_id y).neg).mul_const (Real.cosh t)
      refine hd.exp.congr_deriv ?_
      simp only [F']; ring)
  have hderiv := hres.2
  refine hderiv.congr_deriv ?_
  simp only [K1, F', μ, integral_neg]

private lemma hasDerivAt_K1 {x : ℝ} (hx : 0 < x) : HasDerivAt K1 (K2 x) x := by
  set a : ℝ := x / 2 with ha_def
  have ha : 0 < a := by positivity
  let μ := volume.restrict (Set.Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℝ := fun y t => Real.cosh t * Real.exp (-y * Real.cosh t)
  let F' : ℝ → ℝ → ℝ := fun y t => -(Real.cosh t ^ 2 * Real.exp (-y * Real.cosh t))
  let bound : ℝ → ℝ := fun t => Real.cosh t ^ 2 * Real.exp (-a * Real.cosh t)
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := x)
    (s := Set.Ioi a) (F := F) (F' := F') (bound := bound)
    (Ioi_mem_nhds (by linarith))
    (Eventually.of_forall fun y => Continuous.aestronglyMeasurable (by fun_prop))
    (show Integrable (F x) μ by
      simpa only [IntegrableOn, F, μ, pow_one] using integrableOn_cosh_pow_mul_exp (m := 1) hx)
    (Continuous.aestronglyMeasurable (by fun_prop))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ y hy
      simp only [F', bound, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg (by positivity : 0 ≤ Real.cosh t ^ 2 * Real.exp (-y * Real.cosh t))]
      have h1 : Real.exp (-y * Real.cosh t) ≤ Real.exp (-a * Real.cosh t) := by
        apply Real.exp_le_exp.mpr
        have hmem : a < y := hy
        nlinarith [Real.cosh_pos t]
      exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _))
    (show Integrable bound μ from integrableOn_cosh_pow_mul_exp (m := 2) ha)
    (Eventually.of_forall fun t y _ => by
      have hd : HasDerivAt (fun z : ℝ => -z * Real.cosh t) (-Real.cosh t) y := by
        simpa using ((hasDerivAt_id y).neg).mul_const (Real.cosh t)
      refine ((hd.exp).const_mul (Real.cosh t)).congr_deriv ?_
      simp only [F']; ring)
  have hneg := hres.2.neg
  refine hneg.congr_deriv ?_
  simp only [K2, F', μ, integral_neg, neg_neg]

private lemma K0_ode {x : ℝ} (hx : 0 < x) : x * K2 x + K1 x = x * K0 x := by
  have hint0 : IntegrableOn (fun t : ℝ => Real.exp (-x * Real.cosh t)) (Set.Ioi 0) volume := by
    simpa using integrableOn_cosh_pow_mul_exp (m := 0) hx
  have hint1 : IntegrableOn (fun t : ℝ => Real.cosh t * Real.exp (-x * Real.cosh t)) (Set.Ioi 0) volume := by
    simpa using integrableOn_cosh_pow_mul_exp (m := 1) hx
  have hint2 : IntegrableOn (fun t : ℝ => Real.cosh t ^ 2 * Real.exp (-x * Real.cosh t)) (Set.Ioi 0) volume :=
    integrableOn_cosh_pow_mul_exp (m := 2) hx
  let f : ℝ → ℝ := fun t => -Real.sinh t * Real.exp (-x * Real.cosh t)
  let f' : ℝ → ℝ := fun t =>
    x * (Real.cosh t ^ 2 * Real.exp (-x * Real.cosh t)) -
      Real.cosh t * Real.exp (-x * Real.cosh t) -
      x * Real.exp (-x * Real.cosh t)
  have hf_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt f (f' t) t := by
    intro t _
    have h1 : HasDerivAt (fun u : ℝ => -Real.sinh u) (-Real.cosh t) t := (Real.hasDerivAt_sinh t).neg
    have h2 : HasDerivAt (fun u : ℝ => Real.exp (-x * Real.cosh u))
        (Real.exp (-x * Real.cosh t) * (-x * Real.sinh t)) t :=
      ((Real.hasDerivAt_cosh t).const_mul (-x)).exp
    refine (h1.mul h2).congr_deriv ?_
    have hcs : Real.sinh t ^ 2 = Real.cosh t ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq t]
    simp only [f']
    calc -Real.cosh t * Real.exp (-x * Real.cosh t) +
            -Real.sinh t * (Real.exp (-x * Real.cosh t) * (-x * Real.sinh t))
        = Real.exp (-x * Real.cosh t) * (x * Real.sinh t ^ 2 - Real.cosh t) := by ring
      _ = Real.exp (-x * Real.cosh t) * (x * (Real.cosh t ^ 2 - 1) - Real.cosh t) := by rw [hcs]
      _ = x * (Real.cosh t ^ 2 * Real.exp (-x * Real.cosh t)) -
            Real.cosh t * Real.exp (-x * Real.cosh t) - x * Real.exp (-x * Real.cosh t) := by ring
  have hf_int : IntegrableOn f' (Set.Ioi 0) volume :=
    ((hint2.const_mul x).sub hint1).sub (hint0.const_mul x)
  have hf_tend : Tendsto f atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ (by
      simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (Filter.Tendsto.const_mul_atTop (by positivity : (0 : ℝ) < x / 2) Real.tendsto_exp_atTop)
        |>.const_mul (2 / x)))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simp only [f, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
    have hsinh : |Real.sinh t| ≤ Real.exp t := by
      rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr ht), Real.sinh_eq]
      linarith [Real.exp_pos (-t), Real.exp_pos t]
    have hexp : Real.exp (-x * Real.cosh t) ≤ Real.exp (-(x / 2 * Real.exp t)) := by
      apply Real.exp_le_exp.mpr
      have := cosh_ge_half_exp t
      nlinarith
    have hstep : |Real.sinh t| * Real.exp (-x * Real.cosh t) ≤
        Real.exp t * Real.exp (-(x / 2 * Real.exp t)) :=
      mul_le_mul hsinh hexp (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _))
    have heq : 2 / x * (x / 2 * Real.exp t * Real.exp (-(x / 2 * Real.exp t))) =
        Real.exp t * Real.exp (-(x / 2 * Real.exp t)) := by field_simp
    linarith
  have hint_zero : ∫ t in Set.Ioi (0 : ℝ), f' t = 0 := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' hf_deriv hf_int hf_tend
    simp only [f, Real.sinh_zero, neg_zero, zero_mul, sub_zero] at h
    exact h
  have hsplit : ∫ t in Set.Ioi (0 : ℝ), f' t = x * K2 x + K1 x - x * K0 x := by
    have h12 : IntegrableOn
        (fun t : ℝ => x * (Real.cosh t ^ 2 * Real.exp (-x * Real.cosh t)) -
          Real.cosh t * Real.exp (-x * Real.cosh t)) (Set.Ioi 0) volume :=
      (hint2.const_mul x).sub hint1
    have hs1 : ∫ t in Set.Ioi (0 : ℝ), f' t =
        (∫ t in Set.Ioi (0 : ℝ), x * (Real.cosh t ^ 2 * Real.exp (-x * Real.cosh t)) -
          Real.cosh t * Real.exp (-x * Real.cosh t)) -
        ∫ t in Set.Ioi (0 : ℝ), x * Real.exp (-x * Real.cosh t) :=
      integral_sub h12 (hint0.const_mul x)
    have hs2 : ∫ t in Set.Ioi (0 : ℝ), x * (Real.cosh t ^ 2 * Real.exp (-x * Real.cosh t)) -
          Real.cosh t * Real.exp (-x * Real.cosh t) =
        (∫ t in Set.Ioi (0 : ℝ), x * (Real.cosh t ^ 2 * Real.exp (-x * Real.cosh t))) -
        ∫ t in Set.Ioi (0 : ℝ), Real.cosh t * Real.exp (-x * Real.cosh t) :=
      integral_sub (hint2.const_mul x) hint1
    rw [hs1, hs2, integral_const_mul, integral_const_mul]
    simp only [K0, K1, K2]
    ring
  linarith

private lemma K0_nonneg (x : ℝ) : 0 ≤ K0 x :=
  setIntegral_nonneg measurableSet_Ioi fun _ _ => le_of_lt (Real.exp_pos _)

private lemma K1_nonpos (x : ℝ) : K1 x ≤ 0 := by
  simp only [K1, Left.neg_nonpos_iff]
  exact setIntegral_nonneg measurableSet_Ioi fun t _ =>
    mul_nonneg (le_of_lt (Real.cosh_pos t)) (le_of_lt (Real.exp_pos _))

private lemma neg_K1_le {x : ℝ} (hx : 0 < x) :
    -K1 x ≤ (12 / x) * Real.exp (-(5 / 6) * x) := by
  simp only [K1, neg_neg]
  set c : ℝ := x / 12
  have hc : 0 < c := by positivity
  have h1 : IntegrableOn (fun t : ℝ => Real.cosh t * Real.exp (-x * Real.cosh t))
      (Set.Ioi 0) volume := by
    simpa using integrableOn_cosh_pow_mul_exp (m := 1) hx
  have h2 : IntegrableOn (fun t : ℝ => Real.exp (-(5 / 6) * x) * (Real.exp t * Real.exp (-c * Real.exp t)))
      (Set.Ioi 0) volume :=
    (integrableOn_exp_mul_exp_neg_exp hc 0).const_mul _
  have hmono : ∫ t in Set.Ioi (0 : ℝ), Real.cosh t * Real.exp (-x * Real.cosh t) ≤
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(5 / 6) * x) * (Real.exp t * Real.exp (-c * Real.exp t)) := by
    refine setIntegral_mono_on h1 h2 measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 ≤ t := le_of_lt ht
    have hc1 : 1 ≤ Real.cosh t := Real.one_le_cosh t
    have hce : Real.cosh t ≤ Real.exp t := cosh_le_exp ht0
    have hch : Real.exp t / 2 ≤ Real.cosh t := cosh_ge_half_exp t
    have hexp_le : Real.exp (-x * Real.cosh t) ≤
        Real.exp (-(5 / 6) * x) * Real.exp (-c * Real.exp t) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have : c = x / 12 := rfl
      nlinarith
    calc Real.cosh t * Real.exp (-x * Real.cosh t)
        ≤ Real.exp t * (Real.exp (-(5 / 6) * x) * Real.exp (-c * Real.exp t)) :=
          mul_le_mul hce hexp_le (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _))
      _ = Real.exp (-(5 / 6) * x) * (Real.exp t * Real.exp (-c * Real.exp t)) := by ring
  rw [integral_const_mul, integral_Ioi_exp_mul_exp_neg_exp hc 0, Real.exp_zero, mul_one] at hmono
  have hexp1 : Real.exp (-c) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hval : 1 / c = 12 / x := by simp only [c]; field_simp
  rw [hval] at hmono
  have hstep : Real.exp (-(5 / 6) * x) * (12 / x * Real.exp (-c)) ≤
      Real.exp (-(5 / 6) * x) * (12 / x * 1) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp1 (by positivity))
      (le_of_lt (Real.exp_pos _))
  linarith

private lemma integral_exp_neg_exp_le {c : ℝ} (hc : 0 < c) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-c * Real.exp t) ≤ 1 + 2 / Real.sqrt c := by
  have hint_full : IntegrableOn (fun t : ℝ => Real.exp (-c * Real.exp t)) (Set.Ioi 0) volume := by
    refine (integrableOn_exp_mul_exp_neg_exp hc 0).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h1 : 1 ≤ Real.exp t := Real.one_le_exp (le_of_lt ht)
    nlinarith [Real.exp_pos (-c * Real.exp t)]
  by_cases hc1 : 1 ≤ c
  · have hmono : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-c * Real.exp t) ≤
        ∫ t in Set.Ioi (0 : ℝ), c * (Real.exp t * Real.exp (-c * Real.exp t)) := by
      refine setIntegral_mono_on hint_full ((integrableOn_exp_mul_exp_neg_exp hc 0).const_mul c)
        measurableSet_Ioi fun t ht => ?_
      have h1 : 1 ≤ Real.exp t := Real.one_le_exp (le_of_lt ht)
      have h2 : 1 ≤ c * Real.exp t := by nlinarith
      nlinarith [Real.exp_pos (-c * Real.exp t)]
    rw [integral_const_mul, integral_Ioi_exp_mul_exp_neg_exp hc 0, Real.exp_zero, mul_one] at hmono
    have hEq : c * (1 / c * Real.exp (-c)) = Real.exp (-c) := by field_simp
    rw [hEq] at hmono
    have hexp1 : Real.exp (-c) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hpos : 0 ≤ 2 / Real.sqrt c := by positivity
    linarith
  · push Not at hc1
    set T : ℝ := Real.log (1 / c)
    have hTpos : 0 < T := Real.log_pos (by rw [one_lt_div hc]; exact hc1)
    have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 T ∪ Set.Ioi T := by
      ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      exact ⟨fun ht => by by_cases h : t ≤ T; exact Or.inl ⟨ht, h⟩; exact Or.inr (lt_of_not_ge h),
        fun h => h.elim (fun h => h.1) (fun h => lt_trans hTpos h)⟩
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) T) (Set.Ioi T) :=
      Set.disjoint_left.mpr fun t h1 h2 => not_lt_of_ge h1.2 h2
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioi
        (hint_full.mono_set (fun t ht => ht.1))
        (hint_full.mono_set (fun t ht => lt_trans hTpos ht))]
    have hpart1 : ∫ t in Set.Ioc (0 : ℝ) T, Real.exp (-c * Real.exp t) ≤ 2 / Real.sqrt c := by
      have hm1 : ∫ t in Set.Ioc (0 : ℝ) T, Real.exp (-c * Real.exp t) ≤
          ∫ _ in Set.Ioc (0 : ℝ) T, (1 : ℝ) := by
        refine setIntegral_mono_on (hint_full.mono_set (fun t ht => ht.1))
          (integrableOn_const (by simp)) measurableSet_Ioc fun t _ => ?_
        exact Real.exp_le_one_iff.mpr (by nlinarith [Real.exp_pos t])
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal (le_of_lt hTpos)] at hm1
      have hlog : T ≤ 2 / Real.sqrt c := by
        have hsq : 1 / c = (1 / Real.sqrt c) ^ 2 := by
          rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hc)]
        have h1 : T = 2 * Real.log (1 / Real.sqrt c) := by
          simp only [T, hsq, Real.log_pow]; ring
        have h2 : Real.log (1 / Real.sqrt c) ≤ 1 / Real.sqrt c :=
          le_trans (Real.log_le_sub_one_of_pos (by positivity)) (by linarith)
        have h3 : 2 * (1 / Real.sqrt c) = 2 / Real.sqrt c := by ring
        linarith
      linarith
    have hpart2 : ∫ t in Set.Ioi T, Real.exp (-c * Real.exp t) ≤ 1 := by
      have hm2 : ∫ t in Set.Ioi T, Real.exp (-c * Real.exp t) ≤
          ∫ t in Set.Ioi T, c * (Real.exp t * Real.exp (-c * Real.exp t)) := by
        refine setIntegral_mono_on (hint_full.mono_set (fun t ht => lt_trans hTpos ht))
          ((integrableOn_exp_mul_exp_neg_exp hc T).const_mul c) measurableSet_Ioi fun t ht => ?_
        have heT : 1 / c ≤ Real.exp t := by
          rw [← Real.exp_log (one_div_pos.mpr hc)]
          exact Real.exp_le_exp.mpr (le_of_lt ht)
        have hce : 1 ≤ c * Real.exp t := by
          have := mul_le_mul_of_nonneg_left heT (le_of_lt hc)
          rwa [mul_one_div_cancel (ne_of_gt hc)] at this
        nlinarith [Real.exp_pos (-c * Real.exp t)]
      rw [integral_const_mul, integral_Ioi_exp_mul_exp_neg_exp hc T] at hm2
      have hEq : c * (1 / c * Real.exp (-c * Real.exp T)) = Real.exp (-c * Real.exp T) := by
        field_simp
      rw [hEq] at hm2
      exact le_trans hm2 (Real.exp_le_one_iff.mpr (by nlinarith [Real.exp_pos T]))
    linarith

private lemma K0_le {x : ℝ} (hx : 0 < x) :
    K0 x ≤ (1 + 8 / Real.sqrt x) * Real.exp (-(5 / 6) * x) := by
  set c : ℝ := x / 12
  have hc : 0 < c := by positivity
  have h1 : IntegrableOn (fun t : ℝ => Real.exp (-x * Real.cosh t)) (Set.Ioi 0) volume := by
    simpa using integrableOn_cosh_pow_mul_exp (m := 0) hx
  have hint_c : IntegrableOn (fun t : ℝ => Real.exp (-c * Real.exp t)) (Set.Ioi 0) volume := by
    refine (integrableOn_exp_mul_exp_neg_exp hc 0).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h1' : 1 ≤ Real.exp t := Real.one_le_exp (le_of_lt ht)
    nlinarith [Real.exp_pos (-c * Real.exp t)]
  have hmono : K0 x ≤ Real.exp (-(5 / 6) * x) * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-c * Real.exp t) := by
    rw [K0, ← integral_const_mul]
    refine setIntegral_mono_on h1 (hint_c.const_mul _) measurableSet_Ioi fun t _ => ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hc1 : 1 ≤ Real.cosh t := Real.one_le_cosh t
    have hch : Real.exp t / 2 ≤ Real.cosh t := cosh_ge_half_exp t
    have : c = x / 12 := rfl
    nlinarith
  have hbd := integral_exp_neg_exp_le hc
  have hsqrt : 2 / Real.sqrt c ≤ 8 / Real.sqrt x := by
    have hsq : Real.sqrt c = Real.sqrt x / Real.sqrt 12 := by
      simp only [c, Real.sqrt_div (le_of_lt hx)]
    rw [hsq, div_div_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg x)
    have h12 : Real.sqrt 12 ≤ 4 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  have htot : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-c * Real.exp t) ≤ 1 + 8 / Real.sqrt x := by linarith
  nlinarith [Real.exp_pos (-(5 / 6) * x)]

/-! ## Step 4: Integrability of `t5 k` and boundary limits of monomials -/

private lemma integrableOn_pow_mul_exp_neg_half (k : ℕ) :
    IntegrableOn (fun x : ℝ => x ^ k * Real.exp (-(1 / 2) * x)) (Set.Ioi (1 : ℝ)) volume := by
  let C : ℝ := (k.factorial : ℝ) * 4 ^ k
  have hdom : IntegrableOn (fun x : ℝ => C * Real.exp (-(1 / 4) * x)) (Set.Ioi (1 : ℝ)) volume := by
    let g : ℝ → ℝ := fun x => -(4 * C) * Real.exp (-(1 / 4) * x)
    refine integrableOn_Ioi_deriv_of_nonneg (g := g) (l := 0)
      (Continuous.continuousWithinAt (by fun_prop))
      (fun x _ => by
        have hd : HasDerivAt (fun u : ℝ => -(1 / 4) * u) (-(1 / 4)) x := by
          simpa using (hasDerivAt_id x).const_mul (-(1 / 4 : ℝ))
        refine ((hd.exp).const_mul (-(4 * C))).congr_deriv ?_
        ring)
      (fun x _ => by positivity)
      (by
        have h1 : Tendsto (fun u : ℝ => -(1 / 4 : ℝ) * u) atTop atBot :=
          Filter.Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id
        simpa [g] using (Real.tendsto_exp_atBot.comp h1).const_mul (-(4 * C)))
  refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 ≤ x := by linarith [Set.mem_Ioi.mp hx]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hfac : ((1 / 4 : ℝ) * x) ^ k / (k.factorial : ℝ) ≤ Real.exp ((1 / 4) * x) :=
    Real.pow_div_factorial_le_exp _ (by positivity) k
  have hpow : x ^ k ≤ C * Real.exp ((1 / 4) * x) := by
    have hmf : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    rw [mul_pow, div_le_iff₀ hmf] at hfac
    have h4 : (1 / 4 : ℝ) ^ k * 4 ^ k = 1 := by rw [← mul_pow]; norm_num
    calc x ^ k = ((1 / 4 : ℝ) ^ k * x ^ k) * 4 ^ k := by
          rw [mul_right_comm, h4, one_mul]
      _ ≤ (Real.exp ((1 / 4) * x) * (k.factorial : ℝ)) * 4 ^ k :=
          mul_le_mul_of_nonneg_right hfac (by positivity)
      _ = C * Real.exp ((1 / 4) * x) := by simp only [C]; ring
  calc x ^ k * Real.exp (-(1 / 2) * x)
      ≤ (C * Real.exp ((1 / 4) * x)) * Real.exp (-(1 / 2) * x) :=
        mul_le_mul_of_nonneg_right hpow (le_of_lt (Real.exp_pos _))
    _ = C * Real.exp (-(1 / 4) * x) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma integrableOn_t5_integrand {k : ℕ} (hk : 1 ≤ k) :
    IntegrableOn (fun x : ℝ => x ^ k * I0 x ^ 2 * K0 x ^ 3) (Set.Ioi (0 : ℝ)) volume := by
  have hcont : ContinuousOn (fun x : ℝ => x ^ k * I0 x ^ 2 * K0 x ^ 3) (Set.Ioi (0 : ℝ)) := by
    refine (((continuousOn_pow k).mul
        ((ContinuousOn.pow (fun x _ => (hasDerivAt_I0 x).continuousAt.continuousWithinAt) 2))).mul
        (ContinuousOn.pow (fun x hx => (hasDerivAt_K0 hx).continuousAt.continuousWithinAt) 3))
  have haesm : AEStronglyMeasurable (fun x : ℝ => x ^ k * I0 x ^ 2 * K0 x ^ 3)
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    hcont.aestronglyMeasurable measurableSet_Ioi
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
    ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    exact ⟨fun hx => by by_cases h : x ≤ 1; exact Or.inl ⟨hx, h⟩; exact Or.inr (lt_of_not_ge h),
      fun h => h.elim (fun h => h.1) (fun h => by linarith)⟩
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · -- On `Ioc 0 1`, bounded by `C * x^(-1/2)`
    let C : ℝ := Real.exp 2 * 9 ^ 3
    have hrpow : IntegrableOn (fun x : ℝ => C * x ^ (-(1 / 2 : ℝ))) (Set.Ioc (0 : ℝ) 1) volume := by
      have hi : IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) volume 0 1 :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hi |>.const_mul C
    refine hrpow.mono' (haesm.mono_set (fun x hx => hx.1)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rcases hx with ⟨hx0, hx1⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (le_of_lt hx0) _)
        (sq_nonneg _)) (pow_nonneg (K0_nonneg x) _))]
    have hI : I0 x ^ 2 ≤ Real.exp 2 := by
      have h1 : I0 x ≤ Real.exp 1 := le_trans (I0_le_exp (le_of_lt hx0)) (Real.exp_le_exp.mpr hx1)
      have h2 : I0 x ^ 2 ≤ Real.exp 1 ^ 2 :=
        pow_le_pow_left₀ (I0_nonneg (le_of_lt hx0)) h1 2
      rwa [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at h2
    have hsq1 : Real.sqrt x ≤ 1 := Real.sqrt_le_one.mpr hx1
    have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
    have hK : K0 x ≤ 9 / Real.sqrt x := by
      have h1 := K0_le hx0
      have h2 : Real.exp (-(5 / 6) * x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h3 : 1 + 8 / Real.sqrt x ≤ 9 / Real.sqrt x := by
        rw [show (9 : ℝ) / Real.sqrt x = 1 / Real.sqrt x + 8 / Real.sqrt x by ring]
        have : 1 ≤ 1 / Real.sqrt x := (le_div_iff₀ hsq_pos).mpr (by linarith)
        linarith
      nlinarith [K0_nonneg x, Real.exp_pos (-(5 / 6) * x)]
    have hK3 : K0 x ^ 3 ≤ 9 ^ 3 / (Real.sqrt x ^ 3) := by
      rw [← div_pow]; exact pow_le_pow_left₀ (K0_nonneg x) hK 3
    have hxk : x ^ k ≤ x := by
      have h1 : x ^ k ≤ x ^ 1 := pow_le_pow_of_le_one (le_of_lt hx0) hx1 hk
      simpa using h1
    have hxr : x / Real.sqrt x ^ 3 = x ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg (le_of_lt hx0), ← Real.sqrt_eq_rpow]
      have hsq2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt (le_of_lt hx0)
      have hne : Real.sqrt x ≠ 0 := ne_of_gt hsq_pos
      calc x / Real.sqrt x ^ 3 = Real.sqrt x ^ 2 / (Real.sqrt x ^ 2 * Real.sqrt x) := by
            rw [show Real.sqrt x ^ 3 = Real.sqrt x ^ 2 * Real.sqrt x by ring, hsq2]
        _ = (Real.sqrt x)⁻¹ := by field_simp
    calc x ^ k * I0 x ^ 2 * K0 x ^ 3
        ≤ x * Real.exp 2 * (9 ^ 3 / Real.sqrt x ^ 3) := by
          have h1 : x ^ k * I0 x ^ 2 ≤ x * Real.exp 2 :=
            mul_le_mul hxk hI (sq_nonneg _) (le_of_lt hx0)
          exact mul_le_mul h1 hK3 (pow_nonneg (K0_nonneg x) 3) (by positivity)
      _ = C * (x / Real.sqrt x ^ 3) := by simp only [C]; ring
      _ = C * x ^ (-(1 / 2 : ℝ)) := by rw [hxr]
  · -- On `Ioi 1`, bounded by `9^3 * x^k * exp(-x/2)`
    have hdom := (integrableOn_pow_mul_exp_neg_half k).const_mul (9 ^ 3 : ℝ)
    refine hdom.mono' (haesm.mono_set (Set.Ioi_subset_Ioi zero_le_one)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : 1 < x := hx
    have hx0 : 0 < x := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (le_of_lt hx0) _)
        (sq_nonneg _)) (pow_nonneg (K0_nonneg x) _))]
    have hI2 : I0 x ^ 2 ≤ Real.exp (2 * x) := by
      have := pow_le_pow_left₀ (I0_nonneg (le_of_lt hx0)) (I0_le_exp (le_of_lt hx0)) 2
      rwa [← Real.exp_nat_mul, Nat.cast_ofNat] at this
    have hsq : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr (le_of_lt hx1)
    have hK : K0 x ≤ 9 * Real.exp (-(5 / 6) * x) := by
      have h1 := K0_le hx0
      have h2 : 8 / Real.sqrt x ≤ 8 := div_le_self (by norm_num) hsq
      nlinarith [Real.exp_pos (-(5 / 6) * x)]
    have hK3 : K0 x ^ 3 ≤ 9 ^ 3 * Real.exp (-(5 / 2) * x) := by
      have h1 := pow_le_pow_left₀ (K0_nonneg x) hK 3
      have hexp3 : Real.exp (-(5 / 6) * x) ^ 3 = Real.exp (-(5 / 2) * x) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rwa [mul_pow, hexp3] at h1
    calc x ^ k * I0 x ^ 2 * K0 x ^ 3
        ≤ x ^ k * Real.exp (2 * x) * (9 ^ 3 * Real.exp (-(5 / 2) * x)) := by
          have h1 : x ^ k * I0 x ^ 2 ≤ x ^ k * Real.exp (2 * x) :=
            mul_le_mul_of_nonneg_left hI2 (pow_nonneg (le_of_lt hx0) _)
          exact mul_le_mul h1 hK3 (pow_nonneg (K0_nonneg x) 3) (by positivity)
      _ = 9 ^ 3 * (x ^ k * Real.exp (-(1 / 2) * x)) := by
          have hex : Real.exp (2 * x) * Real.exp (-(5 / 2) * x) = Real.exp (-(1 / 2) * x) := by
            rw [← Real.exp_add]; congr 1; ring
          calc x ^ k * Real.exp (2 * x) * (9 ^ 3 * Real.exp (-(5 / 2) * x))
              = 9 ^ 3 * (x ^ k * (Real.exp (2 * x) * Real.exp (-(5 / 2) * x))) := by ring
            _ = 9 ^ 3 * (x ^ k * Real.exp (-(1 / 2) * x)) := by rw [hex]

private lemma tendsto_monomial_zero {p a b c d : ℕ} (hab : a + b = 2) (hcd : c + d = 3)
    (hdeg : 2 * d + c < 2 * p) :
    Tendsto (fun x : ℝ => x ^ p * I0 x ^ a * I1 x ^ b * K0 x ^ c * K1 x ^ d)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  let C : ℝ := Real.exp 2 * 9 ^ c * 12 ^ d
  set e : ℕ := 2 * p - 2 * d - c
  have he : 1 ≤ e := by omega
  have hsqrt0 : Tendsto (fun x : ℝ => C * Real.sqrt x ^ e) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.sqrt x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have h2 : Tendsto (fun x : ℝ => C * Real.sqrt x ^ e) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (C * 0 ^ e)) := (h1.pow e).const_mul C
    simpa [zero_pow (by omega : e ≠ 0)] using h2
  refine squeeze_zero_norm' ?_ hsqrt0
  have hev : ∀ᶠ x : ℝ in nhdsWithin 0 (Set.Ioi 0), x ∈ Set.Ioo (0 : ℝ) 1 := by
    have h1 : Set.Iio (1 : ℝ) ∈ nhds (0 : ℝ) := Iio_mem_nhds zero_lt_one
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with x hx1 hx0
    exact ⟨hx0, hx1⟩
  filter_upwards [hev] with x hx
  rcases hx with ⟨hx0, hx1⟩
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsq1 : Real.sqrt x ≤ 1 := Real.sqrt_le_one.mpr (le_of_lt hx1)
  have hI0 : |I0 x| ≤ Real.exp 1 := by
    rw [abs_of_nonneg (I0_nonneg (le_of_lt hx0))]
    exact le_trans (I0_le_exp (le_of_lt hx0)) (Real.exp_le_exp.mpr (le_of_lt hx1))
  have hI1 : |I1 x| ≤ Real.exp 1 := by
    rw [abs_of_nonneg (I1_nonneg (le_of_lt hx0))]
    exact le_trans (I1_le_exp (le_of_lt hx0)) (Real.exp_le_exp.mpr (le_of_lt hx1))
  have hK0 : |K0 x| ≤ 9 / Real.sqrt x := by
    rw [abs_of_nonneg (K0_nonneg x)]
    have h1 := K0_le hx0
    have h2 : Real.exp (-(5 / 6) * x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h3 : 1 + 8 / Real.sqrt x ≤ 9 / Real.sqrt x := by
      rw [show (9 : ℝ) / Real.sqrt x = 1 / Real.sqrt x + 8 / Real.sqrt x by ring]
      have : 1 ≤ 1 / Real.sqrt x := (le_div_iff₀ hsq_pos).mpr (by linarith)
      linarith
    nlinarith [K0_nonneg x, Real.exp_pos (-(5 / 6) * x)]
  have hK1 : |K1 x| ≤ 12 / x := by
    rw [abs_of_nonpos (K1_nonpos x)]
    have h1 := neg_K1_le hx0
    have h2 : Real.exp (-(5 / 6) * x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h3 : 12 / x * Real.exp (-(5 / 6) * x) ≤ 12 / x * 1 :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_pow, abs_pow, abs_pow, abs_pow, abs_pow, abs_of_pos hx0]
  have hbound1 : x ^ p * |I0 x| ^ a * |I1 x| ^ b * |K0 x| ^ c * |K1 x| ^ d ≤
      x ^ p * Real.exp 1 ^ a * Real.exp 1 ^ b * (9 / Real.sqrt x) ^ c * (12 / x) ^ d := by
    gcongr
  have hIexp : Real.exp 1 ^ a * Real.exp 1 ^ b = Real.exp 2 := by
    rw [← pow_add, hab, ← Real.exp_nat_mul]; norm_num
  have hpow_eq : x ^ p * (9 / Real.sqrt x) ^ c * (12 / x) ^ d =
      9 ^ c * 12 ^ d * Real.sqrt x ^ e := by
    set s : ℝ := Real.sqrt x
    have hsq2 : x = s ^ 2 := (Real.sq_sqrt (le_of_lt hx0)).symm
    have hne : s ≠ 0 := ne_of_gt hsq_pos
    rw [div_pow, div_pow, hsq2, ← pow_mul, ← pow_mul]
    have hexp_add : 2 * p = e + (c + 2 * d) := by omega
    rw [hexp_add, pow_add, pow_add]
    field_simp
  calc x ^ p * |I0 x| ^ a * |I1 x| ^ b * |K0 x| ^ c * |K1 x| ^ d
      ≤ x ^ p * Real.exp 1 ^ a * Real.exp 1 ^ b * (9 / Real.sqrt x) ^ c * (12 / x) ^ d := hbound1
    _ = Real.exp 2 * (x ^ p * (9 / Real.sqrt x) ^ c * (12 / x) ^ d) := by
        calc x ^ p * Real.exp 1 ^ a * Real.exp 1 ^ b * (9 / Real.sqrt x) ^ c * (12 / x) ^ d
            = (Real.exp 1 ^ a * Real.exp 1 ^ b) * (x ^ p * (9 / Real.sqrt x) ^ c * (12 / x) ^ d) := by ring
          _ = Real.exp 2 * (x ^ p * (9 / Real.sqrt x) ^ c * (12 / x) ^ d) := by rw [hIexp]
    _ = C * Real.sqrt x ^ e := by rw [hpow_eq]; simp only [C]; ring

private lemma tendsto_monomial_atTop {p a b c d : ℕ} (hab : a + b = 2) (hcd : c + d = 3) :
    Tendsto (fun x : ℝ => x ^ p * I0 x ^ a * I1 x ^ b * K0 x ^ c * K1 x ^ d)
      atTop (nhds 0) := by
  let C : ℝ := 9 ^ c * 12 ^ d * 2 ^ p
  have hlim : Tendsto (fun x : ℝ => C * ((x / 2) ^ p * Real.exp (-(x / 2)))) atTop (nhds 0) := by
    have h1 : Tendsto (fun x : ℝ => x / 2) atTop atTop :=
      Filter.Tendsto.atTop_div_const two_pos tendsto_id
    simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero p).comp h1).const_mul C
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
  have hx0 : 0 < x := by linarith
  have hsq : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx1
  have hI0 : |I0 x| ≤ Real.exp x := by
    rw [abs_of_nonneg (I0_nonneg (le_of_lt hx0))]; exact I0_le_exp (le_of_lt hx0)
  have hI1 : |I1 x| ≤ Real.exp x := by
    rw [abs_of_nonneg (I1_nonneg (le_of_lt hx0))]; exact I1_le_exp (le_of_lt hx0)
  have hK0 : |K0 x| ≤ 9 * Real.exp (-(5 / 6) * x) := by
    rw [abs_of_nonneg (K0_nonneg x)]
    have h1 := K0_le hx0
    have h2 : 8 / Real.sqrt x ≤ 8 := div_le_self (by norm_num) hsq
    nlinarith [Real.exp_pos (-(5 / 6) * x)]
  have hK1 : |K1 x| ≤ 12 * Real.exp (-(5 / 6) * x) := by
    rw [abs_of_nonpos (K1_nonpos x)]
    have h1 := neg_K1_le hx0
    have h2 : 12 / x ≤ 12 := div_le_self (by norm_num) hx1
    nlinarith [Real.exp_pos (-(5 / 6) * x)]
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_pow, abs_pow, abs_pow, abs_pow, abs_pow, abs_of_pos hx0]
  have hbound : x ^ p * |I0 x| ^ a * |I1 x| ^ b * |K0 x| ^ c * |K1 x| ^ d ≤
      x ^ p * Real.exp x ^ a * Real.exp x ^ b *
        (9 * Real.exp (-(5 / 6) * x)) ^ c * (12 * Real.exp (-(5 / 6) * x)) ^ d := by
    gcongr
  have hexp_ab : Real.exp x ^ a * Real.exp x ^ b = Real.exp (2 * x) := by
    rw [← pow_add, hab, ← Real.exp_nat_mul]; norm_num
  have hexp_cd : Real.exp (-(5 / 6) * x) ^ c * Real.exp (-(5 / 6) * x) ^ d =
      Real.exp (-(5 / 2) * x) := by
    rw [← pow_add, hcd, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hexp_tot : Real.exp (2 * x) * Real.exp (-(5 / 2) * x) = Real.exp (-(x / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hxpow : x ^ p = 2 ^ p * (x / 2) ^ p := by
    rw [div_pow, mul_div_cancel₀ _ (by positivity)]
  calc x ^ p * |I0 x| ^ a * |I1 x| ^ b * |K0 x| ^ c * |K1 x| ^ d
      ≤ x ^ p * Real.exp x ^ a * Real.exp x ^ b *
          (9 * Real.exp (-(5 / 6) * x)) ^ c * (12 * Real.exp (-(5 / 6) * x)) ^ d := hbound
    _ = 9 ^ c * 12 ^ d * x ^ p *
          ((Real.exp x ^ a * Real.exp x ^ b) *
            (Real.exp (-(5 / 6) * x) ^ c * Real.exp (-(5 / 6) * x) ^ d)) := by
        rw [mul_pow, mul_pow]; ring
    _ = 9 ^ c * 12 ^ d * x ^ p * Real.exp (-(x / 2)) := by
        rw [hexp_ab, hexp_cd, hexp_tot]
    _ = C * ((x / 2) ^ p * Real.exp (-(x / 2))) := by
        rw [hxpow]; simp only [C]; ring

/-! ## Step 5: Exact 13-term antiderivative and FTC on `(0, ∞)` -/

private noncomputable def G (x : ℝ) : ℝ :=
    24 * (x ^ 5 * I0 x ^ 0 * I1 x ^ 2 * K0 x ^ 0 * K1 x ^ 3)
  - 18 * (x ^ 5 * I0 x ^ 0 * I1 x ^ 2 * K0 x ^ 2 * K1 x ^ 1)
  +  4 * (x ^ 4 * I0 x ^ 0 * I1 x ^ 2 * K0 x ^ 3 * K1 x ^ 0)
  - 36 * (x ^ 5 * I0 x ^ 1 * I1 x ^ 1 * K0 x ^ 1 * K1 x ^ 2)
  + 24 * (x ^ 4 * I0 x ^ 1 * I1 x ^ 1 * K0 x ^ 2 * K1 x ^ 1)
  -  8 * (x ^ 3 * I0 x ^ 1 * I1 x ^ 1 * K0 x ^ 3 * K1 x ^ 0)
  + 18 * (x ^ 5 * I0 x ^ 1 * I1 x ^ 1 * K0 x ^ 3 * K1 x ^ 0)
  -  6 * (x ^ 5 * I0 x ^ 2 * I1 x ^ 0 * K0 x ^ 0 * K1 x ^ 3)
  + 12 * (x ^ 4 * I0 x ^ 2 * I1 x ^ 0 * K0 x ^ 1 * K1 x ^ 2)
  - 12 * (x ^ 3 * I0 x ^ 2 * I1 x ^ 0 * K0 x ^ 2 * K1 x ^ 1)
  + 27 * (x ^ 5 * I0 x ^ 2 * I1 x ^ 0 * K0 x ^ 2 * K1 x ^ 1)
  +  8 * (x ^ 2 * I0 x ^ 2 * I1 x ^ 0 * K0 x ^ 3 * K1 x ^ 0)
  - 52 * (x ^ 4 * I0 x ^ 2 * I1 x ^ 0 * K0 x ^ 3 * K1 x ^ 0)

private lemma hasDerivAt_G {x : ℝ} (hx : 0 < x) :
    HasDerivAt G (45 * (x ^ 5 * I0 x ^ 2 * K0 x ^ 3) -
      228 * (x ^ 3 * I0 x ^ 2 * K0 x ^ 3) +
      16 * (x ^ 1 * I0 x ^ 2 * K0 x ^ 3)) x := by
  have hI0 := hasDerivAt_I0 x
  have hI1 := hasDerivAt_I1 x
  have hK0 := hasDerivAt_K0 hx
  have hK1 := hasDerivAt_K1 hx
  have hx_ne : x ≠ 0 := ne_of_gt hx
  have hI2 : I2 x = I0 x - I1 x / x := by
    have := I0_ode x; field_simp; linarith
  have hK2 : K2 x = K0 x - K1 x / x := by
    have := K0_ode hx; field_simp; linarith
  have hI1' : HasDerivAt I1 (I0 x - I1 x / x) x := hI2 ▸ hI1
  have hK1' : HasDerivAt K1 (K0 x - K1 x / x) x := hK2 ▸ hK1
  have hterm : ∀ (p a b c d : ℕ),
      HasDerivAt (fun y => y ^ p * I0 y ^ a * I1 y ^ b * K0 y ^ c * K1 y ^ d)
        ((((((p : ℝ) * x ^ (p - 1)) * I0 x ^ a + x ^ p * ((a : ℝ) * I0 x ^ (a - 1) * I1 x)) *
          I1 x ^ b + x ^ p * I0 x ^ a * ((b : ℝ) * I1 x ^ (b - 1) * (I0 x - I1 x / x))) *
          K0 x ^ c + x ^ p * I0 x ^ a * I1 x ^ b * ((c : ℝ) * K0 x ^ (c - 1) * K1 x)) *
          K1 x ^ d + x ^ p * I0 x ^ a * I1 x ^ b * K0 x ^ c *
          ((d : ℝ) * K1 x ^ (d - 1) * (K0 x - K1 x / x))) x := fun p a b c d =>
    ((((((hasDerivAt_pow p x).mul (hI0.pow a)).mul (hI1'.pow b)).mul (hK0.pow c)).mul (hK1'.pow d)))
  have hG : HasDerivAt G _ x :=
    (((((((((((
      ((hterm 5 0 2 0 3).const_mul 24).sub
      ((hterm 5 0 2 2 1).const_mul 18)).add
      ((hterm 4 0 2 3 0).const_mul 4)).sub
      ((hterm 5 1 1 1 2).const_mul 36)).add
      ((hterm 4 1 1 2 1).const_mul 24)).sub
      ((hterm 3 1 1 3 0).const_mul 8)).add
      ((hterm 5 1 1 3 0).const_mul 18)).sub
      ((hterm 5 2 0 0 3).const_mul 6)).add
      ((hterm 4 2 0 1 2).const_mul 12)).sub
      ((hterm 3 2 0 2 1).const_mul 12)).add
      ((hterm 5 2 0 2 1).const_mul 27)).add
      ((hterm 2 2 0 3 0).const_mul 8)).sub
      ((hterm 4 2 0 3 0).const_mul 52)
  refine hG.congr_deriv ?_
  norm_num
  field_simp
  ring

private lemma tendsto_G_zero : Tendsto G (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have h :=
    (((((((((((
      ((tendsto_monomial_zero (p := 5) (a := 0) (b := 2) (c := 0) (d := 3) rfl rfl (by omega)).const_mul 24).sub
      ((tendsto_monomial_zero (p := 5) (a := 0) (b := 2) (c := 2) (d := 1) rfl rfl (by omega)).const_mul 18)).add
      ((tendsto_monomial_zero (p := 4) (a := 0) (b := 2) (c := 3) (d := 0) rfl rfl (by omega)).const_mul 4)).sub
      ((tendsto_monomial_zero (p := 5) (a := 1) (b := 1) (c := 1) (d := 2) rfl rfl (by omega)).const_mul 36)).add
      ((tendsto_monomial_zero (p := 4) (a := 1) (b := 1) (c := 2) (d := 1) rfl rfl (by omega)).const_mul 24)).sub
      ((tendsto_monomial_zero (p := 3) (a := 1) (b := 1) (c := 3) (d := 0) rfl rfl (by omega)).const_mul 8)).add
      ((tendsto_monomial_zero (p := 5) (a := 1) (b := 1) (c := 3) (d := 0) rfl rfl (by omega)).const_mul 18)).sub
      ((tendsto_monomial_zero (p := 5) (a := 2) (b := 0) (c := 0) (d := 3) rfl rfl (by omega)).const_mul 6)).add
      ((tendsto_monomial_zero (p := 4) (a := 2) (b := 0) (c := 1) (d := 2) rfl rfl (by omega)).const_mul 12)).sub
      ((tendsto_monomial_zero (p := 3) (a := 2) (b := 0) (c := 2) (d := 1) rfl rfl (by omega)).const_mul 12)).add
      ((tendsto_monomial_zero (p := 5) (a := 2) (b := 0) (c := 2) (d := 1) rfl rfl (by omega)).const_mul 27)).add
      ((tendsto_monomial_zero (p := 2) (a := 2) (b := 0) (c := 3) (d := 0) rfl rfl (by omega)).const_mul 8)).sub
      ((tendsto_monomial_zero (p := 4) (a := 2) (b := 0) (c := 3) (d := 0) rfl rfl (by omega)).const_mul 52)
  unfold G
  simpa only [mul_zero, sub_zero, add_zero] using h

private lemma tendsto_G_atTop : Tendsto G atTop (nhds 0) := by
  have h :=
    (((((((((((
      ((tendsto_monomial_atTop (p := 5) (a := 0) (b := 2) (c := 0) (d := 3) rfl rfl).const_mul 24).sub
      ((tendsto_monomial_atTop (p := 5) (a := 0) (b := 2) (c := 2) (d := 1) rfl rfl).const_mul 18)).add
      ((tendsto_monomial_atTop (p := 4) (a := 0) (b := 2) (c := 3) (d := 0) rfl rfl).const_mul 4)).sub
      ((tendsto_monomial_atTop (p := 5) (a := 1) (b := 1) (c := 1) (d := 2) rfl rfl).const_mul 36)).add
      ((tendsto_monomial_atTop (p := 4) (a := 1) (b := 1) (c := 2) (d := 1) rfl rfl).const_mul 24)).sub
      ((tendsto_monomial_atTop (p := 3) (a := 1) (b := 1) (c := 3) (d := 0) rfl rfl).const_mul 8)).add
      ((tendsto_monomial_atTop (p := 5) (a := 1) (b := 1) (c := 3) (d := 0) rfl rfl).const_mul 18)).sub
      ((tendsto_monomial_atTop (p := 5) (a := 2) (b := 0) (c := 0) (d := 3) rfl rfl).const_mul 6)).add
      ((tendsto_monomial_atTop (p := 4) (a := 2) (b := 0) (c := 1) (d := 2) rfl rfl).const_mul 12)).sub
      ((tendsto_monomial_atTop (p := 3) (a := 2) (b := 0) (c := 2) (d := 1) rfl rfl).const_mul 12)).add
      ((tendsto_monomial_atTop (p := 5) (a := 2) (b := 0) (c := 2) (d := 1) rfl rfl).const_mul 27)).add
      ((tendsto_monomial_atTop (p := 2) (a := 2) (b := 0) (c := 3) (d := 0) rfl rfl).const_mul 8)).sub
      ((tendsto_monomial_atTop (p := 4) (a := 2) (b := 0) (c := 3) (d := 0) rfl rfl).const_mul 52)
  unfold G
  simpa only [mul_zero, sub_zero, add_zero] using h

private theorem main_proof : t5 5 = 76 / 15 * t5 3 - 16 / 45 * t5 1 := by
  let G0 : ℝ → ℝ := fun x => if x = 0 then 0 else G x
  let F : ℝ → ℝ := fun x =>
    45 * (x ^ 5 * I0 x ^ 2 * K0 x ^ 3) -
      228 * (x ^ 3 * I0 x ^ 2 * K0 x ^ 3) +
      16 * (x ^ 1 * I0 x ^ 2 * K0 x ^ 3)
  have hint5 := integrableOn_t5_integrand (k := 5) (by omega)
  have hint3 := integrableOn_t5_integrand (k := 3) (by omega)
  have hint1 := integrableOn_t5_integrand (k := 1) (by omega)
  have hF_int : IntegrableOn F (Set.Ioi (0 : ℝ)) volume :=
    ((hint5.const_mul 45).sub (hint3.const_mul 228)).add (hint1.const_mul 16)
  have hG0_cont : ContinuousWithinAt G0 (Set.Ici (0 : ℝ)) 0 := by
    rw [ContinuousWithinAt, show G0 0 = 0 from if_pos rfl]
    have hsplit : Set.Ici (0 : ℝ) = {0} ∪ Set.Ioi 0 := by
      ext x; simp only [Set.mem_Ici, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioi]
      exact ⟨fun h => (eq_or_lt_of_le h).imp Eq.symm id,
        fun h => h.elim (fun h => by linarith) le_of_lt⟩
    rw [hsplit, nhdsWithin_union, tendsto_sup]
    refine ⟨?_, ?_⟩
    · rw [nhdsWithin_singleton]
      simpa [G0] using tendsto_pure_nhds G0 0
    · refine tendsto_G_zero.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (if_neg (ne_of_gt hx)).symm
  have hG0_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt G0 (F x) x := by
    intro x hx
    refine (hasDerivAt_G hx).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact if_neg (ne_of_gt hy)
  have hG0_top : Tendsto G0 atTop (nhds 0) := by
    refine tendsto_G_atTop.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (if_neg (ne_of_gt hx)).symm
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto hG0_cont hG0_deriv hF_int hG0_top
  simp only [G0, ↓reduceIte, sub_zero] at hFTC
  have hlin : ∫ x in Set.Ioi (0 : ℝ), F x = 45 * t5 5 - 228 * t5 3 + 16 * t5 1 := by
    have h12 : IntegrableOn
        (fun x : ℝ => 45 * (x ^ 5 * I0 x ^ 2 * K0 x ^ 3) - 228 * (x ^ 3 * I0 x ^ 2 * K0 x ^ 3))
        (Set.Ioi (0 : ℝ)) volume :=
      (hint5.const_mul 45).sub (hint3.const_mul 228)
    have hadd : ∫ x in Set.Ioi (0 : ℝ), F x =
        (∫ x in Set.Ioi (0 : ℝ),
          45 * (x ^ 5 * I0 x ^ 2 * K0 x ^ 3) - 228 * (x ^ 3 * I0 x ^ 2 * K0 x ^ 3)) +
        ∫ x in Set.Ioi (0 : ℝ), 16 * (x ^ 1 * I0 x ^ 2 * K0 x ^ 3) :=
      integral_add h12 (hint1.const_mul 16)
    have hsub : ∫ x in Set.Ioi (0 : ℝ),
          45 * (x ^ 5 * I0 x ^ 2 * K0 x ^ 3) - 228 * (x ^ 3 * I0 x ^ 2 * K0 x ^ 3) =
        (∫ x in Set.Ioi (0 : ℝ), 45 * (x ^ 5 * I0 x ^ 2 * K0 x ^ 3)) -
        ∫ x in Set.Ioi (0 : ℝ), 228 * (x ^ 3 * I0 x ^ 2 * K0 x ^ 3) :=
      integral_sub (hint5.const_mul 45) (hint3.const_mul 228)
    rw [hadd, hsub, integral_const_mul, integral_const_mul, integral_const_mul]
    rfl
  linarith

end OMA.S_oeis_a273991

theorem OMA.solution : type_of% @OMA.S_oeis_a273991.main :=
  OMA.S_oeis_a273991.main_proof
