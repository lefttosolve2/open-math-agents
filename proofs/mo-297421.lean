import OMAStatements.S_mo_297421
import Mathlib.NumberTheory.Harmonic.Bounds

/- Crux. For every real frequency y with 1 ≤ |y| and every natural X,
the norm of the sum over 1 ≤ n ≤ X of exp(i y log n) / n is at most
2 + 2 * (1 + |y|), uniformly in X. -/

open OMA.S_mo_297421
open scoped BigOperators

namespace OMA

private noncomputable def phase (y x : ℝ) : ℂ :=
  Complex.exp ((↑(y * Real.log x) : ℂ) * Complex.I)

private noncomputable def kernel (y x : ℝ) : ℂ :=
  (↑(x⁻¹ : ℝ) : ℂ) * phase y x

private lemma norm_phase (y x : ℝ) : ‖phase y x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private lemma phase_deriv (y : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (phase y)
      (phase y x * ((y : ℂ) * Complex.I) * (↑(x⁻¹ : ℝ) : ℂ)) x := by
  have h := ((((Real.hasDerivAt_log hx).const_mul y).ofReal_comp).mul_const Complex.I).cexp
  have heq : (↑(y * x⁻¹) : ℂ) * Complex.I = (y : ℂ) * Complex.I * ↑x⁻¹ := by
    push_cast
    ring
  rw [heq] at h
  rw [← mul_assoc] at h
  exact h

private lemma kernel_deriv (y : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (kernel y)
      (phase y x * ((y : ℂ) * Complex.I - 1) * (↑(x⁻¹ : ℝ) : ℂ) ^ 2) x := by
  have h := (hasDerivAt_inv hx).ofReal_comp.mul (phase_deriv y hx)
  convert h using 1 <;> try rfl
  all_goals
    simp only [Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_inv, ← inv_pow]
    ring

private lemma nat_Icc_eq_Ico (a b : ℕ) :
    Finset.Icc a b = Finset.Ico a (b + 1) := by
  ext n
  simp

private lemma inverse_square_sum (X : ℕ) :
    (∑ n ∈ Finset.Icc 1 X, ((n : ℝ)⁻¹) ^ 2) ≤ 2 := by
  have h (n : ℕ) (hn : n ∈ Finset.Icc 1 X) :
      ((n : ℝ)⁻¹) ^ 2 ≤ 2 * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    push_cast
    have hp : 0 < (n : ℝ) := by linarith
    have hq : 0 < (n : ℝ) + 1 := by positivity
    field_simp
    nlinarith
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 X, 2 * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) :=
      Finset.sum_le_sum h
    _ = 2 * (1 - ((X + 1 : ℕ) : ℝ)⁻¹) := by
      rw [← Finset.mul_sum, nat_Icc_eq_Ico]
      have ht := Finset.sum_Ico_sub (fun n : ℕ => (n : ℝ)⁻¹) (m := 1)
        (n := X + 1) (by omega)
      calc
        _ = 2 * -(∑ n ∈ Finset.Ico 1 (X + 1), (((n + 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹)) := by
          rw [← Finset.sum_neg_distrib]
          simp only [neg_sub]
        _ = _ := by rw [ht]; simp
    _ ≤ 2 := by have := inv_nonneg.mpr (show 0 ≤ ((X + 1 : ℕ) : ℝ) by positivity); linarith

private lemma oscillating_harmonic_bound (y : ℝ) (hy : 1 ≤ |y|) (X : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 X, kernel y (n : ℝ)‖ ≤ 2 + 2 * (1 + |y|) := by
  let z : ℂ := (y : ℂ) * Complex.I
  have hz : ‖z‖ = |y| := by simp [z, Complex.norm_real]
  have hz' : z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hz
    linarith
  let P (x : ℝ) := phase y x / z
  have hP (x : ℝ) (hx : 0 < x) : HasDerivAt P (kernel y x) x := by
    have h := (phase_deriv y hx.ne').div_const z
    have heq : phase y x * z * (↑(x⁻¹ : ℝ) : ℂ) / z = kernel y x := by
      unfold kernel
      field_simp
    change HasDerivAt P (phase y x * z * (↑(x⁻¹ : ℝ) : ℂ) / z) x at h
    rwa [heq] at h
  have hPnorm (x : ℝ) : ‖P x‖ ≤ 1 := by
    rw [show P x = phase y x / z from rfl, norm_div, norm_phase, hz]
    exact (div_le_iff₀ (by linarith)).2 (by simpa using hy)
  have hlocal (a : ℝ) (ha : 0 < a) :
      ‖kernel y a - (P (a + 1) - P a)‖ ≤ (1 + |y|) * (a⁻¹) ^ 2 := by
    let D := (1 + |y|) * (a⁻¹) ^ 2
    have hK (x : ℝ) (hx : x ∈ Set.Icc a (a + 1)) :
        HasDerivWithinAt (kernel y)
          (phase y x * (z - 1) * (↑(x⁻¹ : ℝ) : ℂ) ^ 2) (Set.Icc a (a + 1)) x :=
      (kernel_deriv y (ha.trans_le hx.1).ne').hasDerivWithinAt
    have hKbound (x : ℝ) (hx : x ∈ Set.Ico a (a + 1)) :
        ‖phase y x * (z - 1) * (↑(x⁻¹ : ℝ) : ℂ) ^ 2‖ ≤ D := by
      have hx' := ha.trans_le hx.1
      have hzbound : ‖z - 1‖ ≤ 1 + |y| := by
        simpa [hz, add_comm] using (norm_sub_le z (1 : ℂ))
      rw [Complex.norm_mul, Complex.norm_mul, norm_phase, one_mul, norm_pow,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx')]
      exact mul_le_mul hzbound
        (pow_le_pow_left₀ (inv_nonneg.mpr hx'.le) (inv_anti₀ ha hx.1) 2)
        (by positivity) (by positivity)
    let Q (x : ℝ) := P x - (x : ℂ) * kernel y a
    have hQ (x : ℝ) (hx : x ∈ Set.Icc a (a + 1)) :
        HasDerivWithinAt Q (kernel y x - kernel y a) (Set.Icc a (a + 1)) x := by
      have h := (hP x (ha.trans_le hx.1)).sub ((hasDerivAt_id x).ofReal_comp.mul_const (kernel y a))
      change HasDerivAt Q (kernel y x - (↑(1 : ℝ) : ℂ) * kernel y a) x at h
      rw [Complex.ofReal_one, one_mul] at h
      exact h.hasDerivWithinAt
    have hQbound (x : ℝ) (hx : x ∈ Set.Ico a (a + 1)) :
        ‖kernel y x - kernel y a‖ ≤ D := by
      have h := norm_image_sub_le_of_norm_deriv_le_segment' hK hKbound x ⟨hx.1, hx.2.le⟩
      have hD : 0 ≤ D := by dsimp [D]; positivity
      exact h.trans (by nlinarith [mul_nonneg hD (show 0 ≤ 1 - (x - a) by linarith [hx.2])])
    have h := norm_image_sub_le_of_norm_deriv_le_segment' hQ hQbound (a + 1)
      (Set.right_mem_Icc.mpr (by linarith : a ≤ a + 1))
    have hdiff : Q (a + 1) - Q a = (P (a + 1) - P a) - kernel y a := by
      simp only [Q, Complex.ofReal_add, Complex.ofReal_one]
      ring
    rw [hdiff, norm_sub_rev] at h
    simpa only [add_sub_cancel_left, mul_one] using h
  have htel :
      (∑ n ∈ Finset.Icc 1 X, (P ((n : ℝ) + 1) - P n)) = P ((X : ℝ) + 1) - P 1 := by
    rw [nat_Icc_eq_Ico]
    simpa using Finset.sum_Ico_sub (fun n : ℕ => P n) (m := 1) (n := X + 1) (by omega)
  let S := ∑ n ∈ Finset.Icc 1 X, kernel y n
  let R := P ((X : ℝ) + 1) - P 1
  have herr : ‖S - R‖ ≤ 2 * (1 + |y|) := by
    calc
      ‖S - R‖ = ‖∑ n ∈ Finset.Icc 1 X, (kernel y n - (P ((n : ℝ) + 1) - P n))‖ := by
        rw [Finset.sum_sub_distrib, htel]
      _ ≤ ∑ n ∈ Finset.Icc 1 X, ‖kernel y n - (P ((n : ℝ) + 1) - P n)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 X, (1 + |y|) * ((n : ℝ)⁻¹) ^ 2 := by
        apply Finset.sum_le_sum
        intro n hn
        exact hlocal n (by exact_mod_cast (Finset.mem_Icc.mp hn).1)
      _ ≤ _ := by
        rw [← Finset.mul_sum, mul_comm 2]
        exact mul_le_mul_of_nonneg_left (inverse_square_sum X) (by positivity)
  change ‖S‖ ≤ _
  rw [show S = (S - R) + R by ring]
  have hR : ‖R‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith [hPnorm ((X : ℝ) + 1), hPnorm 1])
  exact (norm_add_le _ _).trans (by linarith)

private noncomputable def weight (n : ℤ) : ℝ := 1 / ((n : ℝ) ^ 2 + 1)

private lemma weight_nonneg (n : ℤ) : 0 ≤ weight n := by
  unfold weight
  positivity

private lemma weight_neg (n : ℤ) : weight (-n) = weight n := by
  simp [weight]

private lemma sum_symmetric_succ (f : ℤ → ℝ) (m : ℕ) :
    (∑ n ∈ Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ), f n) =
      (∑ n ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), f n) +
        f (-((m + 1 : ℕ) : ℤ)) + f ((m + 1 : ℕ) : ℤ) := by
  have hset :
      Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) =
        insert ((m + 1 : ℕ) : ℤ)
          (insert (-((m + 1 : ℕ) : ℤ)) (Finset.Icc (-(m : ℤ)) (m : ℤ))) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hleft : -((m + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(m : ℤ)) (m : ℤ) := by
    simp only [Finset.mem_Icc]
    omega
  have hright : ((m + 1 : ℕ) : ℤ) ∉
      insert (-((m + 1 : ℕ) : ℤ)) (Finset.Icc (-(m : ℤ)) (m : ℤ)) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hset, Finset.sum_insert hright, Finset.sum_insert hleft]
  ring

private lemma weight_step (m : ℕ) (hm : 1 ≤ m) :
    weight ((m + 1 : ℕ) : ℤ) ≤ (m : ℝ)⁻¹ - ((m + 1 : ℕ) : ℝ)⁻¹ := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 < (m : ℝ) := by linarith
  have hq : 0 < (m : ℝ) + 1 := by positivity
  have hr : 0 < ((m : ℝ) + 1)^2 + 1 := by positivity
  unfold weight
  push_cast
  field_simp
  nlinarith

private lemma sum_weight_sharp (m : ℕ) (hm : 1 ≤ m) :
    (∑ n ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), weight n) ≤ 4 - 2 * (m : ℝ)⁻¹ := by
  induction m, hm using Nat.le_induction with
  | base =>
    norm_num [show Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} by decide, weight,
      Finset.sum_insert]
  | succ m hm ih =>
    rw [sum_symmetric_succ, weight_neg]
    linarith [weight_step m hm]

private lemma sum_weight_le_four (m : ℕ) :
    (∑ n ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), weight n) ≤ 4 := by
  by_cases hm : m = 0
  · subst m
    norm_num [weight]
  · have h := sum_weight_sharp m (by omega)
    have hi : 0 ≤ (m : ℝ)⁻¹ := by positivity
    linarith

private lemma intervalSup_le_bound (G : ℝ → ℂ) {a b B : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Set.Icc a b, ‖G t‖ ≤ B) : intervalSup G a b ≤ B := by
  exact csSup_le (Set.Nonempty.image _ (Set.nonempty_Icc.mpr hab)) (by
    rintro _ ⟨t, ht, rfl⟩
    exact h t ht)

private lemma norm_le_intervalSup (G : ℝ → ℂ) {a b B : ℝ}
    (h : ∀ t ∈ Set.Icc a b, ‖G t‖ ≤ B) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ‖G t‖ ≤ intervalSup G a b := by
  exact le_csSup ⟨B, by rintro _ ⟨u, hu, rfl⟩; exact h u hu⟩ ⟨t, ht, rfl⟩

private lemma intervalSup_nonneg (G : ℝ → ℂ) {a b B : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Set.Icc a b, ‖G t‖ ≤ B) : 0 ≤ intervalSup G a b :=
  (norm_nonneg _).trans (norm_le_intervalSup G h (Set.left_mem_Icc.mpr hab))

private lemma cell_subset {n : ℤ} {M : ℕ}
    (hn : n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ)) :
    Set.Icc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2) ⊆
      Set.Icc (-(M : ℝ) - 1 / 2) ((M : ℝ) + 1 / 2) := by
  have hl : -(M : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
  have hr : (n : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).2
  exact Set.Icc_subset_Icc (by linarith) (by linarith)

private lemma weighted_sum_bound {g : ℤ → ℝ} {M : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), g n ≤ B) :
    (∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), weight n * g n) ≤ 4 * B := by
  calc
    _ ≤ ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), weight n * B :=
      Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (h n hn) (weight_nonneg n)
    _ = (∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), weight n) * B :=
      Finset.sum_mul .. |>.symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (sum_weight_le_four M) hB

private lemma halasz_upper (G : ℝ → ℂ) (M : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ t ∈ Set.Icc (-(M : ℝ) - 1 / 2) ((M : ℝ) + 1 / 2), ‖G t‖ ≤ B) :
    halaszL G M ≤ 2 * B := by
  apply (Real.sqrt_le_iff).2
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ 4 * B ^ 2 := by
      apply weighted_sum_bound (sq_nonneg B)
      intro n hn
      have hcell t (ht : t ∈ Set.Icc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2)) :=
        h t (cell_subset hn ht)
      exact pow_le_pow_left₀ (intervalSup_nonneg G (by linarith) hcell)
        (intervalSup_le_bound G (by linarith) hcell) 2
    _ = _ := by ring

private lemma halasz_upper_sup (G : ℝ → ℂ) (M : ℕ)
    (h : BddAbove ((fun t => ‖G t‖) '' Set.Icc (-(M : ℝ) - 1 / 2) ((M : ℝ) + 1 / 2))) :
    halaszL G M ≤ 2 * intervalSup G (-(M : ℝ) - 1 / 2) ((M : ℝ) + 1 / 2) := by
  have hb t (ht : t ∈ Set.Icc (-(M : ℝ) - 1 / 2) ((M : ℝ) + 1 / 2)) :
      ‖G t‖ ≤ intervalSup G (-(M : ℝ) - 1 / 2) ((M : ℝ) + 1 / 2) :=
    le_csSup h ⟨t, ht, rfl⟩
  have hm : 0 ≤ (M : ℝ) := by positivity
  exact halasz_upper G M _ ((norm_nonneg _).trans (hb 0 ⟨by linarith, by linarith⟩)) hb

private lemma halaszL_sq (G : ℝ → ℂ) (M : ℕ) :
    halaszL G M ^ 2 =
      ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        weight n * (intervalSup G ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2)) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun n _ => mul_nonneg (weight_nonneg n) (sq_nonneg _))

private lemma weighted_sum_split {g : ℤ → ℝ} {B D : ℝ} {K M : ℕ}
    (hK : 1 ≤ K) (hKM : K ≤ M) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hcentral : ∀ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), g n ≤ D)
    (hglobal : ∀ n, g n ≤ B) :
    (∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), weight n * g n) ≤
      4 * D + (2 * (K : ℝ)⁻¹ - 2 * (M : ℝ)⁻¹) * B := by
  induction M, hKM using Nat.le_induction with
  | base =>
    simpa only [sub_self, zero_mul, add_zero] using weighted_sum_bound hD hcentral
  | succ m hm ih =>
    rw [sum_symmetric_succ, weight_neg]
    have hl := mul_le_mul_of_nonneg_left (hglobal (-((m + 1 : ℕ) : ℤ)))
      (weight_nonneg ((m + 1 : ℕ) : ℤ))
    have hr := mul_le_mul_of_nonneg_left (hglobal ((m + 1 : ℕ) : ℤ))
      (weight_nonneg ((m + 1 : ℕ) : ℤ))
    have hw := mul_le_mul_of_nonneg_right (weight_step m (hK.trans hm)) hB
    linarith only [ih, hl, hr, hw]

private noncomputable def harmonicWeight (X : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 X, (n : ℝ)⁻¹

private lemma harmonicWeight_nonneg (X : ℕ) : 0 ≤ harmonicWeight X :=
  Finset.sum_nonneg fun n _ => by positivity

private lemma log_le_harmonicWeight (X : ℕ) : Real.log (X : ℝ) ≤ harmonicWeight X := by
  simpa only [harmonicWeight, Nat.floor_natCast, harmonic_eq_sum_Icc, Rat.cast_sum,
    Rat.cast_inv, Rat.cast_natCast] using log_le_harmonic_floor (X : ℝ) (by positivity)

private lemma twist_multiplicative (T : ℝ) :
    IsCompletelyMultiplicativeBounded (fun n : ℕ => phase T n) := by
  refine ⟨by simp [phase], ?_, fun n => (norm_phase T n).le⟩
  intro m n hm hn
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  simp only [phase, Nat.cast_mul, Real.log_mul hm' hn']
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma trunc_twist_eq (T t : ℝ) (X : ℕ) :
    truncDirichlet (fun n : ℕ => phase T n) X t =
      ∑ n ∈ Finset.Icc 1 X, kernel (T - t) n := by
  unfold truncDirichlet
  apply Finset.sum_congr rfl
  intro n _
  have he : phase (T - t) n = phase T n *
      Complex.exp (-(↑(t * Real.log (n : ℝ)) : ℂ) * Complex.I) := by
    simp only [phase, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [kernel, he, Complex.ofReal_inv]
  push_cast
  ring

private lemma trunc_twist_bound (T t : ℝ) (X : ℕ) :
    ‖truncDirichlet (fun n : ℕ => phase T n) X t‖ ≤ harmonicWeight X := by
  rw [trunc_twist_eq]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro n _
  simp [kernel, norm_phase]

private lemma trunc_twist_peak (T : ℝ) (X : ℕ) :
    ‖truncDirichlet (fun n : ℕ => phase T n) X T‖ = harmonicWeight X := by
  rw [trunc_twist_eq, sub_self]
  have he : (∑ n ∈ Finset.Icc 1 X, kernel 0 (n : ℝ)) = (harmonicWeight X : ℂ) := by
    simp [harmonicWeight, Complex.ofReal_sum, kernel, phase]
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (harmonicWeight_nonneg X)]

private lemma halasz_ratio_small (c : ℝ) (hc : 0 < c) :
    ∃ (X : ℕ) (f : ℕ → ℂ),
      3 ≤ X ∧ IsCompletelyMultiplicativeBounded f ∧
      halaszL (truncDirichlet f X) (Nat.floor ((Real.log (X : ℝ)) ^ 2) + 1) <
        c * intervalSup (truncDirichlet f X)
          (-((Real.log (X : ℝ)) ^ 2)) ((Real.log (X : ℝ)) ^ 2) := by
  obtain ⟨K, hKlarge⟩ := exists_nat_gt (4 / c ^ 2)
  have hKpos : 0 < (K : ℝ) := (by positivity : 0 < 4 / c ^ 2).trans hKlarge
  have hK : 1 ≤ K := by exact_mod_cast hKpos
  let T : ℝ := K + 2
  let D : ℝ := 4 * (K : ℝ) + 10
  have hT : 1 ≤ T := by dsimp [T]; linarith
  have hD : 0 < D := by dsimp [D]; positivity
  obtain ⟨X, hX⟩ := exists_nat_gt (max 3 (Real.exp (max T (4 * D / c))))
  have hXexp := (le_max_right (3 : ℝ) _).trans_lt hX
  have hXthree : (3 : ℝ) < X := (le_max_left _ _).trans_lt hX
  have hlog := Real.log_lt_log (Real.exp_pos _) hXexp
  rw [Real.log_exp] at hlog
  have hlogT := (le_max_left T _).trans_lt hlog
  have hlogD := (le_max_right T (4 * D / c)).trans_lt hlog
  have hlog1 : 1 ≤ Real.log (X : ℝ) := hT.trans hlogT.le
  have hlog0 : 0 ≤ Real.log (X : ℝ) := by linarith
  have hlogsquare := mul_le_mul_of_nonneg_left hlog1 hlog0
  have hTsq : T ≤ (Real.log (X : ℝ)) ^ 2 := hlogT.le.trans (by nlinarith)
  let M := Nat.floor ((Real.log (X : ℝ)) ^ 2) + 1
  have hKM : K ≤ M :=
    (Nat.le_floor ((show (K : ℝ) ≤ T by dsimp [T]; linarith).trans hTsq)).trans (by omega)
  let H := harmonicWeight X
  have hH : 0 < H := by dsimp [H]; linarith [log_le_harmonicWeight X]
  have hDH : 4 * D < c * H := by
    have h := (div_lt_iff₀ hc).mp (hlogD.trans_le (log_le_harmonicWeight X))
    simpa only [mul_comm (harmonicWeight X) c] using h
  let f (n : ℕ) := phase T n
  let G := truncDirichlet f X
  have hG (t : ℝ) : ‖G t‖ ≤ H := trunc_twist_bound T t X
  have hGpeak : ‖G T‖ = H := trunc_twist_peak T X
  have hGcentral (t : ℝ) (ht : t ∈ Set.Icc (-(K : ℝ) - 1 / 2) ((K : ℝ) + 1 / 2)) :
      ‖G t‖ ≤ D := by
    have ht' : 1 ≤ T - t := by dsimp [T]; linarith [ht.2]
    have habs : |T - t| = T - t := abs_of_nonneg (by linarith)
    have h := oscillating_harmonic_bound (T - t) (by rw [habs]; exact ht') X
    change ‖truncDirichlet f X t‖ ≤ D
    rw [trunc_twist_eq]
    refine h.trans ?_
    rw [habs]
    dsimp [T, D]
    linarith [ht.1]
  have hsq :
      halaszL G M ^ 2 ≤ 4 * D ^ 2 + (2 * (K : ℝ)⁻¹ - 2 * (M : ℝ)⁻¹) * H ^ 2 := by
    rw [halaszL_sq]
    apply weighted_sum_split hK hKM (sq_nonneg H) (sq_nonneg D)
    · intro n hn
      have hcell t (ht : t ∈ Set.Icc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2)) :=
        hGcentral t (cell_subset hn ht)
      exact pow_le_pow_left₀ (intervalSup_nonneg G (by linarith) hcell)
        (intervalSup_le_bound G (by linarith) hcell) 2
    · intro n
      have hcell t (_ : t ∈ Set.Icc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2)) := hG t
      exact pow_le_pow_left₀ (intervalSup_nonneg G (by linarith) hcell)
        (intervalSup_le_bound G (by linarith) hcell) 2
  have hsmall : 4 * D ^ 2 < (c * H) ^ 2 / 2 := by
    have h := (sq_lt_sq₀ (show 0 ≤ 4 * D by positivity) (show 0 ≤ c * H by positivity)).2 hDH
    nlinarith only [h, sq_nonneg D]
  have htail : (2 * (K : ℝ)⁻¹ - 2 * (M : ℝ)⁻¹) * H ^ 2 < c ^ 2 / 2 * H ^ 2 := by
    have hp := (div_lt_iff₀ (sq_pos_of_pos hc)).mp hKlarge
    have hq : 2 / (K : ℝ) < c ^ 2 / 2 := by
      apply (div_lt_iff₀ hKpos).2
      nlinarith only [hp]
    have hi : 0 ≤ (M : ℝ)⁻¹ := by positivity
    apply mul_lt_mul_of_pos_right _ (by positivity)
    rw [div_eq_mul_inv] at hq
    linarith
  have hL : halaszL G M < c * H := by
    apply lt_of_pow_lt_pow_left₀ 2 (show 0 ≤ c * H by positivity)
    refine hsq.trans_lt ?_
    nlinarith only [hsmall, htail]
  have hHsup : H ≤ intervalSup G (-((Real.log (X : ℝ)) ^ 2)) ((Real.log (X : ℝ)) ^ 2) := by
    rw [← hGpeak]
    exact norm_le_intervalSup G (fun t _ => hG t)
      ⟨by linarith [sq_nonneg (Real.log (X : ℝ))], hTsq⟩
  exact ⟨X, f, (by exact_mod_cast hXthree.le), twist_multiplicative T,
    hL.trans_le (mul_le_mul_of_nonneg_left hHsup hc.le)⟩

private lemma halasz_lower (G : ℝ → ℂ) (M : ℕ)
    (h : BddAbove ((fun t => ‖G t‖) '' Set.Icc (-(M : ℝ) - 1 / 2) ((M : ℝ) + 1 / 2)))
    (t : ℝ) (ht : t ∈ Set.Icc (-(M : ℝ)) (M : ℝ)) :
    ‖G t‖ / (Real.sqrt 2 * (1 + |t|)) ≤ halaszL G M := by
  obtain ⟨B, hB⟩ := h
  let n := ⌊t + 1 / 2⌋
  have hnu : (n : ℝ) ≤ t + 1 / 2 := Int.floor_le _
  have hnl : t + 1 / 2 < (n : ℝ) + 1 := Int.lt_floor_add_one _
  have hnlM : -(M : ℤ) ≤ n := Int.le_floor.mpr (by push_cast; linarith [ht.1])
  have hnuM : n ≤ (M : ℤ) := Int.lt_add_one_iff.mp (by
    exact_mod_cast (show (n : ℝ) < (M : ℝ) + 1 by linarith [ht.2]))
  have hn : n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := Finset.mem_Icc.mpr ⟨hnlM, hnuM⟩
  have hcell u (hu : u ∈ Set.Icc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2)) : ‖G u‖ ≤ B :=
    hB ⟨u, cell_subset hn hu, rfl⟩
  let V := intervalSup G ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2)
  have htV : ‖G t‖ ≤ V := norm_le_intervalSup G hcell ⟨by linarith, by linarith⟩
  have hterm : weight n * V ^ 2 ≤ halaszL G M ^ 2 := by
    rw [halaszL_sq]
    exact Finset.single_le_sum (f := fun i : ℤ =>
      weight i * (intervalSup G ((i : ℝ) - 1 / 2) ((i : ℝ) + 1 / 2)) ^ 2)
      (fun i _ => mul_nonneg (weight_nonneg i) (sq_nonneg _)) hn
  have hV : V ^ 2 ≤ halaszL G M ^ 2 * ((n : ℝ) ^ 2 + 1) := by
    have hw : weight n * V ^ 2 = V ^ 2 / ((n : ℝ) ^ 2 + 1) := by unfold weight; ring
    rw [hw] at hterm
    exact (div_le_iff₀ (by positivity)).mp hterm
  let D := Real.sqrt 2 * (1 + |t|)
  have hD : 0 < D := by dsimp [D]; positivity
  have hnabs : |(n : ℝ)| ≤ 1 + |t| :=
    abs_le.mpr ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  have hnsq := pow_le_pow_left₀ (abs_nonneg (n : ℝ)) hnabs 2
  rw [sq_abs] at hnsq
  have honesq := pow_le_pow_left₀ (by norm_num : 0 ≤ (1 : ℝ))
    (by linarith [abs_nonneg t] : 1 ≤ 1 + |t|) 2
  have hDs : (n : ℝ) ^ 2 + 1 ≤ D ^ 2 := by
    dsimp [D]
    rw [mul_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
    linarith
  apply (div_le_iff₀ hD).2
  have hL : 0 ≤ halaszL G M := Real.sqrt_nonneg _
  apply le_of_sq_le_sq _ (mul_nonneg hL hD.le)
  calc
    ‖G t‖ ^ 2 ≤ V ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htV 2
    _ ≤ halaszL G M ^ 2 * ((n : ℝ) ^ 2 + 1) := hV
    _ ≤ halaszL G M ^ 2 * D ^ 2 := mul_le_mul_of_nonneg_left hDs (sq_nonneg _)
    _ = (halaszL G M * D) ^ 2 := (mul_pow _ _ _).symm

private lemma profile_monotone (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    halaszProfile u ≤ halaszProfile v := by
  by_cases huz : u ≤ 0
  · have heq := le_antisymm huz hu
    subst u
    by_cases hvz : v ≤ 0
    · simp [halaszProfile, hvz]
    · simp only [halaszProfile, le_refl, if_true, if_neg hvz]
      exact mul_nonneg huv (by linarith [Real.log_nonpos huv hv])
  · let F (w : ℝ) := w * (1 - Real.log w)
    have hF (w : ℝ) (hw : 0 < w) : HasDerivAt F (-Real.log w) w := by
      have hd := (hasDerivAt_id w).mul ((hasDerivAt_const w (1 : ℝ)).sub
        (Real.hasDerivAt_log hw.ne'))
      convert hd using 1 <;> try rfl
      all_goals
        simp only [id_eq, one_mul, zero_sub]
        field_simp
        change -Real.log w = 1 - Real.log w + -1
        ring
    have hmono : MonotoneOn F (Set.Ioc 0 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 1)
      · exact fun w hw => (hF w hw.1).continuousAt.continuousWithinAt
      · intro w hw
        have hw' : w ∈ Set.Ioc (0 : ℝ) 1 := interior_subset hw
        exact (hF w hw'.1).differentiableAt.differentiableWithinAt
      · intro w hw
        have hw' : w ∈ Set.Ioc (0 : ℝ) 1 := interior_subset hw
        rw [(hF w hw'.1).deriv]
        exact neg_nonneg.mpr (Real.log_nonpos hw'.1.le hw'.2)
    have hup := lt_of_not_ge huz
    have hvp := hup.trans_le huv
    rw [halaszProfile, if_neg huz, halaszProfile, if_neg (not_le.mpr hvp)]
    exact hmono ⟨hup, huv.trans hv⟩ ⟨hvp, hv⟩ huv

private lemma profile_exp (m : ℝ) (_hm : 0 ≤ m) :
    halaszProfile (Real.exp (-m)) = (1 + m) * Real.exp (-m) := by
  rw [halaszProfile, if_neg (not_le.mpr (Real.exp_pos _)), Real.log_exp]
  ring

private lemma profile_bound (G : ℝ → ℂ) (M : ℕ) (x C₀ m : ℝ)
    (hx : 1 < x) (hC : 1 ≤ C₀) (hm : 0 ≤ m)
    (h : ∀ t ∈ Set.Icc (-(M : ℝ) - 1 / 2) ((M : ℝ) + 1 / 2),
      ‖G t‖ ≤ C₀ * Real.log x * Real.exp (-m)) :
    halaszProfile (min 1 (halaszL G M / Real.log x)) ≤
      2 * C₀ * (1 + m) * Real.exp (-m) := by
  let a := 2 * C₀
  let r := Real.exp (-m)
  have ha1 : 1 ≤ a := by dsimp [a]; linarith
  have ha : 0 < a := by linarith
  have hr : 0 < r := Real.exp_pos _
  have hxlog := Real.log_pos hx
  have hdiv : halaszL G M / Real.log x ≤ a * r := by
    apply (div_le_iff₀ hxlog).2
    calc
      _ ≤ 2 * (C₀ * Real.log x * r) := halasz_upper G M _ (by positivity) h
      _ = _ := by dsimp [a]; ring
  have hL : 0 ≤ halaszL G M := Real.sqrt_nonneg _
  refine (profile_monotone _ _ (le_min zero_le_one (div_nonneg hL hxlog.le))
    (min_le_min_left 1 hdiv) (min_le_left _ _)).trans ?_
  change halaszProfile (min 1 (a * r)) ≤ a * (1 + m) * r
  by_cases hcut : 1 ≤ a * r
  · rw [min_eq_left hcut, show halaszProfile 1 = 1 by norm_num [halaszProfile]]
    exact hcut.trans (by nlinarith only [mul_nonneg (mul_nonneg ha.le hr.le) hm])
  · rw [min_eq_right (le_of_not_ge hcut), halaszProfile, if_neg (not_le.mpr (mul_pos ha hr)),
      Real.log_mul ha.ne' hr.ne', show Real.log r = -m from Real.log_exp _]
    calc
      _ ≤ a * r * (1 + m) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.log_nonneg ha1]) (mul_nonneg ha.le hr.le)
      _ = _ := by ring

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_297421.main := by
  exact ⟨OMA.halasz_upper, OMA.halasz_upper_sup, OMA.halasz_lower, OMA.profile_monotone,
    OMA.profile_exp, OMA.profile_bound, OMA.halasz_ratio_small⟩
