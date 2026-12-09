import OMAStatements.S_mo_353644

namespace MO353644Proof

open Filter MeasureTheory Topology
open scoped ENNReal

private noncomputable def f (x : ℝ) : ℝ :=
  2 - Real.sin (2 * Real.pi * x) - Real.sin (2 * Real.pi * Real.sqrt 2 * x)

private noncomputable def df (x : ℝ) : ℝ :=
  -2 * Real.pi * Real.cos (2 * Real.pi * x) -
    2 * Real.pi * Real.sqrt 2 * Real.cos (2 * Real.pi * Real.sqrt 2 * x)

private noncomputable def ddf (x : ℝ) : ℝ :=
  4 * Real.pi ^ 2 * Real.sin (2 * Real.pi * x) +
    8 * Real.pi ^ 2 * Real.sin (2 * Real.pi * Real.sqrt 2 * x)

private lemma V_eq (γ x : ℝ) : OMA.S_mo_353644.V γ x = -(f x) ^ γ := rfl

private lemma f_nonneg (x : ℝ) : 0 ≤ f x := by
  unfold f
  have h1 := Real.sin_le_one (2 * Real.pi * x)
  have h2 := Real.sin_le_one (2 * Real.pi * Real.sqrt 2 * x)
  linarith

private lemma f_le_four (x : ℝ) : f x ≤ 4 := by
  unfold f
  have h1 := Real.neg_one_le_sin (2 * Real.pi * x)
  have h2 := Real.neg_one_le_sin (2 * Real.pi * Real.sqrt 2 * x)
  linarith

private lemma f_zero : f 0 = 2 := by
  simp [f]

private lemma continuous_f : Continuous f := by
  unfold f; fun_prop

private lemma continuous_ddf : Continuous ddf := by
  unfold ddf; fun_prop

private lemma hasDerivAt_f (x : ℝ) : HasDerivAt f (df x) x := by
  have h1 : HasDerivAt (fun t : ℝ => Real.sin (2 * Real.pi * t))
      (Real.cos (2 * Real.pi * x) * (2 * Real.pi)) x := by
    have hm : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
    exact hm.sin
  have h2 : HasDerivAt (fun t : ℝ => Real.sin (2 * Real.pi * Real.sqrt 2 * t))
      (Real.cos (2 * Real.pi * Real.sqrt 2 * x) * (2 * Real.pi * Real.sqrt 2)) x := by
    have hm : HasDerivAt (fun t : ℝ => 2 * Real.pi * Real.sqrt 2 * t)
        (2 * Real.pi * Real.sqrt 2) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * Real.pi * Real.sqrt 2)
    exact hm.sin
  have h3 : HasDerivAt (fun t : ℝ => 2 - Real.sin (2 * Real.pi * t) -
      Real.sin (2 * Real.pi * Real.sqrt 2 * t))
      (-(Real.cos (2 * Real.pi * x) * (2 * Real.pi)) -
        Real.cos (2 * Real.pi * Real.sqrt 2 * x) * (2 * Real.pi * Real.sqrt 2)) x :=
    (h1.const_sub (2 : ℝ)).sub h2
  have heq : -(Real.cos (2 * Real.pi * x) * (2 * Real.pi)) -
      Real.cos (2 * Real.pi * Real.sqrt 2 * x) * (2 * Real.pi * Real.sqrt 2) = df x := by
    unfold df; ring
  rw [← heq]
  exact h3

private lemma hasDerivAt_df (x : ℝ) : HasDerivAt df (ddf x) x := by
  have h1 : HasDerivAt (fun t : ℝ => Real.cos (2 * Real.pi * t))
      (-Real.sin (2 * Real.pi * x) * (2 * Real.pi)) x := by
    have hm : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
    exact hm.cos
  have h2 : HasDerivAt (fun t : ℝ => Real.cos (2 * Real.pi * Real.sqrt 2 * t))
      (-Real.sin (2 * Real.pi * Real.sqrt 2 * x) * (2 * Real.pi * Real.sqrt 2)) x := by
    have hm : HasDerivAt (fun t : ℝ => 2 * Real.pi * Real.sqrt 2 * t)
        (2 * Real.pi * Real.sqrt 2) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * Real.pi * Real.sqrt 2)
    exact hm.cos
  have h3 := (h1.const_mul (-2 * Real.pi)).sub (h2.const_mul (2 * Real.pi * Real.sqrt 2))
  have heq : -2 * Real.pi * (-Real.sin (2 * Real.pi * x) * (2 * Real.pi)) -
      2 * Real.pi * Real.sqrt 2 *
        (-Real.sin (2 * Real.pi * Real.sqrt 2 * x) * (2 * Real.pi * Real.sqrt 2)) = ddf x := by
    unfold ddf
    have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc -2 * Real.pi * (-Real.sin (2 * Real.pi * x) * (2 * Real.pi)) -
          2 * Real.pi * Real.sqrt 2 *
            (-Real.sin (2 * Real.pi * Real.sqrt 2 * x) * (2 * Real.pi * Real.sqrt 2))
        = 4 * Real.pi ^ 2 * Real.sin (2 * Real.pi * x) +
            4 * Real.pi ^ 2 * (Real.sqrt 2 * Real.sqrt 2) *
              Real.sin (2 * Real.pi * Real.sqrt 2 * x) := by ring
      _ = 4 * Real.pi ^ 2 * Real.sin (2 * Real.pi * x) +
            8 * Real.pi ^ 2 * Real.sin (2 * Real.pi * Real.sqrt 2 * x) := by rw [hs2]; ring
  rw [← heq]
  exact h3

private lemma continuous_V (γ : ℝ) (hγ : 0 < γ) : Continuous (OMA.S_mo_353644.V γ) := by
  have h : (OMA.S_mo_353644.V γ) = fun x => -((f x) ^ γ) := rfl
  rw [h]
  exact (continuous_f.rpow_const (fun _ => Or.inr (le_of_lt hγ))).neg

/-! ### Section 1: Reusable MVT, trig, and Diophantine lower bound -/

private lemma sub_le_of_hasDerivAt_le {g g' : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hg : ∀ x ∈ Set.Icc a b, HasDerivAt g (g' x) x)
    (hle : ∀ x ∈ Set.Ioo a b, g' x ≤ C) :
    g b - g a ≤ C * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hcont : ContinuousOn g (Set.Icc a b) :=
      fun x hx => (hg x hx).continuousAt.continuousWithinAt
    have hdiff : ∀ x ∈ Set.Ioo a b, HasDerivAt g (g' x) x :=
      fun x hx => hg x (Set.Ioo_subset_Icc_self hx)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hlt hcont hdiff
    have hba : 0 < b - a := sub_pos.mpr hlt
    have hcC : g' c ≤ C := hle c hc
    rwa [hslope, div_le_iff₀ hba] at hcC

private lemma sub_ge_of_hasDerivAt_ge {g g' : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hg : ∀ x ∈ Set.Icc a b, HasDerivAt g (g' x) x)
    (hge : ∀ x ∈ Set.Ioo a b, C ≤ g' x) :
    C * (b - a) ≤ g b - g a := by
  have h := sub_le_of_hasDerivAt_le (g := fun x => -g x) (g' := fun x => -g' x) (C := -C) hab
    (fun x hx => (hg x hx).neg) (fun x hx => neg_le_neg (hge x hx))
  linarith

private lemma one_sub_sin_eq_two_sin_sq (t : ℝ) (n : ℤ) :
    1 - Real.sin (2 * Real.pi * t) =
      2 * (Real.sin (Real.pi * (t - n - 1 / 4))) ^ 2 := by
  set u : ℝ := t - n - 1 / 4
  have ht : 2 * Real.pi * t = 2 * Real.pi * u + Real.pi / 2 + n * (2 * Real.pi) := by
    simp only [u]; ring
  rw [ht, Real.sin_add_int_mul_two_pi, Real.sin_add_pi_div_two]
  have h2 : 2 * Real.pi * u = 2 * (Real.pi * u) := by ring
  rw [h2, Real.cos_two_mul']
  have hsc := Real.sin_sq_add_cos_sq (Real.pi * u)
  linarith

private lemma f_eq_two_sin_sq (x : ℝ) (n m : ℤ) :
    f x = 2 * (Real.sin (Real.pi * (x - n - 1 / 4))) ^ 2 +
          2 * (Real.sin (Real.pi * (Real.sqrt 2 * x - m - 1 / 4))) ^ 2 := by
  have h1 := one_sub_sin_eq_two_sin_sq x n
  have h2 := one_sub_sin_eq_two_sin_sq (Real.sqrt 2 * x) m
  have hmul : 2 * Real.pi * (Real.sqrt 2 * x) = 2 * Real.pi * Real.sqrt 2 * x := by ring
  rw [hmul] at h2
  unfold f
  linarith

private lemma jordan_lower_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    2 * t ≤ Real.sin (Real.pi * t) := by
  rcases eq_or_lt_of_le ht0 with rfl | ht0'
  · simp
  rcases eq_or_lt_of_le ht1 with rfl | ht1'
  · have : Real.pi * (1 / 2 : ℝ) = Real.pi / 2 := by ring
    rw [this, Real.sin_pi_div_two]; norm_num
  by_contra hlt
  push Not at hlt
  let g : ℝ → ℝ := fun u => Real.sin (Real.pi * u) - 2 * u
  let g' : ℝ → ℝ := fun u => Real.pi * Real.cos (Real.pi * u) - 2
  have hdg : ∀ u, HasDerivAt g (g' u) u := by
    intro u
    have hs : HasDerivAt (fun v => Real.sin (Real.pi * v))
        (Real.cos (Real.pi * u) * Real.pi) u := by
      have hm : HasDerivAt (fun v => Real.pi * v) Real.pi u := by
        simpa using (hasDerivAt_id u).const_mul Real.pi
      exact hm.sin
    have hl : HasDerivAt (fun v => 2 * v) 2 u := by
      simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
    have heq : Real.cos (Real.pi * u) * Real.pi - 2 = g' u := by dsimp only [g']; ring
    rw [← heq]
    exact hs.sub hl
  have hcont : Continuous g := continuous_iff_continuousAt.mpr fun u => (hdg u).continuousAt
  obtain ⟨c1, hc1, hs1⟩ := exists_hasDerivAt_eq_slope g g' ht0' hcont.continuousOn
    (fun u _ => hdg u)
  obtain ⟨c2, hc2, hs2⟩ := exists_hasDerivAt_eq_slope g g' ht1' hcont.continuousOn
    (fun u _ => hdg u)
  have hg0 : g 0 = 0 := by simp [g]
  have hgh : g (1 / 2) = 0 := by
    simp only [g, show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    norm_num
  have hgt : g t < 0 := sub_neg.mpr hlt
  have h1 : g' c1 < 0 := by
    rw [hs1, hg0, sub_zero]
    exact div_neg_of_neg_of_pos hgt (by linarith)
  have h2 : 0 < g' c2 := by
    rw [hs2, hgh, zero_sub]
    exact div_pos (neg_pos.mpr hgt) (by linarith)
  have hcos : Real.cos (Real.pi * c1) < Real.cos (Real.pi * c2) := by
    dsimp only [g'] at h1 h2
    nlinarith [Real.pi_pos]
  have hanti : Real.cos (Real.pi * c2) < Real.cos (Real.pi * c1) := by
    apply Real.cos_lt_cos_of_nonneg_of_le_pi
    · exact mul_nonneg Real.pi_pos.le (le_of_lt hc1.1)
    · nlinarith [hc2.2, Real.pi_pos]
    · exact mul_lt_mul_of_pos_left (lt_trans hc1.2 hc2.1) Real.pi_pos
  linarith

private lemma jordan_lower {t : ℝ} (ht : |t| ≤ 1 / 2) :
    2 * |t| ≤ |Real.sin (Real.pi * t)| := by
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h] at ht ⊢
    have h1 := jordan_lower_nonneg h ht
    rw [abs_of_nonneg (by linarith : 0 ≤ Real.sin (Real.pi * t))]
    exact h1
  · rw [abs_of_nonpos h] at ht ⊢
    have h1 := jordan_lower_nonneg (neg_nonneg.mpr h) ht
    have h2 : Real.sin (Real.pi * (-t)) = -Real.sin (Real.pi * t) := by
      rw [mul_neg, Real.sin_neg]
    rw [h2] at h1
    rw [abs_of_nonpos (by linarith)]
    exact h1

private lemma sq_le_sq_of_abs {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ |b|) : a ^ 2 ≤ b ^ 2 := by
  nlinarith [sq_abs b, abs_nonneg b]

private lemma f_ge_eight_sq (x : ℝ) (n m : ℤ)
    (hu : |x - n - 1 / 4| ≤ 1 / 2) (hv : |Real.sqrt 2 * x - m - 1 / 4| ≤ 1 / 2) :
    8 * ((x - n - 1 / 4) ^ 2 + (Real.sqrt 2 * x - m - 1 / 4) ^ 2) ≤ f x := by
  rw [f_eq_two_sin_sq x n m]
  have hs1 := sq_le_sq_of_abs (by positivity) (jordan_lower hu)
  have hs2 := sq_le_sq_of_abs (by positivity) (jordan_lower hv)
  nlinarith [sq_abs (x - n - 1 / 4), sq_abs (Real.sqrt 2 * x - m - 1 / 4)]

private lemma sqrt_two_lt_three_halves : Real.sqrt 2 < 3 / 2 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

private lemma one_lt_sqrt_two : 1 < Real.sqrt 2 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

private lemma int_two_sq_sub_sq_mod8 (n m : ℤ) :
    (2 * (4 * n + 1) ^ 2 - (4 * m + 1) ^ 2) % 8 = 1 := by
  have h : 2 * (4 * n + 1) ^ 2 - (4 * m + 1) ^ 2 =
      8 * (4 * n ^ 2 + 2 * n - 2 * m ^ 2 - m) + 1 := by ring
  omega

private lemma int_abs_ge_one_of_mod8 {z : ℤ} (h : z % 8 = 1) : (1 : ℤ) ≤ |z| := by
  rcases le_total 0 z with hz | hz
  · rw [abs_of_nonneg hz]; omega
  · rw [abs_of_nonpos hz]; omega

private lemma int_abs_ge_seven_of_mod8 {z : ℤ} (h : z % 8 = 1) (hne : z ≠ 1) :
    (7 : ℤ) ≤ |z| := by
  rcases le_total 0 z with hz | hz
  · rw [abs_of_nonneg hz]; omega
  · rw [abs_of_nonpos hz]; omega

private lemma f_pos (x : ℝ) : 0 < f x := by
  by_contra h
  have h0 : f x = 0 := le_antisymm (not_lt.mp h) (f_nonneg x)
  set n : ℤ := round (x - 1 / 4)
  set m : ℤ := round (Real.sqrt 2 * x - 1 / 4)
  have hu : |x - n - 1 / 4| ≤ 1 / 2 := by
    have := abs_sub_round (x - 1 / 4)
    have heq : x - 1 / 4 - n = x - n - 1 / 4 := by ring
    rwa [heq] at this
  have hv : |Real.sqrt 2 * x - m - 1 / 4| ≤ 1 / 2 := by
    have := abs_sub_round (Real.sqrt 2 * x - 1 / 4)
    have heq : Real.sqrt 2 * x - 1 / 4 - m = Real.sqrt 2 * x - m - 1 / 4 := by ring
    rwa [heq] at this
  have hge := f_ge_eight_sq x n m hu hv
  rw [h0] at hge
  have hu0 : x - n - 1 / 4 = 0 := by nlinarith
  have hv0 : Real.sqrt 2 * x - m - 1 / 4 = 0 := by nlinarith
  have hx : 4 * x = 4 * (n : ℝ) + 1 := by linarith
  have hy : 4 * (Real.sqrt 2 * x) = 4 * (m : ℝ) + 1 := by linarith
  have hq : (4 * (n : ℝ) + 1) * Real.sqrt 2 = 4 * (m : ℝ) + 1 := by
    calc (4 * (n : ℝ) + 1) * Real.sqrt 2 = (4 * x) * Real.sqrt 2 := by rw [← hx]
      _ = 4 * (Real.sqrt 2 * x) := by ring
      _ = 4 * (m : ℝ) + 1 := hy
  have hsq : (2 : ℝ) * (4 * (n : ℝ) + 1) ^ 2 = (4 * (m : ℝ) + 1) ^ 2 := by
    have := congrArg (fun z => z ^ 2) hq
    simp only [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at this
    linarith
  have hsqZ : 2 * (4 * n + 1) ^ 2 - (4 * m + 1) ^ 2 = 0 := by
    have hcast : ((2 * (4 * n + 1) ^ 2 - (4 * m + 1) ^ 2 : ℤ) : ℝ) = 0 := by
      push_cast; linarith
    exact_mod_cast hcast
  have hmod := int_two_sq_sub_sq_mod8 n m
  omega

private lemma round_sub_quarter_nonneg {y : ℝ} (hy : 0 ≤ y) : (0 : ℤ) ≤ round (y - 1 / 4) := by
  have h := abs_sub_round (y - 1 / 4)
  rw [abs_le] at h
  have h1 : (-1 : ℝ) < (round (y - 1 / 4) : ℝ) := by linarith
  have h2 : (-1 : ℤ) < round (y - 1 / 4) := by exact_mod_cast h1
  omega

private lemma f_lower_general {x : ℝ} (hx : 0 ≤ x) :
    1 / (864 * (x + 1) ^ 2) ≤ f x := by
  set n : ℤ := round (x - 1 / 4)
  set m : ℤ := round (Real.sqrt 2 * x - 1 / 4)
  have hn : 0 ≤ n := round_sub_quarter_nonneg hx
  have hm : 0 ≤ m := round_sub_quarter_nonneg (by positivity)
  set u : ℝ := x - n - 1 / 4
  set v : ℝ := Real.sqrt 2 * x - m - 1 / 4
  have hu : |u| ≤ 1 / 2 := by
    have := abs_sub_round (x - 1 / 4)
    have heq : x - 1 / 4 - n = u := by simp only [u]; ring
    rwa [heq] at this
  have hv : |v| ≤ 1 / 2 := by
    have := abs_sub_round (Real.sqrt 2 * x - 1 / 4)
    have heq : Real.sqrt 2 * x - 1 / 4 - m = v := by simp only [v]; ring
    rwa [heq] at this
  have hge : 8 * (u ^ 2 + v ^ 2) ≤ f x := f_ge_eight_sq x n m hu hv
  set q : ℤ := 4 * n + 1
  set p : ℤ := 4 * m + 1
  have hq_pos : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ q)
  have hp_pos : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ p)
  have hdiff : 4 * (v - Real.sqrt 2 * u) = Real.sqrt 2 * (q : ℝ) - (p : ℝ) := by
    simp only [u, v, q, p]; push_cast; ring
  have hprod : (Real.sqrt 2 * (q : ℝ) - (p : ℝ)) * (Real.sqrt 2 * (q : ℝ) + (p : ℝ)) =
      ((2 * q ^ 2 - p ^ 2 : ℤ) : ℝ) := by
    push_cast; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hne : (1 : ℝ) ≤ |((2 * q ^ 2 - p ^ 2 : ℤ) : ℝ)| := by
    exact_mod_cast int_abs_ge_one_of_mod8 (int_two_sq_sub_sq_mod8 n m)
  have hsum_pos : 0 < Real.sqrt 2 * (q : ℝ) + (p : ℝ) := by positivity
  have hsum_le : Real.sqrt 2 * (q : ℝ) + (p : ℝ) ≤ 12 * (x + 1) := by
    have hq_le : (q : ℝ) ≤ 4 * x + 2 := by
      have := (abs_le.mp hu).1; simp only [u, q] at this ⊢; push_cast; linarith
    have hp_le : (p : ℝ) ≤ 4 * Real.sqrt 2 * x + 2 := by
      have := (abs_le.mp hv).1; simp only [v, p] at this ⊢; push_cast; linarith
    nlinarith only [hq_le, hp_le, sqrt_two_lt_three_halves, hx, Real.sqrt_nonneg 2]
  have habs_diff : 1 / (48 * (x + 1)) ≤ |v - Real.sqrt 2 * u| := by
    have h1 : 4 * |v - Real.sqrt 2 * u| * (Real.sqrt 2 * (q : ℝ) + (p : ℝ)) =
        |((2 * q ^ 2 - p ^ 2 : ℤ) : ℝ)| := by
      rw [← hprod, abs_mul, abs_of_pos hsum_pos, ← hdiff, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h2 : 1 ≤ 4 * |v - Real.sqrt 2 * u| * (12 * (x + 1)) := by
      calc (1 : ℝ) ≤ |((2 * q ^ 2 - p ^ 2 : ℤ) : ℝ)| := hne
        _ = 4 * |v - Real.sqrt 2 * u| * (Real.sqrt 2 * (q : ℝ) + (p : ℝ)) := h1.symm
        _ ≤ 4 * |v - Real.sqrt 2 * u| * (12 * (x + 1)) := by gcongr
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 48 * (x + 1))]
    linarith
  have hcs : (v - Real.sqrt 2 * u) ^ 2 ≤ 3 * (u ^ 2 + v ^ 2) := by
    have h0 : 0 ≤ (Real.sqrt 2 * v + u) ^ 2 := sq_nonneg _
    nlinarith only [h0, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsq : (1 / (48 * (x + 1))) ^ 2 ≤ (v - Real.sqrt 2 * u) ^ 2 :=
    sq_le_sq_of_abs (by positivity) habs_diff
  have h8 : 1 / (864 * (x + 1) ^ 2) = (8 / 3) * (1 / (48 * (x + 1))) ^ 2 := by
    have hx1 : (x + 1 : ℝ) ≠ 0 := by linarith
    field_simp [hx1]; ring
  rw [h8]
  linarith only [hge, hcs, hsq]

/-! ### Section 2: Explicit Pell sequence and record gap -/

private def pellPQ : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | k + 1 =>
    let pq := pellPQ k
    (17 * pq.1 + 24 * pq.2, 12 * pq.1 + 17 * pq.2)

private def pellP (k : ℕ) : ℕ := (pellPQ k).1
private def pellQ (k : ℕ) : ℕ := (pellPQ k).2

private lemma pell_props (k : ℕ) :
    2 * (pellQ k : ℤ) ^ 2 - (pellP k : ℤ) ^ 2 = 1 ∧
    pellP k % 4 = 1 ∧ pellQ k % 4 = 1 ∧
    1 ≤ pellP k ∧ 1 ≤ pellQ k := by
  induction k with
  | zero => simp [pellP, pellQ, pellPQ]
  | succ k ih =>
    rcases ih with ⟨heq, hp4, hq4, hp1, hq1⟩
    have hp_def : pellP (k + 1) = 17 * pellP k + 24 * pellQ k := rfl
    have hq_def : pellQ (k + 1) = 12 * pellP k + 17 * pellQ k := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hp_def, hq_def]; push_cast; nlinarith
    · omega
    · omega
    · omega
    · omega

private lemma pellP_le_two_pellQ (k : ℕ) : 2 * pellP k ≤ 3 * pellQ k := by
  have heq := (pell_props k).1
  have : (2 * (pellP k : ℤ)) ^ 2 ≤ (3 * (pellQ k : ℤ)) ^ 2 := by nlinarith
  nlinarith

private lemma pellQ_le_pellP (k : ℕ) : pellQ k ≤ pellP k := by
  have heq := (pell_props k).1
  have hq1 := (pell_props k).2.2.2.2
  have : ((pellQ k : ℤ)) ^ 2 ≤ ((pellP k : ℤ)) ^ 2 := by nlinarith
  nlinarith

private lemma pellQ_succ_le (k : ℕ) : pellQ (k + 1) ≤ 35 * pellQ k := by
  have hq_def : pellQ (k + 1) = 12 * pellP k + 17 * pellQ k := rfl
  have := pellP_le_two_pellQ k
  omega

private lemma pellQ_succ_ge (k : ℕ) : 29 * pellQ k ≤ pellQ (k + 1) := by
  have hq_def : pellQ (k + 1) = 12 * pellP k + 17 * pellQ k := rfl
  have := pellQ_le_pellP k
  omega

private lemma pellQ_ge_pow (k : ℕ) : 29 ^ k ≤ pellQ k := by
  induction k with
  | zero => simp [pellQ, pellPQ]
  | succ k ih =>
    calc 29 ^ (k + 1) = 29 * 29 ^ k := by ring
      _ ≤ 29 * pellQ k := by omega
      _ ≤ pellQ (k + 1) := pellQ_succ_ge k

private noncomputable def xPell (k : ℕ) : ℝ := (pellQ k : ℝ) / 4

private noncomputable def Dpell (k : ℕ) : ℝ :=
  (pellQ k : ℝ) * Real.sqrt 2 + (pellP k : ℝ)

private lemma Dpell_pos (k : ℕ) : 0 < Dpell k := by
  unfold Dpell
  have : (1 : ℝ) ≤ (pellQ k : ℝ) := by exact_mod_cast (pell_props k).2.2.2.2
  positivity

private lemma Dpell_ge_two_Q (k : ℕ) : 2 * (pellQ k : ℝ) ≤ Dpell k := by
  unfold Dpell
  have h2 : (pellQ k : ℝ) ≤ (pellP k : ℝ) := by exact_mod_cast pellQ_le_pellP k
  have hq : (0 : ℝ) ≤ (pellQ k : ℝ) := by positivity
  nlinarith [one_lt_sqrt_two]

private lemma Dpell_ge_seventy {k : ℕ} (hk : 1 ≤ k) : (70 : ℝ) ≤ Dpell k := by
  have hq : 29 ≤ pellQ k :=
    le_trans (by norm_num : 29 ≤ 29 ^ 1) (le_trans (Nat.pow_le_pow_right (by norm_num) hk)
      (pellQ_ge_pow k))
  have hp : 41 ≤ pellP k := by
    have heq := (pell_props k).1
    have hqZ : (29 : ℤ) ≤ pellQ k := by exact_mod_cast hq
    have : (40 : ℤ) ^ 2 < (pellP k : ℤ) ^ 2 := by nlinarith
    have hpZ : (41 : ℤ) ≤ pellP k := by nlinarith
    exact_mod_cast hpZ
  unfold Dpell
  have hqR : (29 : ℝ) ≤ pellQ k := by exact_mod_cast hq
  have hpR : (41 : ℝ) ≤ pellP k := by exact_mod_cast hp
  nlinarith [one_lt_sqrt_two]

private lemma tendsto_Dpell_atTop : Tendsto Dpell atTop atTop := by
  refine tendsto_atTop_mono (fun k => Dpell_ge_two_Q k) ?_
  have hpow : Tendsto (fun k : ℕ => (29 : ℝ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  refine tendsto_atTop_mono (fun k => ?_) hpow
  have h1 : (29 : ℝ) ^ k ≤ (pellQ k : ℝ) := by exact_mod_cast pellQ_ge_pow k
  linarith

private lemma f_xPell_le (k : ℕ) : f (xPell k) ≤ 2 / (Dpell k) ^ 2 := by
  have hpr := pell_props k
  set nk : ℤ := (pellQ k : ℤ) / 4
  set mk : ℤ := (pellP k : ℤ) / 4
  have hq_eq : (pellQ k : ℤ) = 4 * nk + 1 := by omega
  have hp_eq : (pellP k : ℤ) = 4 * mk + 1 := by omega
  have hu : xPell k - nk - 1 / 4 = 0 := by
    have : (pellQ k : ℝ) = 4 * (nk : ℝ) + 1 := by exact_mod_cast hq_eq
    unfold xPell; linarith
  have hv : Real.sqrt 2 * xPell k - mk - 1 / 4 = 1 / (4 * Dpell k) := by
    have hqR : (pellQ k : ℝ) = 4 * (nk : ℝ) + 1 := by exact_mod_cast hq_eq
    have hpR : (pellP k : ℝ) = 4 * (mk : ℝ) + 1 := by exact_mod_cast hp_eq
    have hprod : ((pellQ k : ℝ) * Real.sqrt 2 - (pellP k : ℝ)) * Dpell k = 1 := by
      unfold Dpell
      have h1 : (2 : ℝ) * (pellQ k : ℝ) ^ 2 - (pellP k : ℝ) ^ 2 = 1 := by exact_mod_cast hpr.1
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hD := Dpell_pos k
    have hsub : Real.sqrt 2 * xPell k - mk - 1 / 4 =
        ((pellQ k : ℝ) * Real.sqrt 2 - (pellP k : ℝ)) / 4 := by
      unfold xPell; linarith
    rw [hsub]; field_simp [hD.ne']; linarith
  rw [f_eq_two_sin_sq (xPell k) nk mk, hu, hv]
  simp only [mul_zero, Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_add]
  have hD := Dpell_pos k
  have harg : Real.pi * (1 / (4 * Dpell k)) = Real.pi / (4 * Dpell k) := by ring
  rw [harg]
  have hsin : |Real.sin (Real.pi / (4 * Dpell k))| ≤ Real.pi / (4 * Dpell k) :=
    le_trans (Real.abs_sin_le_abs) (le_of_eq (abs_of_pos (by positivity)))
  have hsq : (Real.sin (Real.pi / (4 * Dpell k))) ^ 2 ≤ (Real.pi / (4 * Dpell k)) ^ 2 :=
    by nlinarith [sq_abs (Real.sin (Real.pi / (4 * Dpell k))),
                  abs_nonneg (Real.sin (Real.pi / (4 * Dpell k)))]
  have hpi_sq : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
  calc 2 * (Real.sin (Real.pi / (4 * Dpell k))) ^ 2
      ≤ 2 * (Real.pi / (4 * Dpell k)) ^ 2 := by linarith
    _ = (Real.pi ^ 2 / 8) / (Dpell k) ^ 2 := by ring
    _ ≤ 2 / (Dpell k) ^ 2 := by gcongr; linarith

private lemma f_xPell_sub_alpha_le (k : ℕ) :
    f (xPell k - 1 / (4 * Dpell k)) ≤ (5 / 2 : ℝ) / (Dpell k) ^ 2 := by
  have hpr := pell_props k
  set nk : ℤ := (pellQ k : ℤ) / 4
  set mk : ℤ := (pellP k : ℤ) / 4
  have hq_eq : (pellQ k : ℤ) = 4 * nk + 1 := by omega
  have hp_eq : (pellP k : ℤ) = 4 * mk + 1 := by omega
  have hD := Dpell_pos k
  set α : ℝ := 1 / (4 * Dpell k)
  have hα_pos : 0 < α := by positivity
  have hu : xPell k - α - nk - 1 / 4 = -α := by
    have : (pellQ k : ℝ) = 4 * (nk : ℝ) + 1 := by exact_mod_cast hq_eq
    unfold xPell; linarith
  have hv : Real.sqrt 2 * (xPell k - α) - mk - 1 / 4 = -(Real.sqrt 2 - 1) * α := by
    have hqR : (pellQ k : ℝ) = 4 * (nk : ℝ) + 1 := by exact_mod_cast hq_eq
    have hpR : (pellP k : ℝ) = 4 * (mk : ℝ) + 1 := by exact_mod_cast hp_eq
    have hprod : ((pellQ k : ℝ) * Real.sqrt 2 - (pellP k : ℝ)) * Dpell k = 1 := by
      unfold Dpell
      have h1 : (2 : ℝ) * (pellQ k : ℝ) ^ 2 - (pellP k : ℝ) ^ 2 = 1 := by exact_mod_cast hpr.1
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have h1 : ((pellQ k : ℝ) * Real.sqrt 2 - (pellP k : ℝ)) / 4 = α := by
      simp only [α]; field_simp [hD.ne']; linarith
    unfold xPell; linarith
  rw [f_eq_two_sin_sq (xPell k - α) nk mk, hu, hv]
  have hs1 : (Real.sin (Real.pi * (-α))) ^ 2 ≤ (Real.pi * α) ^ 2 := by
    have h := Real.abs_sin_le_abs (x := Real.pi * (-α))
    have ha : |Real.pi * (-α)| = Real.pi * α := by
      rw [mul_neg, abs_neg, abs_of_pos (by positivity)]
    rw [ha] at h
    nlinarith [sq_abs (Real.sin (Real.pi * (-α))), abs_nonneg (Real.sin (Real.pi * (-α)))]
  have hs2 : (Real.sin (Real.pi * (-(Real.sqrt 2 - 1) * α))) ^ 2 ≤
      (Real.pi * ((Real.sqrt 2 - 1) * α)) ^ 2 := by
    have h := Real.abs_sin_le_abs (x := Real.pi * (-(Real.sqrt 2 - 1) * α))
    have hpos : 0 < Real.pi * ((Real.sqrt 2 - 1) * α) := by
      have := one_lt_sqrt_two; positivity
    have ha : |Real.pi * (-(Real.sqrt 2 - 1) * α)| = Real.pi * ((Real.sqrt 2 - 1) * α) := by
      have : Real.pi * (-(Real.sqrt 2 - 1) * α) = -(Real.pi * ((Real.sqrt 2 - 1) * α)) := by ring
      rw [this, abs_neg, abs_of_pos hpos]
    rw [ha] at h
    nlinarith [sq_abs (Real.sin (Real.pi * (-(Real.sqrt 2 - 1) * α))),
               abs_nonneg (Real.sin (Real.pi * (-(Real.sqrt 2 - 1) * α)))]
  have hpi_sq : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
  have hs2_sub : (Real.sqrt 2 - 1) ^ 2 < 1 / 4 := by
    nlinarith [one_lt_sqrt_two, sqrt_two_lt_three_halves]
  have hα_sq : α ^ 2 = 1 / (16 * (Dpell k) ^ 2) := by simp only [α]; ring
  have hsum : 2 * (Real.pi * α) ^ 2 + 2 * (Real.pi * ((Real.sqrt 2 - 1) * α)) ^ 2 =
      2 * Real.pi ^ 2 * (1 + (Real.sqrt 2 - 1) ^ 2) * α ^ 2 := by ring
  have hbd : 2 * Real.pi ^ 2 * (1 + (Real.sqrt 2 - 1) ^ 2) ≤ 40 := by
    nlinarith [sq_nonneg (Real.sqrt 2 - 1), sq_nonneg Real.pi]
  have hfin : 40 * α ^ 2 = (5 / 2 : ℝ) / (Dpell k) ^ 2 := by rw [hα_sq]; ring
  nlinarith [sq_nonneg α]

private lemma pell_prev_bound {k : ℕ} {p q : ℤ}
    (hq1 : 1 ≤ q) (hp1 : 1 ≤ p) (hlt : q < (pellQ k : ℤ))
    (hq4 : q % 4 = 1) (hp4 : p % 4 = 1) (heq : 2 * q ^ 2 - p ^ 2 = 1) :
    17 * q ≤ (pellQ k : ℤ) ∧ 17 * p ≤ (pellP k : ℤ) := by
  have hpr := pell_props k
  let pk : ℤ := (pellP k : ℤ)
  let qk : ℤ := (pellQ k : ℤ)
  have hkeq : 2 * qk ^ 2 - pk ^ 2 = 1 := hpr.1
  have hpk1 : 1 ≤ pk := Int.ofNat_le.mpr hpr.2.2.2.1
  have hqk1 : 1 ≤ qk := Int.ofNat_le.mpr hpr.2.2.2.2
  have hpk4 : pk % 4 = 1 := by dsimp only [pk]; omega
  have hqk4 : qk % 4 = 1 := by dsimp only [qk]; omega
  let a : ℤ := 2 * qk * q - pk * p
  let b : ℤ := pk * q - qk * p
  have hnorm : a ^ 2 - 2 * b ^ 2 = 1 := by
    dsimp only [a, b]
    have h1 : (2 * qk * q - pk * p) ^ 2 - 2 * (pk * q - qk * p) ^ 2 =
        (2 * qk ^ 2 - pk ^ 2) * (2 * q ^ 2 - p ^ 2) := by ring
    rw [h1, hkeq, heq]; norm_num
  have hb_pos : 0 < b := by
    have h1 : (qk * p) ^ 2 < (pk * q) ^ 2 := by nlinarith
    have h2 : 0 < pk * q + qk * p := by nlinarith
    dsimp only [b]; nlinarith
  have ha_pos : 0 < a := by
    have h1 : (pk * p) ^ 2 < (2 * qk * q) ^ 2 := by nlinarith
    have h2 : 0 < 2 * qk * q + pk * p := by nlinarith
    dsimp only [a]; nlinarith
  have hb4 : b % 4 = 0 := by
    dsimp only [b]
    rw [Int.sub_emod, Int.mul_emod pk q, Int.mul_emod qk p, hpk4, hqk4, hq4, hp4]
    norm_num
  have hb12 : 12 ≤ b := by
    by_contra hlt12
    have hcases : b = 4 ∨ b = 8 := by omega
    rcases hcases with hb4' | hb8'
    · rw [hb4'] at hnorm
      have ha33 : a ^ 2 = 33 := by linarith
      rcases (show a ≤ 5 ∨ 6 ≤ a by omega) with h | h <;> nlinarith
    · rw [hb8'] at hnorm
      have ha129 : a ^ 2 = 129 := by linarith
      rcases (show a ≤ 11 ∨ 12 ≤ a by omega) with h | h <;> nlinarith
  have ha17 : 17 ≤ a := by
    have : 16 ^ 2 < a ^ 2 := by nlinarith only [hnorm, hb12]
    nlinarith only [this, ha_pos]
  have hqk_id : qk = a * q + b * p := by
    dsimp only [a, b]
    have : (2 * qk * q - pk * p) * q + (pk * q - qk * p) * p = qk * (2 * q ^ 2 - p ^ 2) := by ring
    rw [this, heq]; ring
  have hpk_id : pk = a * p + 2 * b * q := by
    dsimp only [a, b]
    have : (2 * qk * q - pk * p) * p + 2 * (pk * q - qk * p) * q =
        pk * (2 * q ^ 2 - p ^ 2) := by ring
    rw [this, heq]; ring
  exact ⟨by nlinarith only [hqk_id, ha17, hb12, hq1, hp1],
         by nlinarith only [hpk_id, ha17, hb12, hq1, hp1]⟩

private lemma f_ge_six_div_Dpell_sq {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ xPell k - 1 / 4) :
    6 / (Dpell k) ^ 2 ≤ f x := by
  have hD70 := Dpell_ge_seventy hk
  have hDpos := Dpell_pos k
  set nk : ℤ := (pellQ k : ℤ) / 4
  have hq_eq : (pellQ k : ℤ) = 4 * nk + 1 := by
    have := (pell_props k).2.2.1; omega
  have hqR : xPell k = (nk : ℝ) + 1 / 4 := by
    have : (pellQ k : ℝ) = 4 * (nk : ℝ) + 1 := by exact_mod_cast hq_eq
    unfold xPell; linarith
  by_cases hmid : xPell k - 3 / 4 ≤ x
  · set t : ℝ := xPell k - x
    have ht1 : 1 / 4 ≤ t := by simp only [t]; linarith
    have ht2 : t ≤ 3 / 4 := by simp only [t]; linarith
    have hsin : Real.sin (2 * Real.pi * x) = Real.cos (2 * Real.pi * t) := by
      have hx_eq : 2 * Real.pi * x = -(2 * Real.pi * t) + Real.pi / 2 + nk * (2 * Real.pi) := by
        have htx : x = (nk : ℝ) + 1 / 4 - t := by simp only [t]; linarith
        rw [htx]; ring
      rw [hx_eq, Real.sin_add_int_mul_two_pi, Real.sin_add_pi_div_two, Real.cos_neg]
    have hcos : Real.cos (2 * Real.pi * t) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le
        (by nlinarith [ht1, Real.pi_pos]) (by nlinarith [ht2, Real.pi_pos])
    have hfx : 1 ≤ f x := by
      unfold f; linarith [Real.sin_le_one (2 * Real.pi * Real.sqrt 2 * x)]
    have h6 : 6 / (Dpell k) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    linarith
  · push Not at hmid
    set n : ℤ := round (x - 1 / 4)
    set m : ℤ := round (Real.sqrt 2 * x - 1 / 4)
    have hn : 0 ≤ n := round_sub_quarter_nonneg hx0
    have hm : 0 ≤ m := round_sub_quarter_nonneg (by positivity)
    set u : ℝ := x - n - 1 / 4
    set v : ℝ := Real.sqrt 2 * x - m - 1 / 4
    have hu : |u| ≤ 1 / 2 := by
      have := abs_sub_round (x - 1 / 4)
      have heq : x - 1 / 4 - n = u := by simp only [u]; ring
      rwa [heq] at this
    have hv : |v| ≤ 1 / 2 := by
      have := abs_sub_round (Real.sqrt 2 * x - 1 / 4)
      have heq : Real.sqrt 2 * x - 1 / 4 - m = v := by simp only [v]; ring
      rwa [heq] at this
    have hge : 8 * (u ^ 2 + v ^ 2) ≤ f x := f_ge_eight_sq x n m hu hv
    have hn_lt : n < nk := by
      have := (abs_le.mp hu).1
      have hR : (n : ℝ) < (nk : ℝ) := by simp only [u] at this; linarith
      exact_mod_cast hR
    set q : ℤ := 4 * n + 1
    set p : ℤ := 4 * m + 1
    have hq1 : 1 ≤ q := by omega
    have hp1 : 1 ≤ p := by omega
    have hq_lt : q < (pellQ k : ℤ) := by omega
    have hq_le4 : q ≤ (pellQ k : ℤ) - 4 := by omega
    have hdiff : 4 * (v - Real.sqrt 2 * u) = Real.sqrt 2 * (q : ℝ) - (p : ℝ) := by
      simp only [u, v, q, p]; push_cast; ring
    have hprod : (Real.sqrt 2 * (q : ℝ) - (p : ℝ)) * (Real.sqrt 2 * (q : ℝ) + (p : ℝ)) =
        ((2 * q ^ 2 - p ^ 2 : ℤ) : ℝ) := by
      push_cast; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hsum_pos : 0 < Real.sqrt 2 * (q : ℝ) + (p : ℝ) := by
      have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
      have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
      positivity
    have hcs : (v - Real.sqrt 2 * u) ^ 2 ≤ 3 * (u ^ 2 + v ^ 2) := by
      have h0 : 0 ≤ (Real.sqrt 2 * v + u) ^ 2 := sq_nonneg _
      nlinarith only [h0, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hm_abs : 4 * |v - Real.sqrt 2 * u| * (Real.sqrt 2 * (q : ℝ) + (p : ℝ)) =
        |((2 * q ^ 2 - p ^ 2 : ℤ) : ℝ)| := by
      rw [← hprod, abs_mul, abs_of_pos hsum_pos, ← hdiff, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    by_cases h1 : 2 * q ^ 2 - p ^ 2 = 1
    · have ⟨hbq, hbp⟩ := pell_prev_bound hq1 hp1 hq_lt (by omega) (by omega) h1
      have hsum_le : Real.sqrt 2 * (q : ℝ) + (p : ℝ) ≤ Dpell k / 17 := by
        have hqR : 17 * (q : ℝ) ≤ (pellQ k : ℝ) := by exact_mod_cast hbq
        have hpR : 17 * (p : ℝ) ≤ (pellP k : ℝ) := by exact_mod_cast hbp
        unfold Dpell; nlinarith only [hqR, hpR, Real.sqrt_nonneg 2]
      have habs : 17 / (4 * Dpell k) ≤ |v - Real.sqrt 2 * u| := by
        have hm1 : 4 * |v - Real.sqrt 2 * u| * (Real.sqrt 2 * (q : ℝ) + (p : ℝ)) = 1 := by
          rw [hm_abs, h1]; norm_num
        have hm2 : 1 ≤ 4 * |v - Real.sqrt 2 * u| * (Dpell k / 17) := by
          calc (1 : ℝ) = 4 * |v - Real.sqrt 2 * u| * (Real.sqrt 2 * (q : ℝ) + (p : ℝ)) := hm1.symm
            _ ≤ 4 * |v - Real.sqrt 2 * u| * (Dpell k / 17) := by gcongr
        rw [div_le_iff₀ (by positivity)]; linarith only [hm2]
      have hsq := sq_le_sq_of_abs (by positivity) habs
      have hcoef : 6 / (Dpell k) ^ 2 ≤ (8 / 3) * (17 / (4 * Dpell k)) ^ 2 := by
        have : (8 / 3 : ℝ) * (17 / (4 * Dpell k)) ^ 2 = (289 / 6) / (Dpell k) ^ 2 := by ring
        rw [this]; gcongr; norm_num
      linarith only [hge, hcs, hsq, hcoef]
    · have h7 : (7 : ℝ) ≤ |((2 * q ^ 2 - p ^ 2 : ℤ) : ℝ)| := by
        exact_mod_cast int_abs_ge_seven_of_mod8 (int_two_sq_sub_sq_mod8 n m) h1
      have hsum_le : Real.sqrt 2 * (q : ℝ) + (p : ℝ) ≤ Dpell k := by
        have hqle : (q : ℝ) ≤ (pellQ k : ℝ) - 4 := by exact_mod_cast hq_le4
        have hpk_ge : (pellQ k : ℝ) * Real.sqrt 2 - 1 ≤ (pellP k : ℝ) := by
          have hprod2 : ((pellQ k : ℝ) * Real.sqrt 2 - (pellP k : ℝ)) * Dpell k = 1 := by
            unfold Dpell
            have h1' : (2 : ℝ) * (pellQ k : ℝ) ^ 2 - (pellP k : ℝ) ^ 2 = 1 := by
              exact_mod_cast (pell_props k).1
            nlinarith only [h1', Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          nlinarith only [hprod2, hD70]
        have hple : (p : ℝ) ≤ (pellP k : ℝ) + 1 := by
          have hv1 : -(1 / 2 : ℝ) ≤ v := (abs_le.mp hv).1
          have hp_eq : (p : ℝ) = 4 * Real.sqrt 2 * x - 4 * v := by
            simp only [v, p]; push_cast; ring
          have hx_lt : 4 * x < (pellQ k : ℝ) - 3 := by unfold xPell at hmid; linarith only [hmid]
          nlinarith only [hv1, hp_eq, hx_lt, hpk_ge, one_lt_sqrt_two]
        unfold Dpell; nlinarith only [hqle, hple, one_lt_sqrt_two]
      have habs : 7 / (4 * Dpell k) ≤ |v - Real.sqrt 2 * u| := by
        have hm2 : 7 ≤ 4 * |v - Real.sqrt 2 * u| * Dpell k := by
          calc (7 : ℝ) ≤ |((2 * q ^ 2 - p ^ 2 : ℤ) : ℝ)| := h7
            _ = 4 * |v - Real.sqrt 2 * u| * (Real.sqrt 2 * (q : ℝ) + (p : ℝ)) := hm_abs.symm
            _ ≤ 4 * |v - Real.sqrt 2 * u| * Dpell k := by gcongr
        rw [div_le_iff₀ (by positivity)]; linarith only [hm2]
      have hsq := sq_le_sq_of_abs (by positivity) habs
      have hcoef : 6 / (Dpell k) ^ 2 ≤ (8 / 3) * (7 / (4 * Dpell k)) ^ 2 := by
        have : (8 / 3 : ℝ) * (7 / (4 * Dpell k)) ^ 2 = (49 / 6) / (Dpell k) ^ 2 := by ring
        rw [this]; gcongr; norm_num
      linarith only [hge, hcs, hsq, hcoef]

/-! ### Section 3: Properties and Θ(|r|^{-1/(2γ)}) bounds for `a γ r` -/

private lemma exists_xPell_f_lt {δ : ℝ} (hδ : 0 < δ) : ∃ k : ℕ, f (xPell k) < δ := by
  have ht : Tendsto (fun k => 2 / (Dpell k) ^ 2) atTop (𝓝 (0 : ℝ)) := by
    have hsq : Tendsto (fun k => (Dpell k) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_Dpell_atTop
    simpa using tendsto_const_nhds.div_atTop hsq
  obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds hδ)).exists
  exact ⟨k, lt_of_le_of_lt (f_xPell_le k) hk⟩

private lemma a_props {γ r : ℝ} (hγ : 0 < γ) (hr0 : -(2 : ℝ) ^ γ < r) (hr1 : r < 0) :
    0 < OMA.S_mo_353644.a γ r ∧
    OMA.S_mo_353644.V γ (OMA.S_mo_353644.a γ r) = r ∧
    ∀ x : ℝ, 0 ≤ x → x < OMA.S_mo_353644.a γ r → OMA.S_mo_353644.V γ x < r := by
  set S : Set ℝ := {x : ℝ | 0 < x ∧ OMA.S_mo_353644.V γ x = r}
  set S0 : Set ℝ := {x : ℝ | 0 ≤ x ∧ OMA.S_mo_353644.V γ x = r}
  have hV0 : OMA.S_mo_353644.V γ 0 < r := by rw [V_eq, f_zero]; linarith
  have hS_eq : S = S0 := by
    ext x
    change (0 < x ∧ OMA.S_mo_353644.V γ x = r) ↔ (0 ≤ x ∧ OMA.S_mo_353644.V γ x = r)
    constructor
    · rintro ⟨hx, hv⟩; exact ⟨le_of_lt hx, hv⟩
    · rintro ⟨hx, hv⟩
      refine ⟨lt_of_le_of_ne hx ?_, hv⟩
      intro h0; rw [h0, hv] at hV0; exact lt_irrefl _ hV0
  have hS_ne : S.Nonempty := by
    have hδ : 0 < (-r) ^ (1 / γ) := Real.rpow_pos_of_pos (by linarith) _
    obtain ⟨k, hk⟩ := exists_xPell_f_lt hδ
    have hVk : r < OMA.S_mo_353644.V γ (xPell k) := by
      rw [V_eq]
      have h1 : (f (xPell k)) ^ γ < ((-r) ^ (1 / γ)) ^ γ :=
        Real.rpow_lt_rpow (f_nonneg _) hk hγ
      rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hγ.ne', Real.rpow_one] at h1
      linarith
    obtain ⟨x, hxI, hVx⟩ := intermediate_value_Icc
      (show (0 : ℝ) ≤ xPell k by unfold xPell; positivity)
      (continuous_V γ hγ).continuousOn ⟨le_of_lt hV0, le_of_lt hVk⟩
    have hxS0 : x ∈ S0 := ⟨hxI.1, hVx⟩
    rw [← hS_eq] at hxS0
    exact ⟨x, hxS0⟩
  have hS_closed : IsClosed S := by
    rw [hS_eq]
    exact isClosed_Ici.inter (isClosed_eq (continuous_V γ hγ) continuous_const)
  have hS_bdd : BddBelow S := ⟨0, fun x hx => le_of_lt hx.1⟩
  have hmem_a : OMA.S_mo_353644.a γ r ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  refine ⟨hmem_a.1, hmem_a.2, ?_⟩
  intro x hx0 hxa
  by_contra hge
  push Not at hge
  have hne : OMA.S_mo_353644.V γ x ≠ r := by
    intro heq
    have hxS : x ∈ S := by rw [hS_eq]; exact ⟨hx0, heq⟩
    have hle : OMA.S_mo_353644.a γ r ≤ x := csInf_le hS_bdd hxS
    linarith
  have hgt : r < OMA.S_mo_353644.V γ x := lt_of_le_of_ne hge hne.symm
  obtain ⟨y, hyI, hVy⟩ := intermediate_value_Icc hx0 (continuous_V γ hγ).continuousOn
    ⟨le_of_lt hV0, le_of_lt hgt⟩
  have hyS : y ∈ S := by rw [hS_eq]; exact ⟨hyI.1, hVy⟩
  have hle : OMA.S_mo_353644.a γ r ≤ y := csInf_le hS_bdd hyS
  linarith [hyI.2]

private lemma a_bounds {γ : ℝ} (hγ0 : 0 < γ) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧
      ∀ᶠ r in 𝓝[<] (0 : ℝ),
        0 < OMA.S_mo_353644.a γ r ∧
        OMA.S_mo_353644.V γ (OMA.S_mo_353644.a γ r) = r ∧
        c₀ * |r| ^ (-(1 : ℝ) / (2 * γ)) ≤ OMA.S_mo_353644.a γ r ∧
        OMA.S_mo_353644.a γ r ≤ C₀ * |r| ^ (-(1 : ℝ) / (2 * γ)) := by
  refine ⟨1 / 60, 10, by norm_num, by norm_num, ?_⟩
  have h2γ : (1 : ℝ) < (2 : ℝ) ^ γ := Real.one_lt_rpow (by norm_num) hγ0
  set rmax : ℝ := min (1 / 2) ((1 / 3600 : ℝ) ^ γ)
  have hrmax_pos : 0 < rmax := lt_min (by norm_num) (Real.rpow_pos_of_pos (by norm_num) γ)
  filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr hrmax_pos)] with r ⟨hr_lo, hr_hi⟩
  have hr_gt2 : -(2 : ℝ) ^ γ < r := by
    have : rmax ≤ 1 / 2 := min_le_left _ _
    linarith
  have ⟨ha_pos, hVa, _⟩ := a_props hγ0 hr_gt2 hr_hi
  have habsr : |r| = -r := abs_of_neg hr_hi
  have habsr_pos : 0 < |r| := abs_pos.mpr hr_hi.ne
  set δ : ℝ := |r| ^ (1 / γ)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos habsr_pos _
  have hpow_eq : (|r| ^ (-(1 : ℝ) / (2 * γ))) ^ 2 * δ = 1 := by
    simp only [δ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul habsr_pos.le, ← Real.rpow_add habsr_pos]
    have hexp : -(1 : ℝ) / (2 * γ) * (2 : ℕ) + 1 / γ = 0 := by
      push_cast; field_simp [hγ0.ne']; ring
    rw [hexp, Real.rpow_zero]
  have hδ_lt : δ < 1 / 3600 := by
    have hr_lt : |r| < (1 / 3600 : ℝ) ^ γ := by
      have : rmax ≤ (1 / 3600 : ℝ) ^ γ := min_le_right _ _
      linarith
    calc δ = |r| ^ (1 / γ) := rfl
      _ < ((1 / 3600 : ℝ) ^ γ) ^ (1 / γ) :=
          Real.rpow_lt_rpow habsr_pos.le hr_lt (by positivity)
      _ = 1 / 3600 := by
          rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel hγ0.ne', Real.rpow_one]
  refine ⟨ha_pos, hVa, ?_, ?_⟩
  · have hfa : f (OMA.S_mo_353644.a γ r) = δ := by
      have h1 : (f (OMA.S_mo_353644.a γ r)) ^ γ = |r| := by rw [V_eq] at hVa; linarith
      calc f (OMA.S_mo_353644.a γ r)
          = ((f (OMA.S_mo_353644.a γ r)) ^ γ) ^ (1 / γ) := by
              rw [← Real.rpow_mul (f_nonneg _), mul_one_div_cancel hγ0.ne', Real.rpow_one]
        _ = δ := by rw [h1]
    have hlow := f_lower_general (le_of_lt ha_pos)
    rw [hfa] at hlow
    have hsq_ge : (|r| ^ (-(1 : ℝ) / (2 * γ))) ^ 2 ≤ 864 * (OMA.S_mo_353644.a γ r + 1) ^ 2 := by
      rw [div_le_iff₀ (by positivity)] at hlow
      nlinarith only [hlow, hpow_eq, sq_nonneg (|r| ^ (-(1 : ℝ) / (2 * γ)))]
    have hlin : (1 / 30 : ℝ) * |r| ^ (-(1 : ℝ) / (2 * γ)) ≤ OMA.S_mo_353644.a γ r + 1 := by
      have hpos1 : 0 ≤ (1 / 30 : ℝ) * |r| ^ (-(1 : ℝ) / (2 * γ)) := by positivity
      have hpos2 : 0 ≤ OMA.S_mo_353644.a γ r + 1 := by linarith
      nlinarith only [hsq_ge, hpos1, hpos2]
    have hbig : (2 : ℝ) ≤ (1 / 30 : ℝ) * |r| ^ (-(1 : ℝ) / (2 * γ)) := by
      have h2 : (3600 : ℝ) ≤ (|r| ^ (-(1 : ℝ) / (2 * γ))) ^ 2 := by
        nlinarith only [hpow_eq, hδ_lt, hδ_pos]
      have hpos3 : 0 ≤ |r| ^ (-(1 : ℝ) / (2 * γ)) := by positivity
      nlinarith only [h2, hpos3]
    linarith only [hlin, hbig]
  · have hex : ∃ k : ℕ, f (xPell k) ≤ δ := by
      obtain ⟨k, hk⟩ := exists_xPell_f_lt hδ_pos; exact ⟨k, le_of_lt hk⟩
    classical
    let k : ℕ := Nat.find hex
    have hk_le : f (xPell k) ≤ δ := Nat.find_spec hex
    have hk_pos : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0] at hk_le
      have hx0 : xPell 0 = 1 / 4 := by simp [xPell, pellQ, pellPQ]
      rw [hx0] at hk_le
      have := f_lower_general (x := 1 / 4) (by norm_num)
      nlinarith
    have hprev : δ < f (xPell (k - 1)) := by
      have := Nat.find_min hex (show k - 1 < k by omega)
      push Not at this; exact this
    have ha_le_xk : OMA.S_mo_353644.a γ r ≤ xPell k := by
      have hVk : r ≤ OMA.S_mo_353644.V γ (xPell k) := by
        rw [V_eq]
        have h1 := Real.rpow_le_rpow (f_nonneg _) hk_le hγ0.le
        have hδγ : δ ^ γ = |r| := by
          simp only [δ]
          rw [← Real.rpow_mul habsr_pos.le, one_div_mul_cancel hγ0.ne', Real.rpow_one]
        rw [hδγ, habsr] at h1; linarith
      have hV0 : OMA.S_mo_353644.V γ 0 ≤ r := by rw [V_eq, f_zero]; linarith
      obtain ⟨y, hyI, hVy⟩ := intermediate_value_Icc
        (show (0 : ℝ) ≤ xPell k by unfold xPell; positivity)
        (continuous_V γ hγ0).continuousOn ⟨hV0, hVk⟩
      have hy_pos : 0 < y := by
        refine lt_of_le_of_ne hyI.1 ?_
        intro hy0; rw [← hy0, V_eq, f_zero] at hVy; linarith
      have hbdd : BddBelow {x : ℝ | 0 < x ∧ OMA.S_mo_353644.V γ x = r} :=
        ⟨0, fun x hx => le_of_lt hx.1⟩
      exact le_trans (csInf_le hbdd ⟨hy_pos, hVy⟩) hyI.2
    have hprev_le : f (xPell (k - 1)) ≤ 1 / (2 * (pellQ (k - 1) : ℝ) ^ 2) := by
      have h2 := Dpell_ge_two_Q (k - 1)
      have hqpos : (0 : ℝ) < (pellQ (k - 1) : ℝ) := by
        exact_mod_cast (pell_props (k - 1)).2.2.2.2
      have hsq : 4 * (pellQ (k - 1) : ℝ) ^ 2 ≤ (Dpell (k - 1)) ^ 2 := by nlinarith
      calc f (xPell (k - 1)) ≤ 2 / (Dpell (k - 1)) ^ 2 := f_xPell_le (k - 1)
        _ ≤ 2 / (4 * (pellQ (k - 1) : ℝ) ^ 2) := by gcongr
        _ = 1 / (2 * (pellQ (k - 1) : ℝ) ^ 2) := by ring
    have hδ_bound : 2 * (pellQ (k - 1) : ℝ) ^ 2 * δ ≤ 1 := by
      have hqpos : (0 : ℝ) < 2 * (pellQ (k - 1) : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (pellQ (k - 1) : ℝ) := by exact_mod_cast (pell_props (k - 1)).2.2.2.2
        positivity
      have hlt : δ ≤ 1 / (2 * (pellQ (k - 1) : ℝ) ^ 2) := le_trans (le_of_lt hprev) hprev_le
      rw [le_div_iff₀ hqpos] at hlt; linarith
    have hq_succ : (pellQ k : ℝ) ≤ 35 * (pellQ (k - 1) : ℝ) := by
      have h1 : pellQ ((k - 1) + 1) ≤ 35 * pellQ (k - 1) := pellQ_succ_le (k - 1)
      rw [show (k - 1) + 1 = k by omega] at h1
      exact_mod_cast h1
    have hxk_sq : (xPell k) ^ 2 ≤ (10 * |r| ^ (-(1 : ℝ) / (2 * γ))) ^ 2 := by
      have h1 : (pellQ (k - 1) : ℝ) ^ 2 ≤ (1 / 2 : ℝ) * (|r| ^ (-(1 : ℝ) / (2 * γ))) ^ 2 := by
        nlinarith only [hδ_bound, hpow_eq, hδ_pos]
      have h2 : (xPell k) ^ 2 ≤ (35 / 4 : ℝ) ^ 2 * (pellQ (k - 1) : ℝ) ^ 2 := by
        unfold xPell
        have hq0 : (0 : ℝ) ≤ (pellQ k : ℝ) := by positivity
        nlinarith only [hq_succ, hq0]
      nlinarith only [h1, h2]
    have hx_nonneg : 0 ≤ xPell k := by unfold xPell; positivity
    have hr_nonneg : 0 ≤ 10 * |r| ^ (-(1 : ℝ) / (2 * γ)) := by positivity
    exact le_trans ha_le_xk (by nlinarith only [hxk_sq, hx_nonneg, hr_nonneg])

/-! ### Section 4: Universal lower bound on `s γ r` -/

private lemma s_lower_bound {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ᶠ r in 𝓝[<] (0 : ℝ),
        ENNReal.ofReal (c₁ * |r| ^ (-(1 : ℝ) / (2 * γ))) ≤ OMA.S_mo_353644.s γ r := by
  obtain ⟨c₀, _, hc₀, _, h_ev⟩ := a_bounds hγ0
  refine ⟨c₀ / 4, by positivity, ?_⟩
  filter_upwards [h_ev, Ioo_mem_nhdsLT (show -(1 : ℝ) < 0 by norm_num)] with r
    ⟨_, _, ha_lo, _⟩ ⟨hr_lo, hr_hi⟩
  have hr2 : -(2 : ℝ) ^ γ < r := by
    have : (1 : ℝ) < (2 : ℝ) ^ γ := Real.one_lt_rpow (by norm_num) hγ0
    linarith
  have ⟨_, _, hlt_a⟩ := a_props hγ0 hr2 hr_hi
  have h2_le : ∀ x ∈ Set.Ioo (0 : ℝ) (OMA.S_mo_353644.a γ r),
      ENNReal.ofReal (1 / 4 : ℝ) ≤
        ENNReal.ofReal (1 / Real.sqrt (2 * (r - OMA.S_mo_353644.V γ x))) := by
    intro x hx
    apply ENNReal.ofReal_le_ofReal
    have hfg : (f x) ^ γ ≤ 4 := by
      calc (f x) ^ γ ≤ (4 : ℝ) ^ γ := Real.rpow_le_rpow (f_nonneg x) (f_le_four x) hγ0.le
        _ ≤ (4 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hγ1
        _ = 4 := Real.rpow_one 4
    have hsub : 2 * (r - OMA.S_mo_353644.V γ x) ≤ 16 := by rw [V_eq]; linarith
    have hsqrt_le : Real.sqrt (2 * (r - OMA.S_mo_353644.V γ x)) ≤ 4 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith
    have hpos : 0 < 2 * (r - OMA.S_mo_353644.V γ x) := by
      linarith [hlt_a x (le_of_lt hx.1) hx.2]
    have hsp : 0 < Real.sqrt (2 * (r - OMA.S_mo_353644.V γ x)) := Real.sqrt_pos.mpr hpos
    rw [div_le_div_iff₀ (by norm_num) hsp]
    linarith
  have hmono : ∫⁻ _ in Set.Ioo (0 : ℝ) (OMA.S_mo_353644.a γ r), ENNReal.ofReal (1 / 4 : ℝ) ≤
      OMA.S_mo_353644.s γ r := by
    unfold OMA.S_mo_353644.s
    exact lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall h2_le))
  rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul (by norm_num)] at hmono
  exact le_trans (ENNReal.ofReal_le_ofReal (by linarith)) hmono

/-! ### Section 5: Elementary integral & summation lemmas -/

private lemma measurable_f_rpow_neg (γ : ℝ) :
    Measurable (fun x : ℝ => ENNReal.ofReal ((f x) ^ (-γ / 2))) :=
  (continuous_f.rpow_const (fun x => Or.inl (f_pos x).ne')).measurable.ennreal_ofReal

private lemma lintegral_biUnion_finset_le {ι : Type*} (s : Finset ι) (t : ι → Set ℝ)
    (g : ℝ → ℝ≥0∞) :
    ∫⁻ x in ⋃ i ∈ s, t i, g x ≤ ∑ i ∈ s, ∫⁻ x in t i, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact le_trans (MeasureTheory.lintegral_union_le _ _ _) (add_le_add le_rfl ih)

private lemma lintegral_Ico_le_Ioo (a b : ℝ) (g : ℝ → ℝ≥0∞) :
    ∫⁻ x in Set.Ico a b, g x ≤ ∫⁻ x in Set.Ioo a b, g x := by
  have hsub : Set.Ico a b ⊆ Set.Ioo a b ∪ ({a} : Set ℝ) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hlt
    · exact Or.inr rfl
    · exact Or.inl ⟨hlt, hx.2⟩
  calc ∫⁻ x in Set.Ico a b, g x
      ≤ (∫⁻ x in Set.Ioo a b, g x) + ∫⁻ x in ({a} : Set ℝ), g x :=
        le_trans (MeasureTheory.lintegral_mono_set hsub) (MeasureTheory.lintegral_union_le _ _ _)
    _ = ∫⁻ x in Set.Ioo a b, g x := by simp

private lemma setLIntegral_Ioo_eq_ofReal_integral {b c : ℝ} (hbc : b ≤ c) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Icc b c)) (hg_nn : ∀ x ∈ Set.Icc b c, 0 ≤ g x) :
    ∫⁻ x in Set.Ioo b c, ENNReal.ofReal (g x) = ENNReal.ofReal (∫ x in b..c, g x) := by
  rw [intervalIntegral.integral_of_le hbc]
  have hint : IntegrableOn g (Set.Ioc b c) :=
    (hg_cont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hae : 0 ≤ᵐ[volume.restrict (Set.Ioc b c)] g :=
    (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx =>
      hg_nn x (Set.Ioc_subset_Icc_self hx))
  rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hae]
  rw [MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc]

private lemma setLIntegral_Ioo_inv_sqrt_le {b c : ℝ} (hbc : b < c) :
    ∫⁻ x in Set.Ioo b c, ENNReal.ofReal (1 / Real.sqrt (c - x)) ≤
      ENNReal.ofReal (2 * Real.sqrt (c - b)) := by
  let F : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (1 / Real.sqrt (c - x))
  have hFm : Measurable F := by fun_prop
  let u : ℕ → ℝ := fun n => c - (c - b) / ((n : ℝ) + 2)
  have hu_lt : ∀ n : ℕ, b < u n ∧ u n < c := by
    intro n
    have hcb : 0 < c - b := sub_pos.mpr hbc
    have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv_pos : 0 < (c - b) / ((n : ℝ) + 2) := div_pos hcb (by linarith)
    have hdiv_lt : (c - b) / ((n : ℝ) + 2) < c - b := by
      rw [div_lt_iff₀ (by linarith)]; nlinarith
    exact ⟨by dsimp only [u]; linarith, by dsimp only [u]; linarith⟩
  have hIoo_eq : Set.Ioo b c = ⋃ n : ℕ, Set.Ioo b (u n) := by
    ext x
    simp only [Set.mem_Ioo, Set.mem_iUnion]
    constructor
    · rintro ⟨hxb, hxc⟩
      have hpos : 0 < c - x := sub_pos.mpr hxc
      obtain ⟨n, hn⟩ := exists_nat_gt ((c - b) / (c - x))
      refine ⟨n, hxb, ?_⟩
      dsimp only [u]
      have h1 : (c - b) / ((n : ℝ) + 2) < c - x := by
        rw [div_lt_iff₀ (by positivity)]
        have : (c - b) / (c - x) < (n : ℝ) + 2 := by linarith
        rwa [div_lt_iff₀ hpos, mul_comm] at this
      linarith
    · rintro ⟨n, hxb, hxu⟩; exact ⟨hxb, lt_trans hxu (hu_lt n).2⟩
  have hmono_ind : Monotone (fun n : ℕ => (Set.Ioo b (u n)).indicator F) := by
    intro m n hmn x
    apply Set.indicator_le_indicator_of_subset
    · apply Set.Ioo_subset_Ioo_right
      dsimp only [u]
      have hle : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
      have := div_le_div_of_nonneg_left (sub_nonneg.mpr hbc.le)
        (by positivity : (0 : ℝ) < (m : ℝ) + 2) hle
      linarith
    · exact fun _ => bot_le
  have hsup_eq : (Set.Ioo b c).indicator F = fun x => ⨆ n : ℕ, (Set.Ioo b (u n)).indicator F x := by
    ext x
    by_cases hx : x ∈ Set.Ioo b c
    · rw [Set.indicator_of_mem hx]
      rw [hIoo_eq, Set.mem_iUnion] at hx
      obtain ⟨n, hn⟩ := hx
      refine le_antisymm (le_iSup_of_le n (by rw [Set.indicator_of_mem hn])) (iSup_le fun m => ?_)
      by_cases hm : x ∈ Set.Ioo b (u m)
      · rw [Set.indicator_of_mem hm]
      · rw [Set.indicator_of_notMem hm]; exact bot_le
    · rw [Set.indicator_of_notMem hx]
      refine le_antisymm bot_le (iSup_le fun n => ?_)
      have hnot : x ∉ Set.Ioo b (u n) := fun h =>
        hx (by rw [hIoo_eq]; exact Set.mem_iUnion.mpr ⟨n, h⟩)
      rw [Set.indicator_of_notMem hnot]
  have hlint_eq : ∫⁻ x in Set.Ioo b c, F x = ⨆ n : ℕ, ∫⁻ x in Set.Ioo b (u n), F x := by
    rw [← MeasureTheory.lintegral_indicator measurableSet_Ioo, hsup_eq,
        MeasureTheory.lintegral_iSup (fun n => hFm.indicator measurableSet_Ioo) hmono_ind]
    congr 1; ext n; exact MeasureTheory.lintegral_indicator measurableSet_Ioo F
  rw [hlint_eq]
  refine iSup_le fun n => ?_
  have ⟨hbu, huc⟩ := hu_lt n
  have hcont : ContinuousOn (fun x => 1 / Real.sqrt (c - x)) (Set.Icc b (u n)) := by
    intro x hx
    have hpos : 0 < c - x := by linarith [hx.2]
    exact (continuousAt_const.div ((continuousAt_const.sub continuousAt_id).sqrt)
      (Real.sqrt_ne_zero'.mpr hpos)).continuousWithinAt
  rw [setLIntegral_Ioo_eq_ofReal_integral hbu.le hcont (fun _ _ => by positivity)]
  have hderiv : ∀ x ∈ Set.uIcc b (u n),
      HasDerivAt (fun t => -2 * Real.sqrt (c - t)) (1 / Real.sqrt (c - x)) x := by
    intro x hx
    rw [Set.uIcc_of_le hbu.le] at hx
    have hpos : 0 < c - x := by linarith [hx.2]
    have h1 : HasDerivAt (fun t : ℝ => c - t) (-1) x := (hasDerivAt_id x).const_sub c
    have h2 := (h1.sqrt hpos.ne').const_mul (-2 : ℝ)
    have h3 : -2 * (-1 / (2 * Real.sqrt (c - x))) = 1 / Real.sqrt (c - x) := by
      field_simp [(Real.sqrt_pos.mpr hpos).ne']
    rw [← h3]; exact h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable_of_Icc hbu.le)]
  apply ENNReal.ofReal_le_ofReal
  linarith [Real.sqrt_nonneg (c - u n)]

private lemma setLIntegral_Ioo_inv_sub_eq_log {b c d : ℝ} (hbd : b ≤ d) (hdc : d < c) :
    ∫⁻ x in Set.Ioo b d, ENNReal.ofReal (1 / (c - x)) =
      ENNReal.ofReal (Real.log ((c - b) / (c - d))) := by
  have hcont : ContinuousOn (fun x : ℝ => 1 / (c - x)) (Set.Icc b d) := by
    intro x hx
    have hne : c - x ≠ 0 := ne_of_gt (by linarith [hx.2])
    exact (continuousAt_const.div (continuousAt_const.sub continuousAt_id) hne).continuousWithinAt
  rw [setLIntegral_Ioo_eq_ofReal_integral hbd hcont (fun x hx =>
    div_nonneg zero_le_one (by linarith [hx.2]))]
  have hderiv : ∀ x ∈ Set.uIcc b d, HasDerivAt (fun t => -Real.log (c - t)) (1 / (c - x)) x := by
    intro x hx
    rw [Set.uIcc_of_le hbd] at hx
    have hne : c - x ≠ 0 := ne_of_gt (by linarith [hx.2])
    have h1 : HasDerivAt (fun t : ℝ => c - t) (-1) x := (hasDerivAt_id x).const_sub c
    have h2 := (h1.log hne).neg
    have h3 : -(-1 / (c - x)) = 1 / (c - x) := by ring
    rw [← h3]; exact h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc hbd)]
  have hcb : 0 < c - b := by linarith
  have hcd : 0 < c - d := by linarith
  rw [Real.log_div hcb.ne' hcd.ne']
  ring_nf

private lemma setLIntegral_Ioo_inv_sub_left_eq_log {c b d : ℝ} (hcb : c < b) (hbd : b ≤ d) :
    ∫⁻ x in Set.Ioo b d, ENNReal.ofReal (1 / (x - c)) =
      ENNReal.ofReal (Real.log ((d - c) / (b - c))) := by
  have hcont : ContinuousOn (fun x : ℝ => 1 / (x - c)) (Set.Icc b d) := by
    intro x hx
    have hne : x - c ≠ 0 := ne_of_gt (by linarith [hx.1])
    exact (continuousAt_const.div (continuousAt_id.sub continuousAt_const) hne).continuousWithinAt
  rw [setLIntegral_Ioo_eq_ofReal_integral hbd hcont (fun x hx =>
    div_nonneg zero_le_one (by linarith [hx.1]))]
  have hderiv : ∀ x ∈ Set.uIcc b d, HasDerivAt (fun t => Real.log (t - c)) (1 / (x - c)) x := by
    intro x hx
    rw [Set.uIcc_of_le hbd] at hx
    have hne : x - c ≠ 0 := ne_of_gt (by linarith [hx.1])
    exact ((hasDerivAt_id x).sub_const c).log hne
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc hbd)]
  rw [Real.log_div (by linarith) (by linarith)]

private lemma setLIntegral_Ioo_inv_sub_eq_top {b c : ℝ} (hbc : b < c) :
    ∫⁻ x in Set.Ioo b c, ENNReal.ofReal (1 / (c - x)) = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun M => ?_
  set ε : ℝ := (c - b) * Real.exp (-((M : ℝ) + 1))
  have hcb : 0 < c - b := sub_pos.mpr hbc
  have hε_pos : 0 < ε := by positivity
  have hε_lt : ε < c - b := by
    have hlt : Real.exp (-((M : ℝ) + 1)) < 1 := by
      rw [Real.exp_lt_one_iff]; linarith [M.coe_nonneg]
    nlinarith
  have h1 : ∫⁻ x in Set.Ioo b (c - ε), ENNReal.ofReal (1 / (c - x)) ≤
      ∫⁻ x in Set.Ioo b c, ENNReal.ofReal (1 / (c - x)) :=
    MeasureTheory.lintegral_mono_set (Set.Ioo_subset_Ioo_right (by linarith : c - ε ≤ c))
  rw [setLIntegral_Ioo_inv_sub_eq_log (by linarith) (by linarith)] at h1
  have hlog : Real.log ((c - b) / (c - (c - ε))) = (M : ℝ) + 1 := by
    have : (c - b) / (c - (c - ε)) = Real.exp ((M : ℝ) + 1) := by
      simp only [ε, sub_sub_cancel]
      rw [div_eq_iff hε_pos.ne']
      calc c - b = (c - b) * 1 := (mul_one _).symm
        _ = (c - b) * (Real.exp (-((M : ℝ) + 1)) * Real.exp ((M : ℝ) + 1)) := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        _ = Real.exp ((M : ℝ) + 1) * ((c - b) * Real.exp (-((M : ℝ) + 1))) := by ring
    rw [this, Real.log_exp]
  rw [hlog] at h1
  have hM : (M : ℝ≥0∞) ≤ ENNReal.ofReal ((M : ℝ) + 1) := by
    rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (by linarith)
  exact le_trans hM h1

private lemma rpow_sub_ge_linear {γ y δ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hδ : 0 < δ) (hδy : δ ≤ y) (hy4 : y ≤ 4) :
    γ * (4 : ℝ) ^ (γ - 1) * (y - δ) ≤ y ^ γ - δ ^ γ :=
  sub_ge_of_hasDerivAt_ge (g := fun t => t ^ γ) (g' := fun t => γ * t ^ (γ - 1))
    (C := γ * (4 : ℝ) ^ (γ - 1)) hδy
    (fun t ht => Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht.1])))
    (fun t ht => by
      have ht_pos : 0 < t := by linarith [ht.1]
      have hle : (4 : ℝ) ^ (γ - 1) ≤ t ^ (γ - 1) :=
        Real.rpow_le_rpow_of_nonpos ht_pos (le_trans (le_of_lt ht.2) hy4) (by linarith)
      exact mul_le_mul_of_nonneg_left hle hγ0.le)

private lemma rpow_sub_le_linear {γ y M : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hM : 0 < M) (hMy : M ≤ y) :
    y ^ γ - M ^ γ ≤ γ * M ^ (γ - 1) * (y - M) :=
  sub_le_of_hasDerivAt_le (g := fun t => t ^ γ) (g' := fun t => γ * t ^ (γ - 1))
    (C := γ * M ^ (γ - 1)) hMy
    (fun t ht => Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht.1])))
    (fun t ht => by
      have hle : t ^ (γ - 1) ≤ M ^ (γ - 1) :=
        Real.rpow_le_rpow_of_nonpos hM (le_of_lt ht.1) (by linarith)
      exact mul_le_mul_of_nonneg_left hle hγ0.le)

private lemma log_le_two_sqrt {y : ℝ} (hy : 0 < y) : Real.log y ≤ 2 * Real.sqrt y := by
  have h1 := Real.add_one_le_exp (Real.log y / 2)
  have h2 : Real.exp (Real.log y / 2) = Real.sqrt y := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy]; ring_nf
  rw [h2] at h1; linarith

private lemma sum_inv_sqrt_le (M : ℕ) :
    ∑ j ∈ Finset.Icc 1 M, (1 : ℝ) / Real.sqrt (j : ℝ) ≤ 2 * Real.sqrt (M : ℝ) := by
  induction M with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hstep : (1 : ℝ) / Real.sqrt ((m + 1 : ℕ) : ℝ) ≤
        2 * (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) := by
      have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hs1 : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hm1
      have hsm : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ m)
      have hdiff : (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) *
          (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) = 1 := by
        have : (Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ 2 - (Real.sqrt (m : ℝ)) ^ 2 = 1 := by
          rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          push_cast; ring
        linarith
      rw [div_le_iff₀ hs1]
      nlinarith only [hdiff, hsm, hs1]
    linarith

/-! ### Section 6: Modular block bounds and β-bucketing -/

private noncomputable def betaVal (n : ℕ) : ℝ :=
  Real.sqrt 2 * ((n : ℝ) + 1 / 4) - 1 / 4 -
    (round (Real.sqrt 2 * ((n : ℝ) + 1 / 4) - 1 / 4) : ℝ)

private lemma abs_betaVal_le (n : ℕ) : |betaVal n| ≤ 1 / 2 :=
  abs_sub_round _

private lemma abs_betaVal_pos (n : ℕ) : 0 < |betaVal n| := by
  rw [abs_pos]
  intro h0
  set m : ℤ := round (Real.sqrt 2 * ((n : ℝ) + 1 / 4) - 1 / 4)
  have hq : (4 * (n : ℝ) + 1) * Real.sqrt 2 = 4 * (m : ℝ) + 1 := by
    simp only [betaVal] at h0; linarith
  have hsq : (2 : ℝ) * (4 * (n : ℝ) + 1) ^ 2 = (4 * (m : ℝ) + 1) ^ 2 := by
    have := congrArg (fun z => z ^ 2) hq
    simp only [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at this
    linarith
  have hsqZ : 2 * (4 * (n : ℤ) + 1) ^ 2 - (4 * m + 1) ^ 2 = 0 := by
    have hc : ((2 * (4 * (n : ℤ) + 1) ^ 2 - (4 * m + 1) ^ 2 : ℤ) : ℝ) = 0 := by
      push_cast; linarith
    exact_mod_cast hc
  have hmod := int_two_sq_sub_sq_mod8 (n : ℤ) m
  omega

private lemma block_outer_bound {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (n : ℕ) :
    let c0 : ℝ := (n : ℝ) + 1 / 4
    ∫⁻ x in Set.Ioo (c0 - 1 / 2) (c0 + 1 / 2) \ Set.Ioo (c0 - 1 / 8) (c0 + 1 / 8),
      ENNReal.ofReal ((f x) ^ (-γ / 2)) ≤ ENNReal.ofReal 3 := by
  intro c0
  set I_out := Set.Ioo (c0 - 1 / 2) (c0 + 1 / 2) \ Set.Ioo (c0 - 1 / 8) (c0 + 1 / 8)
  have hpt : ∀ x ∈ I_out, ENNReal.ofReal ((f x) ^ (-γ / 2)) ≤ ENNReal.ofReal 3 := by
    intro x hx
    apply ENNReal.ofReal_le_ofReal
    set u : ℝ := x - c0
    have hu_le : |u| ≤ 1 / 2 := by
      rw [abs_le]; exact ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩
    have hu_ge : 1 / 8 ≤ |u| := by
      by_contra hlt; push Not at hlt; rw [abs_lt] at hlt
      exact hx.2 ⟨by linarith, by linarith⟩
    have hfx : 1 / 8 ≤ f x := by
      have h1 := f_eq_two_sin_sq x (n : ℤ) 0
      have hu_eq : x - (n : ℤ) - 1 / 4 = u := by simp only [u, c0]; push_cast; ring
      rw [hu_eq] at h1
      have h2 := sq_le_sq_of_abs (by positivity) (jordan_lower hu_le)
      have h3 := sq_le_sq_of_abs (by norm_num : (0 : ℝ) ≤ 1 / 8) hu_ge
      have h4 : 0 ≤ 2 * (Real.sin (Real.pi * (Real.sqrt 2 * x - (0 : ℤ) - 1 / 4))) ^ 2 := by
        positivity
      nlinarith [sq_abs u]
    have hrp : (f x) ^ (-γ / 2) ≤ (1 / 8 : ℝ) ^ (-γ / 2) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hfx (by linarith)
    have h8 : (1 / 8 : ℝ) ^ (-γ / 2) ≤ (1 / 8 : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
    have h3 : (1 / 8 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 := by
      have hsq : ((1 / 8 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 8 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      have hnn : 0 ≤ (1 / 8 : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
      nlinarith
    linarith
  have hmeas : MeasurableSet I_out := measurableSet_Ioo.diff measurableSet_Ioo
  calc ∫⁻ x in I_out, ENNReal.ofReal ((f x) ^ (-γ / 2))
      ≤ ∫⁻ _ in I_out, ENNReal.ofReal 3 :=
        lintegral_mono_ae ((ae_restrict_iff' hmeas).mpr (Eventually.of_forall hpt))
    _ = ENNReal.ofReal 3 * volume I_out := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal 3 * volume (Set.Ioo (c0 - 1 / 2) (c0 + 1 / 2)) := by
        gcongr; exact Set.sdiff_subset
    _ = ENNReal.ofReal 3 := by
        rw [Real.volume_Ioo]
        have : c0 + 1 / 2 - (c0 - 1 / 2) = 1 := by ring
        rw [this, ENNReal.ofReal_one, mul_one]

private lemma block_inner_large_beta {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (n : ℕ)
    (hβ4 : 1 / 4 < |betaVal n|) :
    let c0 : ℝ := (n : ℝ) + 1 / 4
    ∫⁻ x in Set.Ioo (c0 - 1 / 8) (c0 + 1 / 8),
      ENNReal.ofReal ((f x) ^ (-γ / 2)) ≤ ENNReal.ofReal 2 := by
  intro c0
  set m : ℤ := round (Real.sqrt 2 * ((n : ℝ) + 1 / 4) - 1 / 4)
  set β : ℝ := betaVal n
  have hβ_le : |β| ≤ 1 / 2 := abs_betaVal_le n
  have hpt : ∀ x ∈ Set.Ioo (c0 - 1 / 8) (c0 + 1 / 8),
      ENNReal.ofReal ((f x) ^ (-γ / 2)) ≤ ENNReal.ofReal 8 := by
    intro x hx
    apply ENNReal.ofReal_le_ofReal
    set u : ℝ := x - c0
    have hu_lt : |u| < 1 / 8 := by rw [abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    set v : ℝ := β + Real.sqrt 2 * u
    have hv_eq : Real.sqrt 2 * x - m - 1 / 4 = v := by simp only [v, β, betaVal, m, u, c0]; ring
    have hvu : |Real.sqrt 2 * u| < 3 / 16 := by
      rw [abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
      nlinarith [sqrt_two_lt_three_halves, abs_nonneg u]
    have hv_abs : 1 / 10 ≤ |Real.sin (Real.pi * v)| := by
      rcases le_total 0 β with hβ0 | hβ0
      · have hβ_lo : 1 / 4 < β := by rwa [abs_of_nonneg hβ0] at hβ4
        have hβ_hi : β ≤ 1 / 2 := by rwa [abs_of_nonneg hβ0] at hβ_le
        have hv_lo : 1 / 20 ≤ v := by have := (abs_lt.mp hvu).1; simp only [v]; linarith
        have hv_hi : v ≤ 19 / 20 := by have := (abs_lt.mp hvu).2; simp only [v]; linarith
        by_cases hv2 : v ≤ 1 / 2
        · have := jordan_lower (t := v) (abs_le.mpr ⟨by linarith, hv2⟩)
          rw [abs_of_nonneg (by linarith)] at this; linarith
        · push Not at hv2
          have hsin_eq : Real.sin (Real.pi * v) = Real.sin (Real.pi * (1 - v)) := by
            have : Real.pi * (1 - v) = Real.pi - Real.pi * v := by ring
            rw [this, Real.sin_pi_sub]
          rw [hsin_eq]
          have := jordan_lower (t := 1 - v) (abs_le.mpr ⟨by linarith, by linarith⟩)
          rw [abs_of_nonneg (by linarith)] at this; linarith
      · have hβ_hi : β < -(1 / 4) := by rw [abs_of_nonpos hβ0] at hβ4; linarith
        have hβ_lo : -(1 / 2) ≤ β := by rw [abs_of_nonpos hβ0] at hβ_le; linarith
        have hv_hi : v ≤ -(1 / 20) := by have := (abs_lt.mp hvu).2; simp only [v]; linarith
        have hv_lo : -(19 / 20) ≤ v := by have := (abs_lt.mp hvu).1; simp only [v]; linarith
        have hsin_neg : |Real.sin (Real.pi * v)| = |Real.sin (Real.pi * (-v))| := by
          rw [mul_neg, Real.sin_neg, abs_neg]
        rw [hsin_neg]
        by_cases hv2 : -v ≤ 1 / 2
        · have := jordan_lower (t := -v) (abs_le.mpr ⟨by linarith, hv2⟩)
          rw [abs_of_nonneg (by linarith)] at this; linarith
        · push Not at hv2
          have hsin_eq : Real.sin (Real.pi * (-v)) = Real.sin (Real.pi * (1 + v)) := by
            have : Real.pi * (1 + v) = Real.pi - Real.pi * (-v) := by ring
            rw [this, Real.sin_pi_sub]
          rw [hsin_eq]
          have := jordan_lower (t := 1 + v) (abs_le.mpr ⟨by linarith, by linarith⟩)
          rw [abs_of_nonneg (by linarith)] at this; linarith
    have hfx : 1 / 50 ≤ f x := by
      rw [f_eq_two_sin_sq x (n : ℤ) m, hv_eq]
      have h1 : 0 ≤ 2 * (Real.sin (Real.pi * (x - (n : ℤ) - 1 / 4))) ^ 2 := by positivity
      have h2 := sq_le_sq_of_abs (by norm_num : (0 : ℝ) ≤ 1 / 10) hv_abs
      linarith
    have hrp : (f x) ^ (-γ / 2) ≤ (1 / 50 : ℝ) ^ (-γ / 2) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 50) hfx (by linarith)
    have h50 : (1 / 50 : ℝ) ^ (-γ / 2) ≤ (1 / 50 : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
    have h8 : (1 / 50 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 8 := by
      have hsq : ((1 / 50 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 50 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      have hnn : 0 ≤ (1 / 50 : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
      nlinarith
    linarith
  calc ∫⁻ x in Set.Ioo (c0 - 1 / 8) (c0 + 1 / 8), ENNReal.ofReal ((f x) ^ (-γ / 2))
      ≤ ∫⁻ _ in Set.Ioo (c0 - 1 / 8) (c0 + 1 / 8), ENNReal.ofReal 8 :=
        lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hpt))
    _ = ENNReal.ofReal 8 * volume (Set.Ioo (c0 - 1 / 8) (c0 + 1 / 8)) := setLIntegral_const _ _
    _ = ENNReal.ofReal 8 * ENNReal.ofReal (1 / 4) := by rw [Real.volume_Ioo]; congr 2; ring
    _ = ENNReal.ofReal 2 := by rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num

private lemma inv_sqrt_quad_integral_le {β xstar : ℝ} (hβ_pos : 0 < |β|) (hβ_le : |β| ≤ 1 / 4) :
    ∫⁻ x in Set.Ioo (xstar - 1 / 2) (xstar + 1 / 2),
      ENNReal.ofReal (1 / Real.sqrt (β ^ 2 + (x - xstar) ^ 2)) ≤
      ENNReal.ofReal (2 + 2 * Real.log (1 / |β|)) := by
  have hlog_nn : 0 ≤ Real.log (1 / |β|) :=
    Real.log_nonneg (by rw [one_le_div hβ_pos]; linarith)
  set J_L := Set.Ioo (xstar - 1 / 2) (xstar - |β|)
  set J_M := Set.Icc (xstar - |β|) (xstar + |β|)
  set J_R := Set.Ioo (xstar + |β|) (xstar + 1 / 2)
  have hcov : Set.Ioo (xstar - 1 / 2) (xstar + 1 / 2) ⊆ J_L ∪ (J_M ∪ J_R) := by
    intro x hx
    by_cases hL : x < xstar - |β|
    · exact Or.inl ⟨hx.1, hL⟩
    · by_cases hR : xstar + |β| < x
      · exact Or.inr (Or.inr ⟨hR, hx.2⟩)
      · exact Or.inr (Or.inl ⟨not_lt.mp hL, not_lt.mp hR⟩)
  have hsplit := le_trans (MeasureTheory.lintegral_mono_set (μ := volume)
      (f := fun x => ENNReal.ofReal (1 / Real.sqrt (β ^ 2 + (x - xstar) ^ 2))) hcov)
    (le_trans (MeasureTheory.lintegral_union_le _ _ _)
      (add_le_add le_rfl (MeasureTheory.lintegral_union_le _ _ _)))
  have hJM : ∫⁻ x in J_M, ENNReal.ofReal (1 / Real.sqrt (β ^ 2 + (x - xstar) ^ 2)) ≤
      ENNReal.ofReal 2 := by
    have hpt : ∀ x ∈ J_M,
        ENNReal.ofReal (1 / Real.sqrt (β ^ 2 + (x - xstar) ^ 2)) ≤ ENNReal.ofReal (1 / |β|) := by
      intro x _; apply ENNReal.ofReal_le_ofReal
      have h1 : |β| ≤ Real.sqrt (β ^ 2 + (x - xstar) ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (x - xstar)])
      exact one_div_le_one_div_of_le hβ_pos h1
    calc ∫⁻ x in J_M, ENNReal.ofReal (1 / Real.sqrt (β ^ 2 + (x - xstar) ^ 2))
        ≤ ∫⁻ _ in J_M, ENNReal.ofReal (1 / |β|) :=
          lintegral_mono_ae ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hpt))
      _ = ENNReal.ofReal (1 / |β|) * volume J_M := setLIntegral_const _ _
      _ = ENNReal.ofReal (1 / |β|) * ENNReal.ofReal (2 * |β|) := by
          rw [Real.volume_Icc]; congr 2; ring
      _ = ENNReal.ofReal 2 := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp [hβ_pos.ne']
  have hJL : ∫⁻ x in J_L, ENNReal.ofReal (1 / Real.sqrt (β ^ 2 + (x - xstar) ^ 2)) ≤
      ENNReal.ofReal (Real.log (1 / |β|)) := by
    have hpt : ∀ x ∈ J_L,
        ENNReal.ofReal (1 / Real.sqrt (β ^ 2 + (x - xstar) ^ 2)) ≤
          ENNReal.ofReal (1 / (xstar - x)) := by
      intro x hx; apply ENNReal.ofReal_le_ofReal
      have hpos : 0 < xstar - x := by linarith [hx.2]
      have h1 : xstar - x ≤ Real.sqrt (β ^ 2 + (x - xstar) ^ 2) := by
        rw [← Real.sqrt_sq hpos.le]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg β])
      exact one_div_le_one_div_of_le hpos h1
    calc ∫⁻ x in J_L, ENNReal.ofReal (1 / Real.sqrt (β ^ 2 + (x - xstar) ^ 2))
        ≤ ∫⁻ x in J_L, ENNReal.ofReal (1 / (xstar - x)) :=
          lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hpt))
      _ = ENNReal.ofReal (Real.log ((xstar - (xstar - 1 / 2)) / (xstar - (xstar - |β|)))) :=
          setLIntegral_Ioo_inv_sub_eq_log (by linarith) (by linarith)
      _ ≤ ENNReal.ofReal (Real.log (1 / |β|)) := by
          apply ENNReal.ofReal_le_ofReal
          have : (xstar - (xstar - 1 / 2)) / (xstar - (xstar - |β|)) = (1 / 2) / |β| := by ring
          rw [this]
          exact Real.log_le_log (by positivity) (by gcongr; norm_num)
  have hJR : ∫⁻ x in J_R, ENNReal.ofReal (1 / Real.sqrt (β ^ 2 + (x - xstar) ^ 2)) ≤
      ENNReal.ofReal (Real.log (1 / |β|)) := by
    have hpt : ∀ x ∈ J_R,
        ENNReal.ofReal (1 / Real.sqrt (β ^ 2 + (x - xstar) ^ 2)) ≤
          ENNReal.ofReal (1 / (x - xstar)) := by
      intro x hx; apply ENNReal.ofReal_le_ofReal
      have hpos : 0 < x - xstar := by linarith [hx.1]
      have h1 : x - xstar ≤ Real.sqrt (β ^ 2 + (x - xstar) ^ 2) := by
        calc x - xstar = Real.sqrt ((x - xstar) ^ 2) := (Real.sqrt_sq hpos.le).symm
          _ ≤ Real.sqrt (β ^ 2 + (x - xstar) ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg β])
      exact one_div_le_one_div_of_le hpos h1
    calc ∫⁻ x in J_R, ENNReal.ofReal (1 / Real.sqrt (β ^ 2 + (x - xstar) ^ 2))
        ≤ ∫⁻ x in J_R, ENNReal.ofReal (1 / (x - xstar)) :=
          lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hpt))
      _ = ENNReal.ofReal (Real.log (((xstar + 1 / 2) - xstar) / ((xstar + |β|) - xstar))) :=
          setLIntegral_Ioo_inv_sub_left_eq_log (by linarith) (by linarith)
      _ ≤ ENNReal.ofReal (Real.log (1 / |β|)) := by
          apply ENNReal.ofReal_le_ofReal
          have : ((xstar + 1 / 2) - xstar) / ((xstar + |β|) - xstar) = (1 / 2) / |β| := by ring
          rw [this]
          exact Real.log_le_log (by positivity) (by gcongr; norm_num)
  calc ∫⁻ x in Set.Ioo (xstar - 1 / 2) (xstar + 1 / 2),
        ENNReal.ofReal (1 / Real.sqrt (β ^ 2 + (x - xstar) ^ 2))
      ≤ ENNReal.ofReal (Real.log (1 / |β|)) +
          (ENNReal.ofReal 2 + ENNReal.ofReal (Real.log (1 / |β|))) :=
        le_trans hsplit (add_le_add hJL (add_le_add hJM hJR))
    _ = ENNReal.ofReal (2 + 2 * Real.log (1 / |β|)) := by
        rw [← ENNReal.ofReal_add (by norm_num) hlog_nn,
            ← ENNReal.ofReal_add hlog_nn (by linarith)]
        congr 1; ring

private lemma block_inner_small_beta {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (n : ℕ)
    (hβ4 : |betaVal n| ≤ 1 / 4) :
    let c0 : ℝ := (n : ℝ) + 1 / 4
    ∫⁻ x in Set.Ioo (c0 - 1 / 8) (c0 + 1 / 8),
      ENNReal.ofReal ((f x) ^ (-γ / 2)) ≤
      ENNReal.ofReal (2 + 2 * Real.log (1 / |betaVal n|)) := by
  intro c0
  set m : ℤ := round (Real.sqrt 2 * ((n : ℝ) + 1 / 4) - 1 / 4)
  set β : ℝ := betaVal n
  have hβ_pos : 0 < |β| := abs_betaVal_pos n
  set xstar : ℝ := c0 - (Real.sqrt 2 / 3) * β
  have hpt : ∀ x ∈ Set.Ioo (c0 - 1 / 8) (c0 + 1 / 8),
      ENNReal.ofReal ((f x) ^ (-γ / 2)) ≤
        ENNReal.ofReal (1 / Real.sqrt (β ^ 2 + (x - xstar) ^ 2)) := by
    intro x hx
    apply ENNReal.ofReal_le_ofReal
    set u : ℝ := x - c0
    have hu_le : |u| ≤ 1 / 8 := by rw [abs_le]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    set v : ℝ := β + Real.sqrt 2 * u
    have hv_eq : Real.sqrt 2 * x - m - 1 / 4 = v := by simp only [v, β, betaVal, m, u, c0]; ring
    have hu_eq : x - (n : ℤ) - 1 / 4 = u := by simp only [u, c0]; push_cast; ring
    have hv_le : |v| ≤ 1 / 2 := by
      have h1 := abs_add_le β (Real.sqrt 2 * u)
      rw [abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))] at h1
      nlinarith [sqrt_two_lt_three_halves, abs_nonneg u]
    have hge8 : 8 * (u ^ 2 + v ^ 2) ≤ f x := by
      have hu2 : |x - (n : ℤ) - 1 / 4| ≤ 1 / 2 := by rw [hu_eq]; linarith [hu_le]
      have hv2 : |Real.sqrt 2 * x - m - 1 / 4| ≤ 1 / 2 := by rwa [hv_eq]
      have := f_ge_eight_sq x (n : ℤ) m hu2 hv2
      rwa [hu_eq, hv_eq] at this
    set w : ℝ := x - xstar
    have hw_eq : w = u + (Real.sqrt 2 / 3) * β := by simp only [w, xstar, u]; ring
    have hquad : β ^ 2 + w ^ 2 ≤ 3 * (u ^ 2 + v ^ 2) := by
      have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hident : 3 * (u ^ 2 + (β + Real.sqrt 2 * u) ^ 2) -
          (β ^ 2 + (u + (Real.sqrt 2 / 3) * β) ^ 2) =
          8 * (u + (Real.sqrt 2 / 3) * β) ^ 2 := by
        ring_nf; rw [hs2]; ring
      have hnn : 0 ≤ 8 * (u + (Real.sqrt 2 / 3) * β) ^ 2 := by positivity
      rw [hw_eq]; simp only [v]; linarith only [hident, hnn]
    have hbw_pos : 0 < β ^ 2 + w ^ 2 := by
      have : 0 < β ^ 2 := sq_pos_of_ne_zero (abs_pos.mp hβ_pos)
      linarith [sq_nonneg w]
    have hbw_le1 : β ^ 2 + w ^ 2 ≤ 1 := by
      have hw_le : |w| ≤ 1 / 2 := by
        rw [hw_eq]
        have h1 := abs_add_le u ((Real.sqrt 2 / 3) * β)
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.sqrt 2 / 3)] at h1
        nlinarith [sqrt_two_lt_three_halves, abs_nonneg β]
      nlinarith [sq_abs β, sq_abs w, abs_nonneg β, abs_nonneg w]
    have hr1 : (f x) ^ (-γ / 2) ≤ (β ^ 2 + w ^ 2) ^ (-γ / 2) :=
      Real.rpow_le_rpow_of_nonpos hbw_pos
        (by linarith only [hge8, hquad, hbw_pos] : β ^ 2 + w ^ 2 ≤ f x) (by linarith)
    have hr2 : (β ^ 2 + w ^ 2) ^ (-γ / 2) ≤ (β ^ 2 + w ^ 2) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hbw_pos hbw_le1 (by linarith)
    have hr3 : (β ^ 2 + w ^ 2) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt (β ^ 2 + w ^ 2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_neg hbw_pos.le, ← one_div]
    linarith
  have hsub : Set.Ioo (c0 - 1 / 8) (c0 + 1 / 8) ⊆ Set.Ioo (xstar - 1 / 2) (xstar + 1 / 2) := by
    intro x hx
    have h2 : |c0 - xstar| ≤ 1 / 4 := by
      have : c0 - xstar = (Real.sqrt 2 / 3) * β := by simp only [xstar]; ring
      rw [this, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.sqrt 2 / 3)]
      nlinarith [sqrt_two_lt_three_halves, abs_nonneg β]
    rw [abs_le] at h2
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  calc ∫⁻ x in Set.Ioo (c0 - 1 / 8) (c0 + 1 / 8), ENNReal.ofReal ((f x) ^ (-γ / 2))
      ≤ ∫⁻ x in Set.Ioo (c0 - 1 / 8) (c0 + 1 / 8),
          ENNReal.ofReal (1 / Real.sqrt (β ^ 2 + (x - xstar) ^ 2)) :=
        lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hpt))
    _ ≤ ∫⁻ x in Set.Ioo (xstar - 1 / 2) (xstar + 1 / 2),
          ENNReal.ofReal (1 / Real.sqrt (β ^ 2 + (x - xstar) ^ 2)) :=
        MeasureTheory.lintegral_mono_set hsub
    _ ≤ ENNReal.ofReal (2 + 2 * Real.log (1 / |β|)) :=
        inv_sqrt_quad_integral_le hβ_pos hβ4

private lemma block_integral_bound {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (n : ℕ) :
    ∫⁻ x in Set.Ioo ((n : ℝ) - 1 / 4) ((n : ℝ) + 3 / 4),
      ENNReal.ofReal ((f x) ^ (-γ / 2)) ≤
      ENNReal.ofReal (5 + 2 * Real.log (1 / |betaVal n|)) := by
  have hβ_pos := abs_betaVal_pos n
  have hβ_le := abs_betaVal_le n
  have hlog_nn : 0 ≤ Real.log (1 / |betaVal n|) :=
    Real.log_nonneg (by rw [one_le_div hβ_pos]; linarith)
  set c0 : ℝ := (n : ℝ) + 1 / 4
  have hcov : Set.Ioo ((n : ℝ) - 1 / 4) ((n : ℝ) + 3 / 4) ⊆
      (Set.Ioo (c0 - 1 / 2) (c0 + 1 / 2) \ Set.Ioo (c0 - 1 / 8) (c0 + 1 / 8)) ∪
      Set.Ioo (c0 - 1 / 8) (c0 + 1 / 8) := by
    intro x hx
    have hx' : x ∈ Set.Ioo (c0 - 1 / 2) (c0 + 1 / 2) := by
      simp only [c0, Set.mem_Ioo] at hx ⊢; exact ⟨by linarith, by linarith⟩
    by_cases hin : x ∈ Set.Ioo (c0 - 1 / 8) (c0 + 1 / 8)
    · exact Or.inr hin
    · exact Or.inl ⟨hx', hin⟩
  have hsplit := le_trans (MeasureTheory.lintegral_mono_set (μ := volume)
      (f := fun x => ENNReal.ofReal ((f x) ^ (-γ / 2))) hcov)
    (MeasureTheory.lintegral_union_le _ _ _)
  have hout := block_outer_bound hγ0 hγ1 n
  have hin : ∫⁻ x in Set.Ioo (c0 - 1 / 8) (c0 + 1 / 8), ENNReal.ofReal ((f x) ^ (-γ / 2)) ≤
      ENNReal.ofReal (2 + 2 * Real.log (1 / |betaVal n|)) := by
    by_cases hβ4 : 1 / 4 < |betaVal n|
    · exact le_trans (block_inner_large_beta hγ0 hγ1 n hβ4) (ENNReal.ofReal_le_ofReal (by linarith))
    · exact block_inner_small_beta hγ0 hγ1 n (not_lt.mp hβ4)
  calc ∫⁻ x in Set.Ioo ((n : ℝ) - 1 / 4) ((n : ℝ) + 3 / 4), ENNReal.ofReal ((f x) ^ (-γ / 2))
      ≤ ENNReal.ofReal 3 + ENNReal.ofReal (2 + 2 * Real.log (1 / |betaVal n|)) :=
        le_trans hsplit (add_le_add hout hin)
    _ = ENNReal.ofReal (5 + 2 * Real.log (1 / |betaVal n|)) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by linarith)]; congr 1; ring

private lemma two_mul_sq_ne_sq {d : ℕ} (hd : 1 ≤ d) (e : ℤ) :
    2 * (d : ℤ) ^ 2 ≠ e ^ 2 := by
  intro h
  have hirr := irrational_sqrt_two
  rw [Irrational] at hirr
  apply hirr
  refine ⟨(|e| : ℚ) / (d : ℚ), ?_⟩
  have h1 : ((|e| : ℝ) / (d : ℝ)) ^ 2 = 2 := by
    have hdR : (d : ℝ) ≠ 0 := by positivity
    have heR : (2 : ℝ) * (d : ℝ) ^ 2 = (e : ℝ) ^ 2 := by exact_mod_cast h
    rw [div_pow, sq_abs]; field_simp [hdR]; linarith
  have hsq := Real.sqrt_sq (show 0 ≤ (|e| : ℝ) / (d : ℝ) by positivity)
  rw [h1] at hsq
  push_cast
  exact hsq.symm

private lemma betaVal_sep {N n1 n2 : ℕ} (hn1 : n1 < N) (hn2 : n2 < N) (hne : n1 ≠ n2) :
    1 / (4 * (N : ℝ)) ≤ |betaVal n1 - betaVal n2| := by
  wlog hlt : n1 < n2 generalizing n1 n2
  · rw [abs_sub_comm]; exact this hn2 hn1 hne.symm (by omega)
  set m1 : ℤ := round (Real.sqrt 2 * ((n1 : ℝ) + 1 / 4) - 1 / 4)
  set m2 : ℤ := round (Real.sqrt 2 * ((n2 : ℝ) + 1 / 4) - 1 / 4)
  set d : ℕ := n2 - n1
  set e : ℤ := m2 - m1
  have hd1 : 1 ≤ d := by omega
  have hdN : d ≤ N := by omega
  have hdiff : betaVal n2 - betaVal n1 = Real.sqrt 2 * (d : ℝ) - (e : ℝ) := by
    have hdR : (d : ℝ) = (n2 : ℝ) - (n1 : ℝ) := by
      exact_mod_cast (Nat.cast_sub (le_of_lt hlt) : ((n2 - n1 : ℕ) : ℝ) = (n2 : ℝ) - (n1 : ℝ))
    simp only [betaVal, m1, m2, e]; rw [hdR]; push_cast; ring
  have hle1 : |Real.sqrt 2 * (d : ℝ) - (e : ℝ)| ≤ 1 := by
    rw [← hdiff]; linarith [abs_sub (betaVal n2) (betaVal n1), abs_betaVal_le n1, abs_betaVal_le n2]
  have he_nn : (0 : ℝ) ≤ (e : ℝ) := by
    have := (abs_le.mp hle1).2
    have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    nlinarith [one_lt_sqrt_two]
  have hsum_pos : 0 < Real.sqrt 2 * (d : ℝ) + (e : ℝ) := by
    have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    positivity
  have hsum_le : Real.sqrt 2 * (d : ℝ) + (e : ℝ) ≤ 4 * (N : ℝ) := by
    have := (abs_le.mp hle1).1
    have hdR : (d : ℝ) ≤ (N : ℝ) := by exact_mod_cast hdN
    have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    nlinarith [sqrt_two_lt_three_halves]
  have hprod : (Real.sqrt 2 * (d : ℝ) - (e : ℝ)) * (Real.sqrt 2 * (d : ℝ) + (e : ℝ)) =
      ((2 * (d : ℤ) ^ 2 - e ^ 2 : ℤ) : ℝ) := by
    push_cast; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hne0 : (1 : ℝ) ≤ |((2 * (d : ℤ) ^ 2 - e ^ 2 : ℤ) : ℝ)| := by
    set z : ℤ := 2 * (d : ℤ) ^ 2 - e ^ 2
    have hz : z ≠ 0 := sub_ne_zero.mpr (two_mul_sq_ne_sq hd1 e)
    have hz1 : (1 : ℤ) ≤ |z| := by
      rcases le_total 0 z with h | h
      · rw [abs_of_nonneg h]; omega
      · rw [abs_of_nonpos h]; omega
    exact_mod_cast hz1
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [abs_sub_comm, hdiff, div_le_iff₀ (by positivity)]
  calc (1 : ℝ) ≤ |((2 * (d : ℤ) ^ 2 - e ^ 2 : ℤ) : ℝ)| := hne0
    _ = |Real.sqrt 2 * (d : ℝ) - (e : ℝ)| * (Real.sqrt 2 * (d : ℝ) + (e : ℝ)) := by
        rw [← hprod, abs_mul, abs_of_pos hsum_pos]
    _ ≤ |Real.sqrt 2 * (d : ℝ) - (e : ℝ)| * (4 * (N : ℝ)) := by gcongr

private lemma log_inv_betaVal_le {N n : ℕ} (hN : 1 ≤ N) (hn : n < N) :
    Real.log (1 / |betaVal n|) ≤ 18 * (N : ℝ) := by
  set m : ℤ := round (Real.sqrt 2 * ((n : ℝ) + 1 / 4) - 1 / 4)
  have hm : 0 ≤ m := round_sub_quarter_nonneg (by positivity)
  set q : ℤ := 4 * (n : ℤ) + 1
  set p : ℤ := 4 * m + 1
  have hdiff : 4 * betaVal n = Real.sqrt 2 * (q : ℝ) - (p : ℝ) := by
    simp only [betaVal, m, q, p]; push_cast; ring
  have hprod : (Real.sqrt 2 * (q : ℝ) - (p : ℝ)) * (Real.sqrt 2 * (q : ℝ) + (p : ℝ)) =
      ((2 * q ^ 2 - p ^ 2 : ℤ) : ℝ) := by
    push_cast; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hne1 : (1 : ℝ) ≤ |((2 * q ^ 2 - p ^ 2 : ℤ) : ℝ)| := by
    exact_mod_cast int_abs_ge_one_of_mod8 (int_two_sq_sub_sq_mod8 (n : ℤ) m)
  have hsum_pos : 0 < Real.sqrt 2 * (q : ℝ) + (p : ℝ) := by
    have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ q)
    have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ p)
    positivity
  have hsum_le : Real.sqrt 2 * (q : ℝ) + (p : ℝ) ≤ 18 * (N : ℝ) := by
    have hβ_abs := (abs_le.mp (abs_betaVal_le n)).1
    have hp_le : (p : ℝ) ≤ 4 * Real.sqrt 2 * ((n : ℝ) + 1 / 4) + 2 := by
      simp only [betaVal, m, p] at hβ_abs ⊢; push_cast; linarith
    have hnR : (n : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hn
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hq_le : (q : ℝ) ≤ 4 * (N : ℝ) := by simp only [q]; push_cast; linarith
    nlinarith only [hp_le, hq_le, sqrt_two_lt_three_halves, hnR, hN1, Real.sqrt_nonneg 2]
  have hβ_pos := abs_betaVal_pos n
  have hinv_le : 1 / |betaVal n| ≤ 72 * (N : ℝ) := by
    have h1 : 4 * |betaVal n| * (Real.sqrt 2 * (q : ℝ) + (p : ℝ)) =
        |((2 * q ^ 2 - p ^ 2 : ℤ) : ℝ)| := by
      rw [← hprod, abs_mul, abs_of_pos hsum_pos, ← hdiff, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    rw [div_le_iff₀ hβ_pos]
    calc (1 : ℝ) ≤ |((2 * q ^ 2 - p ^ 2 : ℤ) : ℝ)| := hne1
      _ = 4 * |betaVal n| * (Real.sqrt 2 * (q : ℝ) + (p : ℝ)) := h1.symm
      _ ≤ 4 * |betaVal n| * (18 * (N : ℝ)) := by gcongr
      _ = 72 * (N : ℝ) * |betaVal n| := by ring
  have hlog1 : Real.log (1 / |betaVal n|) ≤ 2 * Real.sqrt (72 * (N : ℝ)) :=
    le_trans (log_le_two_sqrt (by positivity)) (by gcongr)
  have hsq : (2 * Real.sqrt (72 * (N : ℝ))) ^ 2 ≤ (18 * (N : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  have hnn1 : 0 ≤ 2 * Real.sqrt (72 * (N : ℝ)) := by positivity
  have hnn2 : 0 ≤ 18 * (N : ℝ) := by positivity
  nlinarith only [hlog1, hsq, hnn1, hnn2]

private lemma sum_log_4N_div_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ j ∈ Finset.Icc 1 (2 * N), Real.log (4 * (N : ℝ) / (j : ℝ)) ≤ 17 * (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  calc ∑ j ∈ Finset.Icc 1 (2 * N), Real.log (4 * (N : ℝ) / (j : ℝ))
      ≤ ∑ j ∈ Finset.Icc 1 (2 * N), (2 * Real.sqrt (4 * (N : ℝ) / (j : ℝ))) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj1 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
        exact log_le_two_sqrt (by positivity)
    _ = 4 * Real.sqrt (N : ℝ) * ∑ j ∈ Finset.Icc 1 (2 * N), (1 : ℝ) / Real.sqrt (j : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj1 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
            show Real.sqrt 4 = 2 by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        ring
    _ ≤ 4 * Real.sqrt (N : ℝ) * (2 * Real.sqrt ((2 * N : ℕ) : ℝ)) := by
        gcongr; exact sum_inv_sqrt_le (2 * N)
    _ ≤ 17 * (N : ℝ) := by
        have hsq : (4 * Real.sqrt (N : ℝ) * (2 * Real.sqrt ((2 * N : ℕ) : ℝ))) ^ 2 =
            128 * (N : ℝ) ^ 2 := by
          push_cast
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
              Real.sq_sqrt (by positivity)]
          ring
        have hnn : 0 ≤ 4 * Real.sqrt (N : ℝ) * (2 * Real.sqrt ((2 * N : ℕ) : ℝ)) := by positivity
        nlinarith only [hsq, hnn, hN_pos]

private lemma sum_log_inv_beta_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.range N, Real.log (1 / |betaVal n|) ≤ 70 * (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let κ : ℕ → ℤ := fun n => ⌊4 * (N : ℝ) * betaVal n⌋
  have hκ_inj : Set.InjOn κ (Finset.range N) := by
    intro n1 hn1 n2 hn2 heq
    by_contra hne
    have h1 := betaVal_sep (Finset.mem_range.mp hn1) (Finset.mem_range.mp hn2) hne
    have hfl1 : (κ n1 : ℝ) ≤ 4 * (N : ℝ) * betaVal n1 := Int.floor_le _
    have hlt1 : 4 * (N : ℝ) * betaVal n1 < (κ n1 : ℝ) + 1 := Int.lt_floor_add_one _
    have hfl2 : (κ n2 : ℝ) ≤ 4 * (N : ℝ) * betaVal n2 := Int.floor_le _
    have hlt2 : 4 * (N : ℝ) * betaVal n2 < (κ n2 : ℝ) + 1 := Int.lt_floor_add_one _
    rw [heq] at hfl1 hlt1
    have hdiff_lt : |4 * (N : ℝ) * (betaVal n1 - betaVal n2)| < 1 := by
      rw [abs_lt]; constructor <;> linarith
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * (N : ℝ))] at hdiff_lt
    have : 1 ≤ 4 * (N : ℝ) * |betaVal n1 - betaVal n2| := by
      rwa [div_le_iff₀ (by positivity), mul_comm] at h1
    linarith
  let S0 : Finset ℕ := (Finset.range N).filter (fun n => κ n = -1 ∨ κ n = 0)
  let Sp : Finset ℕ := (Finset.range N).filter (fun n => 1 ≤ κ n)
  let Sm : Finset ℕ := (Finset.range N).filter (fun n => κ n ≤ -2)
  have hpart : ∑ n ∈ Finset.range N, Real.log (1 / |betaVal n|) =
      (∑ n ∈ S0, Real.log (1 / |betaVal n|)) +
      (∑ n ∈ Sp, Real.log (1 / |betaVal n|)) +
      (∑ n ∈ Sm, Real.log (1 / |betaVal n|)) := by
    have h12 : Disjoint S0 Sp := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have h13 : Disjoint (S0 ∪ Sp) Sm := by
      rw [Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega,
             Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega⟩
    have hunion : S0 ∪ Sp ∪ Sm = Finset.range N := by
      ext n
      simp only [S0, Sp, Sm, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases h1 : 1 ≤ κ n
        · exact Or.inl (Or.inr ⟨h, h1⟩)
        · by_cases h2 : κ n ≤ -2
          · exact Or.inr ⟨h, h2⟩
          · exact Or.inl (Or.inl ⟨h, by omega⟩)
    rw [← hunion, Finset.sum_union h13, Finset.sum_union h12]
  have hS0_sum : ∑ n ∈ S0, Real.log (1 / |betaVal n|) ≤ 36 * (N : ℝ) := by
    have hS0_card : S0.card ≤ 2 := by
      have himg : (S0.image κ) ⊆ ({-1, 0} : Finset ℤ) := by
        intro z hz; rcases Finset.mem_image.mp hz with ⟨n, hn, rfl⟩
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact (Finset.mem_filter.mp hn).2
      rw [← Finset.card_image_of_injOn (hκ_inj.mono (Finset.filter_subset _ _))]
      exact le_trans (Finset.card_le_card himg) (by decide)
    calc ∑ n ∈ S0, Real.log (1 / |betaVal n|)
        ≤ ∑ _ ∈ S0, (18 * (N : ℝ)) :=
          Finset.sum_le_sum fun n hn =>
            log_inv_betaVal_le hN (Finset.mem_range.mp (Finset.mem_filter.mp hn).1)
      _ = (S0.card : ℝ) * (18 * (N : ℝ)) := by simp
      _ ≤ 2 * (18 * (N : ℝ)) := by
          have : (S0.card : ℝ) ≤ 2 := by exact_mod_cast hS0_card
          nlinarith
      _ = 36 * (N : ℝ) := by ring
  let glog : ℕ → ℝ := fun j => Real.log (4 * (N : ℝ) / (j : ℝ))
  have hglog_nn : ∀ j ∈ Finset.Icc 1 (2 * N), 0 ≤ glog j := by
    intro j hj
    apply Real.log_nonneg
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    have hj2 : (j : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).2
    rw [one_le_div (by linarith)]; linarith
  have hSp_sum : ∑ n ∈ Sp, Real.log (1 / |betaVal n|) ≤ 17 * (N : ℝ) := by
    let φp : ℕ → ℕ := fun n => (κ n).toNat
    have hφp_mem : ∀ n ∈ Sp, φp n ∈ Finset.Icc 1 (2 * N) := by
      intro n hn
      have hκ1 : 1 ≤ κ n := (Finset.mem_filter.mp hn).2
      have hβ_le : betaVal n ≤ 1 / 2 := (abs_le.mp (abs_betaVal_le n)).2
      have hfl : (κ n : ℝ) ≤ 4 * (N : ℝ) * betaVal n := Int.floor_le _
      have hκ_leZ : κ n ≤ 2 * (N : ℤ) := by exact_mod_cast (by nlinarith : (κ n : ℝ) ≤ 2 * (N : ℝ))
      simp only [Finset.mem_Icc, φp]; omega
    have hφp_inj : Set.InjOn φp Sp := by
      intro n1 hn1 n2 hn2 heq
      have h1 : 1 ≤ κ n1 := (Finset.mem_filter.mp hn1).2
      have h2 : 1 ≤ κ n2 := (Finset.mem_filter.mp hn2).2
      exact hκ_inj (Finset.filter_subset _ _ hn1) (Finset.filter_subset _ _ hn2)
        (by dsimp only [φp] at heq; omega)
    have hterm : ∀ n ∈ Sp, Real.log (1 / |betaVal n|) ≤ glog (φp n) := by
      intro n hn
      have hκ1 : 1 ≤ κ n := (Finset.mem_filter.mp hn).2
      have hfl : (κ n : ℝ) ≤ 4 * (N : ℝ) * betaVal n := Int.floor_le _
      have hφ_eq : (φp n : ℝ) = (κ n : ℝ) := by
        exact_mod_cast (show ((φp n : ℕ) : ℤ) = κ n by dsimp only [φp]; omega)
      have hφ_pos : (0 : ℝ) < (φp n : ℝ) := by
        rw [hφ_eq]; exact_mod_cast (by omega : (0 : ℤ) < κ n)
      have hβ_ge : (φp n : ℝ) / (4 * (N : ℝ)) ≤ betaVal n := by
        rw [div_le_iff₀ (by positivity), hφ_eq]; linarith
      have hβ_pos : 0 < betaVal n := lt_of_lt_of_le (by positivity) hβ_ge
      apply Real.log_le_log (by rw [abs_of_pos hβ_pos]; positivity)
      rw [abs_of_pos hβ_pos, div_le_div_iff₀ hβ_pos hφ_pos]
      rw [div_le_iff₀ (by positivity)] at hβ_ge; linarith
    calc ∑ n ∈ Sp, Real.log (1 / |betaVal n|)
        ≤ ∑ n ∈ Sp, glog (φp n) := Finset.sum_le_sum hterm
      _ = ∑ j ∈ Sp.image φp, glog j := (Finset.sum_image hφp_inj).symm
      _ ≤ ∑ j ∈ Finset.Icc 1 (2 * N), glog j :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun j hj => by rcases Finset.mem_image.mp hj with ⟨n, hn, rfl⟩; exact hφp_mem n hn)
            (fun j hj _ => hglog_nn j hj)
      _ ≤ 17 * (N : ℝ) := sum_log_4N_div_le N hN
  have hSm_sum : ∑ n ∈ Sm, Real.log (1 / |betaVal n|) ≤ 17 * (N : ℝ) := by
    let φm : ℕ → ℕ := fun n => (-κ n - 1).toNat
    have hφm_mem : ∀ n ∈ Sm, φm n ∈ Finset.Icc 1 (2 * N) := by
      intro n hn
      have hκ2 : κ n ≤ -2 := (Finset.mem_filter.mp hn).2
      have hβ_ge : -(1 / 2 : ℝ) ≤ betaVal n := (abs_le.mp (abs_betaVal_le n)).1
      have hlt : 4 * (N : ℝ) * betaVal n < (κ n : ℝ) + 1 := Int.lt_floor_add_one _
      have hκ_geZ : -2 * (N : ℤ) ≤ κ n := by
        have : -2 * (N : ℤ) - 1 < κ n := by
          exact_mod_cast (by nlinarith : -2 * (N : ℝ) - 1 < (κ n : ℝ))
        omega
      simp only [Finset.mem_Icc, φm]; omega
    have hφm_inj : Set.InjOn φm Sm := by
      intro n1 hn1 n2 hn2 heq
      have h1 : κ n1 ≤ -2 := (Finset.mem_filter.mp hn1).2
      have h2 : κ n2 ≤ -2 := (Finset.mem_filter.mp hn2).2
      exact hκ_inj (Finset.filter_subset _ _ hn1) (Finset.filter_subset _ _ hn2)
        (by dsimp only [φm] at heq; omega)
    have hterm : ∀ n ∈ Sm, Real.log (1 / |betaVal n|) ≤ glog (φm n) := by
      intro n hn
      have hκ2 : κ n ≤ -2 := (Finset.mem_filter.mp hn).2
      have hlt : 4 * (N : ℝ) * betaVal n < (κ n : ℝ) + 1 := Int.lt_floor_add_one _
      have hφ_eq : (φm n : ℝ) = -(κ n : ℝ) - 1 := by
        exact_mod_cast (show ((φm n : ℕ) : ℤ) = -κ n - 1 by dsimp only [φm]; omega)
      have hφ_pos : (0 : ℝ) < (φm n : ℝ) := by
        rw [hφ_eq]; exact_mod_cast (by omega : (0 : ℤ) < -κ n - 1)
      have hβ_le : betaVal n < -((φm n : ℝ) / (4 * (N : ℝ))) := by
        rw [lt_neg, div_lt_iff₀ (by positivity)]; linarith
      have hβ_neg : betaVal n < 0 := lt_trans hβ_le (neg_lt_zero.mpr (by positivity))
      have habs_ge : (φm n : ℝ) / (4 * (N : ℝ)) ≤ |betaVal n| := by
        rw [abs_of_neg hβ_neg]; linarith
      have hneg_pos : 0 < -betaVal n := neg_pos.mpr hβ_neg
      apply Real.log_le_log (by rw [abs_of_neg hβ_neg]; positivity)
      rw [div_le_div_iff₀ (abs_pos.mpr hβ_neg.ne) hφ_pos]
      rw [div_le_iff₀ (by positivity)] at habs_ge; linarith
    calc ∑ n ∈ Sm, Real.log (1 / |betaVal n|)
        ≤ ∑ n ∈ Sm, glog (φm n) := Finset.sum_le_sum hterm
      _ = ∑ j ∈ Sm.image φm, glog j := (Finset.sum_image hφm_inj).symm
      _ ≤ ∑ j ∈ Finset.Icc 1 (2 * N), glog j :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun j hj => by rcases Finset.mem_image.mp hj with ⟨n, hn, rfl⟩; exact hφm_mem n hn)
            (fun j hj _ => hglog_nn j hj)
      _ ≤ 17 * (N : ℝ) := sum_log_4N_div_le N hN
  linarith only [hpart, hS0_sum, hSp_sum, hSm_sum]

/-! ### Section 7: Sharp liminf upper bound on `s γ r` (modular bulk + tail) -/

private lemma f_tail_quad_lower {k : ℕ} {ts t : ℝ}
    (hts_gt : 1 / (4 * Dpell k) < ts) (hts_le : ts ≤ t) (ht_le : t ≤ 1 / 4) :
    4 * (t ^ 2 - ts ^ 2) ≤ f (xPell k - t) - f (xPell k - ts) := by
  have hDpos := Dpell_pos k
  set α : ℝ := 1 / (4 * Dpell k)
  have hα_pos : 0 < α := by positivity
  let g : ℝ → ℝ := fun u => f (xPell k - u) - 4 * u ^ 2
  let g' : ℝ → ℝ := fun u => -df (xPell k - u) - 8 * u
  have hdg : ∀ u, HasDerivAt g (g' u) u := by
    intro u
    have hf' : HasDerivAt (fun v => f (xPell k - v)) (df (xPell k - u) * (-1)) u :=
      (hasDerivAt_f (xPell k - u)).comp u ((hasDerivAt_id u).const_sub (xPell k))
    have hsq' : HasDerivAt (fun v => 4 * v ^ 2) (4 * (2 * u)) u := by
      simpa using ((hasDerivAt_pow 2 u).const_mul (4 : ℝ))
    have heq : df (xPell k - u) * (-1) - 4 * (2 * u) = g' u := by dsimp only [g']; ring
    rw [← heq]
    exact hf'.sub hsq'
  have hg'_nn : ∀ u ∈ Set.Ioo ts t, 0 ≤ g' u := by
    intro u hu
    have hu_gt : α < u := lt_trans hts_gt hu.1
    have hu_lt : u < 1 / 4 := lt_of_lt_of_le hu.2 ht_le
    set nk : ℤ := (pellQ k : ℤ) / 4
    set mk : ℤ := (pellP k : ℤ) / 4
    have hq_eq : (pellQ k : ℤ) = 4 * nk + 1 := by have := (pell_props k).2.2.1; omega
    have hp_eq : (pellP k : ℤ) = 4 * mk + 1 := by have := (pell_props k).2.1; omega
    have hcos1 : Real.cos (2 * Real.pi * (xPell k - u)) = Real.sin (2 * Real.pi * u) := by
      have hqR : xPell k = (nk : ℝ) + 1 / 4 := by
        have : (pellQ k : ℝ) = 4 * (nk : ℝ) + 1 := by exact_mod_cast hq_eq
        unfold xPell; linarith
      have heq : 2 * Real.pi * (xPell k - u) =
          -(2 * Real.pi * u) + Real.pi / 2 + nk * (2 * Real.pi) := by rw [hqR]; ring
      rw [heq, Real.cos_add_int_mul_two_pi, Real.cos_add_pi_div_two, Real.sin_neg, neg_neg]
    have hcos2 : Real.cos (2 * Real.pi * Real.sqrt 2 * (xPell k - u)) =
        Real.sin (2 * Real.pi * (Real.sqrt 2 * u - α)) := by
      have hqR : (pellQ k : ℝ) = 4 * (nk : ℝ) + 1 := by exact_mod_cast hq_eq
      have hpR : (pellP k : ℝ) = 4 * (mk : ℝ) + 1 := by exact_mod_cast hp_eq
      have hprod : ((pellQ k : ℝ) * Real.sqrt 2 - (pellP k : ℝ)) * Dpell k = 1 := by
        unfold Dpell
        have h1 : (2 : ℝ) * (pellQ k : ℝ) ^ 2 - (pellP k : ℝ) ^ 2 = 1 := by
          exact_mod_cast (pell_props k).1
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have h1 : Real.sqrt 2 * xPell k - (mk : ℝ) - 1 / 4 = α := by
        have hsub : Real.sqrt 2 * xPell k - (mk : ℝ) - 1 / 4 =
            ((pellQ k : ℝ) * Real.sqrt 2 - (pellP k : ℝ)) / 4 := by unfold xPell; linarith
        rw [hsub]; simp only [α]; field_simp [hDpos.ne']; linarith
      have h2 : Real.sqrt 2 * (xPell k - u) = (mk : ℝ) + 1 / 4 - (Real.sqrt 2 * u - α) := by
        linarith
      have heq : 2 * Real.pi * Real.sqrt 2 * (xPell k - u) =
          -(2 * Real.pi * (Real.sqrt 2 * u - α)) + Real.pi / 2 + mk * (2 * Real.pi) := by
        calc 2 * Real.pi * Real.sqrt 2 * (xPell k - u)
            = 2 * Real.pi * (Real.sqrt 2 * (xPell k - u)) := by ring
          _ = 2 * Real.pi * ((mk : ℝ) + 1 / 4 - (Real.sqrt 2 * u - α)) := by rw [h2]
          _ = -(2 * Real.pi * (Real.sqrt 2 * u - α)) + Real.pi / 2 + mk * (2 * Real.pi) := by ring
      rw [heq, Real.cos_add_int_mul_two_pi, Real.cos_add_pi_div_two, Real.sin_neg, neg_neg]
    have hsin2_nn : 0 ≤ Real.sin (2 * Real.pi * (Real.sqrt 2 * u - α)) := by
      apply Real.sin_nonneg_of_nonneg_of_le_pi
      · have : 0 ≤ Real.sqrt 2 * u - α := by nlinarith [one_lt_sqrt_two, hα_pos]
        exact mul_nonneg (by positivity) this
      · have : Real.sqrt 2 * u - α ≤ 1 / 2 := by
          nlinarith [sqrt_two_lt_three_halves, hα_pos, hu_lt]
        nlinarith [Real.pi_pos]
    have hsin1_ge : 4 * u ≤ Real.sin (2 * Real.pi * u) := by
      have := jordan_lower_nonneg (t := 2 * u) (by linarith) (by linarith)
      have heq : Real.pi * (2 * u) = 2 * Real.pi * u := by ring
      rw [heq] at this; linarith
    dsimp only [g']; unfold df
    rw [hcos1, hcos2]
    have h1 : 8 * u ≤ 2 * Real.pi * Real.sin (2 * Real.pi * u) := by
      nlinarith [hsin1_ge, Real.pi_gt_three, hu_gt, hα_pos]
    have h2 : 0 ≤ 2 * Real.pi * Real.sqrt 2 * Real.sin (2 * Real.pi * (Real.sqrt 2 * u - α)) := by
      positivity
    linarith
  have hmvt := sub_ge_of_hasDerivAt_ge (C := 0) hts_le (fun u _ => hdg u) hg'_nn
  dsimp only [g] at hmvt
  linarith

private lemma s_liminf_bulk_bound {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    let δ : ℝ := 3 / (Dpell k) ^ 2
    let r : ℝ := -(δ ^ γ)
    let K_bulk : ℝ := 1 / Real.sqrt (2 * (1 - (2 : ℝ) ^ (-γ)))
    ∫⁻ x in Set.Ioo (0 : ℝ) (xPell k - 1 / 4),
      ENNReal.ofReal (1 / Real.sqrt (2 * (r - OMA.S_mo_353644.V γ x))) ≤
      ENNReal.ofReal (100 * K_bulk * Dpell k) := by
  intro δ r K_bulk
  have hDpos := Dpell_pos k
  have hδ_pos : 0 < δ := by positivity
  have h12 : 0 < 1 - (2 : ℝ) ^ (-γ) := by
    have := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith : -γ < 0)
    linarith
  have hKb_pos : 0 < K_bulk := by positivity
  have hpt : ∀ x ∈ Set.Ioo (0 : ℝ) (xPell k - 1 / 4),
      ENNReal.ofReal (1 / Real.sqrt (2 * (r - OMA.S_mo_353644.V γ x))) ≤
        ENNReal.ofReal (K_bulk * (f x) ^ (-γ / 2)) := by
    intro x hx
    apply ENNReal.ofReal_le_ofReal
    have hf2δ : 2 * δ ≤ f x := by
      have h1 := f_ge_six_div_Dpell_sq hk (le_of_lt hx.1) (le_of_lt hx.2)
      have h2 : 2 * δ = 6 / (Dpell k) ^ 2 := by dsimp only [δ]; ring
      linarith
    have hδ_le : δ ^ γ ≤ (2 : ℝ) ^ (-γ) * (f x) ^ γ := by
      have h2 := Real.rpow_le_rpow hδ_pos.le (show δ ≤ (1 / 2 : ℝ) * f x by linarith) hγ0.le
      rw [Real.mul_rpow (by norm_num) (f_nonneg x),
          show (1 / 2 : ℝ) ^ γ = (2 : ℝ) ^ (-γ) by
            rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]] at h2
      exact h2
    have hsub : 2 * (1 - (2 : ℝ) ^ (-γ)) * (f x) ^ γ ≤ 2 * (r - OMA.S_mo_353644.V γ x) := by
      rw [V_eq]; dsimp only [r]; linarith
    have hposL : 0 < 2 * (1 - (2 : ℝ) ^ (-γ)) * (f x) ^ γ := by
      have := Real.rpow_pos_of_pos (f_pos x) γ; positivity
    have hinv := one_div_le_one_div_of_le (Real.sqrt_pos.mpr hposL) (Real.sqrt_le_sqrt hsub)
    have hsimp : 1 / Real.sqrt (2 * (1 - (2 : ℝ) ^ (-γ)) * (f x) ^ γ) =
        K_bulk * (f x) ^ (-γ / 2) := by
      have hfsqrt : Real.sqrt ((f x) ^ γ) = (f x) ^ (γ / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (f_nonneg x),
            show γ * (1 / 2 : ℝ) = γ / 2 by ring]
      rw [Real.sqrt_mul (by positivity), hfsqrt,
          show -γ / 2 = -(γ / 2) by ring, Real.rpow_neg (f_nonneg x)]
      dsimp only [K_bulk]
      rw [← one_div ((f x) ^ (γ / 2)), one_div_mul_one_div]
    linarith
  set nk : ℕ := pellQ k / 4
  have hq_eq : pellQ k = 4 * nk + 1 := by have := (pell_props k).2.2.1; omega
  have hq29 : 29 ≤ pellQ k :=
    le_trans (by norm_num : 29 ≤ 29 ^ 1) (le_trans (Nat.pow_le_pow_right (by norm_num) hk)
      (pellQ_ge_pow k))
  have hcov : Set.Ioo (0 : ℝ) (xPell k - 1 / 4) ⊆
      ⋃ n ∈ Finset.range (nk + 1), Set.Ico ((n : ℝ) - 1 / 4) ((n : ℝ) + 3 / 4) := by
    intro x hx
    have hxk : xPell k - 1 / 4 = (nk : ℝ) := by
      have : (pellQ k : ℝ) = 4 * (nk : ℝ) + 1 := by exact_mod_cast hq_eq
      unfold xPell; linarith
    rw [hxk] at hx
    set m0 : ℕ := ⌊x⌋₊
    have hm0_lt : m0 < nk := by
      have h1 : (m0 : ℝ) ≤ x := Nat.floor_le (le_of_lt hx.1)
      exact_mod_cast (lt_of_le_of_lt h1 hx.2)
    by_cases hfrac : x < (m0 : ℝ) + 3 / 4
    · refine Set.mem_iUnion₂.mpr ⟨m0, Finset.mem_range.mpr (by omega), ?_⟩
      have h1 : (m0 : ℝ) ≤ x := Nat.floor_le (le_of_lt hx.1)
      exact ⟨by linarith, hfrac⟩
    · push Not at hfrac
      refine Set.mem_iUnion₂.mpr ⟨m0 + 1, Finset.mem_range.mpr (by omega), ?_⟩
      have h1 : x < (m0 : ℝ) + 1 := Nat.lt_floor_add_one x
      exact ⟨by push_cast; linarith, by push_cast; linarith⟩
  have hsum_blocks : ∫⁻ x in Set.Ioo (0 : ℝ) (xPell k - 1 / 4),
      ENNReal.ofReal ((f x) ^ (-γ / 2)) ≤ ENNReal.ofReal (100 * Dpell k) := by
    have h1 := le_trans (MeasureTheory.lintegral_mono_set (μ := volume)
        (f := fun x => ENNReal.ofReal ((f x) ^ (-γ / 2))) hcov)
      (lintegral_biUnion_finset_le _ _ _)
    have h2 : ∑ n ∈ Finset.range (nk + 1),
          ∫⁻ x in Set.Ico ((n : ℝ) - 1 / 4) ((n : ℝ) + 3 / 4),
            ENNReal.ofReal ((f x) ^ (-γ / 2)) ≤
        ∑ n ∈ Finset.range (nk + 1), ENNReal.ofReal (5 + 2 * Real.log (1 / |betaVal n|)) :=
      Finset.sum_le_sum fun n _ =>
        le_trans (lintegral_Ico_le_Ioo _ _ _) (block_integral_bound hγ0 hγ1 n)
    have h3 : ∑ n ∈ Finset.range (nk + 1), ENNReal.ofReal (5 + 2 * Real.log (1 / |betaVal n|)) =
        ENNReal.ofReal (∑ n ∈ Finset.range (nk + 1), (5 + 2 * Real.log (1 / |betaVal n|))) := by
      symm; apply ENNReal.ofReal_sum_of_nonneg; intro n _
      have hlog := Real.log_nonneg (show 1 ≤ 1 / |betaVal n| by
        rw [one_le_div (abs_betaVal_pos n)]; linarith [abs_betaVal_le n])
      linarith
    have h4 : ∑ n ∈ Finset.range (nk + 1), (5 + 2 * Real.log (1 / |betaVal n|)) ≤
        100 * Dpell k := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← Finset.mul_sum]
      have hlog_bd := sum_log_inv_beta_le (nk + 1) (by omega)
      have hnk_D : ((nk + 1 : ℕ) : ℝ) ≤ Dpell k / 4 := by
        have hqR : (pellQ k : ℝ) = 4 * (nk : ℝ) + 1 := by exact_mod_cast hq_eq
        have hD2 := Dpell_ge_two_Q k
        have hnkR : (7 : ℝ) ≤ (nk : ℝ) := by exact_mod_cast (show 7 ≤ nk by omega)
        push_cast; linarith
      push_cast at hlog_bd hnk_D ⊢
      linarith only [hlog_bd, hnk_D]
    exact le_trans h1 (le_trans h2 (by rw [h3]; exact ENNReal.ofReal_le_ofReal h4))
  calc ∫⁻ x in Set.Ioo (0 : ℝ) (xPell k - 1 / 4),
        ENNReal.ofReal (1 / Real.sqrt (2 * (r - OMA.S_mo_353644.V γ x)))
      ≤ ∫⁻ x in Set.Ioo (0 : ℝ) (xPell k - 1 / 4),
          ENNReal.ofReal (K_bulk * (f x) ^ (-γ / 2)) :=
        lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hpt))
    _ = ENNReal.ofReal K_bulk *
          ∫⁻ x in Set.Ioo (0 : ℝ) (xPell k - 1 / 4), ENNReal.ofReal ((f x) ^ (-γ / 2)) := by
        rw [← MeasureTheory.lintegral_const_mul _ (measurable_f_rpow_neg γ)]
        congr 1; ext x; rw [ENNReal.ofReal_mul hKb_pos.le]
    _ ≤ ENNReal.ofReal K_bulk * ENNReal.ofReal (100 * Dpell k) := by gcongr
    _ = ENNReal.ofReal (100 * K_bulk * Dpell k) := by
        rw [← ENNReal.ofReal_mul hKb_pos.le]; congr 1; ring

private lemma s_liminf_tail_bound {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) {k : ℕ} (hk : 1 ≤ k)
    (ha_gt : xPell k - 1 / 4 < OMA.S_mo_353644.a γ (-((3 / (Dpell k) ^ 2) ^ γ)))
    (ha_lt : OMA.S_mo_353644.a γ (-((3 / (Dpell k) ^ 2) ^ γ)) < xPell k - 1 / (4 * Dpell k))
    (hfa : f (OMA.S_mo_353644.a γ (-((3 / (Dpell k) ^ 2) ^ γ))) = 3 / (Dpell k) ^ 2) :
    let δ : ℝ := 3 / (Dpell k) ^ 2
    let r : ℝ := -(δ ^ γ)
    let K_tail : ℝ := 1 / Real.sqrt (2 * γ * (4 : ℝ) ^ γ)
    ∫⁻ x in Set.Ico (xPell k - 1 / 4) (OMA.S_mo_353644.a γ r),
      ENNReal.ofReal (1 / Real.sqrt (2 * (r - OMA.S_mo_353644.V γ x))) ≤
      ENNReal.ofReal (4 * K_tail * Dpell k) := by
  intro δ r K_tail
  have hDpos := Dpell_pos k
  have hD70 := Dpell_ge_seventy hk
  have hδ_pos : 0 < δ := by positivity
  have hKt_pos : 0 < K_tail := by positivity
  set ar : ℝ := OMA.S_mo_353644.a γ r
  set ts : ℝ := xPell k - ar
  have hts_gt : 1 / (4 * Dpell k) < ts := by simp only [ts, ar]; linarith
  have hts_pos : 0 < ts := lt_trans (by positivity) hts_gt
  have hts_lt : ts < 1 / 4 := by simp only [ts, ar]; linarith
  have h4pow : (4 : ℝ) ^ (γ - 1) * 4 = (4 : ℝ) ^ γ := by
    rw [← Real.rpow_add_one (by norm_num : (4 : ℝ) ≠ 0), sub_add_cancel]
  set mid : ℝ := xPell k - min (2 * ts) (1 / 4)
  have hmid_lo : xPell k - 1 / 4 ≤ mid := by
    simp only [mid]; linarith [min_le_right (2 * ts) (1 / 4)]
  have hmid_hi : mid < ar := by
    simp only [mid, ts]
    linarith [lt_min (by linarith : ts < 2 * ts) hts_lt]
  have hsplit_t : ∫⁻ x in Set.Ico (xPell k - 1 / 4) ar,
      ENNReal.ofReal (1 / Real.sqrt (2 * (r - OMA.S_mo_353644.V γ x))) ≤
      (∫⁻ x in Set.Ico (xPell k - 1 / 4) mid,
        ENNReal.ofReal (1 / Real.sqrt (2 * (r - OMA.S_mo_353644.V γ x)))) +
      (∫⁻ x in Set.Ioo mid ar,
        ENNReal.ofReal (1 / Real.sqrt (2 * (r - OMA.S_mo_353644.V γ x)))) := by
    have h1 := le_trans (MeasureTheory.lintegral_mono_set (μ := volume)
        (f := fun x => ENNReal.ofReal (1 / Real.sqrt (2 * (r - OMA.S_mo_353644.V γ x))))
        (show Set.Ico (xPell k - 1 / 4) ar ⊆ Set.Ico (xPell k - 1 / 4) mid ∪ Set.Ico mid ar by
          intro x hx; by_cases h : x < mid
          · exact Or.inl ⟨hx.1, h⟩
          · exact Or.inr ⟨not_lt.mp h, hx.2⟩))
      (MeasureTheory.lintegral_union_le _ _ _)
    exact le_trans h1 (add_le_add le_rfl (lintegral_Ico_le_Ioo _ _ _))
  have ht1 : ∫⁻ x in Set.Ico (xPell k - 1 / 4) mid,
      ENNReal.ofReal (1 / Real.sqrt (2 * (r - OMA.S_mo_353644.V γ x))) ≤
      ENNReal.ofReal (K_tail * Dpell k) := by
    have hpt1 : ∀ x ∈ Set.Ico (xPell k - 1 / 4) mid,
        ENNReal.ofReal (1 / Real.sqrt (2 * (r - OMA.S_mo_353644.V γ x))) ≤
          ENNReal.ofReal (4 * K_tail * Dpell k) := by
      intro x hx; apply ENNReal.ofReal_le_ofReal
      set t : ℝ := xPell k - x
      have ht_le : t ≤ 1 / 4 := by simp only [t]; linarith [hx.1]
      have ht_ge2 : 2 * ts ≤ t := by
        have hlt_m : min (2 * ts) (1 / 4) < t := by simp only [t, mid] at hx ⊢; linarith [hx.2]
        rcases min_cases (2 * ts) (1 / 4) with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> linarith
      have hf_sub : 12 * ts ^ 2 ≤ f x - δ := by
        have h1 := f_tail_quad_lower hts_gt (by linarith : ts ≤ t) ht_le
        have hxt : xPell k - t = x := by simp only [t]; ring
        have hts_eq : xPell k - ts = ar := by simp only [ts]; ring
        rw [hxt, hts_eq, hfa] at h1
        dsimp only [δ]; nlinarith
      have hcoef : 2 * γ * (4 : ℝ) ^ γ * ts ^ 2 ≤ 2 * (r - OMA.S_mo_353644.V γ x) := by
        have h1 := rpow_sub_ge_linear hγ0 hγ1 hδ_pos (by nlinarith : δ ≤ f x) (f_le_four x)
        have h2 : 3 * γ * (4 : ℝ) ^ γ * ts ^ 2 ≤ γ * (4 : ℝ) ^ (γ - 1) * (f x - δ) := by
          have h2a := mul_le_mul_of_nonneg_left hf_sub
            (show 0 ≤ γ * (4 : ℝ) ^ (γ - 1) by positivity)
          have h2b : γ * (4 : ℝ) ^ (γ - 1) * (12 * ts ^ 2) =
              3 * γ * ((4 : ℝ) ^ (γ - 1) * 4) * ts ^ 2 := by ring
          rw [h2b, h4pow] at h2a; exact h2a
        have hrV : (f x) ^ γ - δ ^ γ = r - OMA.S_mo_353644.V γ x := by
          rw [V_eq]; dsimp only [r]; ring
        have hpos : 0 ≤ γ * (4 : ℝ) ^ γ * ts ^ 2 := by positivity
        linarith only [h1, h2, hrV, hpos]
      have hinv := one_div_le_one_div_of_le
        (Real.sqrt_pos.mpr (by positivity : 0 < 2 * γ * (4 : ℝ) ^ γ * ts ^ 2))
        (Real.sqrt_le_sqrt hcoef)
      have hsimp : 1 / Real.sqrt (2 * γ * (4 : ℝ) ^ γ * ts ^ 2) = K_tail * (1 / ts) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hts_pos.le]
        dsimp only [K_tail]; ring
      have hts_inv : 1 / ts ≤ 4 * Dpell k := by
        rw [div_le_iff₀ hts_pos]
        have h := le_of_lt hts_gt; rw [div_le_iff₀ (by positivity)] at h; linarith
      calc 1 / Real.sqrt (2 * (r - OMA.S_mo_353644.V γ x))
          ≤ K_tail * (1 / ts) := by linarith
        _ ≤ K_tail * (4 * Dpell k) := mul_le_mul_of_nonneg_left hts_inv hKt_pos.le
        _ = 4 * K_tail * Dpell k := by ring
    calc ∫⁻ x in Set.Ico (xPell k - 1 / 4) mid,
          ENNReal.ofReal (1 / Real.sqrt (2 * (r - OMA.S_mo_353644.V γ x)))
        ≤ ∫⁻ _ in Set.Ico (xPell k - 1 / 4) mid, ENNReal.ofReal (4 * K_tail * Dpell k) :=
          lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ico).mpr (Eventually.of_forall hpt1))
      _ = ENNReal.ofReal (4 * K_tail * Dpell k) * volume (Set.Ico (xPell k - 1 / 4) mid) :=
          setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (4 * K_tail * Dpell k) * ENNReal.ofReal (1 / 4) := by
          rw [Real.volume_Ico]; gcongr
          have : mid ≤ xPell k := by
            simp only [mid]
            linarith [lt_min (by linarith : (0 : ℝ) < 2 * ts) (by norm_num : (0 : ℝ) < 1 / 4)]
          linarith
      _ = ENNReal.ofReal (K_tail * Dpell k) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have ht2 : ∫⁻ x in Set.Ioo mid ar,
      ENNReal.ofReal (1 / Real.sqrt (2 * (r - OMA.S_mo_353644.V γ x))) ≤
      ENNReal.ofReal (3 * K_tail * Dpell k) := by
    have hpt2 : ∀ x ∈ Set.Ioo mid ar,
        ENNReal.ofReal (1 / Real.sqrt (2 * (r - OMA.S_mo_353644.V γ x))) ≤
          ENNReal.ofReal ((K_tail / Real.sqrt ts) * (1 / Real.sqrt (ar - x))) := by
      intro x hx; apply ENNReal.ofReal_le_ofReal
      set t : ℝ := xPell k - x
      have ht_gt : ts < t := by simp only [t, ts]; linarith [hx.2]
      have ht_le : t ≤ 1 / 4 := by simp only [t]; linarith [hx.1, hmid_lo]
      have harx : 0 < ar - x := sub_pos.mpr hx.2
      have hf_sub : 8 * ts * (ar - x) ≤ f x - δ := by
        have h1 := f_tail_quad_lower hts_gt (le_of_lt ht_gt) ht_le
        have hxt : xPell k - t = x := by simp only [t]; ring
        have hts_eq : xPell k - ts = ar := by simp only [ts]; ring
        rw [hxt, hts_eq, hfa] at h1
        have hdiff_eq : t - ts = ar - x := by simp only [t, ts]; ring
        have : t ^ 2 - ts ^ 2 = (t + ts) * (ar - x) := by rw [← hdiff_eq]; ring
        rw [this] at h1; dsimp only [δ]; nlinarith
      have hcoef : 2 * γ * (4 : ℝ) ^ γ * ts * (ar - x) ≤ 2 * (r - OMA.S_mo_353644.V γ x) := by
        have h1 := rpow_sub_ge_linear hγ0 hγ1 hδ_pos (by nlinarith : δ ≤ f x) (f_le_four x)
        have h2 : 2 * γ * (4 : ℝ) ^ γ * ts * (ar - x) ≤ γ * (4 : ℝ) ^ (γ - 1) * (f x - δ) := by
          have h2a := mul_le_mul_of_nonneg_left hf_sub
            (show 0 ≤ γ * (4 : ℝ) ^ (γ - 1) by positivity)
          have h2b : γ * (4 : ℝ) ^ (γ - 1) * (8 * ts * (ar - x)) =
              2 * γ * ((4 : ℝ) ^ (γ - 1) * 4) * ts * (ar - x) := by ring
          rw [h2b, h4pow] at h2a; exact h2a
        have hrV : (f x) ^ γ - δ ^ γ = r - OMA.S_mo_353644.V γ x := by
          rw [V_eq]; dsimp only [r]; ring
        have hpos : 0 ≤ γ * (4 : ℝ) ^ γ * ts * (ar - x) := by positivity
        linarith only [h1, h2, hrV, hpos]
      have hinv := one_div_le_one_div_of_le
        (Real.sqrt_pos.mpr (by positivity : 0 < 2 * γ * (4 : ℝ) ^ γ * ts * (ar - x)))
        (Real.sqrt_le_sqrt hcoef)
      have hsimp : 1 / Real.sqrt (2 * γ * (4 : ℝ) ^ γ * ts * (ar - x)) =
          (K_tail / Real.sqrt ts) * (1 / Real.sqrt (ar - x)) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
        dsimp only [K_tail]; ring
      linarith
    have hlen : ar - mid ≤ ts := by
      simp only [mid, ts]; linarith [min_le_left (2 * ts) (1 / 4)]
    calc ∫⁻ x in Set.Ioo mid ar,
          ENNReal.ofReal (1 / Real.sqrt (2 * (r - OMA.S_mo_353644.V γ x)))
        ≤ ∫⁻ x in Set.Ioo mid ar,
            ENNReal.ofReal ((K_tail / Real.sqrt ts) * (1 / Real.sqrt (ar - x))) :=
          lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hpt2))
      _ = ENNReal.ofReal (K_tail / Real.sqrt ts) *
            ∫⁻ x in Set.Ioo mid ar, ENNReal.ofReal (1 / Real.sqrt (ar - x)) := by
          rw [← MeasureTheory.lintegral_const_mul _ (by fun_prop)]
          congr 1; ext x; rw [ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (K_tail / Real.sqrt ts) * ENNReal.ofReal (2 * Real.sqrt (ar - mid)) := by
          gcongr; exact setLIntegral_Ioo_inv_sqrt_le hmid_hi
      _ ≤ ENNReal.ofReal (K_tail / Real.sqrt ts) * ENNReal.ofReal (2 * Real.sqrt ts) := by
          gcongr
      _ = ENNReal.ofReal (2 * K_tail) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp [(Real.sqrt_pos.mpr hts_pos).ne']
      _ ≤ ENNReal.ofReal (3 * K_tail * Dpell k) := by
          apply ENNReal.ofReal_le_ofReal; nlinarith
  calc ∫⁻ x in Set.Ico (xPell k - 1 / 4) ar,
        ENNReal.ofReal (1 / Real.sqrt (2 * (r - OMA.S_mo_353644.V γ x)))
      ≤ ENNReal.ofReal (K_tail * Dpell k) + ENNReal.ofReal (3 * K_tail * Dpell k) :=
        le_trans hsplit_t (add_le_add ht1 ht2)
    _ = ENNReal.ofReal (4 * K_tail * Dpell k) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

private lemma s_liminf_upper_bound {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∃ᶠ r in 𝓝[<] (0 : ℝ),
        OMA.S_mo_353644.s γ r ≤ ENNReal.ofReal (C₁ * |r| ^ (-(1 : ℝ) / (2 * γ))) := by
  have h12 : 0 < 1 - (2 : ℝ) ^ (-γ) := by
    have := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith : -γ < 0)
    linarith
  set K_bulk : ℝ := 1 / Real.sqrt (2 * (1 - (2 : ℝ) ^ (-γ)))
  set K_tail : ℝ := 1 / Real.sqrt (2 * γ * (4 : ℝ) ^ γ)
  have hKb_pos : 0 < K_bulk := by positivity
  have hKt_pos : 0 < K_tail := by positivity
  set C₁ : ℝ := (100 * K_bulk + 4 * K_tail) * 2
  refine ⟨C₁, by positivity, ?_⟩
  let rseq' : ℕ → ℝ := fun k => -((3 / (Dpell (k + 1)) ^ 2) ^ γ)
  have htend : Tendsto rseq' atTop (𝓝[<] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun k => ?_⟩
    · have hsq : Tendsto (fun k => (Dpell (k + 1)) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          (tendsto_Dpell_atTop.comp (tendsto_add_atTop_nat 1))
      have hδ : Tendsto (fun k => 3 / (Dpell (k + 1)) ^ 2) atTop (𝓝 (0 : ℝ)) := by
        simpa using tendsto_const_nhds.div_atTop hsq
      have hrp : Tendsto (fun k => (3 / (Dpell (k + 1)) ^ 2) ^ γ) atTop (𝓝 ((0 : ℝ) ^ γ)) :=
        (Real.continuous_rpow_const hγ0.le).continuousAt.tendsto.comp hδ
      rw [Real.zero_rpow hγ0.ne'] at hrp
      simpa [rseq'] using hrp.neg
    · simp only [Set.mem_Iio, rseq']
      exact neg_lt_zero.mpr
        (Real.rpow_pos_of_pos (div_pos (by norm_num) (pow_pos (Dpell_pos _) 2)) γ)
  rw [Filter.frequently_iff]
  intro U hU
  obtain ⟨k0, hk0⟩ := (htend.eventually hU).exists
  refine ⟨rseq' k0, hk0, ?_⟩
  set k : ℕ := k0 + 1
  have hk1 : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le k0)
  have hDpos := Dpell_pos k
  have hD70 := Dpell_ge_seventy hk1
  set δ : ℝ := 3 / (Dpell k) ^ 2
  have hδ_pos : 0 < δ := by positivity
  set α : ℝ := 1 / (4 * Dpell k)
  have hα_lt : α < 1 / 4 := by simp only [α]; rw [div_lt_iff₀ (by positivity)]; linarith
  set r : ℝ := rseq' k0
  have hr_eq : r = -(δ ^ γ) := rfl
  have hr_neg : r < 0 := by rw [hr_eq]; exact neg_lt_zero.mpr (Real.rpow_pos_of_pos hδ_pos γ)
  have hr_gt2 : -(2 : ℝ) ^ γ < r := by
    rw [hr_eq]
    have : δ < 2 := by simp only [δ]; rw [div_lt_iff₀ (by positivity)]; nlinarith
    linarith [Real.rpow_lt_rpow hδ_pos.le this hγ0]
  have ⟨ha_pos, hVa, _⟩ := a_props hγ0 hr_gt2 hr_neg
  have hfa : f (OMA.S_mo_353644.a γ r) = δ := by
    have h1 : (f (OMA.S_mo_353644.a γ r)) ^ γ = δ ^ γ := by rw [V_eq, hr_eq] at hVa; linarith
    have h2 := congrArg (fun z : ℝ => z ^ (1 / γ)) h1
    simp only [← Real.rpow_mul (f_nonneg _), ← Real.rpow_mul hδ_pos.le,
               mul_one_div_cancel hγ0.ne', Real.rpow_one] at h2
    exact h2
  have ha_gt : xPell k - 1 / 4 < OMA.S_mo_353644.a γ r := by
    by_contra hle; push Not at hle
    have hge6 := f_ge_six_div_Dpell_sq hk1 (le_of_lt ha_pos) hle
    rw [hfa] at hge6
    have hpos : (0 : ℝ) < (Dpell k) ^ 2 := by positivity
    rw [div_le_div_iff₀ hpos hpos] at hge6; linarith
  have ha_lt : OMA.S_mo_353644.a γ r < xPell k - α := by
    have hfα : f (xPell k - α) < δ :=
      lt_of_le_of_lt (f_xPell_sub_alpha_le k)
        (div_lt_div_of_pos_right (by norm_num : (5 / 2 : ℝ) < 3) (pow_pos hDpos 2))
    have hVα : r < OMA.S_mo_353644.V γ (xPell k - α) := by
      rw [V_eq, hr_eq]; linarith [Real.rpow_lt_rpow (f_nonneg _) hfα hγ0]
    have hV0 : OMA.S_mo_353644.V γ 0 < r := by rw [V_eq, f_zero]; linarith
    have hxα_pos : 0 ≤ xPell k - α := by
      have hq29 : 29 ≤ pellQ k :=
        le_trans (by norm_num : 29 ≤ 29 ^ 1) (le_trans (Nat.pow_le_pow_right (by norm_num) hk1)
          (pellQ_ge_pow k))
      have : (29 : ℝ) ≤ (pellQ k : ℝ) := by exact_mod_cast hq29
      unfold xPell; linarith
    obtain ⟨y, hyI, hVy⟩ := intermediate_value_Icc hxα_pos (continuous_V γ hγ0).continuousOn
      ⟨le_of_lt hV0, le_of_lt hVα⟩
    have hy_pos : 0 < y := by
      refine lt_of_le_of_ne hyI.1 ?_
      intro hy0; rw [hy0, hVy] at hV0; exact lt_irrefl _ hV0
    have hy_lt : y < xPell k - α := by
      refine lt_of_le_of_ne hyI.2 ?_
      intro hyeq; rw [← hyeq, hVy] at hVα; exact lt_irrefl _ hVα
    have hbdd : BddBelow {x : ℝ | 0 < x ∧ OMA.S_mo_353644.V γ x = r} :=
      ⟨0, fun x hx => le_of_lt hx.1⟩
    exact lt_of_le_of_lt (csInf_le hbdd ⟨hy_pos, hVy⟩) hy_lt
  have hcov : Set.Ioo (0 : ℝ) (OMA.S_mo_353644.a γ r) ⊆
      Set.Ioo (0 : ℝ) (xPell k - 1 / 4) ∪ Set.Ico (xPell k - 1 / 4) (OMA.S_mo_353644.a γ r) := by
    intro x hx; by_cases h : x < xPell k - 1 / 4
    · exact Or.inl ⟨hx.1, h⟩
    · exact Or.inr ⟨not_lt.mp h, hx.2⟩
  have hsplit := le_trans (MeasureTheory.lintegral_mono_set (μ := volume)
      (f := fun x => ENNReal.ofReal (1 / Real.sqrt (2 * (r - OMA.S_mo_353644.V γ x)))) hcov)
    (MeasureTheory.lintegral_union_le _ _ _)
  have hbulk := s_liminf_bulk_bound hγ0 hγ1 hk1
  have htail := s_liminf_tail_bound hγ0 hγ1 hk1 ha_gt ha_lt hfa
  have hD_le : Dpell k ≤ 2 * |r| ^ (-(1 : ℝ) / (2 * γ)) := by
    have habsr : |r| = δ ^ γ := by rw [abs_of_neg hr_neg, hr_eq, neg_neg]
    have hpow : |r| ^ (-(1 : ℝ) / (2 * γ)) = δ ^ (-(1 / 2 : ℝ)) := by
      rw [habsr, ← Real.rpow_mul hδ_pos.le]; congr 1; field_simp [hγ0.ne']
    rw [hpow]
    have hsq : (δ ^ (-(1 / 2 : ℝ))) ^ 2 = (Dpell k) ^ 2 / 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hδ_pos.le]
      rw [show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
      simp only [δ]; field_simp [hDpos.ne']
    have hnn : 0 ≤ δ ^ (-(1 / 2 : ℝ)) := by positivity
    nlinarith only [hsq, hnn, hDpos]
  calc OMA.S_mo_353644.s γ r
      ≤ ENNReal.ofReal (100 * K_bulk * Dpell k) + ENNReal.ofReal (4 * K_tail * Dpell k) :=
        le_trans hsplit (add_le_add hbulk htail)
    _ = ENNReal.ofReal ((100 * K_bulk + 4 * K_tail) * Dpell k) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    _ ≤ ENNReal.ofReal (C₁ * |r| ^ (-(1 : ℝ) / (2 * γ))) := by
        apply ENNReal.ofReal_le_ofReal
        simp only [C₁]
        have hK : 0 ≤ 100 * K_bulk + 4 * K_tail := by positivity
        nlinarith only [hD_le, hK]

/-! ### Section 8: Record local minima with `s = ⊤`, left-finiteness, and left-blowup -/

private lemma record_min_exists (k : ℕ) (hk : 1 ≤ k) :
    ∃ xstar : ℝ,
      xPell k - 1 / 4 < xstar ∧
      xstar < xPell k + 1 / 2 ∧
      f xstar ≤ 2 / (Dpell k) ^ 2 ∧
      df xstar = 0 ∧
      (∀ x : ℝ, 0 ≤ x → x < xstar → f xstar < f x) := by
  have hD70 := Dpell_ge_seventy hk
  set bR : ℝ := xPell k + 1 / 2
  have hbR_pos : (0 : ℝ) ≤ bR := by unfold bR xPell; positivity
  obtain ⟨xm, hxm_mem, hxm_min⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := bR)).exists_isMinOn ⟨0, le_rfl, hbR_pos⟩
      continuous_f.continuousOn
  set M : ℝ := f xm
  set T : Set ℝ := {x ∈ Set.Icc (0 : ℝ) bR | f x = M}
  have hT_ne : T.Nonempty := ⟨xm, hxm_mem, rfl⟩
  have hT_closed : IsClosed T :=
    isClosed_Icc.inter (isClosed_eq continuous_f continuous_const)
  have hT_bdd : BddBelow T := ⟨0, fun x hx => hx.1.1⟩
  set xstar : ℝ := sInf T
  have hxstar_mem : xstar ∈ T := hT_closed.csInf_mem hT_ne hT_bdd
  have hfxstar : f xstar = M := hxstar_mem.2
  have hM_le : M ≤ 2 / (Dpell k) ^ 2 := by
    have hxP_mem : xPell k ∈ Set.Icc (0 : ℝ) bR :=
      ⟨by unfold xPell; positivity, by simp only [bR]; linarith⟩
    exact le_trans (hxm_min hxP_mem) (f_xPell_le k)
  have hxstar_gt : xPell k - 1 / 4 < xstar := by
    by_contra hle; push Not at hle
    have h6 := f_ge_six_div_Dpell_sq hk hxstar_mem.1.1 hle
    rw [hfxstar] at h6
    have hle' := le_trans h6 hM_le
    have hpos : (0 : ℝ) < (Dpell k) ^ 2 := by positivity
    rw [div_le_div_iff₀ hpos hpos] at hle'; linarith
  have hxstar_lt : xstar < bR := by
    refine lt_of_le_of_ne hxstar_mem.1.2 ?_
    intro heq
    set nk : ℤ := (pellQ k : ℤ) / 4
    have hq_eq : (pellQ k : ℤ) = 4 * nk + 1 := by have := (pell_props k).2.2.1; omega
    have hqR : xPell k = (nk : ℝ) + 1 / 4 := by
      have : (pellQ k : ℝ) = 4 * (nk : ℝ) + 1 := by exact_mod_cast hq_eq
      unfold xPell; linarith
    have hsinb : Real.sin (2 * Real.pi * bR) = -1 := by
      have : 2 * Real.pi * bR = -(Real.pi / 2) + (nk + 1 : ℤ) * (2 * Real.pi) := by
        simp only [bR]; rw [hqR]; push_cast; ring
      rw [this, Real.sin_add_int_mul_two_pi, Real.sin_neg, Real.sin_pi_div_two]
    have hfbR : 2 ≤ f bR := by
      unfold f; linarith [Real.sin_le_one (2 * Real.pi * Real.sqrt 2 * bR)]
    rw [heq] at hfxstar
    have h2lt : 2 / (Dpell k) ^ 2 < 2 := by rw [div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  have hdf0 : df xstar = 0 := by
    have hmin_on : IsMinOn f (Set.Icc (0 : ℝ) bR) xstar := fun y hy => by
      rw [hfxstar]; exact hxm_min hy
    have hxs_pos : 0 < xstar := by
      have hq29 : 29 ≤ pellQ k :=
        le_trans (by norm_num : 29 ≤ 29 ^ 1) (le_trans (Nat.pow_le_pow_right (by norm_num) hk)
          (pellQ_ge_pow k))
      have : (29 : ℝ) ≤ (pellQ k : ℝ) := by exact_mod_cast hq29
      unfold xPell at hxstar_gt; linarith
    have hderiv0 : deriv f xstar = 0 :=
      (hmin_on.isLocalMin (Icc_mem_nhds hxs_pos hxstar_lt)).deriv_eq_zero
    rwa [(hasDerivAt_f xstar).deriv] at hderiv0
  refine ⟨xstar, hxstar_gt, hxstar_lt, by rwa [hfxstar], hdf0, ?_⟩
  intro x hx0 hxlt
  have hx_mem : x ∈ Set.Icc (0 : ℝ) bR := ⟨hx0, le_of_lt (lt_trans hxlt hxstar_lt)⟩
  have hge : M ≤ f x := hxm_min hx_mem
  have hne : f x ≠ M := fun heq => by
    have : xstar ≤ x := csInf_le hT_bdd ⟨hx_mem, heq⟩; linarith
  rw [hfxstar]; exact lt_of_le_of_ne hge hne.symm

private lemma f_sub_le_quad_at_crit {xstar x : ℝ} (hdf : df xstar = 0) (hx : x ≤ xstar) :
    f x - f xstar ≤ 6 * Real.pi ^ 2 * (xstar - x) ^ 2 := by
  have hddf_le : ∀ t : ℝ, ddf t ≤ 12 * Real.pi ^ 2 := by
    intro t; unfold ddf
    nlinarith [Real.sin_le_one (2 * Real.pi * t),
               Real.sin_le_one (2 * Real.pi * Real.sqrt 2 * t), sq_nonneg Real.pi]
  have hdf_ge : ∀ t : ℝ, t ≤ xstar → -12 * Real.pi ^ 2 * (xstar - t) ≤ df t := by
    intro t ht
    have h := sub_le_of_hasDerivAt_le (g := df) (g' := ddf) (C := 12 * Real.pi ^ 2) ht
      (fun u _ => hasDerivAt_df u) (fun u _ => hddf_le u)
    rw [hdf, zero_sub] at h; linarith
  let g : ℝ → ℝ := fun t => f t - 6 * Real.pi ^ 2 * (xstar - t) ^ 2
  let g' : ℝ → ℝ := fun t => df t + 12 * Real.pi ^ 2 * (xstar - t)
  have hdg : ∀ t, HasDerivAt g (g' t) t := by
    intro t
    have hsq : HasDerivAt (fun u => 6 * Real.pi ^ 2 * (xstar - u) ^ 2)
        (6 * Real.pi ^ 2 * (2 * (xstar - t) ^ 1 * (-1))) t := by
      have h1 := (hasDerivAt_pow 2 (xstar - t)).comp t ((hasDerivAt_id t).const_sub xstar)
      exact h1.const_mul (6 * Real.pi ^ 2)
    have heq : df t - 6 * Real.pi ^ 2 * (2 * (xstar - t) ^ 1 * (-1)) = g' t := by
      dsimp only [g']; ring
    rw [← heq]
    exact (hasDerivAt_f t).sub hsq
  have hmvt := sub_ge_of_hasDerivAt_ge (C := 0) hx (fun t _ => hdg t)
    (fun t ht => by dsimp only [g']; linarith [hdf_ge t (le_of_lt ht.2)])
  dsimp only [g] at hmvt
  have h0 : xstar - xstar = 0 := sub_self xstar
  rw [h0] at hmvt
  nlinarith

private lemma s_record_point_props {γ xs : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hxs_pos : 0 < xs) (hM_lt : f xs < 1 / 2) (hdf0 : df xs = 0)
    (hstrict : ∀ x : ℝ, 0 ≤ x → x < xs → f xs < f x) :
    let rk : ℝ := OMA.S_mo_353644.V γ xs
    OMA.S_mo_353644.s γ rk = ⊤ ∧
    (∀ᶠ r in 𝓝[<] rk, OMA.S_mo_353644.s γ r < ⊤) ∧
    Tendsto (OMA.S_mo_353644.s γ) (𝓝[<] rk) (𝓝 (⊤ : ℝ≥0∞)) := by
  intro rk
  set M : ℝ := f xs
  have hM_pos : 0 < M := f_pos xs
  have hrk_eq : rk = -(M ^ γ) := rfl
  have hrk_neg : rk < 0 := by rw [hrk_eq]; exact neg_lt_zero.mpr (Real.rpow_pos_of_pos hM_pos γ)
  have ha_rk : OMA.S_mo_353644.a γ rk = xs := by
    have hbdd : BddBelow {x : ℝ | 0 < x ∧ OMA.S_mo_353644.V γ x = rk} :=
      ⟨0, fun x hx => le_of_lt hx.1⟩
    refine le_antisymm (csInf_le hbdd ⟨hxs_pos, rfl⟩) (le_csInf ⟨xs, hxs_pos, rfl⟩ ?_)
    rintro y ⟨hy0, hVy⟩
    by_contra hlt; push Not at hlt
    have h2 := Real.rpow_lt_rpow hM_pos.le (hstrict y (le_of_lt hy0) hlt) hγ0
    rw [V_eq, hrk_eq] at hVy; linarith
  set C_M : ℝ := 12 * Real.pi ^ 2 * γ * M ^ (γ - 1)
  have hCM_pos : 0 < C_M := by positivity
  have hquad_int : ∀ r ≤ rk, ∀ x ∈ Set.Ioo (0 : ℝ) xs, OMA.S_mo_353644.V γ x < r →
      ENNReal.ofReal ((1 / Real.sqrt C_M) * (1 / (xs - x))) ≤
        ENNReal.ofReal (1 / Real.sqrt (2 * (r - OMA.S_mo_353644.V γ x))) := by
    intro r hr x hx hrV
    apply ENNReal.ofReal_le_ofReal
    have hfx_gt : M < f x := hstrict x (le_of_lt hx.1) hx.2
    have h1 := f_sub_le_quad_at_crit hdf0 (le_of_lt hx.2)
    have h2 := rpow_sub_le_linear hγ0 hγ1 hM_pos (le_of_lt hfx_gt)
    have h3 : 2 * (r - OMA.S_mo_353644.V γ x) ≤ C_M * (xs - x) ^ 2 := by
      rw [V_eq]
      have h4 : r - -(f x) ^ γ ≤ (f x) ^ γ - M ^ γ := by linarith
      have h5 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ γ * M ^ (γ - 1) by positivity)
      simp only [C_M]; linarith
    have hpos : 0 < 2 * (r - OMA.S_mo_353644.V γ x) := by linarith
    have hsqrt_le : Real.sqrt (2 * (r - OMA.S_mo_353644.V γ x)) ≤ Real.sqrt C_M * (xs - x) := by
      calc Real.sqrt (2 * (r - OMA.S_mo_353644.V γ x))
          ≤ Real.sqrt (C_M * (xs - x) ^ 2) := Real.sqrt_le_sqrt h3
        _ = Real.sqrt C_M * Real.sqrt ((xs - x) ^ 2) := Real.sqrt_mul hCM_pos.le _
        _ = Real.sqrt C_M * (xs - x) := by rw [Real.sqrt_sq (by linarith [hx.2])]
    have hinv := one_div_le_one_div_of_le (Real.sqrt_pos.mpr hpos) hsqrt_le
    have : 1 / (Real.sqrt C_M * (xs - x)) = (1 / Real.sqrt C_M) * (1 / (xs - x)) := by
      rw [one_div_mul_one_div]
    linarith
  have hs_top : OMA.S_mo_353644.s γ rk = ⊤ := by
    unfold OMA.S_mo_353644.s; rw [ha_rk]
    have hge : ENNReal.ofReal (1 / Real.sqrt C_M) *
          ∫⁻ x in Set.Ioo (0 : ℝ) xs, ENNReal.ofReal (1 / (xs - x)) ≤
        ∫⁻ x in Set.Ioo (0 : ℝ) xs,
          ENNReal.ofReal (1 / Real.sqrt (2 * (rk - OMA.S_mo_353644.V γ x))) := by
      rw [← MeasureTheory.lintegral_const_mul _ (by fun_prop)]
      refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioo).mpr
        (Eventually.of_forall fun x hx => ?_))
      rw [← ENNReal.ofReal_mul (by positivity)]
      have hrV : OMA.S_mo_353644.V γ x < rk := by
        rw [V_eq, hrk_eq]
        linarith [Real.rpow_lt_rpow hM_pos.le (hstrict x (le_of_lt hx.1) hx.2) hγ0]
      exact hquad_int rk le_rfl x hx hrV
    rw [setLIntegral_Ioo_inv_sub_eq_top hxs_pos,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'] at hge
    exact top_unique hge
  -- Find η ∈ (0, xs / 2) with ddf ≥ 1 on [xs - η, xs]
  have hddf_xs : 1 < ddf xs := by
    have hM_lt' : 2 - Real.sin (2 * Real.pi * xs) -
        Real.sin (2 * Real.pi * Real.sqrt 2 * xs) < 1 / 2 := hM_lt
    have hs1 : 1 / 2 < Real.sin (2 * Real.pi * xs) := by
      linarith [Real.sin_le_one (2 * Real.pi * Real.sqrt 2 * xs)]
    have hs2 : 1 / 2 < Real.sin (2 * Real.pi * Real.sqrt 2 * xs) := by
      linarith [Real.sin_le_one (2 * Real.pi * xs)]
    unfold ddf; nlinarith [Real.pi_gt_three]
  have hnhds := continuous_ddf.continuousAt.eventually (lt_mem_nhds hddf_xs)
  rw [Metric.eventually_nhds_iff] at hnhds
  obtain ⟨ε0, hε0_pos, hε0⟩ := hnhds
  set η : ℝ := min (ε0 / 2) (xs / 2)
  have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
  have hη_lt_xs : η < xs := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hddf_ge1 : ∀ x ∈ Set.Icc (xs - η) xs, 1 ≤ ddf x := by
    intro x hx
    have hdist : dist x xs < ε0 := by
      rw [Real.dist_eq, abs_lt]
      have : η ≤ ε0 / 2 := min_le_left _ _
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact le_of_lt (hε0 hdist)
  have hdf_neg : ∀ x ∈ Set.Icc (xs - η) xs, df x ≤ -(xs - x) := by
    intro x hx
    have h := sub_ge_of_hasDerivAt_ge (g := df) (g' := ddf) (C := 1) hx.2
      (fun u _ => hasDerivAt_df u)
      (fun u hu => hddf_ge1 u ⟨le_trans hx.1 (le_of_lt hu.1), le_of_lt hu.2⟩)
    rw [hdf0, zero_sub] at h; linarith
  have hf_strict_anti : ∀ x y : ℝ, xs - η ≤ x → x < y → y ≤ xs → f y < f x := by
    intro x y hx hxy hy
    have hleft := sub_le_of_hasDerivAt_le (g := f) (g' := df) (C := -(xs - (x + y) / 2))
      (show x ≤ (x + y) / 2 by linarith) (fun u _ => hasDerivAt_f u)
      (fun u hu => by
        have := hdf_neg u ⟨le_trans hx (le_of_lt hu.1), by linarith [hu.2]⟩
        linarith [hu.2])
    have hright := sub_le_of_hasDerivAt_le (g := f) (g' := df) (C := 0)
      (show (x + y) / 2 ≤ y by linarith) (fun u _ => hasDerivAt_f u)
      (fun u hu => by
        have := hdf_neg u ⟨by linarith [hu.1], le_trans (le_of_lt hu.2) hy⟩
        linarith [hu.2])
    nlinarith
  obtain ⟨x1, hx1_mem, hx1_min⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := xs - η)).exists_isMinOn
      ⟨0, le_rfl, by linarith⟩ continuous_f.continuousOn
  set M1 : ℝ := f x1
  have hM_lt_M1 : M < M1 := hstrict x1 hx1_mem.1 (by linarith [hx1_mem.2])
  have hM1_le2 : M1 ≤ 2 := by
    have h0 : M1 ≤ f 0 := hx1_min (show (0 : ℝ) ∈ Set.Icc 0 (xs - η) from ⟨le_rfl, by linarith⟩)
    rwa [f_zero] at h0
  set r1 : ℝ := -(M1 ^ γ)
  have hr1_lt : r1 < rk := by
    rw [hrk_eq]; simp only [r1]; linarith [Real.rpow_lt_rpow hM_pos.le hM_lt_M1 hγ0]
  have hr1_ge : -(2 : ℝ) ^ γ ≤ r1 := by
    simp only [r1]; linarith [Real.rpow_le_rpow (f_nonneg x1) hM1_le2 hγ0.le]
  have ha_in : ∀ r ∈ Set.Ioo r1 rk,
      xs - η < OMA.S_mo_353644.a γ r ∧ OMA.S_mo_353644.a γ r < xs := by
    intro r hr
    have ⟨ha_pos, hVa, _⟩ := a_props hγ0 (by linarith [hr.1]) (lt_trans hr.2 hrk_neg)
    have hgt : xs - η < OMA.S_mo_353644.a γ r := by
      by_contra hle; push Not at hle
      have hfm : M1 ≤ f (OMA.S_mo_353644.a γ r) := hx1_min ⟨le_of_lt ha_pos, hle⟩
      have hVm : OMA.S_mo_353644.V γ (OMA.S_mo_353644.a γ r) ≤ r1 := by
        rw [V_eq]; simp only [r1]
        linarith [Real.rpow_le_rpow (f_nonneg x1) hfm hγ0.le]
      linarith [hr.1]
    have hlt : OMA.S_mo_353644.a γ r < xs := by
      have hV0 : OMA.S_mo_353644.V γ 0 < r := by rw [V_eq, f_zero]; linarith [hr.1]
      obtain ⟨y, hyI, hVy⟩ := intermediate_value_Icc hxs_pos.le (continuous_V γ hγ0).continuousOn
        ⟨le_of_lt hV0, le_of_lt hr.2⟩
      have hy_pos : 0 < y := by
        refine lt_of_le_of_ne hyI.1 ?_
        intro h0; rw [h0, hVy] at hV0; exact lt_irrefl _ hV0
      have hy_lt : y < xs := by
        refine lt_of_le_of_ne hyI.2 ?_
        intro hyeq; rw [hyeq] at hVy; linarith [hr.2]
      have hbdd : BddBelow {x : ℝ | 0 < x ∧ OMA.S_mo_353644.V γ x = r} :=
        ⟨0, fun x hx => le_of_lt hx.1⟩
      exact lt_of_le_of_lt (csInf_le hbdd ⟨hy_pos, hVy⟩) hy_lt
    exact ⟨hgt, hlt⟩
  have hs_fin : ∀ᶠ r in 𝓝[<] rk, OMA.S_mo_353644.s γ r < ⊤ := by
    filter_upwards [Ioo_mem_nhdsLT hr1_lt] with r hr
    have ⟨ha_gt, ha_lt⟩ := ha_in r hr
    have ⟨_, hVa, _⟩ := a_props hγ0 (by linarith [hr.1]) (lt_trans hr.2 hrk_neg)
    have hcov : Set.Ioo (0 : ℝ) (OMA.S_mo_353644.a γ r) ⊆
        Set.Ioo (0 : ℝ) (xs - η) ∪ Set.Ico (xs - η) (OMA.S_mo_353644.a γ r) := by
      intro x hx; by_cases h : x < xs - η; exact Or.inl ⟨hx.1, h⟩; exact Or.inr ⟨not_lt.mp h, hx.2⟩
    have hsplit : OMA.S_mo_353644.s γ r ≤
        (∫⁻ x in Set.Ioo (0 : ℝ) (xs - η),
          ENNReal.ofReal (1 / Real.sqrt (2 * (r - OMA.S_mo_353644.V γ x)))) +
        (∫⁻ x in Set.Ioo (xs - η) (OMA.S_mo_353644.a γ r),
          ENNReal.ofReal (1 / Real.sqrt (2 * (r - OMA.S_mo_353644.V γ x)))) := by
      have h1 := le_trans (MeasureTheory.lintegral_mono_set (μ := volume)
          (f := fun x => ENNReal.ofReal (1 / Real.sqrt (2 * (r - OMA.S_mo_353644.V γ x)))) hcov)
        (MeasureTheory.lintegral_union_le _ _ _)
      exact le_trans h1 (add_le_add le_rfl (lintegral_Ico_le_Ioo _ _ _))
    have hp1 : ∫⁻ x in Set.Ioo (0 : ℝ) (xs - η),
        ENNReal.ofReal (1 / Real.sqrt (2 * (r - OMA.S_mo_353644.V γ x))) < ⊤ := by
      have hpt : ∀ x ∈ Set.Ioo (0 : ℝ) (xs - η),
          ENNReal.ofReal (1 / Real.sqrt (2 * (r - OMA.S_mo_353644.V γ x))) ≤
            ENNReal.ofReal (1 / Real.sqrt (2 * (r - r1))) := by
        intro x hx; apply ENNReal.ofReal_le_ofReal
        have hfm : M1 ≤ f x := hx1_min ⟨le_of_lt hx.1, le_of_lt hx.2⟩
        have hVx : OMA.S_mo_353644.V γ x ≤ r1 := by
          rw [V_eq]; simp only [r1]
          linarith [Real.rpow_le_rpow (f_nonneg x1) hfm hγ0.le]
        exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith [hr.1]))
          (Real.sqrt_le_sqrt (by linarith))
      have hle : ∫⁻ x in Set.Ioo (0 : ℝ) (xs - η),
          ENNReal.ofReal (1 / Real.sqrt (2 * (r - OMA.S_mo_353644.V γ x))) ≤
          ENNReal.ofReal (1 / Real.sqrt (2 * (r - r1))) * ENNReal.ofReal (xs - η) := by
        calc ∫⁻ x in Set.Ioo (0 : ℝ) (xs - η),
              ENNReal.ofReal (1 / Real.sqrt (2 * (r - OMA.S_mo_353644.V γ x)))
            ≤ ∫⁻ _ in Set.Ioo (0 : ℝ) (xs - η),
                ENNReal.ofReal (1 / Real.sqrt (2 * (r - r1))) :=
              lintegral_mono_ae
                ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hpt))
          _ = ENNReal.ofReal (1 / Real.sqrt (2 * (r - r1))) * volume (Set.Ioo (0 : ℝ) (xs - η)) :=
              setLIntegral_const _ _
          _ = ENNReal.ofReal (1 / Real.sqrt (2 * (r - r1))) * ENNReal.ofReal (xs - η) := by
              rw [Real.volume_Ioo, sub_zero]
      exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    have hp2 : ∫⁻ x in Set.Ioo (xs - η) (OMA.S_mo_353644.a γ r),
        ENNReal.ofReal (1 / Real.sqrt (2 * (r - OMA.S_mo_353644.V γ x))) < ⊤ := by
      set slope : ℝ := xs - OMA.S_mo_353644.a γ r
      have hslope_pos : 0 < slope := sub_pos.mpr ha_lt
      set K2 : ℝ := 1 / Real.sqrt (2 * γ * (4 : ℝ) ^ (γ - 1) * slope)
      have hK2_pos : 0 < K2 := by positivity
      have hpt : ∀ x ∈ Set.Ioo (xs - η) (OMA.S_mo_353644.a γ r),
          ENNReal.ofReal (1 / Real.sqrt (2 * (r - OMA.S_mo_353644.V γ x))) ≤
            ENNReal.ofReal (K2 * (1 / Real.sqrt (OMA.S_mo_353644.a γ r - x))) := by
        intro x hx; apply ENNReal.ofReal_le_ofReal
        have hf_sub : slope * (OMA.S_mo_353644.a γ r - x) ≤
            f x - f (OMA.S_mo_353644.a γ r) := by
          have h := sub_le_of_hasDerivAt_le (g := f) (g' := df) (C := -slope) (le_of_lt hx.2)
            (fun u _ => hasDerivAt_f u)
            (fun u hu => by
              have h1 := hdf_neg u ⟨le_trans (le_of_lt hx.1) (le_of_lt hu.1),
                le_trans (le_of_lt hu.2) (le_of_lt ha_lt)⟩
              simp only [slope]; linarith [hu.2])
          linarith
        have hcoef : 2 * γ * (4 : ℝ) ^ (γ - 1) * slope * (OMA.S_mo_353644.a γ r - x) ≤
            2 * (r - OMA.S_mo_353644.V γ x) := by
          have h1 := rpow_sub_ge_linear hγ0 hγ1 (f_pos (OMA.S_mo_353644.a γ r))
            (by have := sub_pos.mpr hx.2; nlinarith : f (OMA.S_mo_353644.a γ r) ≤ f x)
            (f_le_four x)
          have h2 : (f (OMA.S_mo_353644.a γ r)) ^ γ = -r := by rw [V_eq] at hVa; linarith
          rw [V_eq]
          have h3 := mul_le_mul_of_nonneg_left hf_sub
            (show 0 ≤ γ * (4 : ℝ) ^ (γ - 1) by positivity)
          linarith
        have hposL : 0 < 2 * γ * (4 : ℝ) ^ (γ - 1) * slope * (OMA.S_mo_353644.a γ r - x) := by
          have := sub_pos.mpr hx.2; positivity
        have hinv := one_div_le_one_div_of_le (Real.sqrt_pos.mpr hposL) (Real.sqrt_le_sqrt hcoef)
        have hsimp : 1 / Real.sqrt (2 * γ * (4 : ℝ) ^ (γ - 1) * slope *
            (OMA.S_mo_353644.a γ r - x)) =
            K2 * (1 / Real.sqrt (OMA.S_mo_353644.a γ r - x)) := by
          rw [Real.sqrt_mul (by positivity)]; simp only [K2]; ring
        linarith
      have hle : ∫⁻ x in Set.Ioo (xs - η) (OMA.S_mo_353644.a γ r),
          ENNReal.ofReal (1 / Real.sqrt (2 * (r - OMA.S_mo_353644.V γ x))) ≤
          ENNReal.ofReal K2 *
            ENNReal.ofReal (2 * Real.sqrt (OMA.S_mo_353644.a γ r - (xs - η))) := by
        calc ∫⁻ x in Set.Ioo (xs - η) (OMA.S_mo_353644.a γ r),
              ENNReal.ofReal (1 / Real.sqrt (2 * (r - OMA.S_mo_353644.V γ x)))
            ≤ ∫⁻ x in Set.Ioo (xs - η) (OMA.S_mo_353644.a γ r),
                ENNReal.ofReal (K2 * (1 / Real.sqrt (OMA.S_mo_353644.a γ r - x))) :=
              lintegral_mono_ae
                ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hpt))
          _ = ENNReal.ofReal K2 *
                ∫⁻ x in Set.Ioo (xs - η) (OMA.S_mo_353644.a γ r),
                  ENNReal.ofReal (1 / Real.sqrt (OMA.S_mo_353644.a γ r - x)) := by
              rw [← MeasureTheory.lintegral_const_mul _ (by fun_prop)]
              congr 1; ext x; rw [ENNReal.ofReal_mul hK2_pos.le]
          _ ≤ ENNReal.ofReal K2 *
                ENNReal.ofReal (2 * Real.sqrt (OMA.S_mo_353644.a γ r - (xs - η))) := by
              gcongr; exact setLIntegral_Ioo_inv_sqrt_le ha_gt
      exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    exact lt_of_le_of_lt hsplit (ENNReal.add_lt_top.mpr ⟨hp1, hp2⟩)
  have hs_tend : Tendsto (OMA.S_mo_353644.s γ) (𝓝[<] rk) (𝓝 (⊤ : ℝ≥0∞)) := by
    refine tendsto_order.mpr ⟨fun B hB => ?_, fun _ h => absurd h not_top_lt⟩
    set Bpos : ℝ := B.toReal + 1
    have hBpos : 0 < Bpos := by positivity
    set ε : ℝ := (η / 2) * Real.exp (-Bpos * Real.sqrt C_M)
    have hε_pos : 0 < ε := by positivity
    have hε_lt : ε < η := by
      have hexp : Real.exp (-Bpos * Real.sqrt C_M) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg C_M])
      simp only [ε]; nlinarith [hη_pos, hexp]
    have hf_eps : M < f (xs - ε) :=
      hf_strict_anti (xs - ε) xs (by linarith) (by linarith) le_rfl
    set r_eps : ℝ := max r1 (-((f (xs - ε)) ^ γ))
    have hr_eps_lt : r_eps < rk := by
      refine max_lt hr1_lt ?_
      rw [hrk_eq]; linarith [Real.rpow_lt_rpow hM_pos.le hf_eps hγ0]
    filter_upwards [Ioo_mem_nhdsLT hr_eps_lt] with r hr
    have hr_in : r ∈ Set.Ioo r1 rk := ⟨lt_of_le_of_lt (le_max_left _ _) hr.1, hr.2⟩
    have ⟨ha_gt, _⟩ := ha_in r hr_in
    have ⟨_, hVa, hlt_a⟩ := a_props hγ0 (by linarith [hr_in.1]) (lt_trans hr.2 hrk_neg)
    have ha_ge_eps : xs - ε ≤ OMA.S_mo_353644.a γ r := by
      by_contra hlt_eps; push Not at hlt_eps
      have hfa_gt := hf_strict_anti (OMA.S_mo_353644.a γ r) (xs - ε) (le_of_lt ha_gt) hlt_eps
        (by linarith)
      have hVa_lt : OMA.S_mo_353644.V γ (OMA.S_mo_353644.a γ r) < -((f (xs - ε)) ^ γ) := by
        rw [V_eq]; linarith [Real.rpow_lt_rpow (f_nonneg _) hfa_gt hγ0]
      have : -((f (xs - ε)) ^ γ) < r := lt_of_le_of_lt (le_max_right _ _) hr.1
      linarith
    have hsub : Set.Ioo (xs - η) (xs - ε) ⊆ Set.Ioo (0 : ℝ) (OMA.S_mo_353644.a γ r) :=
      Set.Ioo_subset_Ioo (by linarith) ha_ge_eps
    have h1 : ENNReal.ofReal ((1 / Real.sqrt C_M) *
          Real.log ((xs - (xs - η)) / (xs - (xs - ε)))) ≤ OMA.S_mo_353644.s γ r := by
      rw [ENNReal.ofReal_mul (by positivity),
          ← setLIntegral_Ioo_inv_sub_eq_log (by linarith : xs - η ≤ xs - ε) (by linarith)]
      refine le_trans ?_ (MeasureTheory.lintegral_mono_set hsub)
      rw [← MeasureTheory.lintegral_const_mul _ (by fun_prop)]
      refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioo).mpr
        (Eventually.of_forall fun x hx => ?_))
      rw [← ENNReal.ofReal_mul (by positivity)]
      have hx_in : x ∈ Set.Ioo (0 : ℝ) xs := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hrV : OMA.S_mo_353644.V γ x < r :=
        hlt_a x (le_of_lt hx_in.1) (lt_of_lt_of_le hx.2 ha_ge_eps)
      exact hquad_int r (le_of_lt hr.2) x hx_in hrV
    have hlog_ge : Bpos * Real.sqrt C_M ≤ Real.log ((xs - (xs - η)) / (xs - (xs - ε))) := by
      have hratio : (xs - (xs - η)) / (xs - (xs - ε)) = 2 * Real.exp (Bpos * Real.sqrt C_M) := by
        simp only [sub_sub_cancel, ε]
        rw [div_eq_iff hε_pos.ne']
        have hexp : Real.exp (Bpos * Real.sqrt C_M) * Real.exp (-Bpos * Real.sqrt C_M) = 1 := by
          rw [← Real.exp_add]; simp
        calc η = 2 * (η / 2) * 1 := by ring
          _ = 2 * (η / 2) * (Real.exp (Bpos * Real.sqrt C_M) *
              Real.exp (-Bpos * Real.sqrt C_M)) := by rw [hexp]
          _ = 2 * Real.exp (Bpos * Real.sqrt C_M) *
              (η / 2 * Real.exp (-Bpos * Real.sqrt C_M)) := by ring
      rw [hratio]
      calc Bpos * Real.sqrt C_M = Real.log (Real.exp (Bpos * Real.sqrt C_M)) :=
            (Real.log_exp _).symm
        _ ≤ Real.log (2 * Real.exp (Bpos * Real.sqrt C_M)) :=
            Real.log_le_log (Real.exp_pos _) (by linarith [Real.exp_pos (Bpos * Real.sqrt C_M)])
    have hval : Bpos ≤ (1 / Real.sqrt C_M) * Real.log ((xs - (xs - η)) / (xs - (xs - ε))) := by
      have hsp : 0 < Real.sqrt C_M := Real.sqrt_pos.mpr hCM_pos
      have := mul_le_mul_of_nonneg_left hlog_ge (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt C_M)
      have hcancel : (1 / Real.sqrt C_M) * (Bpos * Real.sqrt C_M) = Bpos := by
        field_simp [hsp.ne']
      linarith
    have hB_lt : B <
        ENNReal.ofReal ((1 / Real.sqrt C_M) * Real.log ((xs - (xs - η)) / (xs - (xs - ε)))) := by
      rw [← ENNReal.ofReal_toReal hB.ne]
      have hB_lt_pos : B.toReal < Bpos := by simp only [Bpos]; linarith
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith only [hB_lt_pos, hval])
    exact lt_of_lt_of_le hB_lt h1
  exact ⟨hs_top, hs_fin, hs_tend⟩

private lemma s_record_blowup {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ rseq : ℕ → ℝ,
      Tendsto rseq atTop (𝓝[<] (0 : ℝ)) ∧
      ∀ k : ℕ,
        OMA.S_mo_353644.s γ (rseq k) = ⊤ ∧
        (∀ᶠ r in 𝓝[<] (rseq k), OMA.S_mo_353644.s γ r < ⊤) ∧
        Tendsto (OMA.S_mo_353644.s γ) (𝓝[<] (rseq k)) (𝓝 (⊤ : ℝ≥0∞)) := by
  classical
  have hrec : ∀ k : ℕ, ∃ xstar : ℝ,
      xPell (k + 1) - 1 / 4 < xstar ∧
      xstar < xPell (k + 1) + 1 / 2 ∧
      f xstar ≤ 2 / (Dpell (k + 1)) ^ 2 ∧
      df xstar = 0 ∧
      (∀ x : ℝ, 0 ≤ x → x < xstar → f xstar < f x) :=
    fun k => record_min_exists (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
  let xseq : ℕ → ℝ := fun k => (hrec k).choose
  let rseq : ℕ → ℝ := fun k => OMA.S_mo_353644.V γ (xseq k)
  refine ⟨rseq, ?_, ?_⟩
  · rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun k => ?_⟩
    · have hDsq : Tendsto (fun k => (Dpell (k + 1)) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          (tendsto_Dpell_atTop.comp (tendsto_add_atTop_nat 1))
      have hhi : Tendsto (fun k => 2 / (Dpell (k + 1)) ^ 2) atTop (𝓝 (0 : ℝ)) := by
        simpa using tendsto_const_nhds.div_atTop hDsq
      have hf_zero_lim : Tendsto (fun k => f (xseq k)) atTop (𝓝 (0 : ℝ)) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi
          (fun k => f_nonneg (xseq k)) (fun k => (hrec k).choose_spec.2.2.1)
      have hrp : Tendsto (fun k => (f (xseq k)) ^ γ) atTop (𝓝 ((0 : ℝ) ^ γ)) :=
        (Real.continuous_rpow_const hγ0.le).continuousAt.tendsto.comp hf_zero_lim
      rw [Real.zero_rpow hγ0.ne'] at hrp
      simpa [rseq, V_eq] using hrp.neg
    · simp only [Set.mem_Iio, rseq, V_eq]
      exact neg_lt_zero.mpr (Real.rpow_pos_of_pos (f_pos _) γ)
  · intro k
    obtain ⟨hx_gt, _, hfx_le, hdf0, hstrict⟩ := (hrec k).choose_spec
    have hD70 := Dpell_ge_seventy (Nat.succ_le_succ (Nat.zero_le k))
    have hM_lt : f (xseq k) < 1 / 2 := by
      have : 2 / (Dpell (k + 1)) ^ 2 < 1 / 2 := by
        rw [div_lt_iff₀ (by positivity)]; nlinarith
      exact lt_of_le_of_lt hfx_le this
    have hxs_pos : 0 < xseq k := by
      have hq29 : 29 ≤ pellQ (k + 1) :=
        le_trans (by norm_num : 29 ≤ 29 ^ 1)
          (le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_succ (Nat.zero_le k)))
            (pellQ_ge_pow (k + 1)))
      have : (29 : ℝ) ≤ (pellQ (k + 1) : ℝ) := by exact_mod_cast hq29
      have hx_gt' : xPell (k + 1) - 1 / 4 < xseq k := hx_gt
      unfold xPell at hx_gt'; linarith
    exact s_record_point_props hγ0 hγ1 hxs_pos hM_lt hdf0 hstrict

lemma full_solution :
    ∀ γ : ℝ, 0 < γ → γ ≤ 1 →
      (∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧
        ∀ᶠ r in 𝓝[<] (0 : ℝ),
          0 < OMA.S_mo_353644.a γ r ∧ OMA.S_mo_353644.V γ (OMA.S_mo_353644.a γ r) = r ∧
          c₀ * |r| ^ (-(1 : ℝ) / (2 * γ)) ≤ OMA.S_mo_353644.a γ r ∧
          OMA.S_mo_353644.a γ r ≤ C₀ * |r| ^ (-(1 : ℝ) / (2 * γ))) ∧
      (∃ c₁ : ℝ, 0 < c₁ ∧
        ∀ᶠ r in 𝓝[<] (0 : ℝ),
          ENNReal.ofReal (c₁ * |r| ^ (-(1 : ℝ) / (2 * γ))) ≤ OMA.S_mo_353644.s γ r) ∧
      (∃ C₁ : ℝ, 0 < C₁ ∧
        ∃ᶠ r in 𝓝[<] (0 : ℝ),
          OMA.S_mo_353644.s γ r ≤ ENNReal.ofReal (C₁ * |r| ^ (-(1 : ℝ) / (2 * γ)))) ∧
      (∃ rseq : ℕ → ℝ,
        Tendsto rseq atTop (𝓝[<] (0 : ℝ)) ∧
        ∀ k : ℕ,
          OMA.S_mo_353644.s γ (rseq k) = ⊤ ∧
          (∀ᶠ r in 𝓝[<] (rseq k), OMA.S_mo_353644.s γ r < ⊤) ∧
          Tendsto (OMA.S_mo_353644.s γ) (𝓝[<] (rseq k)) (𝓝 (⊤ : ℝ≥0∞))) :=
  fun _ hγ0 hγ1 =>
    ⟨a_bounds hγ0, s_lower_bound hγ0 hγ1,
     s_liminf_upper_bound hγ0 hγ1, s_record_blowup hγ0 hγ1⟩

end MO353644Proof

theorem OMA.solution : type_of% @OMA.S_mo_353644.main :=
  MO353644Proof.full_solution
