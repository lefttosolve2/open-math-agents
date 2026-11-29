import OMAStatements.S_mo_230175

open MeasureTheory intervalIntegral

private lemma rpow_le_linear {u p : ℝ} (hu : 0 ≤ u) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    u ^ p ≤ 1 + p * (u - 1) := by
  have h := Real.geom_mean_le_arith_mean2_weighted hp0 (sub_nonneg.mpr hp1) hu zero_le_one
    (add_sub_cancel p 1)
  rw [Real.one_rpow, mul_one] at h
  linarith

private lemma inv_rpow_sub_le {a b p : ℝ} (ha : 0 < a) (hab : a ≤ b) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    a ^ (-p) - b ^ (-p) ≤ p * b ^ (-p) * ((b - a) / a) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hlin := rpow_le_linear (div_nonneg hb.le ha.le) hp0 hp1
  rw [Real.div_rpow hb.le ha.le p] at hlin
  have hap : 0 < a ^ p := Real.rpow_pos_of_pos ha p
  have hbp : 0 < b ^ p := Real.rpow_pos_of_pos hb p
  have h2 : a ^ (-p) - b ^ (-p) = b ^ (-p) * (b ^ p / a ^ p - 1) := by
    rw [Real.rpow_neg ha.le, Real.rpow_neg hb.le]
    field_simp
  rw [h2]
  have hsub : b / a - 1 = (b - a) / a := by field_simp
  rw [hsub] at hlin
  have h3 : b ^ p / a ^ p - 1 ≤ p * ((b - a) / a) := by linarith
  have hbn : 0 ≤ b ^ (-p) := (Real.rpow_pos_of_pos hb (-p)).le
  nlinarith

private lemma rpow_sub_le {a b p : ℝ} (ha : 0 < a) (hab : a ≤ b) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    b ^ p - a ^ p ≤ p * a ^ (p - 1) * (b - a) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hlin := rpow_le_linear (div_nonneg hb.le ha.le) hp0 hp1
  rw [Real.div_rpow hb.le ha.le p] at hlin
  have hap : 0 < a ^ p := Real.rpow_pos_of_pos ha p
  have hmul : b ^ p ≤ a ^ p * (1 + p * (b / a - 1)) := by
    have := mul_le_mul_of_nonneg_left hlin hap.le
    rwa [mul_div_cancel₀ _ hap.ne'] at this
  have hpow : a ^ p * (1 / a) = a ^ (p - 1) := by
    rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add ha, sub_eq_add_neg]
  have hrhs : a ^ p * (1 + p * (b / a - 1)) - a ^ p = p * a ^ (p - 1) * (b - a) := by
    rw [← hpow]
    field_simp
    ring
  linarith

private lemma sum_inv_sq_le (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 - 1 / (m : ℝ) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have hstep : (1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
      push_cast
      rw [div_sub_div _ _ hk'.ne' hk1.ne', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

private lemma sum_inv_le (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) ≤ ((m : ℝ) + 1) / 2 := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hk2 : (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ k + 1 by omega)
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    push_cast at ih hstep ⊢
    linarith

private lemma sum_err1_denom_le (n : ℕ) (hn : 4 ≤ n) :
    ∑ j ∈ Finset.Icc 2 (n - 1), (1 : ℝ) / ((((j : ℝ) - 1) ^ 2) * ((n : ℝ) - (j : ℝ))) ≤
      3 / ((n : ℝ) - 1) := by
  have hm : 1 ≤ n - 2 := by omega
  have hnm : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hshift :
      ∑ j ∈ Finset.Icc 2 (n - 1), (1 : ℝ) / ((((j : ℝ) - 1) ^ 2) * ((n : ℝ) - (j : ℝ))) =
      ∑ k ∈ Finset.Icc 1 (n - 2), (1 : ℝ) / (((k : ℝ) ^ 2) * ((n : ℝ) - 1 - (k : ℝ))) := by
    refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Icc] at hj₁ hj₂; omega
    · intro k hk; rw [Finset.mem_Icc] at hk
      exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj; rw [Finset.mem_Icc] at hj
      have hj1 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; norm_num
      rw [hj1]; ring_nf
  rw [hshift]
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (4 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hpf : ∀ k ∈ Finset.Icc 1 (n - 2),
      (1 : ℝ) / (((k : ℝ) ^ 2) * ((n : ℝ) - 1 - (k : ℝ))) =
      (1 / ((n : ℝ) - 1)) * (1 / ((k : ℝ) ^ 2)) +
      (1 / (((n : ℝ) - 1) ^ 2)) * (1 / (k : ℝ) + 1 / ((n : ℝ) - 1 - (k : ℝ))) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hnk : (0 : ℝ) < (n : ℝ) - 1 - (k : ℝ) := by
      have hle : (k : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by exact_mod_cast hk.2
      linarith [hnm]
    field_simp
    ring
  rw [Finset.sum_congr rfl hpf, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_add_distrib]
  have hsymm :
      ∑ k ∈ Finset.Icc 1 (n - 2), (1 : ℝ) / ((n : ℝ) - 1 - (k : ℝ)) =
      ∑ k ∈ Finset.Icc 1 (n - 2), (1 : ℝ) / (k : ℝ) := by
    refine Finset.sum_bij (fun k _ => n - 1 - k) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro k hk; rw [Finset.mem_Icc] at hk
      exact ⟨n - 1 - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk; rw [Finset.mem_Icc] at hk
      have hcast : ((n - 1 - k : ℕ) : ℝ) = (n : ℝ) - 1 - (k : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num
      rw [hcast]
  rw [hsymm]
  have h1 := sum_inv_sq_le (n - 2) hm
  have h2 := sum_inv_le (n - 2) hm
  have h1' : ∑ k ∈ Finset.Icc 1 (n - 2), (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 := by
    have : (0 : ℝ) ≤ 1 / ((n - 2 : ℕ) : ℝ) := by positivity
    linarith
  have h2' : ∑ k ∈ Finset.Icc 1 (n - 2), (1 : ℝ) / (k : ℝ) ≤ ((n : ℝ) - 1) / 2 := by
    linarith [hnm]
  have hterm1 : (1 / ((n : ℝ) - 1)) * ∑ k ∈ Finset.Icc 1 (n - 2), (1 : ℝ) / ((k : ℝ) ^ 2) ≤
      2 / ((n : ℝ) - 1) := by
    have := mul_le_mul_of_nonneg_left h1' (by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) - 1))
    linarith [show (1 / ((n : ℝ) - 1)) * 2 = 2 / ((n : ℝ) - 1) by ring]
  have hterm2 :
      (1 / (((n : ℝ) - 1) ^ 2)) *
        (∑ k ∈ Finset.Icc 1 (n - 2), (1 : ℝ) / (k : ℝ) +
          ∑ k ∈ Finset.Icc 1 (n - 2), (1 : ℝ) / (k : ℝ)) ≤
      1 / ((n : ℝ) - 1) := by
    have hsum2 : ∑ k ∈ Finset.Icc 1 (n - 2), (1 : ℝ) / (k : ℝ) +
        ∑ k ∈ Finset.Icc 1 (n - 2), (1 : ℝ) / (k : ℝ) ≤ (n : ℝ) - 1 := by linarith
    have := mul_le_mul_of_nonneg_left hsum2 (by positivity : (0 : ℝ) ≤ 1 / (((n : ℝ) - 1) ^ 2))
    have heq : (1 / (((n : ℝ) - 1) ^ 2)) * ((n : ℝ) - 1) = 1 / ((n : ℝ) - 1) := by field_simp
    linarith
  linarith [show 2 / ((n : ℝ) - 1) + 1 / ((n : ℝ) - 1) = 3 / ((n : ℝ) - 1) by ring]

private lemma integrable_sub_rpow (n : ℝ) {p a b : ℝ} (hp : -1 < p) :
    IntervalIntegrable (fun x : ℝ => (n - x) ^ p) volume a b := by
  have h0 : IntervalIntegrable (fun x : ℝ => x ^ p) volume (n - a) (n - b) :=
    intervalIntegrable_rpow' hp
  simpa only [sub_sub_cancel] using h0.comp_sub_left n

private lemma integrand_eq_mul {n α x : ℝ} (hx : 0 ≤ x) (hnx : 0 ≤ n - x) :
    1 / (x ^ (1 - α) * (n - x) ^ α) = x ^ (α - 1) * (n - x) ^ (-α) := by
  rw [one_div, mul_inv, ← Real.rpow_neg hx, ← Real.rpow_neg hnx]
  congr 1
  ring_nf

private lemma integrable_rhs {n α : ℝ} (hn : 2 ≤ n) (hα0 : 0 < α) :
    IntervalIntegrable (fun x : ℝ => 1 / (x ^ (1 - α) * (n - x) ^ α)) volume 0 1 := by
  have h1 : IntervalIntegrable (fun x : ℝ => x ^ (α - 1)) volume 0 1 :=
    intervalIntegrable_rpow' (by linarith)
  have hcont : ContinuousOn (fun x : ℝ => (n - x) ^ (-α)) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    refine ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun x hx => ?_
    left
    linarith [hx.2]
  refine (h1.mul_continuousOn hcont).congr fun x hx => ?_
  rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
  exact (integrand_eq_mul hx.1.le (by linarith [hx.2])).symm

private lemma integrable_main_piece {n α a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (_hb : b ≤ n)
    (hα1 : α ≤ 1 / 2) :
    IntervalIntegrable (fun x : ℝ => x ^ (-1 - α) * (n - x) ^ (-α)) volume a b := by
  have h1 : IntervalIntegrable (fun x : ℝ => (n - x) ^ (-α)) volume a b :=
    integrable_sub_rpow n (by linarith)
  have hcont : ContinuousOn (fun x : ℝ => x ^ (-1 - α)) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    refine ContinuousOn.rpow_const continuousOn_id fun x hx => ?_
    left
    linarith [hx.1]
  exact (h1.mul_continuousOn hcont).congr fun x _ => mul_comm _ _

private lemma integrable_lhs_piece {n α a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ n)
    (hα1 : α ≤ 1 / 2) :
    IntervalIntegrable (fun x : ℝ => 1 / (x ^ (1 - α) * (n - x) ^ α)) volume a b := by
  have h1 : IntervalIntegrable (fun x : ℝ => (n - x) ^ (-α)) volume a b :=
    integrable_sub_rpow n (by linarith)
  have hcont : ContinuousOn (fun x : ℝ => x ^ (α - 1)) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    refine ContinuousOn.rpow_const continuousOn_id fun x hx => ?_
    left
    linarith [hx.1]
  refine (h1.mul_continuousOn hcont).congr fun x hx => ?_
  rw [Set.uIoc_of_le hab] at hx
  rw [mul_comm]
  exact (integrand_eq_mul (by linarith [hx.1]) (by linarith [hx.2])).symm

private lemma case_n_eq_two {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) :
    (1 / ((2 : ℝ) ^ α * ((2 : ℝ) - 1) ^ α)) *
        ∫ x in ((2 : ℝ) - 1)..(2 : ℝ), (1 / (x ^ (1 - α) * ((2 : ℝ) - x) ^ α)) ≤
      ∫ x in (0 : ℝ)..1, (1 / (x ^ (1 - α) * ((2 : ℝ) - x) ^ α)) := by
  have hsub :
      (∫ x in ((2 : ℝ) - 1)..(2 : ℝ), (1 / (x ^ (1 - α) * ((2 : ℝ) - x) ^ α))) =
      ∫ u in (0 : ℝ)..1, (1 / ((2 - u) ^ (1 - α) * u ^ α)) := by
    have h := intervalIntegral.integral_comp_sub_left
      (fun u : ℝ => 1 / ((2 - u) ^ (1 - α) * u ^ α)) (2 : ℝ) (a := (1 : ℝ)) (b := (2 : ℝ))
    have h1 : (2 : ℝ) - 1 = 1 := by norm_num
    have h2 : (2 : ℝ) - 2 = 0 := by norm_num
    rw [h1]
    rw [h2, h1] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun x _ => ?_
    have : (2 : ℝ) - (2 - x) = x := by ring
    rw [this]
  rw [hsub, ← intervalIntegral.integral_const_mul]
  have hintL : IntervalIntegrable
      (fun u : ℝ => (1 / ((2 : ℝ) ^ α * ((2 : ℝ) - 1) ^ α)) *
        (1 / ((2 - u) ^ (1 - α) * u ^ α))) volume 0 1 := by
    refine IntervalIntegrable.const_mul ?_ _
    have h1 : IntervalIntegrable (fun u : ℝ => u ^ (-α)) volume 0 1 :=
      intervalIntegrable_rpow' (by linarith)
    have hcont : ContinuousOn (fun u : ℝ => (2 - u) ^ (α - 1)) (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      refine ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun u hu => ?_
      left
      linarith [hu.2]
    refine (h1.mul_continuousOn hcont).congr fun u hu => ?_
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    rw [one_div, mul_inv, mul_comm, ← Real.rpow_neg hu.1.le, ← Real.rpow_neg (by linarith [hu.2])]
    congr 1
    ring_nf
  have hintR := integrable_rhs (le_refl (2 : ℝ)) hα0
  refine intervalIntegral.integral_mono_on (by norm_num) hintL hintR fun u hu => ?_
  rcases eq_or_lt_of_le hu.1 with rfl | hu0
  · simp [Real.zero_rpow hα0.ne', Real.zero_rpow (show 1 - α ≠ 0 by linarith)]
  · have h2u : 0 < 2 - u := by linarith [hu.2]
    have hpow : u ^ (1 - 2 * α) ≤ (2 - u) ^ (1 - 2 * α) :=
      Real.rpow_le_rpow hu0.le (by linarith [hu.2]) (by linarith)
    have h2a : (1 : ℝ) ≤ (2 : ℝ) ^ α := Real.one_le_rpow (by norm_num) hα0.le
    have hsplit1 : (2 - u) ^ (1 - α) = (2 - u) ^ (1 - 2 * α) * (2 - u) ^ α := by
      rw [← Real.rpow_add h2u]; congr 1; ring
    have hsplit2 : u ^ (1 - α) = u ^ (1 - 2 * α) * u ^ α := by
      rw [← Real.rpow_add hu0]; congr 1; ring
    have hden1 : 0 < u ^ (1 - α) * (2 - u) ^ α := by positivity
    have hcmp : u ^ (1 - α) * (2 - u) ^ α ≤ (2 - u) ^ (1 - α) * u ^ α := by
      rw [hsplit1, hsplit2]
      have := mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ u ^ α * (2 - u) ^ α)
      linarith
    have h1a : ((2 : ℝ) - 1) ^ α = 1 := by norm_num
    rw [h1a, mul_one]
    have hinv : 1 / ((2 - u) ^ (1 - α) * u ^ α) ≤ 1 / (u ^ (1 - α) * (2 - u) ^ α) :=
      one_div_le_one_div_of_le hden1 hcmp
    have hfac : 1 / (2 : ℝ) ^ α ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact h2a
    calc (1 / (2 : ℝ) ^ α) * (1 / ((2 - u) ^ (1 - α) * u ^ α))
        ≤ 1 * (1 / (u ^ (1 - α) * (2 - u) ^ α)) :=
          mul_le_mul hfac hinv (by positivity) zero_le_one
      _ = 1 / (u ^ (1 - α) * (2 - u) ^ α) := one_mul _

private lemma rhs_lower_bound {n α : ℝ} (hn : 2 ≤ n) (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) :
    n ^ (-α) / α ≤ ∫ x in (0 : ℝ)..1, (1 / (x ^ (1 - α) * (n - x) ^ α)) := by
  have hintL : IntervalIntegrable (fun x : ℝ => n ^ (-α) * x ^ (α - 1)) volume 0 1 :=
    (intervalIntegrable_rpow' (by linarith)).const_mul _
  have hintR := integrable_rhs hn hα0
  have heval : ∫ x in (0 : ℝ)..1, n ^ (-α) * x ^ (α - 1) = n ^ (-α) / α := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
    have h0 : (0 : ℝ) ^ (α - 1 + 1) = 0 := by
      rw [sub_add_cancel]
      exact Real.zero_rpow hα0.ne'
    rw [h0, sub_zero, Real.one_rpow, sub_add_cancel]
    ring
  rw [← heval]
  refine intervalIntegral.integral_mono_on (by norm_num) hintL hintR fun x hx => ?_
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simp [Real.zero_rpow (show α - 1 ≠ 0 by linarith),
      Real.zero_rpow (show 1 - α ≠ 0 by linarith)]
  · have hnx : 0 < n - x := by linarith [hx.2]
    rw [integrand_eq_mul hx0.le hnx.le, mul_comm (n ^ (-α))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Real.rpow_neg (by linarith), Real.rpow_neg hnx.le]
    exact inv_anti₀ (by positivity) (Real.rpow_le_rpow hnx.le (by linarith) hα0.le)

private lemma main_integral_upper_bound {n α : ℝ} (hn : 2 ≤ n) (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) :
    ∫ x in (1 : ℝ)..n, x ^ (-1 - α) * (n - x) ^ (-α) ≤ n ^ (-2 * α) * (n - 1) ^ α / α := by
  have hn0 : 0 < n := by linarith
  have hn1 : (1 : ℝ) ≤ n := by linarith
  let F : ℝ → ℝ := fun x => -(n ^ (-2 * α) / α) * ((n - x) / x) ^ α
  let F' : ℝ → ℝ := fun x => n ^ (1 - 2 * α) * x ^ (-1 - α) * (n - x) ^ (α - 1)
  have hcontF : ContinuousOn F (Set.Icc 1 n) := by
    refine ContinuousOn.mul continuousOn_const ?_
    refine ContinuousOn.rpow_const
      ((continuousOn_const.sub continuousOn_id).div continuousOn_id
        fun x hx => by change x ≠ 0; linarith [hx.1]) ?_
    intro _ _
    right
    exact hα0.le
  have hderivF : ∀ x ∈ Set.Ioo (1 : ℝ) n, HasDerivAt F (F' x) x := by
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hnx0 : 0 < n - x := by linarith [hx.2]
    have hq : HasDerivAt (fun t : ℝ => (n - t) / t) (-n / x ^ 2) x :=
      (((hasDerivAt_const x n).sub (hasDerivAt_id x)).div (hasDerivAt_id x) hx0.ne').congr_deriv
        (by simp; ring)
    have hr := hq.rpow_const (p := α) (Or.inl (div_pos hnx0 hx0).ne')
    have hF := hr.const_mul (-(n ^ (-2 * α) / α))
    have hFeq : -(n ^ (-2 * α) / α) * (-n / x ^ 2 * α * ((n - x) / x) ^ (α - 1)) = F' x := by
      dsimp only [F']
      rw [Real.div_rpow hnx0.le hx0.le (α - 1)]
      have hxpow : x ^ (-1 - α) = (x ^ (α - 1))⁻¹ * (x ^ 2)⁻¹ := by
        rw [← Real.rpow_neg hx0.le, ← Real.rpow_natCast x 2, ← Real.rpow_neg hx0.le,
          ← Real.rpow_add hx0]
        congr 1
        norm_num
        ring
      have hnpow : n ^ (1 - 2 * α) = n ^ (-2 * α) * n := by
        rw [show (1 : ℝ) - 2 * α = -2 * α + 1 by ring, Real.rpow_add hn0, Real.rpow_one]
      rw [hxpow, hnpow]
      field_simp [hα0.ne', hx0.ne', (Real.rpow_pos_of_pos hx0 (α - 1)).ne']
    rwa [hFeq] at hF
  have hintF' : IntervalIntegrable F' volume 1 n := by
    have h1 : IntervalIntegrable (fun x : ℝ => (n - x) ^ (α - 1)) volume 1 n :=
      integrable_sub_rpow n (by linarith)
    have hcont : ContinuousOn (fun x : ℝ => n ^ (1 - 2 * α) * x ^ (-1 - α)) (Set.uIcc 1 n) := by
      rw [Set.uIcc_of_le hn1]
      refine continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun x hx => ?_)
      left
      linarith [hx.1]
    exact (h1.mul_continuousOn hcont).congr fun x _ => by dsimp only [F']; ring
  have hFTC : ∫ x in (1 : ℝ)..n, F' x = n ^ (-2 * α) * (n - 1) ^ α / α := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hn1 hcontF hderivF hintF']
    dsimp only [F]
    rw [sub_self, zero_div, Real.zero_rpow hα0.ne', mul_zero, div_one]
    ring
  rw [← hFTC]
  refine intervalIntegral.integral_mono_on hn1
    (integrable_main_piece (le_refl 1) hn1 (le_refl n) hα1) hintF' fun x hx => ?_
  rcases eq_or_lt_of_le hx.2 with rfl | hxn
  · dsimp only [F']
    simp [Real.zero_rpow (show -α ≠ 0 by linarith), Real.zero_rpow (show α - 1 ≠ 0 by linarith)]
  · have hnx0 : 0 < n - x := by linarith
    have hx0 : 0 < x := by linarith [hx.1]
    dsimp only [F']
    have hpow : (n - x) ^ (1 - 2 * α) ≤ n ^ (1 - 2 * α) :=
      Real.rpow_le_rpow hnx0.le (by linarith [hx.1]) (by linarith)
    have hmul : (n - x) ^ (-α) ≤ n ^ (1 - 2 * α) * (n - x) ^ (α - 1) := by
      have hrel : (n - x) ^ (-α) = (n - x) ^ (1 - 2 * α) * (n - x) ^ (α - 1) := by
        rw [← Real.rpow_add hnx0]; congr 1; ring
      rw [hrel]
      exact mul_le_mul_of_nonneg_right hpow (by positivity)
    calc x ^ (-1 - α) * (n - x) ^ (-α)
        ≤ x ^ (-1 - α) * (n ^ (1 - 2 * α) * (n - x) ^ (α - 1)) :=
          mul_le_mul_of_nonneg_left hmul (Real.rpow_pos_of_pos hx0 _).le
      _ = n ^ (1 - 2 * α) * x ^ (-1 - α) * (n - x) ^ (α - 1) := by ring

private lemma sum_adjacent_main {n : ℕ} {α : ℝ} (hn : 2 ≤ n) (hα1 : α ≤ 1 / 2) :
    ∑ j ∈ Finset.Icc 2 n,
        ∫ x in ((j : ℝ) - 1)..(j : ℝ), x ^ (-1 - α) * ((n : ℝ) - x) ^ (-α) =
      ∫ x in (1 : ℝ)..(n : ℝ), x ^ (-1 - α) * ((n : ℝ) - x) ^ (-α) := by
  suffices h : ∀ m : ℕ, 2 ≤ m → m ≤ n →
      ∑ j ∈ Finset.Icc 2 m,
          ∫ x in ((j : ℝ) - 1)..(j : ℝ), x ^ (-1 - α) * ((n : ℝ) - x) ^ (-α) =
        ∫ x in (1 : ℝ)..(m : ℝ), x ^ (-1 - α) * ((n : ℝ) - x) ^ (-α) from h n hn (le_refl n)
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => intro _; norm_num
  | succ k hk ih =>
    intro hk1
    rw [Finset.sum_Icc_succ_top (by omega), ih (by omega)]
    have hk_le : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show k ≤ n by omega)
    have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk1
    have h1k : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    have hsub : ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) := by push_cast; ring
    rw [hsub]
    exact intervalIntegral.integral_add_adjacent_intervals
      (integrable_main_piece (le_refl 1) h1k hk_le hα1)
      (integrable_main_piece h1k (by push_cast; linarith) hk1_le hα1)

private lemma diff_bound_interior {n j : ℕ} {α : ℝ} (hj : 2 ≤ j) (hjn : j ≤ n - 1)
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) :
    (1 / (((j : ℝ) ^ α) * (((j : ℝ) - 1) ^ α))) *
        (∫ x in ((j : ℝ) - 1)..(j : ℝ), (1 / (x ^ (1 - α) * ((n : ℝ) - x) ^ α))) -
      (∫ x in ((j : ℝ) - 1)..(j : ℝ), x ^ (-1 - α) * ((n : ℝ) - x) ^ (-α)) ≤
    (1 / α) * (((n : ℝ) - (j : ℝ)) ^ (-α) - ((n : ℝ) - ((j : ℝ) - 1)) ^ (-α)) *
      (((j : ℝ) - 1) ^ (-α / 2) - (j : ℝ) ^ (-α / 2)) ^ 2 := by
  have hj1 : (1 : ℝ) ≤ (j : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    linarith
  have hj0 : (0 : ℝ) < (j : ℝ) := by linarith
  have hjm0 : (0 : ℝ) < (j : ℝ) - 1 := by linarith
  have hjn_r : (j : ℝ) ≤ (n : ℝ) - 1 := by
    have h1 : j + 1 ≤ n := by omega
    have h2 : ((j + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
    push_cast at h2
    linarith
  have hnj : (0 : ℝ) < (n : ℝ) - (j : ℝ) := by linarith
  let f : ℝ → ℝ := fun x =>
    (1 / (((j : ℝ) ^ α) * (((j : ℝ) - 1) ^ α))) * x ^ (α - 1) - x ^ (-1 - α)
  let g : ℝ → ℝ := fun x => ((n : ℝ) - x) ^ (-α)
  have hcont_f : ContinuousOn f (Set.Icc ((j : ℝ) - 1) (j : ℝ)) := by
    refine (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun x hx =>
      Or.inl (by change x ≠ 0; linarith [hx.1]))).sub
      (ContinuousOn.rpow_const continuousOn_id fun x hx =>
        Or.inl (by linarith [hx.1]))
  have hcont_g : ContinuousOn g (Set.Icc ((j : ℝ) - 1) (j : ℝ)) :=
    ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun x hx =>
      Or.inl (by linarith [hx.2])
  have hcont_fg : ContinuousOn (fun x => f x * g x) (Set.Icc ((j : ℝ) - 1) (j : ℝ)) :=
    hcont_f.mul hcont_g
  have hrew :
      (1 / (((j : ℝ) ^ α) * (((j : ℝ) - 1) ^ α))) *
          (∫ x in ((j : ℝ) - 1)..(j : ℝ), (1 / (x ^ (1 - α) * ((n : ℝ) - x) ^ α))) -
        (∫ x in ((j : ℝ) - 1)..(j : ℝ), x ^ (-1 - α) * ((n : ℝ) - x) ^ (-α)) =
      ∫ x in ((j : ℝ) - 1)..(j : ℝ), f x * g x := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      ((integrable_lhs_piece hj1 (by linarith) (by linarith) hα1).const_mul _)
      (integrable_main_piece hj1 (by linarith) (by linarith) hα1)]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by linarith : (j : ℝ) - 1 ≤ (j : ℝ))] at hx
    rw [integrand_eq_mul (by linarith [hx.1]) (by linarith [hx.2])]
    dsimp only [f, g]
    ring
  rw [hrew]
  let c : ℝ := Real.sqrt ((j : ℝ) * ((j : ℝ) - 1))
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (mul_pos hj0 hjm0)
  have hsq : c ^ 2 = (j : ℝ) * ((j : ℝ) - 1) := Real.sq_sqrt (mul_pos hj0 hjm0).le
  have hjm_le_c : (j : ℝ) - 1 ≤ c := by
    have : ((j : ℝ) - 1) ^ 2 ≤ c ^ 2 := by rw [hsq]; nlinarith
    nlinarith
  have hc_le_j : c ≤ (j : ℝ) := by
    have : c ^ 2 ≤ (j : ℝ) ^ 2 := by rw [hsq]; nlinarith
    nlinarith
  have hint1 : IntervalIntegrable (fun x => f x * g x) volume ((j : ℝ) - 1) c :=
    (hcont_fg.mono (Set.Icc_subset_Icc_right hc_le_j)).intervalIntegrable_of_Icc hjm_le_c
  have hint2 : IntervalIntegrable (fun x => f x * g x) volume c (j : ℝ) :=
    (hcont_fg.mono (Set.Icc_subset_Icc_left hjm_le_c)).intervalIntegrable_of_Icc hc_le_j
  have hintf1 : IntervalIntegrable f volume ((j : ℝ) - 1) c :=
    (hcont_f.mono (Set.Icc_subset_Icc_right hc_le_j)).intervalIntegrable_of_Icc hjm_le_c
  have hintf2 : IntervalIntegrable f volume c (j : ℝ) :=
    (hcont_f.mono (Set.Icc_subset_Icc_left hjm_le_c)).intervalIntegrable_of_Icc hc_le_j
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hf_le : ∀ x ∈ Set.Icc ((j : ℝ) - 1) c, f x ≤ 0 := by
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hx2 : x ^ 2 ≤ (j : ℝ) * ((j : ℝ) - 1) := by
      have : x ^ 2 ≤ c ^ 2 := by nlinarith [hx.2]
      linarith
    have hpow : x ^ (2 * α) ≤ ((j : ℝ) * ((j : ℝ) - 1)) ^ α := by
      have h1 : x ^ (2 * α) = (x ^ 2) ^ α := by
        rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx0.le]; norm_num
      rw [h1]
      exact Real.rpow_le_rpow (by positivity) hx2 hα0.le
    rw [Real.mul_rpow hj0.le hjm0.le] at hpow
    have hinv : 1 / ((j : ℝ) ^ α * ((j : ℝ) - 1) ^ α) ≤ x ^ (-(2 * α)) := by
      rw [Real.rpow_neg hx0.le, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) hpow
    have hfact : x ^ (-1 - α) = x ^ (-(2 * α)) * x ^ (α - 1) := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    dsimp only [f]
    rw [hfact]
    have := mul_le_mul_of_nonneg_right hinv (by positivity : 0 ≤ x ^ (α - 1))
    linarith
  have hf_ge : ∀ x ∈ Set.Icc c (j : ℝ), 0 ≤ f x := by
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hx2 : (j : ℝ) * ((j : ℝ) - 1) ≤ x ^ 2 := by
      have : c ^ 2 ≤ x ^ 2 := by nlinarith [hx.1]
      linarith
    have hpow : ((j : ℝ) * ((j : ℝ) - 1)) ^ α ≤ x ^ (2 * α) := by
      have h1 : x ^ (2 * α) = (x ^ 2) ^ α := by
        rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx0.le]; norm_num
      rw [h1]
      exact Real.rpow_le_rpow (mul_pos hj0 hjm0).le hx2 hα0.le
    rw [Real.mul_rpow hj0.le hjm0.le] at hpow
    have hinv : x ^ (-(2 * α)) ≤ 1 / ((j : ℝ) ^ α * ((j : ℝ) - 1) ^ α) := by
      rw [Real.rpow_neg hx0.le, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) hpow
    have hfact : x ^ (-1 - α) = x ^ (-(2 * α)) * x ^ (α - 1) := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    dsimp only [f]
    rw [hfact]
    have := mul_le_mul_of_nonneg_right hinv (by positivity : 0 ≤ x ^ (α - 1))
    linarith
  have hg_mono : ∀ x y, x ≤ y → y ≤ (j : ℝ) → g x ≤ g y := by
    intro x y hxy hy
    dsimp only [g]
    have hny : 0 < (n : ℝ) - y := by linarith
    rw [Real.rpow_neg (by linarith), Real.rpow_neg hny.le]
    exact inv_anti₀ (by positivity) (Real.rpow_le_rpow hny.le (by linarith) hα0.le)
  have hpart1 :
      ∫ x in ((j : ℝ) - 1)..c, f x * g x ≤ g ((j : ℝ) - 1) * ∫ x in ((j : ℝ) - 1)..c, f x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hjm_le_c hint1 (hintf1.const_mul _) fun x hx => ?_
    have hfx := hf_le x hx
    have hgx := hg_mono ((j : ℝ) - 1) x hx.1 (hx.2.trans hc_le_j)
    nlinarith
  have hpart2 : ∫ x in c..(j : ℝ), f x * g x ≤ g (j : ℝ) * ∫ x in c..(j : ℝ), f x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hc_le_j hint2 (hintf2.const_mul _) fun x hx => ?_
    have hfx := hf_ge x hx
    have hgx := hg_mono x (j : ℝ) hx.2 (le_refl _)
    nlinarith
  have hint_zero : ∫ x in ((j : ℝ) - 1)..(j : ℝ), f x = 0 := by
    have hnot0 : (0 : ℝ) ∉ Set.uIcc ((j : ℝ) - 1) (j : ℝ) := by
      rw [Set.uIcc_of_le (by linarith : (j : ℝ) - 1 ≤ (j : ℝ))]
      intro h0
      linarith [h0.1]
    have hi1 : IntervalIntegrable (fun x : ℝ => x ^ (α - 1)) volume ((j : ℝ) - 1) (j : ℝ) :=
      intervalIntegrable_rpow' (by linarith)
    have hi2 : IntervalIntegrable (fun x : ℝ => x ^ (-1 - α)) volume ((j : ℝ) - 1) (j : ℝ) :=
      (ContinuousOn.rpow_const continuousOn_id fun x hx =>
        Or.inl (by change x ≠ 0; linarith [hx.1])).intervalIntegrable_of_Icc (by linarith)
    dsimp only [f]
    rw [intervalIntegral.integral_sub (hi1.const_mul _) hi2, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith)),
      integral_rpow (Or.inr ⟨by linarith, hnot0⟩)]
    have h1 : α - 1 + 1 = α := by ring
    have h2 : -1 - α + 1 = -α := by ring
    rw [h1, h2, Real.rpow_neg hj0.le, Real.rpow_neg hjm0.le]
    field_simp [hα0.ne', (Real.rpow_pos_of_pos hj0 α).ne', (Real.rpow_pos_of_pos hjm0 α).ne']
    ring
  have hsum_f : ∫ x in ((j : ℝ) - 1)..c, f x = -(∫ x in c..(j : ℝ), f x) := by
    have := intervalIntegral.integral_add_adjacent_intervals hintf1 hintf2
    linarith
  have hcomb : (∫ x in ((j : ℝ) - 1)..c, f x * g x) + (∫ x in c..(j : ℝ), f x * g x) ≤
      (g (j : ℝ) - g ((j : ℝ) - 1)) * (∫ x in c..(j : ℝ), f x) := by
    rw [hsum_f] at hpart1
    linarith
  have heval_c : ∫ x in c..(j : ℝ), f x =
      (1 / α) * (((j : ℝ) - 1) ^ (-α / 2) - (j : ℝ) ^ (-α / 2)) ^ 2 := by
    have hnot0 : (0 : ℝ) ∉ Set.uIcc c (j : ℝ) := by
      rw [Set.uIcc_of_le hc_le_j]
      intro h0
      linarith [h0.1]
    have hi1 : IntervalIntegrable (fun x : ℝ => x ^ (α - 1)) volume c (j : ℝ) :=
      intervalIntegrable_rpow' (by linarith)
    have hi2 : IntervalIntegrable (fun x : ℝ => x ^ (-1 - α)) volume c (j : ℝ) :=
      (ContinuousOn.rpow_const continuousOn_id fun x hx =>
        Or.inl (by change x ≠ 0; linarith [hx.1])).intervalIntegrable_of_Icc hc_le_j
    dsimp only [f]
    rw [intervalIntegral.integral_sub (hi1.const_mul _) hi2, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith)),
      integral_rpow (Or.inr ⟨by linarith, hnot0⟩)]
    have h1 : α - 1 + 1 = α := by ring
    have h2 : -1 - α + 1 = -α := by ring
    rw [h1, h2]
    have hca : c ^ α = (j : ℝ) ^ (α / 2) * ((j : ℝ) - 1) ^ (α / 2) := by
      dsimp only [c]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_pos hj0 hjm0).le, Real.mul_rpow hj0.le hjm0.le]
      ring_nf
    have hcna : c ^ (-α) = (j : ℝ) ^ (-α / 2) * ((j : ℝ) - 1) ^ (-α / 2) := by
      rw [Real.rpow_neg hc_pos.le, hca, mul_inv,
        ← Real.rpow_neg hj0.le, ← Real.rpow_neg hjm0.le]
      ring_nf
    have hja : (j : ℝ) ^ α = ((j : ℝ) ^ (α / 2)) ^ 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hj0.le]; norm_num
    have hjma : ((j : ℝ) - 1) ^ α = (((j : ℝ) - 1) ^ (α / 2)) ^ 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hjm0.le]; norm_num
    have hjna : (j : ℝ) ^ (-α) = ((j : ℝ) ^ (-α / 2)) ^ 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hj0.le]; norm_num
    have hjm_inv : ((j : ℝ) - 1) ^ (-α / 2) = (((j : ℝ) - 1) ^ (α / 2))⁻¹ := by
      rw [← Real.rpow_neg hjm0.le]; ring_nf
    have hj_inv : (j : ℝ) ^ (-α / 2) = ((j : ℝ) ^ (α / 2))⁻¹ := by
      rw [← Real.rpow_neg hj0.le]; ring_nf
    rw [hca, hcna, hjna, hja, hjma, hjm_inv, hj_inv]
    have hp1 : ((j : ℝ) ^ (α / 2)) ≠ 0 := (Real.rpow_pos_of_pos hj0 (α / 2)).ne'
    have hp2 : (((j : ℝ) - 1) ^ (α / 2)) ≠ 0 := (Real.rpow_pos_of_pos hjm0 (α / 2)).ne'
    field_simp [hα0.ne', hp1, hp2]
    ring
  rw [heval_c] at hcomb
  dsimp only [g] at hcomb
  linarith

private lemma diff_bound_last {n : ℕ} {α : ℝ} (hn : 2 ≤ n) (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) :
    (1 / (((n : ℝ) ^ α) * (((n : ℝ) - 1) ^ α))) *
        (∫ x in ((n : ℝ) - 1)..(n : ℝ), (1 / (x ^ (1 - α) * ((n : ℝ) - x) ^ α))) -
      (∫ x in ((n : ℝ) - 1)..(n : ℝ), x ^ (-1 - α) * ((n : ℝ) - x) ^ (-α)) ≤
    ((n : ℝ) ^ α - ((n : ℝ) - 1) ^ α) / ((1 - α) * ((n : ℝ) ^ (2 * α)) * ((n : ℝ) - 1)) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hnm0 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  let C : ℝ := ((n : ℝ) - 1) ^ (α - 1) *
      (1 / ((n : ℝ) ^ α * ((n : ℝ) - 1) ^ α) - (n : ℝ) ^ (-(2 * α)))
  have hintL := (integrable_lhs_piece (n := (n : ℝ)) (a := (n : ℝ) - 1) (b := (n : ℝ))
    hn1 (by linarith) (le_refl _) hα1).const_mul (1 / ((n : ℝ) ^ α * ((n : ℝ) - 1) ^ α))
  have hintM := integrable_main_piece (n := (n : ℝ)) (a := (n : ℝ) - 1) (b := (n : ℝ))
    hn1 (by linarith) (le_refl _) hα1
  have hintR : IntervalIntegrable (fun x : ℝ => C * ((n : ℝ) - x) ^ (-α)) volume
      ((n : ℝ) - 1) (n : ℝ) :=
    (integrable_sub_rpow (n : ℝ) (by linarith)).const_mul C
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hintL hintM]
  have hevalR : ∫ x in ((n : ℝ) - 1)..(n : ℝ), C * ((n : ℝ) - x) ^ (-α) =
      ((n : ℝ) ^ α - ((n : ℝ) - 1) ^ α) / ((1 - α) * ((n : ℝ) ^ (2 * α)) * ((n : ℝ) - 1)) := by
    rw [intervalIntegral.integral_const_mul]
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun u : ℝ => u ^ (-α)) (n : ℝ) (a := (n : ℝ) - 1) (b := (n : ℝ))
    have hsub' : ∫ x in ((n : ℝ) - 1)..(n : ℝ), ((n : ℝ) - x) ^ (-α) = 1 / (1 - α) := by
      rw [hsub]
      have ha : (n : ℝ) - (n : ℝ) = 0 := sub_self _
      have hb : (n : ℝ) - ((n : ℝ) - 1) = 1 := by ring
      rw [ha, hb, integral_rpow (Or.inl (by linarith))]
      have h1a : -α + 1 = 1 - α := by ring
      rw [h1a, Real.zero_rpow (by linarith), sub_zero, Real.one_rpow]
    rw [hsub']
    dsimp only [C]
    have h2a : (n : ℝ) ^ (2 * α) = (n : ℝ) ^ α * (n : ℝ) ^ α := by
      rw [← Real.rpow_add hn0]; congr 1; ring
    have hn2a : (n : ℝ) ^ (-(2 * α)) = 1 / ((n : ℝ) ^ α * (n : ℝ) ^ α) := by
      rw [Real.rpow_neg hn0.le, ← one_div, h2a]
    have hnm_pow : ((n : ℝ) - 1) ^ (α - 1) = ((n : ℝ) - 1) ^ α / ((n : ℝ) - 1) := by
      rw [Real.rpow_sub hnm0, Real.rpow_one]
    rw [h2a, hn2a, hnm_pow]
    field_simp [(show 1 - α ≠ 0 by linarith), (Real.rpow_pos_of_pos hn0 α).ne',
      (Real.rpow_pos_of_pos hnm0 α).ne', hnm0.ne']
  rw [← hevalR]
  refine intervalIntegral.integral_mono_on (by linarith) (hintL.sub hintM) hintR fun x hx => ?_
  rcases eq_or_lt_of_le hx.2 with rfl | hxn
  · simp [Real.zero_rpow hα0.ne', Real.zero_rpow (show -α ≠ 0 by linarith)]
  · have hx0 : 0 < x := by linarith [hx.1]
    have hnx0 : 0 < (n : ℝ) - x := by linarith
    rw [integrand_eq_mul hx0.le hnx0.le]
    have hfact : x ^ (-1 - α) = x ^ (α - 1) * x ^ (-(2 * α)) := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    rw [hfact]
    have hrew : (1 / ((n : ℝ) ^ α * ((n : ℝ) - 1) ^ α)) * (x ^ (α - 1) * ((n : ℝ) - x) ^ (-α)) -
        x ^ (α - 1) * x ^ (-(2 * α)) * ((n : ℝ) - x) ^ (-α) =
        x ^ (α - 1) * (1 / ((n : ℝ) ^ α * ((n : ℝ) - 1) ^ α) - x ^ (-(2 * α))) *
          ((n : ℝ) - x) ^ (-α) := by ring
    rw [hrew]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hinv_x : (n : ℝ) ^ (-(2 * α)) ≤ x ^ (-(2 * α)) := by
      rw [Real.rpow_neg hn0.le, Real.rpow_neg hx0.le]
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow hx0.le hx.2 (by linarith))
    have hdiff_nn : 0 ≤ 1 / ((n : ℝ) ^ α * ((n : ℝ) - 1) ^ α) - (n : ℝ) ^ (-(2 * α)) := by
      have h2a : (n : ℝ) ^ (2 * α) = (n : ℝ) ^ α * (n : ℝ) ^ α := by
        rw [← Real.rpow_add hn0]; congr 1; ring
      rw [Real.rpow_neg hn0.le, ← one_div, h2a]
      have hle : (n : ℝ) ^ α * ((n : ℝ) - 1) ^ α ≤ (n : ℝ) ^ α * (n : ℝ) ^ α :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hnm0.le (by linarith) hα0.le) (by positivity)
      linarith [one_div_le_one_div_of_le (by positivity) hle]
    have hx_le : x ^ (α - 1) ≤ ((n : ℝ) - 1) ^ (α - 1) := by
      have h1 : ((n : ℝ) - 1) ^ (1 - α) ≤ x ^ (1 - α) :=
        Real.rpow_le_rpow hnm0.le hx.1 (by linarith)
      have heq1 : x ^ (α - 1) = (x ^ (1 - α))⁻¹ := by
        rw [← Real.rpow_neg hx0.le]; congr 1; ring
      have heq2 : ((n : ℝ) - 1) ^ (α - 1) = (((n : ℝ) - 1) ^ (1 - α))⁻¹ := by
        rw [← Real.rpow_neg hnm0.le]; congr 1; ring
      rw [heq1, heq2]
      exact inv_anti₀ (by positivity) h1
    calc x ^ (α - 1) * (1 / ((n : ℝ) ^ α * ((n : ℝ) - 1) ^ α) - x ^ (-(2 * α)))
        ≤ x ^ (α - 1) * (1 / ((n : ℝ) ^ α * ((n : ℝ) - 1) ^ α) - (n : ℝ) ^ (-(2 * α))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ C := mul_le_mul_of_nonneg_right hx_le hdiff_nn

private lemma err1_sum_bound {n : ℕ} {α : ℝ} (hn : 3 ≤ n) (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) :
    ∑ j ∈ Finset.Icc 2 (n - 1),
        ((1 / (((j : ℝ) ^ α) * (((j : ℝ) - 1) ^ α))) *
            (∫ x in ((j : ℝ) - 1)..(j : ℝ), (1 / (x ^ (1 - α) * ((n : ℝ) - x) ^ α))) -
          (∫ x in ((j : ℝ) - 1)..(j : ℝ), x ^ (-1 - α) * ((n : ℝ) - x) ^ (-α))) ≤
    (1 / 16) * (n : ℝ) ^ (-α) *
      ∑ j ∈ Finset.Icc 2 (n - 1), (1 : ℝ) / ((((j : ℝ) - 1) ^ 2) * ((n : ℝ) - (j : ℝ))) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [Finset.mem_Icc] at hj
  have hstep := diff_bound_interior hj.1 hj.2 hα0 hα1
  have hj_r : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
  have hjm_pos : (0 : ℝ) < (j : ℝ) - 1 := by linarith
  have hj_pos : (0 : ℝ) < (j : ℝ) := by linarith
  have hjn_r : (j : ℝ) ≤ (n : ℝ) - 1 := by
    have : j + 1 ≤ n := by omega
    have h' : ((j + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
    push_cast at h'
    linarith
  have hnj_pos : (0 : ℝ) < (n : ℝ) - (j : ℝ) := by linarith
  have ht1 : ((n : ℝ) - (j : ℝ)) ^ (-α) - ((n : ℝ) - ((j : ℝ) - 1)) ^ (-α) ≤
      α * ((n : ℝ) - (j : ℝ) + 1) ^ (-α) / ((n : ℝ) - (j : ℝ)) := by
    have h := inv_rpow_sub_le hnj_pos (by linarith : (n : ℝ) - (j : ℝ) ≤ (n : ℝ) - ((j : ℝ) - 1))
      hα0.le (by linarith)
    have heq : (n : ℝ) - ((j : ℝ) - 1) = (n : ℝ) - (j : ℝ) + 1 := by ring
    rw [heq] at h ⊢
    have heq2 : ((n : ℝ) - (j : ℝ) + 1 - ((n : ℝ) - (j : ℝ))) / ((n : ℝ) - (j : ℝ)) =
        1 / ((n : ℝ) - (j : ℝ)) := by ring_nf
    rw [heq2] at h
    linarith [show α * ((n : ℝ) - (j : ℝ) + 1) ^ (-α) * (1 / ((n : ℝ) - (j : ℝ))) =
      α * ((n : ℝ) - (j : ℝ) + 1) ^ (-α) / ((n : ℝ) - (j : ℝ)) by ring]
  have ht2 : ((j : ℝ) - 1) ^ (-α / 2) - (j : ℝ) ^ (-α / 2) ≤
      (α / 2) * (j : ℝ) ^ (-α / 2) / ((j : ℝ) - 1) := by
    have h := inv_rpow_sub_le hjm_pos (by linarith : (j : ℝ) - 1 ≤ (j : ℝ))
      (by linarith : 0 ≤ α / 2) (by linarith : α / 2 ≤ 1)
    have heq : -(α / 2) = -α / 2 := by ring
    rw [heq] at h
    have heq2 : ((j : ℝ) - ((j : ℝ) - 1)) / ((j : ℝ) - 1) = 1 / ((j : ℝ) - 1) := by ring_nf
    rw [heq2] at h
    linarith [show (α / 2) * (j : ℝ) ^ (-α / 2) * (1 / ((j : ℝ) - 1)) =
      (α / 2) * (j : ℝ) ^ (-α / 2) / ((j : ℝ) - 1) by ring]
  have ht2_nn : 0 ≤ ((j : ℝ) - 1) ^ (-α / 2) - (j : ℝ) ^ (-α / 2) := by
    have : (j : ℝ) ^ (-α / 2) ≤ ((j : ℝ) - 1) ^ (-α / 2) := by
      have heq : -α / 2 = -(α / 2) := by ring
      rw [heq, Real.rpow_neg hj_pos.le, Real.rpow_neg hjm_pos.le]
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow hjm_pos.le (by linarith) (by linarith))
    linarith
  have ht2_sq : (((j : ℝ) - 1) ^ (-α / 2) - (j : ℝ) ^ (-α / 2)) ^ 2 ≤
      (α ^ 2 / 4) * (j : ℝ) ^ (-α) / (((j : ℝ) - 1) ^ 2) := by
    have hsq1 : (((j : ℝ) - 1) ^ (-α / 2) - (j : ℝ) ^ (-α / 2)) ^ 2 ≤
        ((α / 2) * (j : ℝ) ^ (-α / 2) / ((j : ℝ) - 1)) ^ 2 :=
      pow_le_pow_left₀ ht2_nn ht2 2
    have hjpow : ((j : ℝ) ^ (-α / 2)) ^ 2 = (j : ℝ) ^ (-α) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hj_pos.le]; norm_num
    calc (((j : ℝ) - 1) ^ (-α / 2) - (j : ℝ) ^ (-α / 2)) ^ 2
        ≤ ((α / 2) * (j : ℝ) ^ (-α / 2) / ((j : ℝ) - 1)) ^ 2 := hsq1
      _ = (α ^ 2 / 4) * ((j : ℝ) ^ (-α / 2)) ^ 2 / (((j : ℝ) - 1) ^ 2) := by
          field_simp [hjm_pos.ne']; ring
      _ = (α ^ 2 / 4) * (j : ℝ) ^ (-α) / (((j : ℝ) - 1) ^ 2) := by rw [hjpow]
  have hprod_ge : (n : ℝ) ≤ (j : ℝ) * ((n : ℝ) - (j : ℝ) + 1) := by
    have : 0 ≤ ((j : ℝ) - 2) * ((n : ℝ) - 1 - (j : ℝ)) := by nlinarith
    nlinarith
  have hprod_pow : ((n : ℝ) - (j : ℝ) + 1) ^ (-α) * (j : ℝ) ^ (-α) ≤ (n : ℝ) ^ (-α) := by
    rw [← Real.mul_rpow (by linarith) hj_pos.le, mul_comm,
      Real.rpow_neg (by positivity), Real.rpow_neg hn0.le]
    exact inv_anti₀ (by positivity) (Real.rpow_le_rpow hn0.le hprod_ge hα0.le)
  have hcomb1 :
      (1 / α) * (((n : ℝ) - (j : ℝ)) ^ (-α) - ((n : ℝ) - ((j : ℝ) - 1)) ^ (-α)) *
        (((j : ℝ) - 1) ^ (-α / 2) - (j : ℝ) ^ (-α / 2)) ^ 2 ≤
      (α ^ 2 / 4) * (((n : ℝ) - (j : ℝ) + 1) ^ (-α) * (j : ℝ) ^ (-α)) *
        (1 / ((((j : ℝ) - 1) ^ 2) * ((n : ℝ) - (j : ℝ)))) := by
    have hm1 := mul_le_mul ht1 ht2_sq (by positivity) (by positivity)
    have hm2 := mul_le_mul_of_nonneg_left hm1 (by positivity : (0 : ℝ) ≤ 1 / α)
    have hrhs_eq :
        (1 / α) * ((α * ((n : ℝ) - (j : ℝ) + 1) ^ (-α) / ((n : ℝ) - (j : ℝ))) *
          ((α ^ 2 / 4) * (j : ℝ) ^ (-α) / (((j : ℝ) - 1) ^ 2))) =
        (α ^ 2 / 4) * (((n : ℝ) - (j : ℝ) + 1) ^ (-α) * (j : ℝ) ^ (-α)) *
          (1 / ((((j : ℝ) - 1) ^ 2) * ((n : ℝ) - (j : ℝ)))) := by
      field_simp [hα0.ne', hjm_pos.ne', hnj_pos.ne']
    linarith
  have ha2 : α ^ 2 / 4 ≤ 1 / 16 := by nlinarith
  have hcomb2 :
      (α ^ 2 / 4) * (((n : ℝ) - (j : ℝ) + 1) ^ (-α) * (j : ℝ) ^ (-α)) ≤
      (1 / 16) * (n : ℝ) ^ (-α) :=
    mul_le_mul ha2 hprod_pow (by positivity) (by norm_num)
  have hcomb3 := mul_le_mul_of_nonneg_right hcomb2
    (by positivity : (0 : ℝ) ≤ 1 / ((((j : ℝ) - 1) ^ 2) * ((n : ℝ) - (j : ℝ))))
  linarith

private lemma err2_last_bound {n : ℕ} {α : ℝ} (hn : 3 ≤ n) (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) :
    (1 / (((n : ℝ) ^ α) * (((n : ℝ) - 1) ^ α))) *
        (∫ x in ((n : ℝ) - 1)..(n : ℝ), (1 / (x ^ (1 - α) * ((n : ℝ) - x) ^ α))) -
      (∫ x in ((n : ℝ) - 1)..(n : ℝ), x ^ (-1 - α) * ((n : ℝ) - x) ^ (-α)) ≤
    ((n : ℝ) / (((n : ℝ) - 1) ^ 2)) * (n : ℝ) ^ (-1 - α) := by
  have hn_r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hnm0 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have h1a : 0 < 1 - α := by linarith
  have hlast := diff_bound_last (by omega : 2 ≤ n) hα0 hα1
  have hsub := rpow_sub_le hnm0 (by linarith : (n : ℝ) - 1 ≤ (n : ℝ)) hα0.le (by linarith)
  have hsub' : (n : ℝ) ^ α - ((n : ℝ) - 1) ^ α ≤ α * ((n : ℝ) - 1) ^ (α - 1) := by
    have : (n : ℝ) - ((n : ℝ) - 1) = 1 := by ring
    linarith
  have hdiv1 :
      ((n : ℝ) ^ α - ((n : ℝ) - 1) ^ α) / ((1 - α) * ((n : ℝ) ^ (2 * α)) * ((n : ℝ) - 1)) ≤
      (α / (1 - α)) * (((n : ℝ) - 1) ^ (α - 1) / ((n : ℝ) ^ (2 * α) * ((n : ℝ) - 1))) := by
    have hpos : 0 < (1 - α) * ((n : ℝ) ^ (2 * α)) * ((n : ℝ) - 1) := by positivity
    have := div_le_div_of_nonneg_right hsub' hpos.le
    have heq : α * ((n : ℝ) - 1) ^ (α - 1) / ((1 - α) * (n : ℝ) ^ (2 * α) * ((n : ℝ) - 1)) =
        (α / (1 - α)) * (((n : ℝ) - 1) ^ (α - 1) / ((n : ℝ) ^ (2 * α) * ((n : ℝ) - 1))) := by
      field_simp [(show 1 - α ≠ 0 by linarith), (Real.rpow_pos_of_pos hn0 (2 * α)).ne', hnm0.ne']
    linarith
  have ha_div : α / (1 - α) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hpow_le : ((n : ℝ) - 1) ^ (α - 1) / ((n : ℝ) ^ (2 * α) * ((n : ℝ) - 1)) ≤
      ((n : ℝ) / (((n : ℝ) - 1) ^ 2)) * (n : ℝ) ^ (-1 - α) := by
    have h1 : ((n : ℝ) - 1) ^ α ≤ (n : ℝ) ^ α :=
      Real.rpow_le_rpow hnm0.le (by linarith) hα0.le
    have h2 : ((n : ℝ) - 1) ^ (α - 1) = ((n : ℝ) - 1) ^ α / ((n : ℝ) - 1) := by
      rw [Real.rpow_sub hnm0, Real.rpow_one]
    have h3 : (n : ℝ) ^ (-1 - α) = (n : ℝ) ^ (-α) / (n : ℝ) := by
      rw [show -1 - α = -α - 1 by ring, Real.rpow_sub hn0, Real.rpow_one]
    have h4 : (n : ℝ) ^ (2 * α) = (n : ℝ) ^ α * (n : ℝ) ^ α := by
      rw [← Real.rpow_add hn0]; congr 1; ring
    have h5 : (n : ℝ) ^ (-α) = 1 / (n : ℝ) ^ α := by
      rw [Real.rpow_neg hn0.le, one_div]
    rw [h2, h3, h4, h5]
    have hden_eq :
        ((n : ℝ) - 1) ^ α / ((n : ℝ) - 1) / ((n : ℝ) ^ α * (n : ℝ) ^ α * ((n : ℝ) - 1)) =
        (((n : ℝ) - 1) ^ α / (n : ℝ) ^ α) * (1 / ((n : ℝ) ^ α * (((n : ℝ) - 1) ^ 2))) := by
      field_simp [hnm0.ne', (Real.rpow_pos_of_pos hn0 α).ne']
    have hrhs_eq :
        ((n : ℝ) / (((n : ℝ) - 1) ^ 2)) * (1 / (n : ℝ) ^ α / (n : ℝ)) =
        1 / ((n : ℝ) ^ α * (((n : ℝ) - 1) ^ 2)) := by
      field_simp [hn0.ne', hnm0.ne', (Real.rpow_pos_of_pos hn0 α).ne']
    rw [hden_eq, hrhs_eq]
    have hrat : ((n : ℝ) - 1) ^ α / (n : ℝ) ^ α ≤ 1 := by
      rw [div_le_one (by positivity)]; exact h1
    calc (((n : ℝ) - 1) ^ α / (n : ℝ) ^ α) * (1 / ((n : ℝ) ^ α * (((n : ℝ) - 1) ^ 2)))
        ≤ 1 * (1 / ((n : ℝ) ^ α * (((n : ℝ) - 1) ^ 2))) :=
          mul_le_mul_of_nonneg_right hrat (by positivity)
      _ = 1 / ((n : ℝ) ^ α * (((n : ℝ) - 1) ^ 2)) := one_mul _
  calc (1 / (((n : ℝ) ^ α) * (((n : ℝ) - 1) ^ α))) *
          (∫ x in ((n : ℝ) - 1)..(n : ℝ), (1 / (x ^ (1 - α) * ((n : ℝ) - x) ^ α))) -
        (∫ x in ((n : ℝ) - 1)..(n : ℝ), x ^ (-1 - α) * ((n : ℝ) - x) ^ (-α))
      ≤ (α / (1 - α)) * (((n : ℝ) - 1) ^ (α - 1) / ((n : ℝ) ^ (2 * α) * ((n : ℝ) - 1))) :=
        hlast.trans hdiv1
    _ ≤ 1 * (((n : ℝ) / (((n : ℝ) - 1) ^ 2)) * (n : ℝ) ^ (-1 - α)) :=
        mul_le_mul ha_div hpow_le (by positivity) zero_le_one
    _ = ((n : ℝ) / (((n : ℝ) - 1) ^ 2)) * (n : ℝ) ^ (-1 - α) := one_mul _

private lemma gap_lower_bound {n : ℕ} {α : ℝ} (hn : 3 ≤ n) (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) :
    (n : ℝ) ^ (-1 - α) ≤
      (n : ℝ) ^ (-α) / α - (n : ℝ) ^ (-2 * α) * ((n : ℝ) - 1) ^ α / α := by
  have hn_r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hnm0 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hbern := rpow_le_linear (div_nonneg hnm0.le hn0.le) hα0.le (by linarith)
  rw [Real.div_rpow hnm0.le hn0.le α] at hbern
  have h1 : α / (n : ℝ) ≤ 1 - ((n : ℝ) - 1) ^ α / (n : ℝ) ^ α := by
    have : ((n : ℝ) - 1) / (n : ℝ) - 1 = -1 / (n : ℝ) := by field_simp; ring
    rw [this] at hbern
    linarith [show α * (-1 / (n : ℝ)) = -(α / (n : ℝ)) by ring]
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (-α) / α)
  have hlhs_eq : ((n : ℝ) ^ (-α) / α) * (α / (n : ℝ)) = (n : ℝ) ^ (-1 - α) := by
    have h3 : (n : ℝ) ^ (-1 - α) = (n : ℝ) ^ (-α) / (n : ℝ) := by
      rw [show -1 - α = -α - 1 by ring, Real.rpow_sub hn0, Real.rpow_one]
    rw [h3]
    field_simp [hα0.ne', hn0.ne']
  have hrhs_eq : ((n : ℝ) ^ (-α) / α) * (1 - ((n : ℝ) - 1) ^ α / (n : ℝ) ^ α) =
      (n : ℝ) ^ (-α) / α - (n : ℝ) ^ (-2 * α) * ((n : ℝ) - 1) ^ α / α := by
    have h2a : (n : ℝ) ^ (-2 * α) = (n : ℝ) ^ (-α) / (n : ℝ) ^ α := by
      rw [show (-2 : ℝ) * α = -(2 * α) by ring, Real.rpow_neg hn0.le, Real.rpow_neg hn0.le]
      have : (n : ℝ) ^ (2 * α) = (n : ℝ) ^ α * (n : ℝ) ^ α := by
        rw [← Real.rpow_add hn0]; congr 1; ring
      rw [this]
      field_simp [(Real.rpow_pos_of_pos hn0 α).ne']
    rw [h2a]
    ring
  linarith

private lemma total_err_le_gap {n : ℕ} {α : ℝ} (hn : 3 ≤ n) :
    (1 / 16) * (n : ℝ) ^ (-α) *
        (∑ j ∈ Finset.Icc 2 (n - 1), (1 : ℝ) / ((((j : ℝ) - 1) ^ 2) * ((n : ℝ) - (j : ℝ)))) +
      ((n : ℝ) / (((n : ℝ) - 1) ^ 2)) * (n : ℝ) ^ (-1 - α) ≤
    (n : ℝ) ^ (-1 - α) := by
  have hn_r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hnm0 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hna : (n : ℝ) ^ (-α) = (n : ℝ) * (n : ℝ) ^ (-1 - α) := by
    have h3 : (n : ℝ) ^ (-1 - α) = (n : ℝ) ^ (-α) / (n : ℝ) := by
      rw [show -1 - α = -α - 1 by ring, Real.rpow_sub hn0, Real.rpow_one]
    rw [h3]
    field_simp [hn0.ne']
  rcases eq_or_lt_of_le hn with rfl | hn4
  · have hsum3 : ∑ j ∈ Finset.Icc (2 : ℕ) (3 - 1),
        (1 : ℝ) / ((((j : ℝ) - 1) ^ 2) * (((3 : ℕ) : ℝ) - (j : ℝ))) = 1 := by
      have : Finset.Icc (2 : ℕ) (3 - 1) = {2} := by decide
      rw [this, Finset.sum_singleton]
      norm_num
    rw [hsum3, hna]
    have hpos : 0 < ((3 : ℕ) : ℝ) ^ (-1 - α) := by positivity
    push_cast at hpos ⊢
    linarith
  · have hdom := sum_err1_denom_le n hn4
    have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    have hcoef :
        (1 / 16) * (n : ℝ) * (3 / ((n : ℝ) - 1)) + (n : ℝ) / (((n : ℝ) - 1) ^ 2) ≤ 1 := by
      rw [show (1 / 16 : ℝ) * (n : ℝ) * (3 / ((n : ℝ) - 1)) + (n : ℝ) / (((n : ℝ) - 1) ^ 2) =
        (3 * (n : ℝ) * ((n : ℝ) - 1) + 16 * (n : ℝ)) / (16 * (((n : ℝ) - 1) ^ 2)) by
          field_simp [hnm0.ne']]
      rw [div_le_one (by positivity)]
      nlinarith
    have hstep1 :
        (1 / 16) * (n : ℝ) ^ (-α) *
            (∑ j ∈ Finset.Icc 2 (n - 1), (1 : ℝ) / ((((j : ℝ) - 1) ^ 2) * ((n : ℝ) - (j : ℝ)))) ≤
        (1 / 16) * (n : ℝ) * (3 / ((n : ℝ) - 1)) * (n : ℝ) ^ (-1 - α) := by
      have := mul_le_mul_of_nonneg_left hdom (by positivity : (0 : ℝ) ≤ (1 / 16) * (n : ℝ) ^ (-α))
      rw [hna] at this ⊢
      linarith
    have hstep2 := mul_le_mul_of_nonneg_right hcoef (by positivity : 0 ≤ (n : ℝ) ^ (-1 - α))
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_230175.main := by
  intro n hn α hα0 hα1
  rcases eq_or_lt_of_le hn with rfl | hn3
  · rw [Finset.Icc_self, Finset.sum_singleton]
    exact case_n_eq_two hα0 hα1
  have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hrhs := rhs_lower_bound hn_r hα0 hα1
  have hmain := main_integral_upper_bound hn_r hα0 hα1
  have hadj := sum_adjacent_main hn hα1
  have hsplit_sum :
      (∑ j ∈ Finset.Icc 2 n,
          (1 / (((j : ℝ) ^ α) * (((j : ℝ) - 1) ^ α))) *
            (∫ x in ((j : ℝ) - 1)..(j : ℝ), (1 / (x ^ (1 - α) * ((n : ℝ) - x) ^ α)))) -
        (∫ x in (1 : ℝ)..(n : ℝ), x ^ (-1 - α) * ((n : ℝ) - x) ^ (-α)) =
      (∑ j ∈ Finset.Icc 2 (n - 1),
          ((1 / (((j : ℝ) ^ α) * (((j : ℝ) - 1) ^ α))) *
              (∫ x in ((j : ℝ) - 1)..(j : ℝ), (1 / (x ^ (1 - α) * ((n : ℝ) - x) ^ α))) -
            (∫ x in ((j : ℝ) - 1)..(j : ℝ), x ^ (-1 - α) * ((n : ℝ) - x) ^ (-α)))) +
      ((1 / (((n : ℝ) ^ α) * (((n : ℝ) - 1) ^ α))) *
          (∫ x in ((n : ℝ) - 1)..(n : ℝ), (1 / (x ^ (1 - α) * ((n : ℝ) - x) ^ α))) -
        (∫ x in ((n : ℝ) - 1)..(n : ℝ), x ^ (-1 - α) * ((n : ℝ) - x) ^ (-α))) := by
    rw [← hadj, ← Finset.sum_sub_distrib]
    have hns : n = (n - 1) + 1 := by omega
    conv_lhs => rw [hns]
    rw [Finset.sum_Icc_succ_top (by omega)]
    rw [← hns]
  have herr1 := err1_sum_bound hn3 hα0 hα1
  have herr2 := err2_last_bound hn3 hα0 hα1
  have hgap := gap_lower_bound hn3 hα0 hα1
  have htot := total_err_le_gap (α := α) hn3
  linarith
