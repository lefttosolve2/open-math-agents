import OMAReductions.R_Erdos542_erdos_542_variants_only_two_R3_H2_R1

/-!
# Proof of `Erdos542.erdos_542.variants.only_two.R3.H2.R1.H2`

For `n > 250000` and an LCM-free set `A ⊆ {1, ..., n}` containing some `d ∈ [8, 28]`,
we prove `∑ a ∈ A, (1 : ℝ) / a ≤ 1`.

The proof uses parity-dependent weights `w(m) = (if m % 2 = 0 then ce (n / m) else co (n / m)) / m`
on `m ∈ (n / d, n]` with `d ∤ m`, together with pairwise disjoint multiple sets:
- for odd `a ∈ A \ {d}`: `M(a) = { j * a | 1 ≤ j ≤ n / a }`;
- for even `a = 2u ∈ A \ {d}`: `M(a) = { j * a | 1 ≤ j ≤ n / a } ∪ { r * u | 3 ≤ r ≤ n / a, r odd }`.

Any collision between `M(a)` and `M(b)` (or divisibility by `d`) forces `lcm(a, b) ≤ n`
(or `lcm(d, a) ≤ n`). All covering inequalities for `1 ≤ ⌊n / a⌋ ≤ 27` and all final
interval-sum bounds for `8 ≤ d ≤ 28` are verified by exact rational arithmetic.
-/

-- Step Erdos542.erdos_542.variants.only_two.R3.H2.R1.H2
-- Credit: @josephabickel

namespace Erdos542R3H2R1H2Proof

open OMA.R_Erdos542_erdos_542_variants_only_two_R3_H2_R1
open Finset

/- ### Section 1: Exact rational weight tables and `decide` certificates -/

private def ce : ℕ → ℚ
  | 1 => 1
  | 2 => 1 / 2
  | 3 => 1 / 10
  | 4 => 1 / 10
  | _ => 0

private def co : ℕ → ℚ
  | 1 => 1
  | 2 => 1 / 2
  | 3 => 1 / 6
  | 4 => 1 / 6
  | 6 => 1 / 6
  | 7 => 1 / 42
  | 8 => 1 / 42
  | 9 => 1 / 42
  | 10 => 37 / 500
  | 12 => 83 / 1000
  | 13 => 3 / 500
  | 14 => 3 / 500
  | 15 => 31 / 500
  | 16 => 31 / 500
  | 17 => 3 / 1000
  | 18 => 7 / 500
  | 21 => 17 / 500
  | 22 => 17 / 500
  | 24 => 41 / 1000
  | 25 => 17 / 500
  | 26 => 17 / 500
  | 27 => 17 / 500
  | _ => 0

private lemma ce_nonneg (k : ℕ) : 0 ≤ ce k := by
  unfold ce
  split <;> norm_num

private lemma co_nonneg (k : ℕ) : 0 ≤ co k := by
  unfold co
  split <;> norm_num

private lemma ce_le_co (k : ℕ) : ce k ≤ co k := by
  match k with
  | 0 | 1 | 2 | 3 | 4 => norm_num [ce, co]
  | n + 5 =>
    have h0 : ce (n + 5) = 0 := rfl
    rw [h0]
    exact co_nonneg (n + 5)

private lemma ce_antitone_pos {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : ce b ≤ ce a := by
  by_cases ha5 : a ≤ 4
  · by_cases hb5 : b ≤ 4
    · interval_cases a <;> interval_cases b <;> norm_num [ce] at *
    · match b, hb5 with
      | m + 5, _ =>
        have h0 : ce (m + 5) = 0 := rfl
        rw [h0]; exact ce_nonneg a
  · have hb5 : 5 ≤ b := by omega
    match b, hb5 with
    | m + 5, _ =>
      have h0 : ce (m + 5) = 0 := rfl
      rw [h0]; exact ce_nonneg a

private def sumUpTo (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => sumUpTo f n + f (n + 1)

private lemma sum_Icc_one_eq_sumUpTo (n : ℕ) (f : ℕ → ℚ) :
    ∑ k ∈ Icc 1 n, f k = sumUpTo f n := by
  induction n with
  | zero => simp [sumUpTo]
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih, sumUpTo]

private def oddCov (q : ℕ) : ℚ :=
  ∑ j ∈ Icc 1 q, (if j % 2 = 1 then co (q / j) else ce (q / j)) / (j : ℚ)

private def evenCov (q : ℕ) : ℚ :=
  (∑ j ∈ Icc 1 q, ce (q / j) / (j : ℚ)) +
  ∑ r ∈ (Icc 3 q).filter (fun r => r % 2 = 1), ce ((2 * q + 1) / r) * (2 / (r : ℚ))

private lemma evenCov_eq_sumUpTo (q : ℕ) :
    evenCov q =
      sumUpTo (fun j => ce (q / j) / (j : ℚ)) q +
      sumUpTo (fun r => if 3 ≤ r ∧ r % 2 = 1 then ce ((2 * q + 1) / r) * (2 / (r : ℚ)) else 0) q := by
  unfold evenCov
  rw [sum_Icc_one_eq_sumUpTo]
  congr 1
  rw [← sum_Icc_one_eq_sumUpTo, ← Finset.sum_filter]
  congr 1
  ext r
  simp only [mem_filter, mem_Icc]
  omega

private lemma oddCov_ge_one : ∀ q ∈ Icc 1 27, (1 : ℚ) ≤ oddCov q := by
  intro q hq
  obtain ⟨h1, h2⟩ := mem_Icc.mp hq
  unfold oddCov
  rw [sum_Icc_one_eq_sumUpTo]
  interval_cases q <;> norm_num [sumUpTo, ce, co]

private lemma evenCov_ge_one : ∀ q ∈ Icc 1 27, (1 : ℚ) ≤ evenCov q := by
  intro q hq
  obtain ⟨h1, h2⟩ := mem_Icc.mp hq
  rw [evenCov_eq_sumUpTo]
  interval_cases q <;> norm_num [sumUpTo, ce]

private def logUb : ℕ → ℚ
  | 1 => 69315 / 100000
  | 2 => 40547 / 100000
  | 3 => 28769 / 100000
  | 4 => 22315 / 100000
  | k => (2 * (k : ℚ) + 1) / (2 * (k : ℚ) * ((k : ℚ) + 1))

private def totalBound (d : ℕ) : ℚ :=
  (1 : ℚ) / d + ∑ k ∈ Icc 1 (d - 1),
    let a_min : ℕ := 250000 / (k + 1)
    let ah_min : ℕ := a_min / 2
    if d % 2 = 1 then
      ce k * (((d - 1 : ℚ) / (2 * d)) * (logUb k + 1 / (ah_min : ℚ)) + 1 / (2 * (ah_min : ℚ))) +
      co k * (((d - 1 : ℚ) / (2 * d)) * (logUb k + 1 / (a_min : ℚ)) + 4 / (a_min : ℚ))
    else
      ce k * (((d - 2 : ℚ) / (2 * d)) * (logUb k + 1 / (ah_min : ℚ)) + 1 / (2 * (ah_min : ℚ))) +
      co k * ((1 / 2 : ℚ) * (logUb k + 1 / (a_min : ℚ)) + 1 / (a_min : ℚ))

set_option maxHeartbeats 800000 in
private lemma totalBound_le_one : ∀ d ∈ Icc 8 28, totalBound d ≤ 1 := by
  intro d hd
  obtain ⟨h1, h2⟩ := mem_Icc.mp hd
  unfold totalBound
  rw [sum_Icc_one_eq_sumUpTo]
  interval_cases d <;> norm_num [sumUpTo, ce, co, logUb]

/- ### Section 2: Analytic log bounds and parity-filtered harmonic tail bounds -/

private lemma log_ratio_le_ub (k : ℕ) (hk : 1 ≤ k) :
    Real.log (((k : ℝ) + 1) / k) ≤ (logUb k : ℝ) := by
  by_cases hk4 : k ≤ 4
  · interval_cases k
    · -- k = 1: log 2 < 0.69315
      have h := Real.log_two_lt_d9
      norm_num [logUb] at h ⊢
      linarith
    · -- k = 2: log (3/2) <= 40547/100000
      norm_num [logUb]
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have he := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 40547 / 100000 by norm_num) 6
      norm_num [Finset.sum_range_succ, Nat.factorial] at he
      linarith
    · -- k = 3: log (4/3) <= 28769/100000
      norm_num [logUb]
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have he := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 28769 / 100000 by norm_num) 6
      norm_num [Finset.sum_range_succ, Nat.factorial] at he
      linarith
    · -- k = 4: log (5/4) <= 22315/100000
      norm_num [logUb]
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have he := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 22315 / 100000 by norm_num) 6
      norm_num [Finset.sum_range_succ, Nat.factorial] at he
      linarith
  · have hge5 : 5 ≤ k := by omega
    have hval : (logUb k : ℝ) = (2 * (k : ℝ) + 1) / (2 * (k : ℝ) * ((k : ℝ) + 1)) := by
      match k, hge5 with
      | m + 5, _ => simp [logUb]
    rw [hval]
    have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    let r : ℝ := (2 * (k : ℝ) + 1) / (2 * (k : ℝ) * ((k : ℝ) + 1))
    have hr_nn : 0 ≤ r := by positivity
    rw [Real.log_le_iff_le_exp (by positivity)]
    have he := Real.sum_le_exp_of_nonneg hr_nn 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at he
    have hpoly : ((k : ℝ) + 1) / k ≤ 1 + r + r ^ 2 / 2 := by
      dsimp only [r]
      have hdiff : 1 + (2 * (k : ℝ) + 1) / (2 * (k : ℝ) * ((k : ℝ) + 1)) +
          ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) * ((k : ℝ) + 1))) ^ 2 / 2 - ((k : ℝ) + 1) / k =
          1 / (8 * (k : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 2) := by
        field_simp
        ring
      have hpos : (0 : ℝ) < 1 / (8 * (k : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 2) := by positivity
      linarith
    linarith

private lemma even_not_dvd_tail (d : ℕ) (hd : 8 ≤ d) (a b : ℕ) (ha : 2 * d ≤ a) (hab : a ≤ b) :
    ∑ m ∈ (Ioc a b).filter (fun m => m % 2 = 0 ∧ m % d ≠ 0), (1 : ℝ) / m ≤
      (if d % 2 = 0 then ((d : ℝ) - 2) / (2 * d) else ((d : ℝ) - 1) / (2 * d)) *
        (Real.log (b / 2 : ℕ) - Real.log (a / 2 : ℕ)) + 1 / (2 * ((a / 2 : ℕ) : ℝ)) := by
  let d' : ℕ := if d % 2 = 0 then d / 2 else d
  have hd'2 : 2 ≤ d' := by dsimp [d']; split_ifs <;> omega
  have ha2 : d' ≤ a / 2 := by dsimp [d']; split_ifs <;> omega
  have hfilt : (Ioc a b).filter (fun m => m % 2 = 0 ∧ m % d ≠ 0) =
      ((Ioc (a / 2) (b / 2)).filter (fun u => u % d' ≠ 0)).image (fun u => 2 * u) := by
    ext m
    simp only [mem_filter, mem_Ioc, mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, hm2, hmd⟩
      refine ⟨m / 2, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
      dsimp only [d']
      split_ifs with hd2
      · intro hmod
        apply hmd
        have hdvd : (d / 2) ∣ (m / 2) := Nat.dvd_of_mod_eq_zero hmod
        have hdm : d ∣ m := by
          obtain ⟨q, hq⟩ := hdvd
          have h2d : 2 * (d / 2) = d := by omega
          have h2m : 2 * (m / 2) = m := by omega
          exact ⟨q, by calc m = 2 * (m / 2) := h2m.symm
            _ = 2 * ((d / 2) * q) := by rw [hq]
            _ = (2 * (d / 2)) * q := by ring
            _ = d * q := by rw [h2d]⟩
        exact Nat.mod_eq_zero_of_dvd hdm
      · intro hmod
        apply hmd
        have hdvd : d ∣ (m / 2) := Nat.dvd_of_mod_eq_zero hmod
        obtain ⟨q, hq⟩ := hdvd
        have h2m : 2 * (m / 2) = m := by omega
        exact Nat.mod_eq_zero_of_dvd ⟨2 * q, by calc m = 2 * (m / 2) := h2m.symm
          _ = 2 * (d * q) := by rw [hq]
          _ = d * (2 * q) := by ring⟩
    · rintro ⟨u, ⟨⟨h1, h2⟩, hud⟩, rfl⟩
      refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
      intro hmod
      apply hud
      have hdm : d ∣ 2 * u := Nat.dvd_of_mod_eq_zero hmod
      dsimp only [d']
      split_ifs with hd2
      · obtain ⟨q, hq⟩ := hdm
        have h2d : 2 * (d / 2) = d := by omega
        have huq : 2 * u = 2 * ((d / 2) * q) := by
          calc 2 * u = d * q := hq
            _ = (2 * (d / 2)) * q := by rw [h2d]
            _ = 2 * ((d / 2) * q) := by ring
        exact Nat.mod_eq_zero_of_dvd ⟨q, by omega⟩
      · have hcop : Nat.Coprime d 2 := by
          rw [Nat.coprime_comm]
          exact Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr (fun h => by
            have := Nat.mod_eq_zero_of_dvd h; omega)
        exact Nat.mod_eq_zero_of_dvd (hcop.dvd_of_dvd_mul_left hdm)
  have hsum : ∑ m ∈ (Ioc a b).filter (fun m => m % 2 = 0 ∧ m % d ≠ 0), (1 : ℝ) / m =
      (1 / 2 : ℝ) * ∑ u ∈ (Ioc (a / 2) (b / 2)).filter (fun u => u % d' ≠ 0), (1 : ℝ) / u := by
    rw [hfilt, Finset.sum_image (fun u1 _ u2 _ h => by omega), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _; push_cast; ring
  rw [hsum]
  have htail := not_dvd_d_tail d' hd'2 (a / 2) (b / 2) ha2 (Nat.div_le_div_right hab)
  have hdens : (1 / 2 : ℝ) * (((d' : ℝ) - 1) / d') =
      if d % 2 = 0 then ((d : ℝ) - 2) / (2 * d) else ((d : ℝ) - 1) / (2 * d) := by
    dsimp only [d']
    split_ifs with hd2
    · have hdpos : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
      have hdh : ((d / 2 : ℕ) : ℝ) = (d : ℝ) / 2 := by
        have : 2 * (d / 2) = d := by omega
        have hR : (2 : ℝ) * ((d / 2 : ℕ) : ℝ) = (d : ℝ) := by exact_mod_cast this
        linarith
      rw [hdh]; field_simp
    · have hdpos : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
      field_simp
  have hmul : (1 / 2 : ℝ) * ((((d' : ℝ) - 1) / d') * (Real.log (b / 2 : ℕ) - Real.log (a / 2 : ℕ)) +
      1 / ((a / 2 : ℕ) : ℝ)) =
      (1 / 2 : ℝ) * (((d' : ℝ) - 1) / d') * (Real.log (b / 2 : ℕ) - Real.log (a / 2 : ℕ)) +
      1 / (2 * ((a / 2 : ℕ) : ℝ)) := by ring
  rw [hdens] at hmul
  linarith [mul_le_mul_of_nonneg_left htail (show (0 : ℝ) ≤ 1 / 2 by norm_num)]

private lemma odd_not_dvd_tail_even_d (d : ℕ) (hd2 : d % 2 = 0) (a b : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) :
    ∑ m ∈ (Ioc a b).filter (fun m => m % 2 = 1 ∧ m % d ≠ 0), (1 : ℝ) / m ≤
      (1 / 2 : ℝ) * (Real.log b - Real.log a) + 1 / a := by
  have heq : (Ioc a b).filter (fun m => m % 2 = 1 ∧ m % d ≠ 0) =
      (Ioc a b).filter (fun m => m % 2 ≠ 0) := by
    ext m
    simp only [mem_filter, mem_Ioc]
    constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, by omega, fun hmd => ?_⟩
      have hdm : d ∣ m := Nat.dvd_of_mod_eq_zero hmd
      have h2d : 2 ∣ d := Nat.dvd_of_mod_eq_zero hd2
      have h2m : 2 ∣ m := dvd_trans h2d hdm
      have := Nat.mod_eq_zero_of_dvd h2m
      omega
  rw [heq]
  have h := not_dvd_d_tail 2 (le_refl 2) a b ha hab
  norm_num at h ⊢
  exact h

private lemma odd_not_dvd_tail_odd_d (d : ℕ) (hd : 8 ≤ d) (hdodd : d % 2 = 1)
    (a b : ℕ) (ha : 4 * d ≤ a) (hab : a ≤ b) :
    ∑ m ∈ (Ioc a b).filter (fun m => m % 2 = 1 ∧ m % d ≠ 0), (1 : ℝ) / m ≤
      (((d : ℝ) - 1) / (2 * d)) * (Real.log b - Real.log a) + 4 / a := by
  have hdpos : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
  have haR : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hbR : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hsplit :
      (∑ m ∈ (Ioc a b).filter (fun m => m % 2 = 1 ∧ m % d ≠ 0), (1 : ℝ) / m) +
      (∑ m ∈ (Ioc a b).filter (fun m => m % 2 = 1 ∧ m % d = 0), (1 : ℝ) / m) =
      ∑ m ∈ (Ioc a b).filter (fun m => m % 2 ≠ 0), (1 : ℝ) / m := by
    have hu : (Ioc a b).filter (fun m => m % 2 ≠ 0) =
        (Ioc a b).filter (fun m => m % 2 = 1 ∧ m % d ≠ 0) ∪
        (Ioc a b).filter (fun m => m % 2 = 1 ∧ m % d = 0) := by
      ext m; simp only [mem_filter, mem_union, mem_Ioc]; omega
    have hdisj : Disjoint ((Ioc a b).filter (fun m => m % 2 = 1 ∧ m % d ≠ 0))
        ((Ioc a b).filter (fun m => m % 2 = 1 ∧ m % d = 0)) := by
      refine Finset.disjoint_left.mpr fun m h1 h2 => ?_
      exact (mem_filter.mp h1).2.2 (mem_filter.mp h2).2.2
    rw [hu, Finset.sum_union hdisj]
  have hodd_all : ∑ m ∈ (Ioc a b).filter (fun m => m % 2 ≠ 0), (1 : ℝ) / m ≤
      (1 / 2 : ℝ) * (Real.log b - Real.log a) + 1 / a := by
    have h := not_dvd_d_tail 2 (le_refl 2) a b (by omega) hab
    norm_num at h ⊢; exact h
  have hfilt_d : (Ioc a b).filter (fun m => m % 2 = 1 ∧ m % d = 0) =
      ((Ioc (a / d) (b / d)).filter (fun t => t % 2 = 1)).image (fun t => d * t) := by
    ext m
    simp only [mem_filter, mem_Ioc, mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, hm2, hmd⟩
      have hdm : d ∣ m := Nat.dvd_of_mod_eq_zero hmd
      refine ⟨m / d, ⟨⟨Nat.div_lt_div_of_lt_of_dvd hdm h1, Nat.div_le_div_right h2⟩, ?_⟩,
        Nat.mul_div_cancel' hdm⟩
      have hmul : d * (m / d) = m := Nat.mul_div_cancel' hdm
      have hmod : (d * (m / d)) % 2 = m % 2 := by rw [hmul]
      rw [Nat.mul_mod, hdodd] at hmod; omega
    · rintro ⟨t, ⟨⟨h1, h2⟩, ht2⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, ?_, Nat.mul_mod_right d t⟩
      · have := Nat.lt_mul_div_succ a hdpos; nlinarith
      · exact le_trans (Nat.mul_le_mul_left d h2) (Nat.mul_div_le b d)
      · rw [Nat.mul_mod, hdodd, ht2]
  have hsum_d : ∑ m ∈ (Ioc a b).filter (fun m => m % 2 = 1 ∧ m % d = 0), (1 : ℝ) / m =
      (1 / (d : ℝ)) * ((∑ t ∈ Ioc (a / d) (b / d), (1 : ℝ) / t) -
        ∑ t ∈ (Ioc (a / d) (b / d)).filter (fun t => t % 2 = 0), (1 : ℝ) / t) := by
    rw [hfilt_d, Finset.sum_image (fun t1 _ t2 _ h => Nat.eq_of_mul_eq_mul_left hdpos h)]
    have hsp : (∑ t ∈ (Ioc (a / d) (b / d)).filter (fun t => t % 2 = 1), (1 : ℝ) / t) +
        (∑ t ∈ (Ioc (a / d) (b / d)).filter (fun t => t % 2 = 0), (1 : ℝ) / t) =
        ∑ t ∈ Ioc (a / d) (b / d), (1 : ℝ) / t := by
      have hu : Ioc (a / d) (b / d) =
          (Ioc (a / d) (b / d)).filter (fun t => t % 2 = 1) ∪
          (Ioc (a / d) (b / d)).filter (fun t => t % 2 = 0) := by
        ext t; simp only [mem_filter, mem_union, mem_Ioc]; omega
      have hdisj : Disjoint ((Ioc (a / d) (b / d)).filter (fun t => t % 2 = 1))
          ((Ioc (a / d) (b / d)).filter (fun t => t % 2 = 0)) := by
        refine Finset.disjoint_left.mpr fun t h1 h2 => ?_
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      conv_rhs => rw [hu, Finset.sum_union hdisj]
    have hmul : ∑ t ∈ (Ioc (a / d) (b / d)).filter (fun t => t % 2 = 1), (1 : ℝ) / ((d * t : ℕ) : ℝ) =
        (1 / (d : ℝ)) * ∑ t ∈ (Ioc (a / d) (b / d)).filter (fun t => t % 2 = 1), (1 : ℝ) / t := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _; push_cast; ring
    rw [hmul, ← hsp]; ring
  have hlow_all : Real.log (((b / d : ℕ) : ℝ) + 1) - Real.log (((a / d : ℕ) : ℝ) + 1) ≤
      ∑ t ∈ Ioc (a / d) (b / d), (1 : ℝ) / t :=
    log_le_tail (a / d) (b / d) ((Nat.le_div_iff_mul_le hdpos).mpr (by omega))
      (Nat.div_le_div_right hab)
  have hfilt_ev : (Ioc (a / d) (b / d)).filter (fun t => t % 2 = 0) =
      (Ioc (a / (2 * d)) (b / (2 * d))).image (fun s => 2 * s) := by
    ext t
    simp only [mem_filter, mem_Ioc, mem_image]
    have hdiv_a : a / (2 * d) = (a / d) / 2 := by rw [mul_comm, Nat.div_div_eq_div_mul]
    have hdiv_b : b / (2 * d) = (b / d) / 2 := by rw [mul_comm, Nat.div_div_eq_div_mul]
    rw [hdiv_a, hdiv_b]
    constructor
    · rintro ⟨⟨h1, h2⟩, ht2⟩; exact ⟨t / 2, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨s, ⟨h1, h2⟩, rfl⟩; exact ⟨⟨by omega, by omega⟩, by omega⟩
  have hev_up : ∑ t ∈ (Ioc (a / d) (b / d)).filter (fun t => t % 2 = 0), (1 : ℝ) / t ≤
      (1 / 2 : ℝ) * (Real.log (b / (2 * d) : ℕ) - Real.log (a / (2 * d) : ℕ)) := by
    rw [hfilt_ev, Finset.sum_image (fun s1 _ s2 _ h => by omega)]
    have hmul : ∑ s ∈ Ioc (a / (2 * d)) (b / (2 * d)), (1 : ℝ) / ((2 * s : ℕ) : ℝ) =
        (1 / 2 : ℝ) * ∑ s ∈ Ioc (a / (2 * d)) (b / (2 * d)), (1 : ℝ) / s := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _; push_cast; ring
    rw [hmul]
    have ha2d : 1 ≤ a / (2 * d) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    exact mul_le_mul_of_nonneg_left
      (tail_le_log (a / (2 * d)) ha2d (b / (2 * d)) (Nat.div_le_div_right hab)) (by norm_num)
  -- Compare logs
  have hlog_bd : Real.log b - Real.log d ≤ Real.log (((b / d : ℕ) : ℝ) + 1) := by
    rw [← Real.log_div hbR.ne' hdR.ne']
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ hdR]
    have h1 : b < d * (b / d + 1) := Nat.lt_mul_div_succ b hdpos
    have h1R : (b : ℝ) < d * ((b / d : ℕ) + 1) := by exact_mod_cast h1
    linarith
  have hlog_ad : Real.log (((a / d : ℕ) : ℝ) + 1) ≤ Real.log a - Real.log d + d / a := by
    have h1 : ((a / d : ℕ) : ℝ) + 1 ≤ ((a : ℝ) + d) / d := by
      rw [le_div_iff₀ hdR]
      have : (d : ℝ) * (a / d : ℕ) ≤ a := by exact_mod_cast Nat.mul_div_le a d
      linarith
    have h2 : Real.log (((a / d : ℕ) : ℝ) + 1) ≤ Real.log (((a : ℝ) + d) / d) :=
      Real.log_le_log (by positivity) h1
    rw [Real.log_div (by positivity) hdR.ne'] at h2
    have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((a : ℝ) + d) / a by positivity)
    rw [Real.log_div (by positivity) haR.ne'] at h3
    have he : ((a : ℝ) + d) / a - 1 = d / a := by field_simp; ring
    linarith
  have hlog_b2d : Real.log (b / (2 * d) : ℕ) ≤ Real.log b - Real.log (2 * (d : ℝ)) := by
    rw [← Real.log_div hbR.ne' (by positivity)]
    apply Real.log_le_log (by exact_mod_cast ((Nat.le_div_iff_mul_le (by omega)).mpr (by omega) : 1 ≤ b / (2 * d)))
    rw [le_div_iff₀ (by positivity)]
    have : (2 * d) * (b / (2 * d)) ≤ b := Nat.mul_div_le b (2 * d)
    have hR : (2 * (d : ℝ)) * (b / (2 * d) : ℕ) ≤ b := by exact_mod_cast this
    linarith
  have hlog_a2d : Real.log a - Real.log (2 * (d : ℝ)) - 4 * d / a ≤ Real.log (a / (2 * d) : ℕ) := by
    have h1 : ((a : ℝ) - 2 * d) / (2 * d) ≤ (a / (2 * d) : ℕ) := by
      rw [div_le_iff₀ (by positivity)]
      have : a < (2 * d) * (a / (2 * d) + 1) := Nat.lt_mul_div_succ a (by omega)
      have hR : (a : ℝ) < (2 * (d : ℝ)) * ((a / (2 * d) : ℕ) + 1) := by exact_mod_cast this
      linarith
    have ha_sub_pos : (0 : ℝ) < (a : ℝ) - 2 * d := by
      have : (4 * d : ℝ) ≤ a := by exact_mod_cast ha
      linarith
    have h2 : Real.log (((a : ℝ) - 2 * d) / (2 * d)) ≤ Real.log (a / (2 * d) : ℕ) :=
      Real.log_le_log (by positivity) h1
    rw [Real.log_div ha_sub_pos.ne' (by positivity)] at h2
    have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (a : ℝ) / ((a : ℝ) - 2 * d) by positivity)
    rw [Real.log_div haR.ne' ha_sub_pos.ne'] at h3
    have h4 : (a : ℝ) / ((a : ℝ) - 2 * d) - 1 ≤ 4 * d / a := by
      have hge : (a : ℝ) / 2 ≤ (a : ℝ) - 2 * d := by
        have : (4 * d : ℝ) ≤ a := by exact_mod_cast ha
        linarith
      have he : (a : ℝ) / ((a : ℝ) - 2 * d) - 1 = (2 * d) / ((a : ℝ) - 2 * d) := by
        field_simp; ring
      rw [he, div_le_div_iff₀ ha_sub_pos haR]
      nlinarith
    linarith
  have hd_inner : (1 / 2 : ℝ) * (Real.log b - Real.log a) - 3 * d / a ≤
      (∑ t ∈ Ioc (a / d) (b / d), (1 : ℝ) / t) -
        ∑ t ∈ (Ioc (a / d) (b / d)).filter (fun t => t % 2 = 0), (1 : ℝ) / t := by
    linarith [show (d : ℝ) / a + (1 / 2 : ℝ) * (4 * d / a) = 3 * d / a by ring]
  have hd_low : (1 / (2 * d : ℝ)) * (Real.log b - Real.log a) - 3 / a ≤
      ∑ m ∈ (Ioc a b).filter (fun m => m % 2 = 1 ∧ m % d = 0), (1 : ℝ) / m := by
    rw [hsum_d]
    have hmul := mul_le_mul_of_nonneg_left hd_inner (show (0 : ℝ) ≤ 1 / (d : ℝ) by positivity)
    have hsimp : (1 / (d : ℝ)) * ((1 / 2 : ℝ) * (Real.log b - Real.log a) - 3 * d / a) =
        (1 / (2 * d : ℝ)) * (Real.log b - Real.log a) - 3 / a := by
      field_simp
    linarith
  have hfrac : (1 / 2 : ℝ) - 1 / (2 * d : ℝ) = ((d : ℝ) - 1) / (2 * d) := by field_simp
  linarith [show (1 / 2 : ℝ) * (Real.log b - Real.log a) -
      (1 / (2 * d : ℝ)) * (Real.log b - Real.log a) =
      (((d : ℝ) - 1) / (2 * d)) * (Real.log b - Real.log a) by rw [← sub_mul, hfrac],
    show (1 : ℝ) / a + 3 / a = 4 / a by ring]

/- ### Section 3: Disjoint parity-weighted multiple sets and main theorem -/

set_option maxHeartbeats 800000 in
private lemma medium_mem_le_one (d : ℕ) (hd8 : 8 ≤ d) (hd28 : d ≤ 28)
    (n : ℕ) (hn : 250000 < n) (A : Finset ℕ) (hA : Erdos542.IsLcmFree n A) (hdA : d ∈ A) :
    ∑ a ∈ A, (1 : ℝ) / a ≤ 1 := by
  obtain ⟨hAsub, hpair⟩ := hA
  have hmem : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n := fun a ha => mem_Icc.mp (hAsub ha)
  have hprop : ∀ a ∈ A.erase d, 1 ≤ a ∧ a ≤ n ∧ n / d < a ∧ n / a ≤ d - 1 := by
    intro a ha
    obtain ⟨hne, haA⟩ := mem_erase.mp ha
    obtain ⟨ha1, haN⟩ := hmem a haA
    have hlcm : n < Nat.lcm d a := hpair hdA haA (Ne.symm hne)
    have hda : n < d * a := lt_of_lt_of_le hlcm
      (Nat.le_of_dvd (Nat.mul_pos (by omega) ha1) (Nat.lcm_dvd (dvd_mul_right d a) (dvd_mul_left a d)))
    have hq1 : n / d < a := Nat.div_lt_of_lt_mul hda
    have hq2 : n / a ≤ d - 1 := by
      have : n / a < d := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      omega
    exact ⟨ha1, haN, hq1, hq2⟩
  let w : ℕ → ℝ := fun m =>
    if m % 2 = 0 then (ce (n / m) : ℝ) / m else (co (n / m) : ℝ) / m
  have hw_nonneg : ∀ m : ℕ, 0 ≤ w m := fun m => by
    dsimp only [w]
    split_ifs
    · exact div_nonneg (by exact_mod_cast ce_nonneg (n / m)) (Nat.cast_nonneg m)
    · exact div_nonneg (by exact_mod_cast co_nonneg (n / m)) (Nat.cast_nonneg m)
  let M1 (a : ℕ) : Finset ℕ := (Icc 1 (n / a)).image (fun j => j * a)
  let M2 (a : ℕ) : Finset ℕ :=
    if a % 2 = 0 then ((Icc 3 (n / a)).filter (fun r => r % 2 = 1)).image (fun r => r * (a / 2))
    else ∅
  let M (a : ℕ) : Finset ℕ := M1 a ∪ M2 a
  have hM_sub : ∀ a ∈ A.erase d, M a ⊆ (Ioc (n / d) n).filter (fun m => m % d ≠ 0) := by
    intro a ha m hm
    obtain ⟨ha1, haN, hgt, hqle⟩ := hprop a ha
    have haA : a ∈ A := (mem_erase.mp ha).2
    have hlcm : n < Nat.lcm d a := hpair hdA haA (Ne.symm (mem_erase.mp ha).1)
    rw [mem_filter, mem_Ioc]
    rcases mem_union.mp hm with hm1 | hm2
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp hm1
      obtain ⟨hj1, hjq⟩ := mem_Icc.mp hj
      have hjn : j * a ≤ n := le_trans (Nat.mul_le_mul_right a hjq) (Nat.div_mul_le_self n a)
      refine ⟨⟨lt_of_lt_of_le hgt (Nat.le_mul_of_pos_left a hj1), hjn⟩, fun hmod => ?_⟩
      have hdm : d ∣ j * a := Nat.dvd_of_mod_eq_zero hmod
      have hld : Nat.lcm d a ∣ j * a := Nat.lcm_dvd hdm (dvd_mul_left a j)
      have hle := Nat.le_of_dvd (Nat.mul_pos hj1 ha1) hld
      omega
    · dsimp only [M2] at hm2
      split_ifs at hm2 with ha2
      · obtain ⟨r, hr, rfl⟩ := mem_image.mp hm2
        obtain ⟨hr_icc, _⟩ := mem_filter.mp hr
        obtain ⟨hr3, hrq⟩ := mem_Icc.mp hr_icc
        have hrn : r * a ≤ n := le_trans (Nat.mul_le_mul_right a hrq) (Nat.div_mul_le_self n a)
        have h2u : 2 * (a / 2) = a := by omega
        have hge_a : a ≤ r * (a / 2) := by nlinarith
        have hle_n : r * (a / 2) ≤ n := by nlinarith
        refine ⟨⟨lt_of_lt_of_le hgt hge_a, hle_n⟩, fun hmod => ?_⟩
        have hdm : d ∣ r * (a / 2) := Nat.dvd_of_mod_eq_zero hmod
        have hd2 : d ∣ r * a := by
          obtain ⟨q, hq⟩ := hdm
          exact ⟨2 * q, by nlinarith⟩
        have hld : Nat.lcm d a ∣ r * a := Nat.lcm_dvd hd2 (dvd_mul_left a r)
        have hle := Nat.le_of_dvd (Nat.mul_pos (by omega) ha1) hld
        omega
      · exact absurd hm2 (Finset.notMem_empty m)
  have hM_disj : (A.erase d : Set ℕ).PairwiseDisjoint M := by
    intro a ha b hb hab
    change Disjoint (M a) (M b)
    rw [Finset.disjoint_left]
    intro m hma hmb
    have haA : a ∈ A := (mem_erase.mp ha).2
    have hbA : b ∈ A := (mem_erase.mp hb).2
    have ha1 := (hmem a haA).1
    have hb1 := (hmem b hbA).1
    have hlcm : n < Nat.lcm a b := hpair haA hbA hab
    rcases mem_union.mp hma with ha1m | ha2m <;> rcases mem_union.mp hmb with hb1m | hb2m
    · obtain ⟨ja, hja, rfl⟩ := mem_image.mp ha1m
      obtain ⟨jb, hjb, hjm⟩ := mem_image.mp hb1m
      obtain ⟨hja1, hjaq⟩ := mem_Icc.mp hja
      have hjn : ja * a ≤ n := le_trans (Nat.mul_le_mul_right a hjaq) (Nat.div_mul_le_self n a)
      have hdvd : Nat.lcm a b ∣ ja * a :=
        Nat.lcm_dvd (dvd_mul_left a ja) (hjm ▸ dvd_mul_left b jb)
      have hle := Nat.le_of_dvd (Nat.mul_pos hja1 ha1) hdvd
      omega
    · obtain ⟨ja, hja, rfl⟩ := mem_image.mp ha1m
      dsimp only [M2] at hb2m
      split_ifs at hb2m with hb2
      · obtain ⟨rb, hrb, hjm⟩ := mem_image.mp hb2m
        obtain ⟨hrb_icc, _⟩ := mem_filter.mp hrb
        obtain ⟨hrb3, hrbq⟩ := mem_Icc.mp hrb_icc
        have hrbn : rb * b ≤ n := le_trans (Nat.mul_le_mul_right b hrbq) (Nat.div_mul_le_self n b)
        have h2v : 2 * (b / 2) = b := by omega
        have ha_dvd : a ∣ rb * b := ⟨2 * ja, by nlinarith⟩
        have hb_dvd : b ∣ rb * b := dvd_mul_left b rb
        have hle := Nat.le_of_dvd (Nat.mul_pos (by omega) hb1) (Nat.lcm_dvd ha_dvd hb_dvd)
        omega
      · exact absurd hb2m (Finset.notMem_empty _)
    · dsimp only [M2] at ha2m
      split_ifs at ha2m with ha2
      · obtain ⟨ra, hra, rfl⟩ := mem_image.mp ha2m
        obtain ⟨jb, hjb, hjm⟩ := mem_image.mp hb1m
        obtain ⟨hra_icc, _⟩ := mem_filter.mp hra
        obtain ⟨hra3, hraq⟩ := mem_Icc.mp hra_icc
        have hran : ra * a ≤ n := le_trans (Nat.mul_le_mul_right a hraq) (Nat.div_mul_le_self n a)
        have h2u : 2 * (a / 2) = a := by omega
        have hb_dvd : b ∣ ra * a := ⟨2 * jb, by nlinarith⟩
        have ha_dvd : a ∣ ra * a := dvd_mul_left a ra
        have hle := Nat.le_of_dvd (Nat.mul_pos (by omega) ha1) (Nat.lcm_dvd ha_dvd hb_dvd)
        omega
      · exact absurd ha2m (Finset.notMem_empty _)
    · dsimp only [M2] at ha2m hb2m
      split_ifs at ha2m with ha2
      · split_ifs at hb2m with hb2
        · obtain ⟨ra, hra, rfl⟩ := mem_image.mp ha2m
          obtain ⟨rb, hrb, hjm⟩ := mem_image.mp hb2m
          obtain ⟨hra_icc, _⟩ := mem_filter.mp hra
          obtain ⟨hra3, hraq⟩ := mem_Icc.mp hra_icc
          have hran : ra * a ≤ n := le_trans (Nat.mul_le_mul_right a hraq) (Nat.div_mul_le_self n a)
          have h2u : 2 * (a / 2) = a := by omega
          have h2v : 2 * (b / 2) = b := by omega
          have ha_dvd : a ∣ ra * a := dvd_mul_left a ra
          have hb_dvd : b ∣ ra * a := ⟨rb, by nlinarith⟩
          have hle := Nat.le_of_dvd (Nat.mul_pos (by omega) ha1) (Nat.lcm_dvd ha_dvd hb_dvd)
          omega
        · exact absurd hb2m (Finset.notMem_empty _)
      · exact absurd ha2m (Finset.notMem_empty _)
  have hM_cover : ∀ a ∈ A.erase d, (1 : ℝ) / a ≤ ∑ m ∈ M a, w m := by
    intro a ha
    obtain ⟨ha1, haN, _, hqle⟩ := hprop a ha
    let q := n / a
    have hq1 : 1 ≤ q := (Nat.le_div_iff_mul_le ha1).mpr (by omega)
    have hq27 : q ≤ 27 := by omega
    have haR : (0 : ℝ) < a := by exact_mod_cast ha1
    by_cases ha2 : a % 2 = 0
    · -- Even a = 2 * u
      have hdisj12 : Disjoint (M1 a) (M2 a) := by
        rw [Finset.disjoint_left]
        intro m hm1 hm2
        obtain ⟨j, _, rfl⟩ := mem_image.mp hm1
        dsimp only [M2] at hm2; rw [if_pos ha2] at hm2
        obtain ⟨r, hr, hrm⟩ := mem_image.mp hm2
        have hrodd : r % 2 = 1 := (mem_filter.mp hr).2
        have h2u : 2 * (a / 2) = a := by omega
        have hu_pos : 0 < a / 2 := by omega
        have h2jr : 2 * j = r := Nat.eq_of_mul_eq_mul_right hu_pos (by nlinarith)
        omega
      rw [show M a = M1 a ∪ M2 a from rfl, Finset.sum_union hdisj12]
      have hsum1 : (∑ j ∈ Icc 1 q, (ce (q / j) : ℝ) / (j : ℝ)) / (a : ℝ) ≤ ∑ m ∈ M1 a, w m := by
        dsimp only [M1]
        rw [Finset.sum_image (fun j1 _ j2 _ h => Nat.eq_of_mul_eq_mul_right ha1 h), Finset.sum_div]
        apply Finset.sum_le_sum
        intro j hj
        have hdiv : n / (j * a) = q / j := by rw [mul_comm, ← Nat.div_div_eq_div_mul]
        have hev : (j * a) % 2 = 0 := by rw [Nat.mul_mod, ha2]; simp
        dsimp only [w]
        rw [if_pos hev, hdiv]
        push_cast; rw [div_div, mul_comm (j : ℝ) (a : ℝ)]
      have hsum2 : (∑ r ∈ (Icc 3 q).filter (fun r => r % 2 = 1),
            (ce ((2 * q + 1) / r) : ℝ) * (2 / (r : ℝ))) / (a : ℝ) ≤ ∑ m ∈ M2 a, w m := by
        dsimp only [M2]
        rw [if_pos ha2]
        have hu_pos : 0 < a / 2 := by omega
        rw [Finset.sum_image (fun r1 _ r2 _ h => Nat.eq_of_mul_eq_mul_right hu_pos h), Finset.sum_div]
        apply Finset.sum_le_sum
        intro r hr
        obtain ⟨hr_icc, _⟩ := mem_filter.mp hr
        obtain ⟨hr3, hrq⟩ := mem_Icc.mp hr_icc
        have h2u : 2 * (a / 2) = a := by omega
        have hr_le : r * (a / 2) ≤ n := by
          have : r * a ≤ n := le_trans (Nat.mul_le_mul_right a hrq) (Nat.div_mul_le_self n a)
          nlinarith
        have hk_ge1 : 1 ≤ n / (r * (a / 2)) :=
          (Nat.le_div_iff_mul_le (Nat.mul_pos (by omega) hu_pos)).mpr (by simpa using hr_le)
        have hk_le : n / (r * (a / 2)) ≤ (2 * q + 1) / r := by
          have hn_lt : n < (q + 1) * a := by rw [mul_comm]; exact Nat.lt_mul_div_succ n ha1
          have hmul_lt : 2 * n < (2 * q + 2) * a := by
            have : (2 * q + 2) * a = 2 * ((q + 1) * a) := by ring
            omega
          have hdiv_le : n / (r * (a / 2)) * r * (a / 2) ≤ n := by
            have := Nat.div_mul_le_self n (r * (a / 2)); nlinarith
          have h1 : n / (r * (a / 2)) * r < 2 * q + 2 := by nlinarith
          exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        have hce_le : ce ((2 * q + 1) / r) ≤ ce (n / (r * (a / 2))) :=
          ce_antitone_pos hk_ge1 hk_le
        have hce_le_R : (ce ((2 * q + 1) / r) : ℝ) ≤ (ce (n / (r * (a / 2))) : ℝ) := by exact_mod_cast hce_le
        have hco_le_R : (ce ((2 * q + 1) / r) : ℝ) ≤ (co (n / (r * (a / 2))) : ℝ) := by
          exact_mod_cast le_trans hce_le (ce_le_co _)
        have hdenom : ((r * (a / 2) : ℕ) : ℝ) = (r : ℝ) * (a : ℝ) / 2 := by
          have h2uR : (2 : ℝ) * ((a / 2 : ℕ) : ℝ) = (a : ℝ) := by exact_mod_cast h2u
          push_cast; rw [← h2uR]; ring
        have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
        have hlhs_eq : (ce ((2 * q + 1) / r) : ℝ) * (2 / (r : ℝ)) / (a : ℝ) =
            (ce ((2 * q + 1) / r) : ℝ) / ((r * (a / 2) : ℕ) : ℝ) := by
          rw [hdenom]; field_simp
        rw [hlhs_eq]
        dsimp only [w]
        split_ifs
        · exact div_le_div_of_nonneg_right hce_le_R (by positivity)
        · exact div_le_div_of_nonneg_right hco_le_R (by positivity)
      have hcov : (1 : ℝ) ≤ (evenCov q : ℝ) := by
        exact_mod_cast evenCov_ge_one q (mem_Icc.mpr ⟨hq1, hq27⟩)
      have hev_cast : (evenCov q : ℝ) =
          (∑ j ∈ Icc 1 q, (ce (q / j) : ℝ) / (j : ℝ)) +
          ∑ r ∈ (Icc 3 q).filter (fun r => r % 2 = 1), (ce ((2 * q + 1) / r) : ℝ) * (2 / (r : ℝ)) := by
        dsimp only [evenCov]
        push_cast; rfl
      rw [hev_cast] at hcov
      have hdiv_cov : (1 : ℝ) / a ≤
          ((∑ j ∈ Icc 1 q, (ce (q / j) : ℝ) / (j : ℝ)) +
           ∑ r ∈ (Icc 3 q).filter (fun r => r % 2 = 1), (ce ((2 * q + 1) / r) : ℝ) * (2 / (r : ℝ))) / a :=
        div_le_div_of_nonneg_right hcov haR.le
      rw [add_div] at hdiv_cov
      linarith
    · -- Odd a
      have hM2_empty : M2 a = ∅ := if_neg ha2
      rw [show M a = M1 a ∪ M2 a from rfl, hM2_empty, Finset.union_empty]
      dsimp only [M1]
      rw [Finset.sum_image (fun j1 _ j2 _ h => Nat.eq_of_mul_eq_mul_right ha1 h)]
      have hcov : (1 : ℝ) ≤ (oddCov q : ℝ) := by
        exact_mod_cast oddCov_ge_one q (mem_Icc.mpr ⟨hq1, hq27⟩)
      have hodd_cast : (oddCov q : ℝ) =
          ∑ j ∈ Icc 1 q, (if j % 2 = 1 then (co (q / j) : ℝ) else (ce (q / j) : ℝ)) / (j : ℝ) := by
        dsimp only [oddCov]
        rw [Rat.cast_sum]
        apply Finset.sum_congr rfl
        intro j _
        split_ifs <;> push_cast <;> rfl
      rw [hodd_cast] at hcov
      have hdiv_cov : (1 : ℝ) / a ≤
          (∑ j ∈ Icc 1 q, (if j % 2 = 1 then (co (q / j) : ℝ) else (ce (q / j) : ℝ)) / (j : ℝ)) / a :=
        div_le_div_of_nonneg_right hcov haR.le
      rw [Finset.sum_div] at hdiv_cov
      have hterm : ∀ j ∈ Icc 1 q,
          (if j % 2 = 1 then (co (q / j) : ℝ) else (ce (q / j) : ℝ)) / (j : ℝ) / (a : ℝ) = w (j * a) := by
        intro j _
        have hdiv : n / (j * a) = q / j := by rw [mul_comm, ← Nat.div_div_eq_div_mul]
        dsimp only [w]
        rw [hdiv]
        by_cases hj : j % 2 = 1
        · have ha_odd : a % 2 = 1 := by omega
          have hja_odd : ¬ (j * a) % 2 = 0 := by rw [Nat.mul_mod, hj, ha_odd]; decide
          rw [if_pos hj, if_neg hja_odd]; push_cast; rw [div_div, mul_comm (j : ℝ) (a : ℝ)]
        · have hj_ev : j % 2 = 0 := by omega
          have hja_ev : (j * a) % 2 = 0 := by rw [Nat.mul_mod, hj_ev]; simp
          rw [if_neg hj, if_pos hja_ev]; push_cast; rw [div_div, mul_comm (j : ℝ) (a : ℝ)]
      rw [Finset.sum_congr rfl hterm] at hdiv_cov
      exact hdiv_cov
  -- Sum over A.erase d <= sum over (Ioc (n / d) n).filter (m % d ≠ 0)
  have hsum_erase : ∑ a ∈ A.erase d, (1 : ℝ) / a ≤
      ∑ m ∈ (Ioc (n / d) n).filter (fun m => m % d ≠ 0), w m := by
    calc ∑ a ∈ A.erase d, (1 : ℝ) / a
        ≤ ∑ a ∈ A.erase d, ∑ m ∈ M a, w m := Finset.sum_le_sum hM_cover
      _ = ∑ m ∈ (A.erase d).biUnion M, w m := (Finset.sum_biUnion hM_disj).symm
      _ ≤ ∑ m ∈ (Ioc (n / d) n).filter (fun m => m % d ≠ 0), w m :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.mpr hM_sub)
            (fun m _ _ => hw_nonneg m)
  -- Partition (Ioc (n / d) n).filter (m % d ≠ 0) by k = n / m ∈ Icc 1 (d - 1)
  let Sk (k : ℕ) : Finset ℕ := (Ioc (n / (k + 1)) (n / k)).filter (fun m => m % d ≠ 0)
  have hpart : (Ioc (n / d) n).filter (fun m => m % d ≠ 0) = (Icc 1 (d - 1)).biUnion Sk := by
    ext m
    simp only [Sk, mem_filter, mem_Ioc, mem_biUnion, mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hmd⟩
      have hmpos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) h1
      have hnm1 : 1 ≤ n / m := (Nat.le_div_iff_mul_le hmpos).mpr (by omega)
      refine ⟨n / m, ⟨hnm1, ?_⟩, ⟨?_, ?_⟩, hmd⟩
      · have hlt : n / m < d := Nat.div_lt_of_lt_mul (by
          calc n < d * (n / d + 1) := Nat.lt_mul_div_succ n (by omega)
            _ ≤ d * m := Nat.mul_le_mul_left d h1
            _ = m * d := mul_comm _ _)
        omega
      · exact Nat.div_lt_of_lt_mul (by
          calc n < m * (n / m + 1) := Nat.lt_mul_div_succ n hmpos
            _ = (n / m + 1) * m := mul_comm _ _)
      · exact (Nat.le_div_iff_mul_le (by omega)).mpr
          (by rw [mul_comm]; exact Nat.div_mul_le_self n m)
    · rintro ⟨k, ⟨hk1, hkd⟩, ⟨h1, h2⟩, hmd⟩
      have hle_nd : n / d ≤ n / (k + 1) := Nat.div_le_div_left (by omega) (by omega)
      have hle_n : n / k ≤ n := Nat.div_le_self n k
      exact ⟨⟨lt_of_le_of_lt hle_nd h1, le_trans h2 hle_n⟩, hmd⟩
  have hdisj_Sk : (Icc 1 (d - 1) : Set ℕ).PairwiseDisjoint Sk := by
    intro k1 hk1 k2 hk2 hne
    refine Finset.disjoint_left.mpr fun m hm1 hm2 => hne ?_
    obtain ⟨h1l', h1u'⟩ := mem_Ioc.mp (mem_filter.mp hm1).1
    obtain ⟨h2l', h2u'⟩ := mem_Ioc.mp (mem_filter.mp hm2).1
    obtain ⟨hk1a, hk1b⟩ := mem_Icc.mp hk1
    obtain ⟨hk2a, hk2b⟩ := mem_Icc.mp hk2
    have hq_eq : ∀ k : ℕ, 1 ≤ k → n / (k + 1) < m → m ≤ n / k → n / m = k := fun k hk hlo hhi => by
      have hmpos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) hlo
      have h1 : k * m ≤ n := le_trans (Nat.mul_le_mul_left k hhi) (Nat.mul_div_le n k)
      have h2 : n < (k + 1) * m := lt_of_lt_of_le (Nat.lt_mul_div_succ n (by omega))
        (Nat.mul_le_mul_left (k + 1) hlo)
      have := (Nat.le_div_iff_mul_le hmpos).mpr h1
      have := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      omega
    exact (hq_eq k1 hk1a h1l' h1u').symm.trans (hq_eq k2 hk2a h2l' h2u')
  rw [hpart, Finset.sum_biUnion hdisj_Sk] at hsum_erase
  -- Bound each k-block by the exact rational term in totalBound d
  have hk_bound : ∀ k ∈ Icc 1 (d - 1),
      ∑ m ∈ Sk k, w m ≤
        ((let a_min : ℕ := 250000 / (k + 1)
          let ah_min : ℕ := a_min / 2
          if d % 2 = 1 then
            ce k * (((d - 1 : ℚ) / (2 * d)) * (logUb k + 1 / (ah_min : ℚ)) + 1 / (2 * (ah_min : ℚ))) +
            co k * (((d - 1 : ℚ) / (2 * d)) * (logUb k + 1 / (a_min : ℚ)) + 4 / (a_min : ℚ))
          else
            ce k * (((d - 2 : ℚ) / (2 * d)) * (logUb k + 1 / (ah_min : ℚ)) + 1 / (2 * (ah_min : ℚ))) +
            co k * ((1 / 2 : ℚ) * (logUb k + 1 / (a_min : ℚ)) + 1 / (a_min : ℚ))) : ℝ) := by
    intro k hk
    obtain ⟨hk1, hkd⟩ := mem_Icc.mp hk
    let a := n / (k + 1)
    let b := n / k
    have hab : a ≤ b := Nat.div_le_div_left (by omega) (by omega)
    have ha_min : 250000 / (k + 1) ≤ a := Nat.div_le_div_right (by omega)
    have ha_ge : 8928 ≤ a := by
      have : 250000 / 28 ≤ 250000 / (k + 1) := Nat.div_le_div_left (by omega) (by omega)
      omega
    have hah_min : (250000 / (k + 1)) / 2 ≤ a / 2 := Nat.div_le_div_right ha_min
    have hah_pos : 1 ≤ (250000 / (k + 1)) / 2 := by
      have : 250000 / 28 ≤ 250000 / (k + 1) := Nat.div_le_div_left (by omega) (by omega)
      omega
    have hsplit_par : ∑ m ∈ Sk k, w m =
        (ce k : ℝ) * ∑ m ∈ (Ioc a b).filter (fun m => m % 2 = 0 ∧ m % d ≠ 0), (1 : ℝ) / m +
        (co k : ℝ) * ∑ m ∈ (Ioc a b).filter (fun m => m % 2 = 1 ∧ m % d ≠ 0), (1 : ℝ) / m := by
      have hu : Sk k =
          (Ioc a b).filter (fun m => m % 2 = 0 ∧ m % d ≠ 0) ∪
          (Ioc a b).filter (fun m => m % 2 = 1 ∧ m % d ≠ 0) := by
        ext m; simp only [Sk, a, b, mem_filter, mem_union, mem_Ioc]; omega
      have hdisj : Disjoint ((Ioc a b).filter (fun m => m % 2 = 0 ∧ m % d ≠ 0))
          ((Ioc a b).filter (fun m => m % 2 = 1 ∧ m % d ≠ 0)) := by
        refine Finset.disjoint_left.mpr fun m h1 h2 => ?_
        have := (mem_filter.mp h1).2.1; have := (mem_filter.mp h2).2.1; omega
      rw [hu, Finset.sum_union hdisj, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro m hm
        obtain ⟨hm_ioc, hm2, _⟩ := mem_filter.mp hm
        obtain ⟨h1, h2⟩ := mem_Ioc.mp hm_ioc
        have hnm : n / m = k := by
          have hmpos : 0 < m := by omega
          have hlo : k * m ≤ n := le_trans (Nat.mul_le_mul_left k h2) (Nat.mul_div_le n k)
          have hhi : n < (k + 1) * m := lt_of_lt_of_le (Nat.lt_mul_div_succ n (by omega))
            (Nat.mul_le_mul_left (k + 1) (by omega : a + 1 ≤ m))
          have := (Nat.le_div_iff_mul_le hmpos).mpr hlo
          have := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
          omega
        dsimp only [w]; rw [if_pos hm2, hnm]; ring
      · apply Finset.sum_congr rfl
        intro m hm
        obtain ⟨hm_ioc, hm2, _⟩ := mem_filter.mp hm
        obtain ⟨h1, h2⟩ := mem_Ioc.mp hm_ioc
        have hnm : n / m = k := by
          have hmpos : 0 < m := by omega
          have hlo : k * m ≤ n := le_trans (Nat.mul_le_mul_left k h2) (Nat.mul_div_le n k)
          have hhi : n < (k + 1) * m := lt_of_lt_of_le (Nat.lt_mul_div_succ n (by omega))
            (Nat.mul_le_mul_left (k + 1) (by omega : a + 1 ≤ m))
          have := (Nat.le_div_iff_mul_le hmpos).mpr hlo
          have := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
          omega
        dsimp only [w]; rw [if_neg (by omega), hnm]; ring
    rw [hsplit_par]
    -- Log bounds for (b, a) and (b/2, a/2)
    have hlog_ba : Real.log b - Real.log a ≤ (logUb k : ℝ) + 1 / (a : ℝ) := by
      have hdiv := log_div_bound b a (((k : ℝ) + 1) / k) (by omega) (by omega) (by positivity) (by
        have h1 : k * b ≤ n := Nat.mul_div_le n k
        have h2 : n < (k + 1) * (a + 1) := Nat.lt_mul_div_succ n (by omega)
        have h12 : (k : ℝ) * (b : ℝ) ≤ ((k : ℝ) + 1) * ((a : ℝ) + 1) := by
          exact_mod_cast (by omega : k * b ≤ (k + 1) * (a + 1))
        have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
        rw [div_mul_eq_mul_div, le_div_iff₀ hkpos]; linarith)
      linarith [log_ratio_le_ub k hk1]
    have hlog_bhah : Real.log (b / 2 : ℕ) - Real.log (a / 2 : ℕ) ≤
        (logUb k : ℝ) + 1 / ((a / 2 : ℕ) : ℝ) := by
      have hdiv := log_div_bound (b / 2) (a / 2) (((k : ℝ) + 1) / k) (by omega) (by omega) (by positivity) (by
        have h1 : k * (2 * (b / 2)) ≤ n := le_trans (Nat.mul_le_mul_left k (Nat.mul_div_le b 2)) (Nat.mul_div_le n k)
        have h2 : n < (k + 1) * (a + 1) := Nat.lt_mul_div_succ n (by omega)
        have h3 : a + 1 ≤ 2 * (a / 2 + 1) := by omega
        have h12_nat : k * (b / 2) ≤ (k + 1) * (a / 2 + 1) := by
          have h4 : 2 * (k * (b / 2)) ≤ 2 * ((k + 1) * (a / 2 + 1)) := by
            have h3' : (k + 1) * (a + 1) ≤ (k + 1) * (2 * (a / 2 + 1)) :=
              Nat.mul_le_mul_left (k + 1) h3
            have h1' : 2 * (k * (b / 2)) = k * (2 * (b / 2)) := by ring
            have h3'' : (k + 1) * (2 * (a / 2 + 1)) = 2 * ((k + 1) * (a / 2 + 1)) := by ring
            omega
          omega
        have h12 : (k : ℝ) * ((b / 2 : ℕ) : ℝ) ≤ ((k : ℝ) + 1) * (((a / 2 : ℕ) : ℝ) + 1) := by
          exact_mod_cast h12_nat
        have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
        rw [div_mul_eq_mul_div, le_div_iff₀ hkpos]; linarith)
      linarith [log_ratio_le_ub k hk1]
    have hinv_a : (1 : ℝ) / (a : ℝ) ≤ 1 / ((250000 / (k + 1) : ℕ) : ℝ) :=
      one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < 250000 / (k + 1))) (by exact_mod_cast ha_min)
    have hinv_ah : (1 : ℝ) / ((a / 2 : ℕ) : ℝ) ≤ 1 / (((250000 / (k + 1)) / 2 : ℕ) : ℝ) :=
      one_div_le_one_div_of_le (by exact_mod_cast hah_pos) (by exact_mod_cast hah_min)
    have hinv_2ah : (1 : ℝ) / (2 * ((a / 2 : ℕ) : ℝ)) ≤ 1 / (2 * (((250000 / (k + 1)) / 2 : ℕ) : ℝ)) := by
      linarith [show (1 : ℝ) / (2 * ((a / 2 : ℕ) : ℝ)) = (1 / 2) * (1 / ((a / 2 : ℕ) : ℝ)) by ring,
                show (1 : ℝ) / (2 * (((250000 / (k + 1)) / 2 : ℕ) : ℝ)) =
                  (1 / 2) * (1 / (((250000 / (k + 1)) / 2 : ℕ) : ℝ)) by ring]
    have hce_nn : (0 : ℝ) ≤ (ce k : ℝ) := by exact_mod_cast ce_nonneg k
    have hco_nn : (0 : ℝ) ≤ (co k : ℝ) := by exact_mod_cast co_nonneg k
    have hev_t := even_not_dvd_tail d hd8 a b (by omega) hab
    by_cases hdodd : d % 2 = 1
    · have hodd_t := odd_not_dvd_tail_odd_d d hd8 hdodd a b (by omega) hab
      rw [if_neg (by omega)] at hev_t
      have hd_dens_nn : (0 : ℝ) ≤ ((d : ℝ) - 1) / (2 * d) := by
        have : (8 : ℝ) ≤ d := by exact_mod_cast hd8
        exact div_nonneg (by linarith) (by linarith)
      have hev_b : ∑ m ∈ (Ioc a b).filter (fun m => m % 2 = 0 ∧ m % d ≠ 0), (1 : ℝ) / m ≤
          (((d : ℝ) - 1) / (2 * d)) * ((logUb k : ℝ) + 1 / (((250000 / (k + 1)) / 2 : ℕ) : ℝ)) +
          1 / (2 * (((250000 / (k + 1)) / 2 : ℕ) : ℝ)) := by
        nlinarith [hev_t, hlog_bhah, hinv_ah, hinv_2ah, hd_dens_nn]
      have hodd_b : ∑ m ∈ (Ioc a b).filter (fun m => m % 2 = 1 ∧ m % d ≠ 0), (1 : ℝ) / m ≤
          (((d : ℝ) - 1) / (2 * d)) * ((logUb k : ℝ) + 1 / ((250000 / (k + 1) : ℕ) : ℝ)) +
          4 / ((250000 / (k + 1) : ℕ) : ℝ) := by
        have h4 : (4 : ℝ) / (a : ℝ) ≤ 4 / ((250000 / (k + 1) : ℕ) : ℝ) := by
          linarith [show (4 : ℝ) / (a : ℝ) = 4 * (1 / (a : ℝ)) by ring,
                    show (4 : ℝ) / ((250000 / (k + 1) : ℕ) : ℝ) = 4 * (1 / ((250000 / (k + 1) : ℕ) : ℝ)) by ring]
        nlinarith [hodd_t, hlog_ba, hinv_a, h4, hd_dens_nn]
      simp only [if_pos hdodd]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hev_b hce_nn, mul_le_mul_of_nonneg_left hodd_b hco_nn]
    · have hdeven : d % 2 = 0 := by omega
      have hodd_t := odd_not_dvd_tail_even_d d hdeven a b (by omega) hab
      rw [if_pos hdeven] at hev_t
      have hd_dens_nn : (0 : ℝ) ≤ ((d : ℝ) - 2) / (2 * d) := by
        have : (8 : ℝ) ≤ d := by exact_mod_cast hd8
        exact div_nonneg (by linarith) (by linarith)
      have hev_b : ∑ m ∈ (Ioc a b).filter (fun m => m % 2 = 0 ∧ m % d ≠ 0), (1 : ℝ) / m ≤
          (((d : ℝ) - 2) / (2 * d)) * ((logUb k : ℝ) + 1 / (((250000 / (k + 1)) / 2 : ℕ) : ℝ)) +
          1 / (2 * (((250000 / (k + 1)) / 2 : ℕ) : ℝ)) := by
        nlinarith [hev_t, hlog_bhah, hinv_ah, hinv_2ah, hd_dens_nn]
      have hodd_b : ∑ m ∈ (Ioc a b).filter (fun m => m % 2 = 1 ∧ m % d ≠ 0), (1 : ℝ) / m ≤
          (1 / 2 : ℝ) * ((logUb k : ℝ) + 1 / ((250000 / (k + 1) : ℕ) : ℝ)) +
          1 / ((250000 / (k + 1) : ℕ) : ℝ) := by
        nlinarith [hodd_t, hlog_ba, hinv_a]
      simp only [if_neg hdodd]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hev_b hce_nn, mul_le_mul_of_nonneg_left hodd_b hco_nn]
  have hsum_tot : ∑ a ∈ A, (1 : ℝ) / a ≤ (totalBound d : ℝ) := by
    have hsplitA : ∑ a ∈ A, (1 : ℝ) / a = 1 / (d : ℝ) + ∑ a ∈ A.erase d, (1 : ℝ) / a := by
      rw [← Finset.add_sum_erase A _ hdA]
    have htot_cast : (totalBound d : ℝ) = (1 : ℝ) / d + ∑ k ∈ Icc 1 (d - 1),
        ((let a_min : ℕ := 250000 / (k + 1)
          let ah_min : ℕ := a_min / 2
          if d % 2 = 1 then
            ce k * (((d - 1 : ℚ) / (2 * d)) * (logUb k + 1 / (ah_min : ℚ)) + 1 / (2 * (ah_min : ℚ))) +
            co k * (((d - 1 : ℚ) / (2 * d)) * (logUb k + 1 / (a_min : ℚ)) + 4 / (a_min : ℚ))
          else
            ce k * (((d - 2 : ℚ) / (2 * d)) * (logUb k + 1 / (ah_min : ℚ)) + 1 / (2 * (ah_min : ℚ))) +
            co k * ((1 / 2 : ℚ) * (logUb k + 1 / (a_min : ℚ)) + 1 / (a_min : ℚ))) : ℝ) := by
      dsimp only [totalBound]
      by_cases hpar : d % 2 = 1
      · simp only [if_pos hpar]; push_cast; rfl
      · simp only [if_neg hpar]; push_cast; rfl
    rw [hsplitA, htot_cast]
    linarith [hsum_erase, Finset.sum_le_sum hk_bound]
  have hle1 : (totalBound d : ℝ) ≤ 1 := by
    exact_mod_cast totalBound_le_one d (mem_Icc.mpr ⟨hd8, hd28⟩)
  linarith

theorem h2_proof : OMA.R_Erdos542_erdos_542_variants_only_two_R3_H2_R1.H2 := by
  intro n A hn hA ⟨d, hdA, hd8, hd28⟩
  exact medium_mem_le_one d hd8 hd28 n hn A hA hdA

end Erdos542R3H2R1H2Proof

theorem OMA.solution : OMA.R_Erdos542_erdos_542_variants_only_two_R3_H2_R1.H2 :=
  Erdos542R3H2R1H2Proof.h2_proof
