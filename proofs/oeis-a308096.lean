import OMAStatements.S_oeis_a308096

/-!
# A308096: Sum of middle sides of integer-sided triangles with perimeter n

We prove Colin Barker's generating function and linear recurrence for OEIS A308096:
1. A bijection between integer triangles `k <= i <= c` with `k + i > c` and `k + i + c = n`,
   and triples `(u, v, w) : ℕ × ℕ × ℕ` satisfying `2 * u + 4 * v + 3 * w + 3 = n` via
   `u = i - k`, `v = c - i`, `w = k + i - c - 1`, under which `i = u + v + w + 1`.
2. Expressing the ordinary generating function in terms of `G d = ∑ m, X ^ (d * m)` and
   `H d = ∑ m, m * X ^ (d * m)` for `d ∈ {2, 3, 4}`, clearing the denominator
   `D = (1 - X)^4 * (1 + X)^3 * (1 + X^2)^2 * (1 + X + X^2)^2` by exact polynomial algebra.
3. Extracting the `n`-th coefficient for `n > 15` to obtain the linear recurrence in `ℤ`.
-/

namespace OMA.S_oeis_a308096.Proof

open PowerSeries OMA.S_oeis_a308096

private lemma a_eq_triple_sum (n : ℕ) :
    a n =
      ∑ u ∈ Finset.range (n + 1),
        ∑ v ∈ Finset.range (n + 1),
          ∑ w ∈ Finset.range (n + 1),
            if 2 * u + 4 * v + 3 * w + 3 = n then u + v + w + 1 else 0 := by
  have hlhs :
      a n =
        ∑ p ∈ (Finset.Icc 1 (n / 3)).sigma
          (fun k => (Finset.Icc k ((n - k) / 2)).filter (fun i => n - i - k < i + k)), p.2 := by
    unfold a
    rw [Finset.sum_sigma]
  have hrhs :
      (∑ u ∈ Finset.range (n + 1),
        ∑ v ∈ Finset.range (n + 1),
          ∑ w ∈ Finset.range (n + 1),
            if 2 * u + 4 * v + 3 * w + 3 = n then u + v + w + 1 else 0) =
      ∑ t ∈ (((Finset.range (n + 1) ×ˢ Finset.range (n + 1)) ×ˢ Finset.range (n + 1)).filter
        (fun t => 2 * t.1.1 + 4 * t.1.2 + 3 * t.2 + 3 = n)),
        (t.1.1 + t.1.2 + t.2 + 1) := by
    rw [Finset.sum_filter, Finset.sum_product, Finset.sum_product]
  rw [hlhs, hrhs]
  refine Finset.sum_nbij'
    (fun p => ((p.2 - p.1, n - 2 * p.2 - p.1), 2 * p.2 + 2 * p.1 - n - 1))
    (fun t => ⟨t.1.2 + t.2 + 1, t.1.1 + t.1.2 + t.2 + 1⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro ⟨k, i⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range] at hp ⊢
    rcases hp with ⟨⟨hk1, hk2⟩, ⟨hki, hi2⟩, htri⟩
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> omega
  · intro ⟨⟨u, v⟩, w⟩ ht
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range] at ht ⊢
    rcases ht with ⟨⟨⟨_, _⟩, _⟩, heq⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> omega
  · intro ⟨k, i⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter] at hp
    rcases hp with ⟨⟨hk1, hk2⟩, ⟨hki, hi2⟩, htri⟩
    simp only [Sigma.mk.inj_iff, heq_eq_eq]
    exact ⟨by omega, by omega⟩
  · intro ⟨⟨u, v⟩, w⟩ ht
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
    rcases ht with ⟨⟨⟨_, _⟩, _⟩, heq⟩
    ext <;> dsimp <;> omega
  · intro ⟨k, i⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter] at hp
    rcases hp with ⟨⟨hk1, hk2⟩, ⟨hki, hi2⟩, htri⟩
    dsimp
    omega

private noncomputable def mkStep (d : ℕ) (f : ℕ → ℚ) : PowerSeries ℚ :=
  PowerSeries.mk (fun n => if d ∣ n then f (n / d) else 0)

private noncomputable def G (d : ℕ) : PowerSeries ℚ :=
  mkStep d (fun _ => 1)

private noncomputable def H (d : ℕ) : PowerSeries ℚ :=
  mkStep d (fun m => (m : ℚ))

private lemma coeff_mkStep (d : ℕ) (f : ℕ → ℚ) (n : ℕ) :
    PowerSeries.coeff n (mkStep d f) = if d ∣ n then f (n / d) else 0 := by
  simp [mkStep]

private lemma coeff_mul_X_pow_eq (F : PowerSeries ℚ) (k n : ℕ) :
    PowerSeries.coeff n (F * X ^ k) = if k ≤ n then PowerSeries.coeff (n - k) F else 0 := by
  rw [PowerSeries.coeff_mul]
  by_cases hkn : k ≤ n
  · rw [if_pos hkn]
    rw [Finset.sum_eq_single (n - k, k)]
    · rw [PowerSeries.coeff_X_pow]
      simp
    · intro p hp hne
      simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have hp2 : p.2 ≠ k := by
        intro h
        apply hne
        ext
        · omega
        · exact h
      rw [PowerSeries.coeff_X_pow, if_neg hp2, mul_zero]
    · intro hmem
      simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hmem
      omega
  · rw [if_neg hkn]
    refine Finset.sum_eq_zero (fun p hp => ?_)
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have hp2 : p.2 ≠ k := by omega
    rw [PowerSeries.coeff_X_pow, if_neg hp2, mul_zero]

private lemma dvd_iff_dvd_sub {d n : ℕ} (hdn : d ≤ n) : d ∣ n ↔ d ∣ n - d := by
  have h := Nat.dvd_sub_iff_left hdn (dvd_refl d)
  exact h.symm

private lemma one_sub_X_pow_mul_G {d : ℕ} (hd : 0 < d) :
    (1 - X ^ d : PowerSeries ℚ) * G d = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, mul_comm (X ^ d), coeff_mul_X_pow_eq, G, coeff_mkStep,
    coeff_mkStep, PowerSeries.coeff_one]
  by_cases h0 : n = 0
  · subst h0
    have hnd : ¬ d ≤ 0 := by omega
    simp [hnd]
  · rw [if_neg h0]
    by_cases hdn : d ≤ n
    · rw [if_pos hdn]
      have hiff := dvd_iff_dvd_sub hdn
      by_cases hdiv : d ∣ n
      · rw [if_pos hdiv, if_pos (hiff.mp hdiv), sub_self]
      · rw [if_neg hdiv, if_neg (fun h => hdiv (hiff.mpr h)), sub_self]
    · rw [if_neg hdn]
      have hndiv : ¬ d ∣ n := by
        intro ⟨m, hm⟩
        rcases m with _ | m
        · omega
        · nlinarith
      simp [hndiv]

private lemma one_sub_X_pow_mul_H {d : ℕ} (hd : 0 < d) :
    (1 - X ^ d : PowerSeries ℚ) * H d = X ^ d * G d := by
  ext n
  rw [sub_mul, one_mul, map_sub, mul_comm (X ^ d), coeff_mul_X_pow_eq,
    mul_comm (X ^ d), coeff_mul_X_pow_eq, H, G, coeff_mkStep, coeff_mkStep, coeff_mkStep]
  by_cases hdn : d ≤ n
  · rw [if_pos hdn, if_pos hdn]
    have hiff := dvd_iff_dvd_sub hdn
    by_cases hdiv : d ∣ n
    · rw [if_pos hdiv, if_pos (hiff.mp hdiv), if_pos (hiff.mp hdiv)]
      have hdiv_eq : (n - d) / d + 1 = n / d := by
        rcases hdiv with ⟨m, rfl⟩
        have hm : 1 ≤ m := by nlinarith
        have hsub : d * m - d = d * (m - 1) := by
          rw [Nat.mul_sub_left_distrib, mul_one]
        rw [hsub, Nat.mul_div_right _ hd, Nat.mul_div_right _ hd]
        omega
      have : ((n / d : ℕ) : ℚ) = (((n - d) / d : ℕ) : ℚ) + 1 := by
        exact_mod_cast hdiv_eq.symm
      linarith
    · rw [if_neg hdiv, if_neg (fun h => hdiv (hiff.mpr h)), if_neg (fun h => hdiv (hiff.mpr h)),
        sub_self]
  · rw [if_neg hdn, if_neg hdn, sub_zero]
    by_cases h0 : n = 0
    · subst h0
      simp
    · have hndiv : ¬ d ∣ n := by
        intro ⟨m, hm⟩
        rcases m with _ | m
        · omega
        · nlinarith
      simp [hndiv]

private lemma one_sub_X_pow_sq_mul_H {d : ℕ} (hd : 0 < d) :
    (1 - X ^ d : PowerSeries ℚ) ^ 2 * H d = X ^ d := by
  calc
    (1 - X ^ d : PowerSeries ℚ) ^ 2 * H d
        = (1 - X ^ d) * ((1 - X ^ d) * H d) := by ring
    _ = (1 - X ^ d) * (X ^ d * G d) := by rw [one_sub_X_pow_mul_H hd]
    _ = X ^ d * ((1 - X ^ d) * G d) := by ring
    _ = X ^ d * 1 := by rw [one_sub_X_pow_mul_G hd]
    _ = X ^ d := mul_one _

private lemma coeff_mul_mkStep (P : PowerSeries ℚ) {d : ℕ} (hd : 0 < d) (f : ℕ → ℚ) (n : ℕ) :
    PowerSeries.coeff n (P * mkStep d f) =
      ∑ k ∈ Finset.range (n + 1),
        if d * k ≤ n then PowerSeries.coeff (n - d * k) P * f k else 0 := by
  rw [PowerSeries.coeff_mul]
  have h1 :
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        PowerSeries.coeff p.1 P * PowerSeries.coeff p.2 (mkStep d f)) =
      ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal n).filter (fun p => d ∣ p.2),
        PowerSeries.coeff p.1 P * f (p.2 / d) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [coeff_mkStep]
    split_ifs <;> simp
  have h2 :
      (∑ k ∈ Finset.range (n + 1),
        if d * k ≤ n then PowerSeries.coeff (n - d * k) P * f k else 0) =
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k => d * k ≤ n),
        PowerSeries.coeff (n - d * k) P * f k := by
    rw [Finset.sum_filter]
  rw [h1, h2]
  refine Finset.sum_nbij' (fun p => p.2 / d) (fun k => (n - d * k, d * k)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_range] at hp ⊢
    rcases hp with ⟨hsum, hdiv⟩
    have hmul : d * (p.2 / d) = p.2 := Nat.mul_div_cancel' hdiv
    refine ⟨?_, ?_⟩
    · have : p.2 / d ≤ p.2 := Nat.div_le_self p.2 d
      omega
    · omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_range] at hk ⊢
    rcases hk with ⟨_, hle⟩
    exact ⟨by omega, dvd_mul_right d k⟩
  · intro p hp
    simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rcases hp with ⟨hsum, hdiv⟩
    have hmul : d * (p.2 / d) = p.2 := Nat.mul_div_cancel' hdiv
    ext <;> dsimp <;> omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    exact Nat.mul_div_right k hd
  · intro p hp
    simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rcases hp with ⟨hsum, hdiv⟩
    have hmul : d * (p.2 / d) = p.2 := Nat.mul_div_cancel' hdiv
    have hp1 : n - d * (p.2 / d) = p.1 := by omega
    rw [hp1]

private lemma coeff_X3_mul_three (f g h : ℕ → ℚ) (n : ℕ) :
    PowerSeries.coeff n ((X ^ 3 : PowerSeries ℚ) * mkStep 2 f * mkStep 4 g * mkStep 3 h) =
      ∑ u ∈ Finset.range (n + 1),
        ∑ v ∈ Finset.range (n + 1),
          ∑ w ∈ Finset.range (n + 1),
            if 2 * u + 4 * v + 3 * w + 3 = n then f u * g v * h w else 0 := by
  rw [coeff_mul_mkStep _ (by omega)]
  have hstep1 :
      (∑ w ∈ Finset.range (n + 1),
        if 3 * w ≤ n then
          PowerSeries.coeff (n - 3 * w) ((X ^ 3 : PowerSeries ℚ) * mkStep 2 f * mkStep 4 g) * h w
        else 0) =
      ∑ w ∈ Finset.range (n + 1),
        ∑ v ∈ Finset.range (n + 1),
          ∑ u ∈ Finset.range (n + 1),
            if 2 * u + 4 * v + 3 * w + 3 = n then f u * g v * h w else 0 := by
    refine Finset.sum_congr rfl (fun w _ => ?_)
    by_cases hw : 3 * w ≤ n
    · rw [if_pos hw, coeff_mul_mkStep _ (by omega), Finset.sum_mul]
      have hsub1 :
          (∑ v ∈ Finset.range (n - 3 * w + 1),
            (if 4 * v ≤ n - 3 * w then
              PowerSeries.coeff (n - 3 * w - 4 * v) ((X ^ 3 : PowerSeries ℚ) * mkStep 2 f) * g v
            else 0) * h w) =
          ∑ v ∈ Finset.range (n + 1),
            (if 4 * v ≤ n - 3 * w then
              PowerSeries.coeff (n - 3 * w - 4 * v) ((X ^ 3 : PowerSeries ℚ) * mkStep 2 f) * g v
            else 0) * h w := by
        refine Finset.sum_subset (Finset.range_mono (by omega)) (fun v _ hvn => ?_)
        simp only [Finset.mem_range] at hvn
        have : ¬ 4 * v ≤ n - 3 * w := by omega
        simp [this]
      rw [hsub1]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      by_cases hv : 4 * v ≤ n - 3 * w
      · rw [if_pos hv, coeff_mul_mkStep _ (by omega), Finset.sum_mul, Finset.sum_mul]
        have hsub2 :
            (∑ u ∈ Finset.range (n - 3 * w - 4 * v + 1),
              (if 2 * u ≤ n - 3 * w - 4 * v then
                PowerSeries.coeff (n - 3 * w - 4 * v - 2 * u) (X ^ 3 : PowerSeries ℚ) * f u
              else 0) * g v * h w) =
            ∑ u ∈ Finset.range (n + 1),
              (if 2 * u ≤ n - 3 * w - 4 * v then
                PowerSeries.coeff (n - 3 * w - 4 * v - 2 * u) (X ^ 3 : PowerSeries ℚ) * f u
              else 0) * g v * h w := by
          refine Finset.sum_subset (Finset.range_mono (by omega)) (fun u _ hun => ?_)
          simp only [Finset.mem_range] at hun
          have : ¬ 2 * u ≤ n - 3 * w - 4 * v := by omega
          simp [this]
        rw [hsub2]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        by_cases hu : 2 * u ≤ n - 3 * w - 4 * v
        · rw [if_pos hu, PowerSeries.coeff_X_pow]
          by_cases heq : 2 * u + 4 * v + 3 * w + 3 = n
          · have h3 : n - 3 * w - 4 * v - 2 * u = 3 := by omega
            simp [h3, heq]
          · have h3 : n - 3 * w - 4 * v - 2 * u ≠ 3 := by omega
            simp [h3, heq]
        · rw [if_neg hu]
          have heq : 2 * u + 4 * v + 3 * w + 3 ≠ n := by omega
          simp [heq]
      · rw [if_neg hv, zero_mul]
        symm
        refine Finset.sum_eq_zero (fun u _ => ?_)
        have heq : 2 * u + 4 * v + 3 * w + 3 ≠ n := by omega
        simp [heq]
    · rw [if_neg hw]
      symm
      refine Finset.sum_eq_zero (fun v _ => Finset.sum_eq_zero (fun u _ => ?_))
      have heq : 2 * u + 4 * v + 3 * w + 3 ≠ n := by omega
      simp [heq]
  rw [hstep1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun v _ => Finset.sum_comm) |>.trans ?_
  rw [Finset.sum_comm]

private lemma series_eq_sum :
    PowerSeries.mk (fun n => (a n : ℚ)) =
      X ^ 3 * (H 2 * G 4 * G 3 + G 2 * H 4 * G 3 + G 2 * G 4 * H 3 + G 2 * G 4 * G 3) := by
  ext n
  have hdist :
      (X ^ 3 : PowerSeries ℚ) *
        (H 2 * G 4 * G 3 + G 2 * H 4 * G 3 + G 2 * G 4 * H 3 + G 2 * G 4 * G 3) =
      X ^ 3 * H 2 * G 4 * G 3 + X ^ 3 * G 2 * H 4 * G 3 +
        X ^ 3 * G 2 * G 4 * H 3 + X ^ 3 * G 2 * G 4 * G 3 := by
    ring
  rw [hdist, PowerSeries.coeff_mk, map_add, map_add, map_add]
  unfold H G
  rw [coeff_X3_mul_three, coeff_X3_mul_three, coeff_X3_mul_three, coeff_X3_mul_three]
  rw [a_eq_triple_sum n]
  push_cast
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ =>
    Finset.sum_congr rfl (fun w _ => ?_)))
  split_ifs <;> ring

private lemma gf_identity :
    PowerSeries.mk (fun n => (a n : ℚ)) *
        ((1 - X) ^ 4 * (1 + X) ^ 3 * (1 + X ^ 2) ^ 2 * (1 + X + X ^ 2) ^ 2) =
      X ^ 3 * (1 + X + 2 * X ^ 2 + 2 * X ^ 3 + 3 * X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6) := by
  set D : PowerSeries ℚ :=
    (1 - X) ^ 4 * (1 + X) ^ 3 * (1 + X ^ 2) ^ 2 * (1 + X + X ^ 2) ^ 2
  have hG2 : (1 - X ^ 2 : PowerSeries ℚ) * G 2 = 1 := one_sub_X_pow_mul_G (by omega)
  have hG3 : (1 - X ^ 3 : PowerSeries ℚ) * G 3 = 1 := one_sub_X_pow_mul_G (by omega)
  have hG4 : (1 - X ^ 4 : PowerSeries ℚ) * G 4 = 1 := one_sub_X_pow_mul_G (by omega)
  have hH2 : (1 - X ^ 2 : PowerSeries ℚ) ^ 2 * H 2 = X ^ 2 := one_sub_X_pow_sq_mul_H (by omega)
  have hH3 : (1 - X ^ 3 : PowerSeries ℚ) ^ 2 * H 3 = X ^ 3 := one_sub_X_pow_sq_mul_H (by omega)
  have hH4 : (1 - X ^ 4 : PowerSeries ℚ) ^ 2 * H 4 = X ^ 4 := one_sub_X_pow_sq_mul_H (by omega)
  have hD1 : D = (1 - X ^ 2) ^ 2 * (1 - X ^ 4) * (1 - X ^ 3) * (1 + X ^ 2) * (1 + X + X ^ 2) := by
    simp only [D]; ring
  have hD2 : D = (1 - X ^ 2) * (1 - X ^ 4) ^ 2 * (1 - X ^ 3) * (1 + X + X ^ 2) := by
    simp only [D]; ring
  have hD3 : D = (1 - X ^ 2) * (1 - X ^ 4) * (1 - X ^ 3) ^ 2 * (1 + X) * (1 + X ^ 2) := by
    simp only [D]; ring
  have hD4 :
      D = (1 - X ^ 2) * (1 - X ^ 4) * (1 - X ^ 3) * (1 - X) * (1 + X) * (1 + X ^ 2) *
        (1 + X + X ^ 2) := by
    simp only [D]; ring
  have ht1 : H 2 * G 4 * G 3 * D = X ^ 2 * (1 + X ^ 2) * (1 + X + X ^ 2) := by
    rw [hD1]
    calc
      H 2 * G 4 * G 3 *
          ((1 - X ^ 2) ^ 2 * (1 - X ^ 4) * (1 - X ^ 3) * (1 + X ^ 2) * (1 + X + X ^ 2))
          = ((1 - X ^ 2) ^ 2 * H 2) * ((1 - X ^ 4) * G 4) * ((1 - X ^ 3) * G 3) *
              (1 + X ^ 2) * (1 + X + X ^ 2) := by ring
      _ = X ^ 2 * 1 * 1 * (1 + X ^ 2) * (1 + X + X ^ 2) := by rw [hH2, hG4, hG3]
      _ = X ^ 2 * (1 + X ^ 2) * (1 + X + X ^ 2) := by ring
  have ht2 : G 2 * H 4 * G 3 * D = X ^ 4 * (1 + X + X ^ 2) := by
    rw [hD2]
    calc
      G 2 * H 4 * G 3 * ((1 - X ^ 2) * (1 - X ^ 4) ^ 2 * (1 - X ^ 3) * (1 + X + X ^ 2))
          = ((1 - X ^ 2) * G 2) * ((1 - X ^ 4) ^ 2 * H 4) * ((1 - X ^ 3) * G 3) *
              (1 + X + X ^ 2) := by ring
      _ = 1 * X ^ 4 * 1 * (1 + X + X ^ 2) := by rw [hG2, hH4, hG3]
      _ = X ^ 4 * (1 + X + X ^ 2) := by ring
  have ht3 : G 2 * G 4 * H 3 * D = X ^ 3 * (1 + X) * (1 + X ^ 2) := by
    rw [hD3]
    calc
      G 2 * G 4 * H 3 *
          ((1 - X ^ 2) * (1 - X ^ 4) * (1 - X ^ 3) ^ 2 * (1 + X) * (1 + X ^ 2))
          = ((1 - X ^ 2) * G 2) * ((1 - X ^ 4) * G 4) * ((1 - X ^ 3) ^ 2 * H 3) *
              (1 + X) * (1 + X ^ 2) := by ring
      _ = 1 * 1 * X ^ 3 * (1 + X) * (1 + X ^ 2) := by rw [hG2, hG4, hH3]
      _ = X ^ 3 * (1 + X) * (1 + X ^ 2) := by ring
  have ht4 :
      G 2 * G 4 * G 3 * D = (1 - X) * (1 + X) * (1 + X ^ 2) * (1 + X + X ^ 2) := by
    rw [hD4]
    calc
      G 2 * G 4 * G 3 *
          ((1 - X ^ 2) * (1 - X ^ 4) * (1 - X ^ 3) * (1 - X) * (1 + X) * (1 + X ^ 2) *
            (1 + X + X ^ 2))
          = ((1 - X ^ 2) * G 2) * ((1 - X ^ 4) * G 4) * ((1 - X ^ 3) * G 3) *
              (1 - X) * (1 + X) * (1 + X ^ 2) * (1 + X + X ^ 2) := by ring
      _ = 1 * 1 * 1 * (1 - X) * (1 + X) * (1 + X ^ 2) * (1 + X + X ^ 2) := by
          rw [hG2, hG4, hG3]
      _ = (1 - X) * (1 + X) * (1 + X ^ 2) * (1 + X + X ^ 2) := by ring
  rw [series_eq_sum]
  calc
    X ^ 3 * (H 2 * G 4 * G 3 + G 2 * H 4 * G 3 + G 2 * G 4 * H 3 + G 2 * G 4 * G 3) * D
        = X ^ 3 * (H 2 * G 4 * G 3 * D + G 2 * H 4 * G 3 * D +
            G 2 * G 4 * H 3 * D + G 2 * G 4 * G 3 * D) := by ring
    _ = X ^ 3 * (X ^ 2 * (1 + X ^ 2) * (1 + X + X ^ 2) + X ^ 4 * (1 + X + X ^ 2) +
            X ^ 3 * (1 + X) * (1 + X ^ 2) +
            (1 - X) * (1 + X) * (1 + X ^ 2) * (1 + X + X ^ 2)) := by
          rw [ht1, ht2, ht3, ht4]
    _ = X ^ 3 * (1 + X + 2 * X ^ 2 + 2 * X ^ 3 + 3 * X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6) := by
          ring

private lemma coeff_rhs_eq_zero {n : ℕ} (hn : 15 < n) :
    PowerSeries.coeff n
      ((X ^ 3 : PowerSeries ℚ) *
        (1 + X + 2 * X ^ 2 + 2 * X ^ 3 + 3 * X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6)) = 0 := by
  have hexp :
      (X ^ 3 : PowerSeries ℚ) *
        (1 + X + 2 * X ^ 2 + 2 * X ^ 3 + 3 * X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6) =
      X ^ 3 + X ^ 4 + 2 • X ^ 5 + 2 • X ^ 6 + 3 • X ^ 7 + 2 • X ^ 8 + 2 • X ^ 9 := by
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  rw [hexp]
  simp only [map_add, map_nsmul, PowerSeries.coeff_X_pow]
  have h3 : n ≠ 3 := by omega
  have h4 : n ≠ 4 := by omega
  have h5 : n ≠ 5 := by omega
  have h6 : n ≠ 6 := by omega
  have h7 : n ≠ 7 := by omega
  have h8 : n ≠ 8 := by omega
  have h9 : n ≠ 9 := by omega
  simp [h3, h4, h5, h6, h7, h8, h9]

private lemma recurrence (n : ℕ) (hn : 15 < n) :
    (a n : ℤ) = -(a (n - 1) : ℤ) + 2 * a (n - 3) + 4 * a (n - 4) + 2 * a (n - 5) - a (n - 6)
      - 5 * a (n - 7) - 5 * a (n - 8) - a (n - 9) + 2 * a (n - 10) + 4 * a (n - 11)
      + 2 * a (n - 12) - a (n - 14) - a (n - 15) := by
  set A : PowerSeries ℚ := PowerSeries.mk (fun k => (a k : ℚ))
  have hD :
      ((1 - X) ^ 4 * (1 + X) ^ 3 * (1 + X ^ 2) ^ 2 * (1 + X + X ^ 2) ^ 2 : PowerSeries ℚ) =
      1 + X - 2 * X ^ 3 - 4 * X ^ 4 - 2 * X ^ 5 + X ^ 6 + 5 * X ^ 7 + 5 * X ^ 8 + X ^ 9 -
        2 * X ^ 10 - 4 * X ^ 11 - 2 * X ^ 12 + X ^ 14 + X ^ 15 := by
    ring
  have hcoeff := congrArg (PowerSeries.coeff n) gf_identity
  rw [coeff_rhs_eq_zero hn, hD] at hcoeff
  have hmul :
      A * (1 + X - 2 * X ^ 3 - 4 * X ^ 4 - 2 * X ^ 5 + X ^ 6 + 5 * X ^ 7 + 5 * X ^ 8 + X ^ 9 -
        2 * X ^ 10 - 4 * X ^ 11 - 2 * X ^ 12 + X ^ 14 + X ^ 15) =
      A + A * X ^ 1 - (2 : ℚ) • (A * X ^ 3) - (4 : ℚ) • (A * X ^ 4) - (2 : ℚ) • (A * X ^ 5) +
        A * X ^ 6 + (5 : ℚ) • (A * X ^ 7) + (5 : ℚ) • (A * X ^ 8) + A * X ^ 9 -
        (2 : ℚ) • (A * X ^ 10) - (4 : ℚ) • (A * X ^ 11) - (2 : ℚ) • (A * X ^ 12) +
        A * X ^ 14 + A * X ^ 15 := by
    simp only [Algebra.smul_def, map_ofNat]
    ring
  rw [hmul] at hcoeff
  simp only [map_add, map_sub, map_smul, coeff_mul_X_pow_eq] at hcoeff
  have h1 : 1 ≤ n := by omega
  have h3 : 3 ≤ n := by omega
  have h4 : 4 ≤ n := by omega
  have h5 : 5 ≤ n := by omega
  have h6 : 6 ≤ n := by omega
  have h7 : 7 ≤ n := by omega
  have h8 : 8 ≤ n := by omega
  have h9 : 9 ≤ n := by omega
  have h10 : 10 ≤ n := by omega
  have h11 : 11 ≤ n := by omega
  have h12 : 12 ≤ n := by omega
  have h14 : 14 ≤ n := by omega
  have h15 : 15 ≤ n := by omega
  simp only [h1, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h14, h15, ↓reduceIte,
    smul_eq_mul, A, PowerSeries.coeff_mk] at hcoeff
  have hq :
      ((a n : ℤ) : ℚ) =
        (-(a (n - 1) : ℤ) + 2 * a (n - 3) + 4 * a (n - 4) + 2 * a (n - 5) - a (n - 6)
          - 5 * a (n - 7) - 5 * a (n - 8) - a (n - 9) + 2 * a (n - 10) + 4 * a (n - 11)
          + 2 * a (n - 12) - a (n - 14) - a (n - 15) : ℤ) := by
    push_cast
    linarith
  exact Int.cast_injective hq

end OMA.S_oeis_a308096.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a308096.main :=
  ⟨OMA.S_oeis_a308096.Proof.gf_identity, OMA.S_oeis_a308096.Proof.recurrence⟩
