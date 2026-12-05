import OMAReductions.R_oeis_a007063_R1_H1_R2

-- Step oeis-a007063.R1.H1.R2.H2: hypothesis H2 of reduction oeis-a007063.R1.H1.R2
-- Credit: @zebramaster

namespace OMA.P_oeis_a007063_R1_H1_R2_H2

private def sgn (i : ℕ) (f : ℕ → ℕ) (t : ℕ) : ℤ :=
  if f t < i + t then -1 else 1

private def Y (f : ℕ → ℕ) (t : ℕ) : ℤ :=
  4 * (f t : ℤ) + 2

private def N (i t : ℕ) : ℤ :=
  4 * ((i + t : ℕ) : ℤ) + 3

private def Δ (f : ℕ → ℕ) (L t : ℕ) : ℤ :=
  (f (t + L) : ℤ) - (f t : ℤ)

private def G (i : ℕ) (f : ℕ → ℕ) (L t : ℕ) : ℤ :=
  (L : ℤ) * Y f t - Δ f L t * N i t

private def r (i : ℕ) (f : ℕ → ℕ) (s : ℕ) : ℕ :=
  2 * (i + s) - f s

private lemma sgn_cases (i : ℕ) (f : ℕ → ℕ) (t : ℕ) :
    sgn i f t = -1 ∨ sgn i f t = 1 := by
  unfold sgn
  split_ifs <;> simp

private lemma abs_sgn (i : ℕ) (f : ℕ → ℕ) (t : ℕ) : |sgn i f t| = 1 := by
  rcases sgn_cases i f t with h | h <;> simp [h]

private lemma abs_Δ_eq (f : ℕ → ℕ) (L t : ℕ) :
    |Δ f L t| = (((f t - f (t + L)) + (f (t + L) - f t) : ℕ) : ℤ) := by
  unfold Δ
  by_cases h : f t ≤ f (t + L)
  · have h1 : f t - f (t + L) = 0 := Nat.sub_eq_zero_of_le h
    rw [h1, zero_add, abs_of_nonneg (by omega)]
    omega
  · have h1 : f (t + L) - f t = 0 := Nat.sub_eq_zero_of_le (by omega)
    rw [h1, add_zero, abs_of_neg (by omega)]
    omega

private lemma bounds_of_no_hit {i p : ℕ} {f : ℕ → ℕ}
    (hp1 : 1 ≤ p) (hp2 : p < 2 * i) (hf0 : f 0 = p)
    (hstep : ∀ t, f (t + 1) =
      if f t = 0 ∨ f t = i + t then 0
      else if f t < i + t then 2 * (i + t - f t) else 2 * (f t - (i + t)) - 1)
    (hno : ∀ t, f t ≠ i + t) :
    ∀ t, 1 ≤ f t ∧ f t < 2 * (i + t) := by
  intro t
  induction t with
  | zero =>
    rw [hf0]
    exact ⟨hp1, by simpa using hp2⟩
  | succ t ih =>
    have hst := hstep t
    have hnt := hno t
    have hne : ¬(f t = 0 ∨ f t = i + t) := by omega
    rw [if_neg hne] at hst
    by_cases hlt : f t < i + t
    · rw [if_pos hlt] at hst
      omega
    · rw [if_neg hlt] at hst
      omega

private lemma Y_succ {i : ℕ} {f : ℕ → ℕ}
    (hstep : ∀ t, f (t + 1) =
      if f t = 0 ∨ f t = i + t then 0
      else if f t < i + t then 2 * (i + t - f t) else 2 * (f t - (i + t)) - 1)
    (hno : ∀ t, f t ≠ i + t)
    (hb : ∀ t, 1 ≤ f t ∧ f t < 2 * (i + t)) (t : ℕ) :
    Y f (t + 1) = 2 * sgn i f t * (Y f t - N i t) := by
  have hst := hstep t
  have hnt := hno t
  have hbt := hb t
  have hne : ¬(f t = 0 ∨ f t = i + t) := by omega
  rw [if_neg hne] at hst
  unfold Y N sgn
  by_cases hlt : f t < i + t
  · rw [if_pos hlt] at hst ⊢
    omega
  · rw [if_neg hlt] at hst ⊢
    omega

private lemma Δ_succ_of_same_sgn {i L : ℕ} {f : ℕ → ℕ}
    (hY : ∀ t, Y f (t + 1) = 2 * sgn i f t * (Y f t - N i t))
    {t : ℕ} (hs : sgn i f (t + L) = sgn i f t) :
    Δ f L (t + 1) = 2 * sgn i f t * (Δ f L t - (L : ℤ)) := by
  have h1 := hY (t + L)
  have h2 := hY t
  rw [hs] at h1
  have hsub : Y f (t + L + 1) - Y f (t + 1) =
      2 * sgn i f t * ((Y f (t + L) - N i (t + L)) - (Y f t - N i t)) := by
    linarith
  have hL1 : Y f (t + 1 + L) = Y f (t + L + 1) := by congr 1; omega
  unfold Y at hsub hL1
  unfold N at hsub
  unfold Δ at ⊢
  rcases sgn_cases i f t with h | h <;> rw [h] at hsub ⊢ <;> push_cast at hsub ⊢ <;> linarith

private lemma r_succ {i : ℕ} {f : ℕ → ℕ}
    (hstep : ∀ t, f (t + 1) =
      if f t = 0 ∨ f t = i + t then 0
      else if f t < i + t then 2 * (i + t - f t) else 2 * (f t - (i + t)) - 1)
    (hb : ∀ t, 1 ≤ f t ∧ f t < 2 * (i + t))
    {s : ℕ} (hgt : i + s < f s) :
    r i f (s + 1) + 3 = 2 * (r i f s + 3) := by
  have hst := hstep s
  have hbs := hb s
  have hne : ¬(f s = 0 ∨ f s = i + s) := by omega
  have hlt : ¬(f s < i + s) := by omega
  rw [if_neg hne, if_neg hlt] at hst
  unfold r
  omega

private lemma r_iter {i : ℕ} {f : ℕ → ℕ}
    (hstep : ∀ t, f (t + 1) =
      if f t = 0 ∨ f t = i + t then 0
      else if f t < i + t then 2 * (i + t - f t) else 2 * (f t - (i + t)) - 1)
    (hb : ∀ t, 1 ≤ f t ∧ f t < 2 * (i + t))
    (s : ℕ) : ∀ k : ℕ, (∀ j < k, i + (s + j) < f (s + j)) →
      r i f (s + k) + 3 = 2 ^ k * (r i f s + 3) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp
  | succ k ih =>
    intro h
    have hk : r i f (s + k) + 3 = 2 ^ k * (r i f s + 3) :=
      ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have hgt : i + (s + k) < f (s + k) := h k (Nat.lt_succ_self k)
    have hnext := r_succ hstep hb hgt
    rw [show s + (k + 1) = (s + k) + 1 by omega, hnext, hk, pow_succ']
    ring

private lemma exists_r_large {i : ℕ} {f : ℕ → ℕ}
    (hstep : ∀ t, f (t + 1) =
      if f t = 0 ∨ f t = i + t then 0
      else if f t < i + t then 2 * (i + t - f t) else 2 * (f t - (i + t)) - 1)
    (hb : ∀ t, 1 ≤ f t ∧ f t < 2 * (i + t))
    (s : ℕ) : ∃ k : ℕ, i + (s + k) ≤ 4 * r i f (s + k) := by
  by_contra! h
  have hgt : ∀ j, i + (s + j) < f (s + j) := by
    intro j
    have hj := h j
    have hbj := hb (s + j)
    unfold r at hj
    omega
  let k := i + s + 10
  have hpow := r_iter hstep hb s k (fun j _ => hgt j)
  have hr1 : 1 ≤ r i f s := by
    have := hb s
    unfold r
    omega
  have h2k : k < 2 ^ k := Nat.lt_two_pow_self
  have hsmall := h k
  have hmul : 2 ^ k * 4 ≤ 2 ^ k * (r i f s + 3) := Nat.mul_le_mul_left _ (by omega)
  dsimp only [k] at hsmall h2k hpow hmul
  omega

private lemma no_flip_steps {i L : ℕ} {f : ℕ → ℕ}
    (hi : 1 ≤ i) (hL : 0 < L)
    (hstep : ∀ t, f (t + 1) =
      if f t = 0 ∨ f t = i + t then 0
      else if f t < i + t then 2 * (i + t - f t) else 2 * (f t - (i + t)) - 1)
    (hno : ∀ t, f t ≠ i + t)
    (hb : ∀ t, 1 ≤ f t ∧ f t < 2 * (i + t))
    {T : ℕ} (hT1 : 128 * (L + 1) * 2 ^ L ≤ i + T)
    (hT2 : ∀ t ≥ T, (64 * 2 ^ L : ℤ) * |Δ f L t| ≤ ((i + t : ℕ) : ℤ)) :
    ∀ t ≥ T, sgn i f (t + L) = sgn i f t := by
  intro t ht
  by_contra hne_sgn
  have h2L_ge : 2 ≤ 2 ^ L := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hL
  have hdiff_bound : |(f t : ℤ) - ((i + t : ℕ) : ℤ)| ≤ |Δ f L t| + (L : ℤ) := by
    unfold sgn at hne_sgn
    unfold Δ
    have hnt := hno t
    have hntL := hno (t + L)
    by_cases h1 : f t < i + t
    · rw [if_pos h1] at hne_sgn
      by_cases h2 : f (t + L) < i + (t + L)
      · rw [if_pos h2] at hne_sgn; exact absurd rfl hne_sgn
      · have h2' : i + (t + L) < f (t + L) := by omega
        have hpos : 0 ≤ (f (t + L) : ℤ) - (f t : ℤ) := by omega
        rw [abs_of_neg (by omega), abs_of_nonneg hpos]
        omega
    · rw [if_neg h1] at hne_sgn
      by_cases h2 : f (t + L) < i + (t + L)
      · have h1' : i + t < f t := by omega
        have hpos : 0 ≤ (f t : ℤ) - ((i + t : ℕ) : ℤ) := by omega
        rw [abs_of_nonneg hpos]
        have : (f t : ℤ) - (f (t + L) : ℤ) ≤ |((f (t + L) : ℤ) - (f t : ℤ))| := by
          linarith [neg_le_abs ((f (t + L) : ℤ) - (f t : ℤ))]
        omega
      · rw [if_neg h2] at hne_sgn; exact absurd rfl hne_sgn
  have hf1_le : (f (t + 1) : ℤ) ≤ 2 * (|Δ f L t| + (L : ℤ)) := by
    have hst := hstep t
    have hnt := hno t
    have hbt := hb t
    have hne0 : ¬(f t = 0 ∨ f t = i + t) := by omega
    rw [if_neg hne0] at hst
    by_cases hlt : f t < i + t
    · rw [if_pos hlt] at hst
      rw [abs_of_neg (by omega)] at hdiff_bound
      omega
    · rw [if_neg hlt] at hst
      rw [abs_of_nonneg (by omega)] at hdiff_bound
      omega
  have hΔt := hT2 t ht
  have h16f1 : 16 * 2 ^ L * f (t + 1) ≤ i + t := by
    have hA : (32 * 2 ^ L : ℤ) * (f (t + 1) : ℤ) ≤
        (64 * 2 ^ L : ℤ) * |Δ f L t| + (64 * 2 ^ L : ℤ) * (L : ℤ) := by
      have : (0 : ℤ) ≤ 32 * 2 ^ L := by positivity
      nlinarith
    have hB : (64 * 2 ^ L : ℤ) * (L : ℤ) ≤ ((i + t : ℕ) : ℤ) := by
      have : 64 * 2 ^ L * L ≤ i + t := by nlinarith
      exact_mod_cast this
    have hC : (16 * 2 ^ L : ℤ) * (f (t + 1) : ℤ) ≤ ((i + t : ℕ) : ℤ) := by linarith
    exact_mod_cast hC
  have hf1_lt : f (t + 1) < i + (t + 1) := by nlinarith
  have hf2 : f (t + 2) = 2 * (i + (t + 1) - f (t + 1)) := by
    have hst := hstep (t + 1)
    have hbt := hb (t + 1)
    have hne0 : ¬(f (t + 1) = 0 ∨ f (t + 1) = i + (t + 1)) := by omega
    rw [if_neg hne0, if_pos hf1_lt] at hst
    exact hst
  have hr2 : r i f (t + 2) = 2 * f (t + 1) + 2 := by
    unfold r
    rw [hf2]
    omega
  have hr2_small : 4 * 2 ^ L * (r i f (t + 2) + 3) < i + (t + 2) := by
    have h20 : 20 * 2 ^ L < 128 * (L + 1) * 2 ^ L := by nlinarith
    have hbig : 128 * (L + 1) * 2 ^ L ≤ i + t := by omega
    nlinarith
  -- Find minimal k* with i + (t + 2 + k*) ≤ 4 * r (t + 2 + k*)
  classical
  have hex := exists_r_large hstep hb (t + 2)
  let kstar := Nat.find hex
  have hkstar_spec : i + (t + 2 + kstar) ≤ 4 * r i f (t + 2 + kstar) := Nat.find_spec hex
  have hkstar_min : ∀ j < kstar, 4 * r i f (t + 2 + j) < i + (t + 2 + j) := by
    intro j hj
    exact Nat.lt_of_not_ge (Nat.find_min hex hj)
  have hgt_below : ∀ j < kstar, i + (t + 2 + j) < f (t + 2 + j) := by
    intro j hj
    have h1 := hkstar_min j hj
    have h2 := hb (t + 2 + j)
    unfold r at h1
    omega
  have hr_formula : ∀ j ≤ kstar, r i f (t + 2 + j) + 3 = 2 ^ j * (r i f (t + 2) + 3) := by
    intro j hj
    exact r_iter hstep hb (t + 2) j (fun m hm => hgt_below m (lt_of_lt_of_le hm hj))
  have hL_le : L ≤ kstar := by
    by_contra! hlt
    have hpow_le : 2 ^ kstar ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hlt.le
    have hfk := hr_formula kstar le_rfl
    have : 4 * (r i f (t + 2 + kstar) + 3) ≤ 4 * 2 ^ L * (r i f (t + 2) + 3) := by
      rw [hfk]
      have := Nat.mul_le_mul_right (r i f (t + 2) + 3) hpow_le
      nlinarith
    omega
  let s0 := t + 2 + (kstar - L)
  have hs0_ge : T ≤ s0 := by omega
  have hs0_add : s0 + L = t + 2 + kstar := by omega
  have hpow_s0 : r i f s0 + 3 = 2 ^ (kstar - L) * (r i f (t + 2) + 3) :=
    hr_formula (kstar - L) (Nat.sub_le kstar L)
  have hpow_end : r i f (s0 + L) + 3 = 2 ^ kstar * (r i f (t + 2) + 3) := by
    rw [hs0_add]; exact hr_formula kstar le_rfl
  have hpow_rel : r i f (s0 + L) + 3 = 2 ^ L * (r i f s0 + 3) := by
    rw [hpow_end, hpow_s0, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hL_le]
  have hr_gap : 2 * (r i f (s0 + L) - r i f s0) ≥ r i f (s0 + L) + 3 := by
    have h2 : 2 * (r i f s0 + 3) ≤ r i f (s0 + L) + 3 := by
      rw [hpow_rel]
      exact Nat.mul_le_mul_right _ h2L_ge
    omega
  have hr_ge : i + (s0 + L) ≤ 4 * r i f (s0 + L) := by
    rw [hs0_add]; exact hkstar_spec
  have hΔs0_ge : ((i + s0 : ℕ) : ℤ) - 15 * (L : ℤ) ≤ 8 * |Δ f L s0| := by
    have hb1 := hb s0
    have hb2 := hb (s0 + L)
    have hf_sub : (f s0 : ℤ) - (f (s0 + L) : ℤ) =
        ((r i f (s0 + L) : ℤ) - (r i f s0 : ℤ)) - 2 * (L : ℤ) := by
      unfold r
      omega
    have h_abs : (f s0 : ℤ) - (f (s0 + L) : ℤ) ≤ |Δ f L s0| := by
      unfold Δ
      linarith [neg_le_abs ((f (s0 + L) : ℤ) - (f s0 : ℤ))]
    have hrg : (r i f (s0 + L) : ℤ) + 3 ≤ 2 * ((r i f (s0 + L) : ℤ) - (r i f s0 : ℤ)) := by
      have : r i f s0 ≤ r i f (s0 + L) := by
        have h2 : 2 * (r i f s0 + 3) ≤ r i f (s0 + L) + 3 := by
          rw [hpow_rel]; exact Nat.mul_le_mul_right _ h2L_ge
        omega
      omega
    omega
  have hΔs0_le := hT2 s0 hs0_ge
  have his0_big : 128 * (L + 1) * 2 ^ L ≤ i + s0 := by omega
  have h15L : 15 * (L : ℤ) * 2 < ((i + s0 : ℕ) : ℤ) := by
    have : 15 * L * 2 < i + s0 := by nlinarith
    exact_mod_cast this
  have h16_le : (16 : ℤ) * |Δ f L s0| ≤ (64 * 2 ^ L : ℤ) * |Δ f L s0| := by
    have hnonneg : 0 ≤ |Δ f L s0| := abs_nonneg _
    have hcoef : (16 : ℤ) ≤ 64 * 2 ^ L := by
      have : 2 ≤ 2 ^ L := h2L_ge
      have : (2 : ℤ) ≤ (2 ^ L : ℤ) := by exact_mod_cast this
      linarith
    exact mul_le_mul_of_nonneg_right hcoef hnonneg
  linarith

private lemma abs_Δ_le_two_mul {i L T : ℕ} {f : ℕ → ℕ}
    (hΔstep : ∀ t ≥ T, Δ f L (t + 1) = 2 * sgn i f t * (Δ f L t - (L : ℤ)))
    (hT2 : ∀ t ≥ T, (64 * 2 ^ L : ℤ) * |Δ f L t| ≤ ((i + t : ℕ) : ℤ)) :
    ∀ t ≥ T, |Δ f L t| ≤ 2 * (L : ℤ) := by
  intro t0 ht0
  by_contra! hgt
  have hgrow : ∀ k : ℕ, 2 * (L : ℤ) + (2 ^ k : ℤ) ≤ |Δ f L (t0 + k)| := by
    intro k
    induction k with
    | zero =>
      simp only [add_zero, pow_zero]
      omega
    | succ k ih =>
      have hs := hΔstep (t0 + k) (by omega)
      rw [show t0 + (k + 1) = (t0 + k) + 1 by omega, hs, abs_mul, abs_mul,
          abs_sgn, mul_one, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
      have htri : |Δ f L (t0 + k)| - (L : ℤ) ≤ |Δ f L (t0 + k) - (L : ℤ)| := by
        have := abs_sub_abs_le_abs_sub (Δ f L (t0 + k)) (L : ℤ)
        rw [abs_of_nonneg (Int.natCast_nonneg L)] at this
        linarith
      rw [pow_succ']
      linarith
  let k := i + t0 + 10
  have h1 := hgrow k
  have h2 := hT2 (t0 + k) (by omega)
  have h2k : (k : ℤ) < (2 ^ k : ℤ) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := k))
  have h64 : (1 : ℤ) ≤ 64 * 2 ^ L := by
    have : (1 : ℤ) ≤ (2 : ℤ) ^ L := one_le_pow₀ (by norm_num)
    linarith
  have h3 : |Δ f L (t0 + k)| ≤ (64 * 2 ^ L : ℤ) * |Δ f L (t0 + k)| :=
    le_mul_of_one_le_left (abs_nonneg _) h64
  have hL0 : (0 : ℤ) ≤ L := Int.natCast_nonneg L
  have : ((i + (t0 + k) : ℕ) : ℤ) < 2 * (L : ℤ) + (2 ^ k : ℤ) := by
    have hk_eq : k = i + t0 + 10 := rfl
    have h2k2 : (2 : ℕ) * k < 2 ^ k := by
      have hk4 : 4 ≤ k := by omega
      have : ∀ n ≥ 4, 2 * n < 2 ^ n := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => decide
        | succ n hn ih => rw [pow_succ']; omega
      exact this k hk4
    have h2k2' : (2 * k : ℤ) < (2 ^ k : ℤ) := by exact_mod_cast h2k2
    push_cast at h2k2' ⊢
    omega
  linarith

private lemma Δ_periodic {i L T : ℕ} {f : ℕ → ℕ}
    (hsgn : ∀ t ≥ T, sgn i f (t + L) = sgn i f t)
    (hΔstep : ∀ t ≥ T, Δ f L (t + 1) = 2 * sgn i f t * (Δ f L t - (L : ℤ)))
    (hΔbd : ∀ t ≥ T, |Δ f L t| ≤ 2 * (L : ℤ)) :
    ∀ t ≥ T, Δ f L (t + L) = Δ f L t := by
  intro t ht
  by_contra hne
  have hgrow : ∀ k : ℕ, |Δ f L (t + L + k) - Δ f L (t + k)| =
      (2 ^ k : ℤ) * |Δ f L (t + L) - Δ f L t| := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := hΔstep (t + L + k) (by omega)
      have h2 := hΔstep (t + k) (by omega)
      have hs : sgn i f (t + L + k) = sgn i f (t + k) := by
        rw [show t + L + k = (t + k) + L by omega]
        exact hsgn (t + k) (by omega)
      rw [show t + L + (k + 1) = (t + L + k) + 1 by omega,
          show t + (k + 1) = (t + k) + 1 by omega, h1, h2, hs]
      have hfac : 2 * sgn i f (t + k) * (Δ f L (t + L + k) - (L : ℤ)) -
          2 * sgn i f (t + k) * (Δ f L (t + k) - (L : ℤ)) =
          2 * sgn i f (t + k) * (Δ f L (t + L + k) - Δ f L (t + k)) := by ring
      rw [hfac, abs_mul, abs_mul, abs_sgn, mul_one,
          abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2), ih, pow_succ']
      ring
  let k := 4 * L + 2
  have h1 := hgrow k
  have hpos : (1 : ℤ) ≤ |Δ f L (t + L) - Δ f L t| :=
    Int.one_le_abs (sub_ne_zero.mpr hne)
  have hbd1 := hΔbd (t + L + k) (by omega)
  have hbd2 := hΔbd (t + k) (by omega)
  have htri : |Δ f L (t + L + k) - Δ f L (t + k)| ≤ 4 * (L : ℤ) := by
    have := abs_sub (Δ f L (t + L + k)) (Δ f L (t + k))
    linarith
  have h2k : (k : ℤ) < (2 ^ k : ℤ) := by exact_mod_cast (Nat.lt_two_pow_self (n := k))
  have hmul : (2 ^ k : ℤ) ≤ (2 ^ k : ℤ) * |Δ f L (t + L) - Δ f L t| :=
    le_mul_of_one_le_right (by positivity) hpos
  have hk_eq : (k : ℤ) = 4 * (L : ℤ) + 2 := by simp [k]
  linarith

private lemma Δ_strict_bounds {i L T : ℕ} {f : ℕ → ℕ}
    (hL : 0 < L)
    (hstep : ∀ t, f (t + 1) =
      if f t = 0 ∨ f t = i + t then 0
      else if f t < i + t then 2 * (i + t - f t) else 2 * (f t - (i + t)) - 1)
    (hno : ∀ t, f t ≠ i + t)
    (hb : ∀ t, 1 ≤ f t ∧ f t < 2 * (i + t))
    (hΔstep : ∀ t ≥ T, Δ f L (t + 1) = 2 * sgn i f t * (Δ f L t - (L : ℤ)))
    (hΔbd : ∀ t ≥ T, |Δ f L t| ≤ 2 * (L : ℤ)) :
    ∀ t ≥ T, 0 < Δ f L t ∧ Δ f L t < 2 * (L : ℤ) ∧ Δ f L t ≠ (L : ℤ) := by
  have hnonneg : ∀ t ≥ T, 0 ≤ Δ f L t := by
    intro t ht
    by_contra! hlt
    have hs := hΔstep t ht
    have hbd := hΔbd (t + 1) (by omega)
    rw [hs, abs_mul, abs_mul, abs_sgn, mul_one,
        abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2), abs_of_neg (by omega)] at hbd
    omega
  have hne_twoL : ∀ t ≥ T, Δ f L t ≠ 2 * (L : ℤ) := by
    intro t ht heq
    have hall : ∀ k : ℕ, Δ f L (t + k) = 2 * (L : ℤ) ∧ sgn i f (t + k) = 1 := by
      intro k
      induction k with
      | zero =>
        simp only [add_zero]
        refine ⟨heq, ?_⟩
        rcases sgn_cases i f t with h | h
        · have hs := hΔstep t ht
          rw [heq, h] at hs
          have hnn := hnonneg (t + 1) (by omega)
          omega
        · exact h
      | succ k ih =>
        have hs := hΔstep (t + k) (by omega)
        rw [ih.1, ih.2] at hs
        have heq' : Δ f L (t + (k + 1)) = 2 * (L : ℤ) := by
          rw [show t + (k + 1) = (t + k) + 1 by omega]; linarith
        refine ⟨heq', ?_⟩
        rcases sgn_cases i f (t + (k + 1)) with h | h
        · have hs2 := hΔstep (t + (k + 1)) (by omega)
          rw [heq', h] at hs2
          have hnn := hnonneg (t + (k + 1) + 1) (by omega)
          omega
        · exact h
    have hgt : ∀ k : ℕ, i + (t + k) < f (t + k) := by
      intro k
      have hs := (hall k).2
      unfold sgn at hs
      have hnt := hno (t + k)
      by_cases hlt : f (t + k) < i + (t + k)
      · rw [if_pos hlt] at hs; omega
      · omega
    let k := i + t + 10
    have hpow := r_iter hstep hb t k (fun j _ => hgt j)
    have hr1 : 1 ≤ r i f t := by have := hb t; unfold r; omega
    have hrtk : r i f (t + k) < i + (t + k) := by
      have := hgt k; have := hb (t + k); unfold r; omega
    have h2k : k < 2 ^ k := Nat.lt_two_pow_self
    have hmul : 2 ^ k * 4 ≤ 2 ^ k * (r i f t + 3) := Nat.mul_le_mul_left _ (by omega)
    dsimp only [k] at hrtk h2k hpow hmul
    omega
  have hne_zero : ∀ t ≥ T, Δ f L t ≠ 0 := by
    intro t ht h0
    have hs := hΔstep t ht
    rw [h0] at hs
    rcases sgn_cases i f t with h | h
    · rw [h] at hs
      exact hne_twoL (t + 1) (by omega) (by linarith)
    · rw [h] at hs
      have := hnonneg (t + 1) (by omega)
      omega
  have hne_L : ∀ t ≥ T, Δ f L t ≠ (L : ℤ) := by
    intro t ht hEq
    have hs := hΔstep t ht
    rw [hEq] at hs
    exact hne_zero (t + 1) (by omega) (by linarith)
  intro t ht
  have h1 := hnonneg t ht
  have h2 := hne_zero t ht
  have h3 := hΔbd t ht
  have h4 := hne_twoL t ht
  have h5 := hne_L t ht
  rw [abs_of_nonneg h1] at h3
  exact ⟨by omega, by omega, h5⟩

private lemma sgn_eq_of_Δ {i L T : ℕ} {f : ℕ → ℕ}
    (hΔstep : ∀ t ≥ T, Δ f L (t + 1) = 2 * sgn i f t * (Δ f L t - (L : ℤ)))
    (hΔstrict : ∀ t ≥ T, 0 < Δ f L t ∧ Δ f L t < 2 * (L : ℤ) ∧ Δ f L t ≠ (L : ℤ))
    {t : ℕ} (ht : T ≤ t) :
    sgn i f t = if Δ f L t < (L : ℤ) then -1 else 1 := by
  have hs := hΔstep t ht
  have hpos := (hΔstrict (t + 1) (by omega)).1
  have hneL := (hΔstrict t ht).2.2
  rcases sgn_cases i f t with h | h
  · rw [h] at hs ⊢
    by_cases hlt : Δ f L t < (L : ℤ)
    · rw [if_pos hlt]
    · omega
  · rw [h] at hs ⊢
    by_cases hlt : Δ f L t < (L : ℤ)
    · omega
    · rw [if_neg hlt]

private lemma two_pow_dvd_Δ {i L T v : ℕ} {f : ℕ → ℕ}
    (hL : 0 < L)
    (h2v : 2 ^ v ∣ L)
    (hΔstep : ∀ t ≥ T, Δ f L (t + 1) = 2 * sgn i f t * (Δ f L t - (L : ℤ)))
    (hΔper : ∀ t ≥ T, Δ f L (t + L) = Δ f L t) :
    ∀ k ≤ v + 1, ∀ t ≥ T, ((2 ^ k : ℕ) : ℤ) ∣ Δ f L t := by
  intro k
  induction k with
  | zero =>
    intro _ _ _
    simp
  | succ k ih =>
    intro hk t ht
    have hk_le : k ≤ v := by omega
    have hprev : ∀ s ≥ T, ((2 ^ k : ℕ) : ℤ) ∣ Δ f L s := ih (by omega)
    have h2kL : ((2 ^ k : ℕ) : ℤ) ∣ (L : ℤ) := by
      exact_mod_cast (Nat.pow_dvd_pow 2 hk_le).trans h2v
    have hsucc : ∀ s ≥ T, ((2 ^ (k + 1) : ℕ) : ℤ) ∣ Δ f L (s + 1) := by
      intro s hs
      have hd := dvd_sub (hprev s hs) h2kL
      rw [hΔstep s hs]
      have hmul := mul_dvd_mul_left (2 : ℤ) (dvd_mul_of_dvd_right hd (sgn i f s))
      have heq : (2 : ℤ) * (sgn i f s * (Δ f L s - (L : ℤ))) =
          2 * sgn i f s * (Δ f L s - (L : ℤ)) := by ring
      rw [heq] at hmul
      have hpow : ((2 ^ (k + 1) : ℕ) : ℤ) = 2 * ((2 ^ k : ℕ) : ℤ) := by
        rw [pow_succ']; push_cast; rfl
      rw [hpow]
      exact hmul
    have heq : Δ f L t = Δ f L ((t + L - 1) + 1) := by
      rw [show (t + L - 1) + 1 = t + L by omega, hΔper t ht]
    rw [heq]
    exact hsucc (t + L - 1) (by omega)

private lemma G_succ {i L T : ℕ} {f : ℕ → ℕ}
    (hY : ∀ t, Y f (t + 1) = 2 * sgn i f t * (Y f t - N i t))
    (hΔstep : ∀ t ≥ T, Δ f L (t + 1) = 2 * sgn i f t * (Δ f L t - (L : ℤ)))
    {t : ℕ} (ht : T ≤ t) :
    G i f L (t + 1) = 2 * sgn i f t * G i f L t - 4 * Δ f L (t + 1) := by
  unfold G
  rw [hY t]
  have hN : N i (t + 1) = N i t + 4 := by
    unfold N; push_cast; ring
  rw [hN, hΔstep t ht]
  ring

private lemma G_periodic_L {i L T : ℕ} {f : ℕ → ℕ}
    (hΔper : ∀ t ≥ T, Δ f L (t + L) = Δ f L t)
    {t : ℕ} (ht : T ≤ t) :
    G i f L (t + L) = G i f L t := by
  unfold G
  rw [hΔper t ht]
  have hY : Y f (t + L) = Y f t + 4 * Δ f L t := by
    unfold Y Δ; ring
  have hN : N i (t + L) = N i t + 4 * (L : ℤ) := by
    unfold N; push_cast; ring
  rw [hY, hN]
  ring

private lemma G_bounded {i L T : ℕ} {f : ℕ → ℕ}
    (hL : 0 < L)
    (hGper : ∀ t ≥ T, G i f L (t + L) = G i f L t) :
    ∃ M : ℕ, ∀ t ≥ T, |G i f L t| ≤ (M : ℤ) := by
  have hshift : ∀ s ≥ T, ∀ n : ℕ, G i f L (s + L * n) = G i f L s := by
    intro s hs n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show s + L * (n + 1) = (s + L * n) + L by ring, hGper (s + L * n) (by omega), ih]
  let M : ℕ := (Finset.range L).sup (fun rem => (G i f L (T + rem)).natAbs)
  refine ⟨M, fun t ht => ?_⟩
  let q := (t - T) / L
  let rem := (t - T) % L
  have hrem_lt : rem < L := Nat.mod_lt _ hL
  have ht_eq : t = (T + rem) + L * q := by
    have := Nat.div_add_mod (t - T) L
    dsimp only [q, rem]
    omega
  rw [ht_eq, hshift (T + rem) (by omega) q]
  have hle : (G i f L (T + rem)).natAbs ≤ M :=
    Finset.le_sup (f := fun r => (G i f L (T + r)).natAbs) (Finset.mem_range.mpr hrem_lt)
  have hcast : ((G i f L (T + rem)).natAbs : ℤ) ≤ (M : ℤ) := by exact_mod_cast hle
  rwa [Int.natCast_natAbs] at hcast

private lemma G_periodic_of_Δ_eq {i L T T' P : ℕ} {f : ℕ → ℕ}
    (hT' : T ≤ T')
    (hsgnP : ∀ k, sgn i f (T' + P + k) = sgn i f (T' + k))
    (hΔP : ∀ k, Δ f L (T' + P + k) = Δ f L (T' + k))
    (hGstep : ∀ t ≥ T, G i f L (t + 1) = 2 * sgn i f t * G i f L t - 4 * Δ f L (t + 1))
    (hGbd : ∃ M : ℕ, ∀ t ≥ T, |G i f L t| ≤ (M : ℤ)) :
    G i f L (T' + P) = G i f L T' := by
  obtain ⟨M, hM⟩ := hGbd
  by_contra hne
  have hgrow : ∀ k : ℕ, |G i f L (T' + P + k) - G i f L (T' + k)| =
      (2 ^ k : ℤ) * |G i f L (T' + P) - G i f L T'| := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := hGstep (T' + P + k) (by omega)
      have h2 := hGstep (T' + k) (by omega)
      have hs := hsgnP k
      have hd : Δ f L (T' + P + k + 1) = Δ f L (T' + k + 1) := by
        simpa [add_assoc] using hΔP (k + 1)
      rw [show T' + P + (k + 1) = (T' + P + k) + 1 by omega,
          show T' + (k + 1) = (T' + k) + 1 by omega, h1, h2, hs, hd]
      have hfac : (2 * sgn i f (T' + k) * G i f L (T' + P + k) - 4 * Δ f L (T' + k + 1)) -
          (2 * sgn i f (T' + k) * G i f L (T' + k) - 4 * Δ f L (T' + k + 1)) =
          2 * sgn i f (T' + k) * (G i f L (T' + P + k) - G i f L (T' + k)) := by ring
      rw [hfac, abs_mul, abs_mul, abs_sgn, mul_one,
          abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2), ih, pow_succ']
      ring
  let k := 2 * M + 2
  have h1 := hgrow k
  have hpos : (1 : ℤ) ≤ |G i f L (T' + P) - G i f L T'| :=
    Int.one_le_abs (sub_ne_zero.mpr hne)
  have hbd1 := hM (T' + P + k) (by omega)
  have hbd2 := hM (T' + k) (by omega)
  have htri : |G i f L (T' + P + k) - G i f L (T' + k)| ≤ 2 * (M : ℤ) := by
    have := abs_sub (G i f L (T' + P + k)) (G i f L (T' + k))
    linarith
  have h2k : (k : ℤ) < (2 ^ k : ℤ) := by exact_mod_cast (Nat.lt_two_pow_self (n := k))
  have hmul : (2 ^ k : ℤ) ≤ (2 ^ k : ℤ) * |G i f L (T' + P) - G i f L T'| :=
    le_mul_of_one_le_right (by positivity) hpos
  have hk_eq : (k : ℤ) = 2 * (M : ℤ) + 2 := by simp [k]
  linarith

private lemma zmod_invariant {q : ℕ} (σ : ℕ → ℤ) (b g : ℕ → ℤ)
    (hb : ∀ k, (b (k + 1) : ZMod q) = 2 * (σ k : ZMod q) * (b k : ZMod q))
    (hg : ∀ k, (g (k + 1) : ZMod q) = 2 * (σ k : ZMod q) * (g k : ZMod q) - 4 * (b (k + 1) : ZMod q)) :
    ∀ k : ℕ, (b 0 : ZMod q) * (g k : ZMod q) =
      (b k : ZMod q) * ((g 0 : ZMod q) - 4 * (k : ZMod q) * (b 0 : ZMod q)) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hg k, mul_sub, show (b 0 : ZMod q) * (2 * (σ k : ZMod q) * (g k : ZMod q)) =
        2 * (σ k : ZMod q) * ((b 0 : ZMod q) * (g k : ZMod q)) by ring, ih]
    rw [show 2 * (σ k : ZMod q) * ((b k : ZMod q) * ((g 0 : ZMod q) - 4 * (k : ZMod q) * (b 0 : ZMod q))) =
        (2 * (σ k : ZMod q) * (b k : ZMod q)) * ((g 0 : ZMod q) - 4 * (k : ZMod q) * (b 0 : ZMod q)) by ring]
    rw [← hb k]
    push_cast
    ring

end OMA.P_oeis_a007063_R1_H1_R2_H2

open OMA.P_oeis_a007063_R1_H1_R2_H2 in
theorem OMA.solution : OMA.R_oeis_a007063_R1_H1_R2.H2 := by
  intro i p hi hp1 hp2 f hf0 hstep ⟨L, hL, hsmall⟩
  by_contra hno_ex
  have hno : ∀ t, f t ≠ i + t := fun t ht => hno_ex ⟨t, ht⟩
  have hb := bounds_of_no_hit hp1 hp2 hf0 hstep hno
  have hY : ∀ t, Y f (t + 1) = 2 * sgn i f t * (Y f t - N i t) :=
    Y_succ hstep hno hb
  -- Step 2: choose m = 64 * 2^L and T large enough
  obtain ⟨T0, hT0⟩ := hsmall (64 * 2 ^ L)
  let T := max T0 (128 * (L + 1) * 2 ^ L)
  have hT1 : 128 * (L + 1) * 2 ^ L ≤ i + T := by omega
  have hT2 : ∀ t ≥ T, (64 * 2 ^ L : ℤ) * |Δ f L t| ≤ ((i + t : ℕ) : ℤ) := by
    intro t ht
    have hle := hT0 t (le_trans (le_max_left _ _) ht)
    rw [abs_Δ_eq]
    exact_mod_cast hle
  have hsgn_per : ∀ t ≥ T, sgn i f (t + L) = sgn i f t :=
    no_flip_steps hi hL hstep hno hb hT1 hT2
  have hΔstep : ∀ t ≥ T, Δ f L (t + 1) = 2 * sgn i f t * (Δ f L t - (L : ℤ)) :=
    fun t ht => Δ_succ_of_same_sgn hY (hsgn_per t ht)
  -- Step 3: boundedness, L-periodicity, strict bounds, sign determination
  have hΔbd : ∀ t ≥ T, |Δ f L t| ≤ 2 * (L : ℤ) :=
    abs_Δ_le_two_mul hΔstep hT2
  have hΔper : ∀ t ≥ T, Δ f L (t + L) = Δ f L t :=
    Δ_periodic hsgn_per hΔstep hΔbd
  have hΔstrict : ∀ t ≥ T, 0 < Δ f L t ∧ Δ f L t < 2 * (L : ℤ) ∧ Δ f L t ≠ (L : ℤ) :=
    Δ_strict_bounds hL hstep hno hb hΔstep hΔbd
  have hsgn_det : ∀ t ≥ T, sgn i f t = if Δ f L t < (L : ℤ) then -1 else 1 :=
    fun t ht => sgn_eq_of_Δ hΔstep hΔstrict ht
  -- Step 4: 2-adic divisibility and gcd reduction
  obtain ⟨v, L', hL'_odd, hL_eq⟩ := Nat.exists_eq_two_pow_mul_odd hL.ne'
  have h2v_dvd_L : 2 ^ v ∣ L := ⟨L', hL_eq⟩
  have h2v1_dvd_Δ : ∀ t ≥ T, ((2 ^ (v + 1) : ℕ) : ℤ) ∣ Δ f L t :=
    two_pow_dvd_Δ hL h2v_dvd_L hΔstep hΔper (v + 1) le_rfl
  let d := Nat.gcd L (Δ f L T).natAbs
  let q := L / d
  have hd_dvd_L : d ∣ L := Nat.gcd_dvd_left _ _
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ hL
  have hdq : d * q = L := Nat.mul_div_cancel' hd_dvd_L
  have h2v_dvd_ΔT : 2 ^ v ∣ (Δ f L T).natAbs := by
    have h1 := h2v1_dvd_Δ T le_rfl
    have h2 : 2 ^ (v + 1) ∣ (Δ f L T).natAbs := Int.natCast_dvd.mp h1
    exact (Nat.pow_dvd_pow 2 (Nat.le_succ v)).trans h2
  have h2v_dvd_d : 2 ^ v ∣ d := Nat.dvd_gcd h2v_dvd_L h2v_dvd_ΔT
  obtain ⟨d', hd'_eq⟩ := h2v_dvd_d
  have hd'q_eq : d' * q = L' := by
    have : 2 ^ v * (d' * q) = 2 ^ v * L' := by
      calc 2 ^ v * (d' * q) = (2 ^ v * d') * q := by ring
        _ = d * q := by rw [← hd'_eq]
        _ = L := hdq
        _ = 2 ^ v * L' := hL_eq
    exact Nat.eq_of_mul_eq_mul_left (by positivity) this
  have hq_odd : Odd q := (Nat.odd_mul.mp (hd'q_eq ▸ hL'_odd)).2
  have hd'_odd : Odd d' := (Nat.odd_mul.mp (hd'q_eq ▸ hL'_odd)).1
  -- Show d | Δ (T + k) for all k
  have hd_dvd_Δ : ∀ k : ℕ, (d : ℤ) ∣ Δ f L (T + k) := by
    intro k
    induction k with
    | zero =>
      simp only [add_zero]
      have h1 : d ∣ (Δ f L T).natAbs := Nat.gcd_dvd_right _ _
      exact Int.natCast_dvd.mpr h1
    | succ k ih =>
      rw [show T + (k + 1) = (T + k) + 1 by omega, hΔstep (T + k) (by omega)]
      have hdL : (d : ℤ) ∣ (L : ℤ) := by exact_mod_cast hd_dvd_L
      exact dvd_mul_of_dvd_right (dvd_sub ih hdL) _
  let a : ℕ → ℕ := fun k => (Δ f L (T + k)).natAbs / d
  have ha_eq : ∀ k : ℕ, (d : ℤ) * (a k : ℤ) = Δ f L (T + k) := by
    intro k
    have hpos := (hΔstrict (T + k) (by omega)).1
    have hdvd : d ∣ (Δ f L (T + k)).natAbs := Int.natCast_dvd.mp (hd_dvd_Δ k)
    have hnat : d * a k = (Δ f L (T + k)).natAbs := Nat.mul_div_cancel' hdvd
    have hcast : (d : ℤ) * (a k : ℤ) = ((Δ f L (T + k)).natAbs : ℤ) := by exact_mod_cast hnat
    rw [hcast, Int.natCast_natAbs, abs_of_pos hpos]
  have ha_step : ∀ k : ℕ, (a (k + 1) : ℤ) = 2 * sgn i f (T + k) * ((a k : ℤ) - (q : ℤ)) := by
    intro k
    have h1 := hΔstep (T + k) (by omega)
    rw [show (T + k) + 1 = T + (k + 1) by omega, ← ha_eq (k + 1), ← ha_eq k] at h1
    have hL_cast : (L : ℤ) = (d : ℤ) * (q : ℤ) := by exact_mod_cast hdq.symm
    rw [hL_cast] at h1
    have hd_ne : (d : ℤ) ≠ 0 := by omega
    apply mul_left_cancel₀ hd_ne
    linarith
  have ha_bounds : ∀ k : ℕ, 0 < a k ∧ a k < 2 * q := by
    intro k
    have hst := hΔstrict (T + k) (by omega)
    have heq := ha_eq k
    have hL_cast : (L : ℤ) = (d : ℤ) * (q : ℤ) := by exact_mod_cast hdq.symm
    have hd_pos' : (0 : ℤ) < d := by exact_mod_cast hd_pos
    constructor
    · have : (0 : ℤ) < (a k : ℤ) := by nlinarith
      exact_mod_cast this
    · have : (a k : ℤ) < 2 * (q : ℤ) := by nlinarith
      exact_mod_cast this
  have ha_even : ∀ k : ℕ, 2 ∣ a k := by
    intro k
    have h2v1 : 2 ^ (v + 1) ∣ (Δ f L (T + k)).natAbs :=
      Int.natCast_dvd.mp (h2v1_dvd_Δ (T + k) (by omega))
    have hnat : d * a k = (Δ f L (T + k)).natAbs :=
      Nat.mul_div_cancel' (Int.natCast_dvd.mp (hd_dvd_Δ k))
    rw [← hnat, hd'_eq, pow_succ] at h2v1
    have h2dvd : 2 ∣ d' * a k := by
      have : 2 ^ v * 2 ∣ 2 ^ v * (d' * a k) := by
        simpa [mul_assoc] using h2v1
      exact (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ v)).mp this
    exact (Nat.Prime.dvd_mul Nat.prime_two).mp h2dvd |>.resolve_left (fun h => by
      obtain ⟨m, hm⟩ := hd'_odd
      omega)
  have hq_ge3 : 3 ≤ q := by
    have hq_pos : 0 < q := by
      by_contra! h
      have hq0 : q = 0 := Nat.eq_zero_of_le_zero h
      rw [hq0, mul_zero] at hdq
      omega
    have hq_ne1 : q ≠ 1 := by
      intro h1
      have ⟨ha1, ha2⟩ := ha_bounds 0
      have hev := ha_even 0
      omega
    obtain ⟨m, hm⟩ := hq_odd
    omega
  have ha_coprime : ∀ k : ℕ, Nat.Coprime q (a k) := by
    intro k
    induction k with
    | zero =>
      simpa [q, a, d] using Nat.coprime_div_gcd_div_gcd hd_pos
    | succ k ih =>
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      let p0 := (Nat.gcd q (a (k + 1))).minFac
      have hp0_prime : p0.Prime := Nat.minFac_prime hne
      have hp0_dvd_q : p0 ∣ q := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
      have hp0_dvd_ak1 : p0 ∣ a (k + 1) := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
      have hp0_dvd_2ak : (p0 : ℤ) ∣ 2 * (a k : ℤ) := by
        have hstep_k := ha_step k
        have h1 : (p0 : ℤ) ∣ (a (k + 1) : ℤ) := by exact_mod_cast hp0_dvd_ak1
        have h2 : (p0 : ℤ) ∣ (q : ℤ) := by exact_mod_cast hp0_dvd_q
        rcases sgn_cases i f (T + k) with hs | hs <;> rw [hs] at hstep_k
        · have : 2 * (a k : ℤ) = 2 * (q : ℤ) - (a (k + 1) : ℤ) := by linarith
          rw [this]; exact dvd_sub (dvd_mul_of_dvd_right h2 2) h1
        · have : 2 * (a k : ℤ) = (a (k + 1) : ℤ) + 2 * (q : ℤ) := by linarith
          rw [this]; exact dvd_add h1 (dvd_mul_of_dvd_right h2 2)
      have hp0_dvd_2ak_nat : p0 ∣ 2 * a k := by exact_mod_cast hp0_dvd_2ak
      have hp0_ne2 : p0 ≠ 2 := by
        intro h2
        rw [h2] at hp0_dvd_q
        obtain ⟨m, hm⟩ := hq_odd
        omega
      have hp0_dvd_ak : p0 ∣ a k :=
        (hp0_prime.dvd_mul.mp hp0_dvd_2ak_nat).resolve_left (fun h =>
          hp0_ne2 ((Nat.prime_two.eq_one_or_self_of_dvd p0 h).resolve_left hp0_prime.ne_one))
      have hp0_dvd_gcd : p0 ∣ Nat.gcd q (a k) := Nat.dvd_gcd hp0_dvd_q hp0_dvd_ak
      rw [Nat.coprime_iff_gcd_eq_one.mp ih] at hp0_dvd_gcd
      exact hp0_prime.not_dvd_one hp0_dvd_gcd
  -- Step 5: Pigeonhole on a k ∈ {2, 4, ..., 2q - 2}
  let φ : Fin q → Fin (q - 1) := fun k =>
    ⟨a k.1 / 2 - 1, by
      have ⟨h1, h2⟩ := ha_bounds k.1
      have hev := ha_even k.1
      omega⟩
  have hcard : Fintype.card (Fin (q - 1)) < Fintype.card (Fin q) := by
    simp; omega
  obtain ⟨u, v_idx, huv_ne, hφ_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hcard
  have ha_uv : a u.1 = a v_idx.1 := by
    have hval : a u.1 / 2 - 1 = a v_idx.1 / 2 - 1 := congrArg Fin.val hφ_eq
    have hu1 := (ha_bounds u.1).1; have hue := ha_even u.1
    have hv1 := (ha_bounds v_idx.1).1; have hve := ha_even v_idx.1
    omega
  have huv_lt_or : u.1 < v_idx.1 ∨ v_idx.1 < u.1 := Nat.lt_or_gt.mp (Fin.val_ne_of_ne huv_ne)
  obtain ⟨j1, P, hP1, hPq, ha_j1P⟩ :
      ∃ j1 P : ℕ, 1 ≤ P ∧ P < q ∧ a (j1 + P) = a j1 := by
    rcases huv_lt_or with hlt | hlt
    · refine ⟨u.1, v_idx.1 - u.1, by omega, by omega, ?_⟩
      rw [Nat.add_sub_of_le hlt.le]; exact ha_uv.symm
    · refine ⟨v_idx.1, u.1 - v_idx.1, by omega, by omega, ?_⟩
      rw [Nat.add_sub_of_le hlt.le]; exact ha_uv
  let T' := T + j1
  have hΔ_P_base : Δ f L (T' + P) = Δ f L T' := by
    rw [show T' + P = T + (j1 + P) by omega, ← ha_eq (j1 + P), ← ha_eq j1, ha_j1P]
  have hΔ_P : ∀ k : ℕ, Δ f L (T' + P + k) = Δ f L (T' + k) := by
    intro k
    induction k with
    | zero => simpa using hΔ_P_base
    | succ k ih =>
      have hs1 := hsgn_det (T' + P + k) (by omega)
      have hs2 := hsgn_det (T' + k) (by omega)
      have hs_eq : sgn i f (T' + P + k) = sgn i f (T' + k) := by rw [hs1, hs2, ih]
      rw [show T' + P + (k + 1) = (T' + P + k) + 1 by omega,
          show T' + (k + 1) = (T' + k) + 1 by omega,
          hΔstep (T' + P + k) (by omega), hΔstep (T' + k) (by omega), hs_eq, ih]
  have hsgn_P : ∀ k : ℕ, sgn i f (T' + P + k) = sgn i f (T' + k) := by
    intro k
    rw [hsgn_det (T' + P + k) (by omega), hsgn_det (T' + k) (by omega), hΔ_P k]
  have hGstep : ∀ t ≥ T, G i f L (t + 1) = 2 * sgn i f t * G i f L t - 4 * Δ f L (t + 1) :=
    fun t ht => G_succ hY hΔstep ht
  have hGper : ∀ t ≥ T, G i f L (t + L) = G i f L t :=
    fun t ht => G_periodic_L hΔper ht
  have hGP : G i f L (T' + P) = G i f L T' :=
    G_periodic_of_Δ_eq (by omega) hsgn_P hΔ_P hGstep (G_bounded hL hGper)
  -- Divide G by d and finish in ZMod q
  have hd_dvd_G : ∀ k : ℕ, (d : ℤ) ∣ G i f L (T' + k) := by
    intro k
    unfold G
    have h1 : (d : ℤ) ∣ (L : ℤ) := by exact_mod_cast hd_dvd_L
    have h2 : (d : ℤ) ∣ Δ f L (T' + k) := by
      rw [show T' + k = T + (j1 + k) by omega]; exact hd_dvd_Δ (j1 + k)
    exact dvd_sub (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)
  let g : ℕ → ℤ := fun k => G i f L (T' + k) / (d : ℤ)
  have hg_eq : ∀ k : ℕ, (d : ℤ) * g k = G i f L (T' + k) :=
    fun k => Int.mul_ediv_cancel' (hd_dvd_G k)
  let b : ℕ → ℤ := fun k => (a (j1 + k) : ℤ)
  let σ : ℕ → ℤ := fun k => sgn i f (T' + k)
  have hb_zmod : ∀ k : ℕ, (b (k + 1) : ZMod q) = 2 * (σ k : ZMod q) * (b k : ZMod q) := by
    intro k
    have hstep_b : b (k + 1) = 2 * σ k * (b k - (q : ℤ)) := by
      dsimp [b, σ, T']
      rw [show j1 + (k + 1) = (j1 + k) + 1 by omega,
          show T + j1 + k = T + (j1 + k) by omega]
      exact ha_step (j1 + k)
    rw [hstep_b]
    push_cast
    simp
  have hg_step : ∀ k : ℕ, g (k + 1) = 2 * σ k * g k - 4 * b (k + 1) := by
    intro k
    have h1 := hGstep (T' + k) (by omega)
    rw [show T' + k + 1 = T' + (k + 1) by omega, ← hg_eq (k + 1), ← hg_eq k] at h1
    have hΔk1 : Δ f L (T' + (k + 1)) = (d : ℤ) * b (k + 1) := by
      dsimp [b, T']
      rw [show T + j1 + (k + 1) = T + (j1 + (k + 1)) by omega]
      exact (ha_eq (j1 + (k + 1))).symm
    rw [hΔk1] at h1
    have hd_ne : (d : ℤ) ≠ 0 := by omega
    apply mul_left_cancel₀ hd_ne
    dsimp [σ]
    linarith
  have hg_zmod : ∀ k : ℕ, (g (k + 1) : ZMod q) =
      2 * (σ k : ZMod q) * (g k : ZMod q) - 4 * (b (k + 1) : ZMod q) := by
    intro k
    rw [hg_step k]
    push_cast
    ring
  have hinv := zmod_invariant (q := q) σ b g hb_zmod hg_zmod P
  have hgP : g P = g 0 := by
    dsimp [g]
    rw [hGP]
  have hbP : b P = b 0 := by
    dsimp [b]
    rw [ha_j1P]
  rw [hgP, hbP] at hinv
  have hzero : (4 * (P : ZMod q) * (b 0 : ZMod q) ^ 2) = 0 := by
    linear_combination hinv
  have hzero_nat : ((4 * P * (a j1) ^ 2 : ℕ) : ZMod q) = 0 := by
    simpa [b, pow_two, mul_assoc] using hzero
  have hdvd_prod : q ∣ 4 * P * (a j1) ^ 2 := (ZMod.natCast_eq_zero_iff _ _).mp hzero_nat
  have hcop_a : Nat.Coprime q ((a j1) ^ 2) := (ha_coprime j1).pow_right 2
  have hdvd_4P : q ∣ 4 * P := hcop_a.dvd_of_dvd_mul_right hdvd_prod
  have hcop_4 : Nat.Coprime q 4 := by
    have h2 : Nat.Coprime q 2 := Nat.coprime_two_right.mpr hq_odd
    simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using h2.pow_right 2
  have hdvd_P : q ∣ P := hcop_4.dvd_of_dvd_mul_left hdvd_4P
  have hq_le_P : q ≤ P := Nat.le_of_dvd (by omega) hdvd_P
  omega
