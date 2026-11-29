import OMAStatements.S_oeis_a059777

/-!
# Proof of OEIS A059777

We prove that for every `n : ℕ`, the partition count `a n = ways n n` equals the coefficient
of `X^n` in `(q 0 (n + 1) - 1)⁻¹` in `PowerSeries ℚ`.

Outline:
1. Define auxiliary formal power series `S k` in `u = -X` satisfying `S 0 = 1`,
   `S k = (1 + u^(k+1)) * S (k+1) - u^(k+3) * S (k+2)`, and `1 - u^2 * S 1 = (1 - u) * T0`,
   where `T0 = ∑_{m ≥ 0} u^(m*(m+1)/2)`. By induction on `d`, `q (k + 1) d` agrees with
   `S k * (S (k + 1))⁻¹` modulo `X^(d + 1)`, so `(q 0 (n + 1) - 1)⁻¹` agrees with
   `((1 - u) * T0)⁻¹` modulo `X^(n + 1)`.
2. Show the generating function `W k` of `ways k` satisfies `P_even N * W (2 * N + 1) = P_odd N`
   and stabilizes at `a n` for `k ≥ n`.
3. Prove Gauss's triangular number identity modulo `X^(n + 1)` via a finite q-binomial
   polynomial identity and Euler's odd-distinct product identity.
-/

namespace OMA.S_oeis_a059777.Proof

open PowerSeries OMA.S_oeis_a059777

private noncomputable abbrev u : PowerSeries ℚ := -PowerSeries.X

private lemma coeff_X_pow_mul (r n : ℕ) (f : PowerSeries ℚ) :
    coeff n (X ^ r * f) = if r ≤ n then coeff (n - r) f else 0 := by
  rw [coeff_mul]
  by_cases h : r ≤ n
  · rw [if_pos h, Finset.sum_eq_single (r, n - r)]
    · rw [coeff_X_pow, if_pos rfl, one_mul]
    · intro p hp hne
      simp at hp
      have hr : p.1 ≠ r := by
        intro h1
        apply hne
        ext
        · exact h1
        · omega
      rw [coeff_X_pow, if_neg hr, zero_mul]
    · intro hmem
      simp at hmem
      omega
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro p hp
    simp at hp
    have hr : p.1 ≠ r := by omega
    rw [coeff_X_pow, if_neg hr, zero_mul]

private lemma u_pow_eq (r : ℕ) : u ^ r = C ((-1 : ℚ) ^ r) * X ^ r := by
  have hu : u = C (-1 : ℚ) * X := by
    simp [u]
  rw [hu, mul_pow, ← map_pow]

private lemma coeff_u_pow_mul (r n : ℕ) (f : PowerSeries ℚ) :
    coeff n (u ^ r * f) = if r ≤ n then (-1 : ℚ) ^ r * coeff (n - r) f else 0 := by
  rw [u_pow_eq, mul_assoc, coeff_C_mul, coeff_X_pow_mul]
  split_ifs <;> simp

private lemma coeff_u_pow (r n : ℕ) :
    coeff n (u ^ r) = if r = n then (-1 : ℚ) ^ r else 0 := by
  rw [← mul_one (u ^ r), coeff_u_pow_mul, coeff_one]
  by_cases h : r = n
  · subst h
    simp
  · rw [if_neg h]
    split_ifs with h1 h2
    · omega
    · simp
    · rfl

private lemma constantCoeff_u_pow (r : ℕ) (hr : 0 < r) :
    constantCoeff (u ^ r) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_u_pow]
  simp [Nat.ne_of_gt hr]

private lemma mul_inv_cancel_of_cc {f : PowerSeries ℚ} (h : constantCoeff f ≠ 0) :
    f * f⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel f h

private lemma inv_mul_cancel_of_cc {f : PowerSeries ℚ} (h : constantCoeff f ≠ 0) :
    f⁻¹ * f = 1 :=
  PowerSeries.inv_mul_cancel f h

private lemma constantCoeff_inv_of_cc {f : PowerSeries ℚ} (h : constantCoeff f ≠ 0) :
    constantCoeff (f⁻¹) = (constantCoeff f)⁻¹ := by
  have h1 := congrArg constantCoeff (mul_inv_cancel_of_cc h)
  simp only [map_mul, map_one] at h1
  exact eq_inv_of_mul_eq_one_right h1

/-- Agreement of two power series through degree `N - 1`. -/
private def Agree (N : ℕ) (f g : PowerSeries ℚ) : Prop :=
  ∀ n < N, coeff n f = coeff n g

private lemma agree_refl (N : ℕ) (f : PowerSeries ℚ) : Agree N f f := fun _ _ => rfl

private lemma agree_symm {N : ℕ} {f g : PowerSeries ℚ} (h : Agree N f g) : Agree N g f :=
  fun n hn => (h n hn).symm

private lemma agree_trans {N : ℕ} {f g h : PowerSeries ℚ}
    (h1 : Agree N f g) (h2 : Agree N g h) : Agree N f h :=
  fun n hn => (h1 n hn).trans (h2 n hn)

private lemma agree_mono {M N : ℕ} {f g : PowerSeries ℚ} (hMN : M ≤ N) (h : Agree N f g) :
    Agree M f g :=
  fun n hn => h n (lt_of_lt_of_le hn hMN)

private lemma agree_add {N : ℕ} {f₁ g₁ f₂ g₂ : PowerSeries ℚ}
    (h1 : Agree N f₁ g₁) (h2 : Agree N f₂ g₂) : Agree N (f₁ + f₂) (g₁ + g₂) := by
  intro n hn
  rw [map_add, map_add, h1 n hn, h2 n hn]

private lemma agree_sub {N : ℕ} {f₁ g₁ f₂ g₂ : PowerSeries ℚ}
    (h1 : Agree N f₁ g₁) (h2 : Agree N f₂ g₂) : Agree N (f₁ - f₂) (g₁ - g₂) := by
  intro n hn
  rw [map_sub, map_sub, h1 n hn, h2 n hn]

private lemma agree_mul {N : ℕ} {f₁ g₁ f₂ g₂ : PowerSeries ℚ}
    (h1 : Agree N f₁ g₁) (h2 : Agree N f₂ g₂) : Agree N (f₁ * f₂) (g₁ * g₂) := by
  intro n hn
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  simp at hp
  rw [h1 p.1 (by omega), h2 p.2 (by omega)]

private lemma agree_mul_u_pow {N : ℕ} (r : ℕ) {f g : PowerSeries ℚ} (h : Agree N f g) :
    Agree (N + r) (u ^ r * f) (u ^ r * g) := by
  intro n hn
  rw [coeff_u_pow_mul, coeff_u_pow_mul]
  split_ifs with hr
  · rw [h (n - r) (by omega)]
  · rfl

private lemma agree_u_pow_zero (r : ℕ) (f : PowerSeries ℚ) : Agree r (u ^ r * f) 0 := by
  intro n hn
  rw [coeff_u_pow_mul, map_zero, if_neg (by omega)]

private lemma agree_inv {N : ℕ} {f g : PowerSeries ℚ}
    (hf : constantCoeff f ≠ 0) (h : Agree N f g) : Agree N f⁻¹ g⁻¹ := by
  cases N with
  | zero => intro n hn; omega
  | succ N' =>
    have hg : constantCoeff g ≠ 0 := by
      rw [← coeff_zero_eq_constantCoeff, ← h 0 (Nat.zero_lt_succ N'), coeff_zero_eq_constantCoeff]
      exact hf
    have h1 : Agree (N' + 1) (f⁻¹ * g) (f⁻¹ * f) :=
      agree_mul (agree_refl _ _) (agree_symm h)
    have h2 : Agree (N' + 1) ((f⁻¹ * g) * g⁻¹) ((f⁻¹ * f) * g⁻¹) :=
      agree_mul h1 (agree_refl _ _)
    rw [mul_assoc, mul_inv_cancel_of_cc hg, mul_one, inv_mul_cancel_of_cc hf, one_mul] at h2
    exact h2

private lemma agree_cancel_left {N : ℕ} {h f g : PowerSeries ℚ}
    (hh : constantCoeff h ≠ 0) (hfg : Agree N (h * f) (h * g)) : Agree N f g := by
  have h1 := agree_mul (agree_refl N h⁻¹) hfg
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel_of_cc hh, one_mul, one_mul] at h1
  exact h1

private lemma agree_sum {N : ℕ} {ι : Type*} (s : Finset ι) (f g : ι → PowerSeries ℚ)
    (h : ∀ i ∈ s, Agree N (f i) (g i)) : Agree N (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  intro n hn
  simp only [map_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi n hn

/-! ### Part 1: Continued fraction `q k d` and the auxiliary series `S k` -/

private def tri (m : ℕ) : ℕ := m * (m + 1) / 2

private lemma tri_zero : tri 0 = 0 := rfl

private lemma tri_succ (m : ℕ) : tri (m + 1) = tri m + m + 1 := by
  unfold tri
  have h1 : (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) := by ring
  rw [h1, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
  omega

private lemma tri_ge (m : ℕ) : m ≤ tri m := by
  induction m with
  | zero => simp [tri]
  | succ m ih => rw [tri_succ]; omega

private def sCoeff (k n : ℕ) : ℚ :=
  ∑ m ∈ Finset.range (n + 1),
    ((if tri m + k * m = n then (1 : ℚ) else 0) -
     (if tri m + k * m + m + 1 = n then (1 : ℚ) else 0))

private lemma sCoeff_eq_sum_range {k n B : ℕ} (hB : n + 1 ≤ B) :
    sCoeff k n = ∑ m ∈ Finset.range B,
      ((if tri m + k * m = n then (1 : ℚ) else 0) -
       (if tri m + k * m + m + 1 = n then (1 : ℚ) else 0)) := by
  unfold sCoeff
  apply Finset.sum_subset (Finset.range_mono hB)
  intro m hm hnot
  simp only [Finset.mem_range] at hm hnot
  have htm : n < tri m := lt_of_lt_of_le (by omega) (tri_ge m)
  have h1 : tri m + k * m ≠ n := by omega
  have h2 : tri m + k * m + m + 1 ≠ n := by omega
  simp [h1, h2]

private noncomputable def S (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (-1 : ℚ) ^ n * sCoeff k n

private lemma constantCoeff_S (k : ℕ) : constantCoeff (S k) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, S, coeff_mk]
  simp only [sCoeff, Finset.range_one, Finset.sum_singleton, tri, mul_zero, add_zero, zero_add]
  norm_num

private lemma S_zero : S 0 = 1 := by
  ext n
  rw [S, coeff_mk, coeff_one]
  have hs : sCoeff 0 n = if n = 0 then 1 else 0 := by
    unfold sCoeff
    have htel :
        ∑ m ∈ Finset.range (n + 1),
          ((if tri m + 0 * m = n then (1 : ℚ) else 0) -
           (if tri m + 0 * m + m + 1 = n then (1 : ℚ) else 0)) =
        ∑ m ∈ Finset.range (n + 1),
          ((if tri m = n then (1 : ℚ) else 0) - (if tri (m + 1) = n then (1 : ℚ) else 0)) := by
      apply Finset.sum_congr rfl
      intro m _
      simp [tri_succ]
    rw [htel, Finset.sum_range_sub' (fun m => if tri m = n then (1 : ℚ) else 0)]
    have hgt : tri (n + 1) ≠ n := by
      have := tri_ge (n + 1)
      omega
    simp [tri_zero, hgt, eq_comm]
  rw [hs]
  split_ifs with hn
  · subst hn; simp
  · simp

private lemma coeff_u_pow_mul_alt (r n : ℕ) (c : ℕ → ℚ) :
    coeff n (u ^ r * PowerSeries.mk fun j => (-1 : ℚ) ^ j * c j) =
      (-1 : ℚ) ^ n * (if r ≤ n then c (n - r) else 0) := by
  rw [coeff_u_pow_mul]
  split_ifs with h
  · rw [coeff_mk, ← mul_assoc, ← pow_add, Nat.add_sub_of_le h]
  · simp

private lemma ite_sub_eq_add (a r n : ℕ) :
    (if r ≤ n then (if a = n - r then (1 : ℚ) else 0) else 0) =
      if a + r = n then (1 : ℚ) else 0 := by
  by_cases h : a + r = n
  · rw [if_pos h, if_pos (by omega), if_pos (by omega)]
  · rw [if_neg h]
    split_ifs with h1 h2
    · omega
    · rfl
    · rfl

private lemma S_rec (k : ℕ) :
    S k = (1 + u ^ (k + 1)) * S (k + 1) - u ^ (k + 3) * S (k + 2) := by
  ext n
  rw [map_sub, add_mul, one_mul, map_add]
  simp only [S, coeff_mk, coeff_u_pow_mul_alt]
  rw [← mul_add, ← mul_sub]
  congr 1
  have h1 : sCoeff k n =
      (∑ j ∈ Finset.range (n + 1),
        ((if tri (j + 1) + k * (j + 1) = n then (1 : ℚ) else 0) -
         (if tri (j + 1) + k * (j + 1) + (j + 1) + 1 = n then (1 : ℚ) else 0))) +
      ((if 0 = n then (1 : ℚ) else 0) - (if 1 = n then (1 : ℚ) else 0)) := by
    rw [sCoeff_eq_sum_range (B := n + 2) (by omega), Finset.sum_range_succ']
    simp [tri_zero]
  have h2 : sCoeff (k + 1) n =
      (∑ j ∈ Finset.range (n + 1),
        ((if tri (j + 1) + (k + 1) * (j + 1) = n then (1 : ℚ) else 0) -
         (if tri (j + 1) + (k + 1) * (j + 1) + (j + 1) + 1 = n then (1 : ℚ) else 0))) +
      ((if 0 = n then (1 : ℚ) else 0) - (if 1 = n then (1 : ℚ) else 0)) := by
    rw [sCoeff_eq_sum_range (B := n + 2) (by omega), Finset.sum_range_succ']
    simp [tri_zero]
  have h3 : (if k + 1 ≤ n then sCoeff (k + 1) (n - (k + 1)) else 0) =
      ∑ j ∈ Finset.range (n + 1),
        ((if tri (j + 1) + k * (j + 1) = n then (1 : ℚ) else 0) -
         (if tri (j + 1) + (k + 1) * (j + 1) = n then (1 : ℚ) else 0)) := by
    by_cases hk : k + 1 ≤ n
    · rw [if_pos hk, sCoeff_eq_sum_range (B := n + 1) (by omega)]
      apply Finset.sum_congr rfl
      intro j _
      have ha : tri j + (k + 1) * j + (k + 1) = tri (j + 1) + k * (j + 1) := by
        rw [tri_succ]; ring
      have hb : tri j + (k + 1) * j + j + 1 + (k + 1) = tri (j + 1) + (k + 1) * (j + 1) := by
        rw [tri_succ]; ring
      rw [← ha, ← hb, ← ite_sub_eq_add _ (k + 1) n, ← ite_sub_eq_add _ (k + 1) n, if_pos hk, if_pos hk]
    · rw [if_neg hk]
      symm
      apply Finset.sum_eq_zero
      intro j _
      have ha : tri (j + 1) + k * (j + 1) ≠ n := by
        have := tri_ge (j + 1)
        have : k + 1 ≤ tri (j + 1) + k * (j + 1) := by nlinarith
        omega
      have hb : tri (j + 1) + (k + 1) * (j + 1) ≠ n := by
        have := tri_ge (j + 1)
        have : k + 1 ≤ tri (j + 1) + (k + 1) * (j + 1) := by nlinarith
        omega
      simp [ha, hb]
  have h4 : (if k + 3 ≤ n then sCoeff (k + 2) (n - (k + 3)) else 0) =
      ∑ j ∈ Finset.range (n + 1),
        ((if tri (j + 1) + k * (j + 1) + (j + 1) + 1 = n then (1 : ℚ) else 0) -
         (if tri (j + 1) + (k + 1) * (j + 1) + (j + 1) + 1 = n then (1 : ℚ) else 0)) := by
    by_cases hk : k + 3 ≤ n
    · rw [if_pos hk, sCoeff_eq_sum_range (B := n + 1) (by omega)]
      apply Finset.sum_congr rfl
      intro j _
      have ha : tri j + (k + 2) * j + (k + 3) = tri (j + 1) + k * (j + 1) + (j + 1) + 1 := by
        rw [tri_succ]; ring
      have hb : tri j + (k + 2) * j + j + 1 + (k + 3) =
          tri (j + 1) + (k + 1) * (j + 1) + (j + 1) + 1 := by
        rw [tri_succ]; ring
      rw [← ha, ← hb, ← ite_sub_eq_add _ (k + 3) n, ← ite_sub_eq_add _ (k + 3) n, if_pos hk, if_pos hk]
    · rw [if_neg hk]
      symm
      apply Finset.sum_eq_zero
      intro j _
      have ha : tri (j + 1) + k * (j + 1) + (j + 1) + 1 ≠ n := by
        have := tri_ge (j + 1)
        have : k + 3 ≤ tri (j + 1) + k * (j + 1) + (j + 1) + 1 := by nlinarith
        omega
      have hb : tri (j + 1) + (k + 1) * (j + 1) + (j + 1) + 1 ≠ n := by
        have := tri_ge (j + 1)
        have : k + 3 ≤ tri (j + 1) + (k + 1) * (j + 1) + (j + 1) + 1 := by nlinarith
        omega
      simp [ha, hb]
  rw [h1, h2, h3, h4]
  have hsum :
      (∑ j ∈ Finset.range (n + 1),
        ((if tri (j + 1) + (k + 1) * (j + 1) = n then (1 : ℚ) else 0) -
         (if tri (j + 1) + (k + 1) * (j + 1) + (j + 1) + 1 = n then (1 : ℚ) else 0))) +
      (∑ j ∈ Finset.range (n + 1),
        ((if tri (j + 1) + k * (j + 1) = n then (1 : ℚ) else 0) -
         (if tri (j + 1) + (k + 1) * (j + 1) = n then (1 : ℚ) else 0))) -
      (∑ j ∈ Finset.range (n + 1),
        ((if tri (j + 1) + k * (j + 1) + (j + 1) + 1 = n then (1 : ℚ) else 0) -
         (if tri (j + 1) + (k + 1) * (j + 1) + (j + 1) + 1 = n then (1 : ℚ) else 0))) =
      ∑ j ∈ Finset.range (n + 1),
        ((if tri (j + 1) + k * (j + 1) = n then (1 : ℚ) else 0) -
         (if tri (j + 1) + k * (j + 1) + (j + 1) + 1 = n then (1 : ℚ) else 0)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  linarith

private def tCoeff (n : ℕ) : ℚ :=
  ∑ m ∈ Finset.range (n + 1), if tri m = n then (1 : ℚ) else 0

private lemma tCoeff_eq_sum_range {n B : ℕ} (hB : n + 1 ≤ B) :
    tCoeff n = ∑ m ∈ Finset.range B, if tri m = n then (1 : ℚ) else 0 := by
  unfold tCoeff
  apply Finset.sum_subset (Finset.range_mono hB)
  intro m hm hnot
  simp only [Finset.mem_range] at hm hnot
  have htm : n < tri m := lt_of_lt_of_le (by omega) (tri_ge m)
  simp [Nat.ne_of_gt htm]

private noncomputable def T0 : PowerSeries ℚ :=
  PowerSeries.mk fun n => (-1 : ℚ) ^ n * tCoeff n

private lemma constantCoeff_T0 : constantCoeff T0 = 1 := by
  rw [← coeff_zero_eq_constantCoeff, T0, coeff_mk]
  unfold tCoeff
  rw [show (0 : ℕ) + 1 = 1 from rfl, Finset.range_one, Finset.sum_singleton]
  norm_num [tri]

private lemma one_sub_u_sq_S_one : 1 - u ^ 2 * S 1 = (1 - u) * T0 := by
  ext n
  rw [sub_mul, one_mul, map_sub, map_sub, coeff_one]
  have hu1 : u * T0 = u ^ 1 * T0 := by simp
  rw [hu1]
  simp only [S, T0, coeff_mk, coeff_u_pow_mul_alt]
  have h1 : (if n = 0 then (1 : ℚ) else 0) = (-1 : ℚ) ^ n * (if n = 0 then (1 : ℚ) else 0) := by
    split_ifs with hn
    · subst hn; simp
    · simp
  rw [h1, ← mul_sub, ← mul_sub]
  congr 1
  have ht1 : tCoeff n =
      (∑ j ∈ Finset.range n, if tri (j + 2) = n then (1 : ℚ) else 0) +
      (if 1 = n then (1 : ℚ) else 0) + (if 0 = n then (1 : ℚ) else 0) := by
    rw [tCoeff_eq_sum_range (B := n + 2) (by omega), Finset.sum_range_succ', Finset.sum_range_succ']
    have htri1 : tri 1 = 1 := rfl
    simp only [tri_zero, htri1]
    rfl
  have ht2 : (if 1 ≤ n then tCoeff (n - 1) else 0) =
      (∑ j ∈ Finset.range n, if tri (j + 1) + 1 = n then (1 : ℚ) else 0) +
      (if 1 = n then (1 : ℚ) else 0) := by
    have hbase : (if 1 ≤ n then tCoeff (n - 1) else 0) =
        ∑ m ∈ Finset.range (n + 1), if tri m + 1 = n then (1 : ℚ) else 0 := by
      by_cases hn : 1 ≤ n
      · rw [if_pos hn, tCoeff_eq_sum_range (B := n + 1) (by omega)]
        apply Finset.sum_congr rfl
        intro m _
        rw [← ite_sub_eq_add _ 1 n, if_pos hn]
      · rw [if_neg hn]
        symm
        apply Finset.sum_eq_zero
        intro m _
        have : tri m + 1 ≠ n := by omega
        simp [this]
    rw [hbase, Finset.sum_range_succ']
    simp [tri_zero]
  have hs : (if 2 ≤ n then sCoeff 1 (n - 2) else 0) =
      (∑ j ∈ Finset.range n, if tri (j + 1) + 1 = n then (1 : ℚ) else 0) -
      (∑ j ∈ Finset.range n, if tri (j + 2) = n then (1 : ℚ) else 0) := by
    rw [← Finset.sum_sub_distrib]
    by_cases hn : 2 ≤ n
    · rw [if_pos hn, sCoeff_eq_sum_range (B := n) (by omega)]
      apply Finset.sum_congr rfl
      intro j _
      have ha : tri j + 1 * j + 2 = tri (j + 1) + 1 := by rw [tri_succ]; ring
      have hb : tri j + 1 * j + j + 1 + 2 = tri (j + 2) := by
        rw [tri_succ, tri_succ]; ring
      rw [← ha, ← hb, ← ite_sub_eq_add _ 2 n, ← ite_sub_eq_add _ 2 n, if_pos hn, if_pos hn]
    · rw [if_neg hn]
      symm
      apply Finset.sum_eq_zero
      intro j _
      have ha : tri (j + 1) + 1 ≠ n := by
        have := tri_ge (j + 1)
        omega
      have hb : tri (j + 2) ≠ n := by
        have := tri_ge (j + 2)
        omega
      simp [ha, hb]
  rw [ht1, ht2, hs]
  have hzero : (if 0 = n then (1 : ℚ) else 0) = (if n = 0 then (1 : ℚ) else 0) := by
    simp [eq_comm]
  linarith

private lemma q_agree_S_ratio :
    ∀ d k, Agree (d + 1) (q (k + 1) d) (S k * (S (k + 1))⁻¹) := by
  intro d
  induction d with
  | zero =>
    intro k n hn
    have hn0 : n = 0 := by omega
    subst hn0
    simp only [q, coeff_zero_eq_constantCoeff, map_one, map_mul]
    rw [constantCoeff_S, constantCoeff_inv_of_cc (by rw [constantCoeff_S]; norm_num),
      constantCoeff_S]
    norm_num
  | succ d ih =>
    intro k
    have hcc1 : constantCoeff (S (k + 1)) ≠ 0 := by rw [constantCoeff_S]; norm_num
    have hcc2 : constantCoeff (S (k + 2)) ≠ 0 := by rw [constantCoeff_S]; norm_num
    have hccr : constantCoeff (S (k + 1) * (S (k + 2))⁻¹) ≠ 0 := by
      rw [map_mul, constantCoeff_inv_of_cc hcc2]
      simp [constantCoeff_S]
    have hinv : Agree (d + 1) (q (k + 2) d)⁻¹ (S (k + 2) * (S (k + 1))⁻¹) := by
      have h1 := agree_inv hccr (agree_symm (ih (k + 1)))
      have heq : (S (k + 1) * (S (k + 2))⁻¹)⁻¹ = S (k + 2) * (S (k + 1))⁻¹ := by
        have hmul : (S (k + 1) * (S (k + 2))⁻¹) * (S (k + 2) * (S (k + 1))⁻¹) = 1 := by
          calc (S (k + 1) * (S (k + 2))⁻¹) * (S (k + 2) * (S (k + 1))⁻¹)
              = S (k + 1) * ((S (k + 2))⁻¹ * S (k + 2)) * (S (k + 1))⁻¹ := by ring
            _ = S (k + 1) * 1 * (S (k + 1))⁻¹ := by rw [inv_mul_cancel_of_cc hcc2]
            _ = 1 := by rw [mul_one, mul_inv_cancel_of_cc hcc1]
        have hleft := congrArg (fun x => (S (k + 1) * (S (k + 2))⁻¹)⁻¹ * x) hmul
        rw [← mul_assoc, inv_mul_cancel_of_cc hccr, one_mul, mul_one] at hleft
        exact hleft.symm
      rw [heq] at h1
      exact agree_symm h1
    have hmul : Agree (d + 2) (u ^ (k + 3) * (q (k + 2) d)⁻¹)
        (u ^ (k + 3) * (S (k + 2) * (S (k + 1))⁻¹)) :=
      agree_mono (by omega) (agree_mul_u_pow (k + 3) hinv)
    have hsub : Agree (d + 2) (q (k + 1) (d + 1))
        (1 + u ^ (k + 1) - u ^ (k + 3) * (S (k + 2) * (S (k + 1))⁻¹)) := by
      simpa [q, u] using agree_sub (agree_refl (d + 2) (1 + u ^ (k + 1))) hmul
    have hrhs : 1 + u ^ (k + 1) - u ^ (k + 3) * (S (k + 2) * (S (k + 1))⁻¹) =
        S k * (S (k + 1))⁻¹ := by
      rw [S_rec k, sub_mul, mul_assoc, mul_inv_cancel_of_cc hcc1, mul_one, mul_assoc]
    rwa [hrhs] at hsub

private lemma constantCoeff_one_sub_u_mul_T0 : constantCoeff ((1 - u) * T0) ≠ 0 := by
  rw [map_mul, map_sub, map_one, constantCoeff_T0, u, map_neg, constantCoeff_X]
  norm_num

private lemma q0_inv_agree (n : ℕ) :
    Agree (n + 1) ((q 0 (n + 1) - 1)⁻¹) (((1 - u) * T0)⁻¹) := by
  have h1 : Agree (n + 1) (q 1 n) ((S 1)⁻¹) := by
    simpa [S_zero] using q_agree_S_ratio n 0
  have hcc1 : constantCoeff (S 1) ≠ 0 := by rw [constantCoeff_S]; norm_num
  have hcc1i : constantCoeff ((S 1)⁻¹) ≠ 0 := by
    rw [constantCoeff_inv_of_cc hcc1]
    simp [constantCoeff_S]
  have h2 : Agree (n + 1) ((q 1 n)⁻¹) (S 1) := by
    have hinv := agree_inv hcc1i (agree_symm h1)
    have hinv_inv : ((S 1)⁻¹)⁻¹ = S 1 := by
      have hmul : (S 1)⁻¹ * S 1 = 1 := inv_mul_cancel_of_cc hcc1
      have hleft := congrArg (fun x => ((S 1)⁻¹)⁻¹ * x) hmul
      rw [← mul_assoc, inv_mul_cancel_of_cc hcc1i, one_mul, mul_one] at hleft
      exact hleft.symm
    rw [hinv_inv] at hinv
    exact agree_symm hinv
  have h3 : Agree (n + 1) (q 0 (n + 1) - 1) ((1 - u) * T0) := by
    have hq0 : q 0 (n + 1) - 1 = 1 - u ^ 2 * (q 1 n)⁻¹ := by
      simp only [q, u, pow_zero]
      ring
    rw [hq0, ← one_sub_u_sq_S_one]
    exact agree_sub (agree_refl (n + 1) 1) (agree_mono (by omega) (agree_mul_u_pow 2 h2))
  exact agree_symm (agree_inv constantCoeff_one_sub_u_mul_T0 (agree_symm h3))

/-! ### Part 2: Generating function of `ways` -/

private noncomputable def W (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (ways k n : ℚ)

private lemma W_one : W 1 = 1 := by
  ext n
  simp [W, ways, coeff_one]

private lemma W_even_step (k : ℕ) (hk : 1 ≤ k) (he : (k + 1) % 2 = 0) :
    (1 - X ^ (k + 1)) * W (k + 1) = W k := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul]
  simp only [W, coeff_mk]
  have hk0 : k ≠ 0 := by omega
  have hrec : ∀ m, ways (k + 1) m =
      ∑ j ∈ Finset.range (m / (k + 1) + 1), ways k (m - j * (k + 1)) := by
    intro m
    simp [ways, hk0, he]
  by_cases hle : k + 1 ≤ n
  · rw [if_pos hle, hrec n, hrec (n - (k + 1))]
    have hdiv : n / (k + 1) = (n - (k + 1)) / (k + 1) + 1 := by
      rw [Nat.div_eq_sub_div (by omega) hle]
    rw [hdiv, Finset.sum_range_succ']
    simp only [zero_mul, Nat.sub_zero, Nat.cast_add, Nat.cast_sum]
    have hshift :
        ∑ j ∈ Finset.range ((n - (k + 1)) / (k + 1) + 1),
          (ways k (n - (j + 1) * (k + 1)) : ℚ) =
        ∑ j ∈ Finset.range ((n - (k + 1)) / (k + 1) + 1),
          (ways k (n - (k + 1) - j * (k + 1)) : ℚ) := by
      apply Finset.sum_congr rfl
      intro j _
      have : n - (j + 1) * (k + 1) = n - (k + 1) - j * (k + 1) := by
        rw [Nat.sub_sub, add_mul, one_mul, add_comm]
      rw [this]
    rw [hshift]
    ring
  · rw [if_neg hle, sub_zero, hrec n]
    have hdiv : n / (k + 1) = 0 := Nat.div_eq_of_lt (by omega)
    simp [hdiv]

private lemma W_odd_step (k : ℕ) (hk : 1 ≤ k) (ho : (k + 1) % 2 ≠ 0) :
    W (k + 1) = (1 + X ^ (k + 1)) * W k := by
  ext n
  rw [add_mul, one_mul, map_add, coeff_X_pow_mul]
  simp only [W, coeff_mk]
  have hk0 : k ≠ 0 := by omega
  simp [ways, hk0, ho]

private lemma ways_stable_step (k n : ℕ) (h : n ≤ k) : ways (k + 1) n = ways k n := by
  by_cases h1 : k + 1 = 1
  · simp [ways, h1]
  · by_cases he : (k + 1) % 2 = 0
    · simp only [ways, h1, ↓reduceIte, he]
      have hdiv : n / (k + 1) = 0 := Nat.div_eq_of_lt (by omega)
      simp [hdiv]
    · simp only [ways, h1, ↓reduceIte, he]
      rw [if_neg (by omega), add_zero]

private lemma ways_eq_a {k n : ℕ} (h : n ≤ k) : ways k n = a n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, ways_stable_step _ _ (by omega), ih]

private noncomputable def P_even (N : ℕ) : PowerSeries ℚ :=
  ∏ j ∈ Finset.Icc 1 N, (1 - u ^ (2 * j))

private noncomputable def P_odd (N : ℕ) : PowerSeries ℚ :=
  ∏ j ∈ Finset.Icc 1 N, (1 - u ^ (2 * j + 1))

private lemma constantCoeff_P_even (N : ℕ) : constantCoeff (P_even N) = 1 := by
  unfold P_even
  rw [map_prod]
  apply Finset.prod_eq_one
  intro j hj
  simp only [Finset.mem_Icc] at hj
  rw [map_sub, map_one, constantCoeff_u_pow _ (by omega), sub_zero]

private lemma constantCoeff_P_odd (N : ℕ) : constantCoeff (P_odd N) = 1 := by
  unfold P_odd
  rw [map_prod]
  apply Finset.prod_eq_one
  intro j hj
  simp only [Finset.mem_Icc] at hj
  rw [map_sub, map_one, constantCoeff_u_pow _ (by omega), sub_zero]

private lemma u_pow_even (j : ℕ) : u ^ (2 * j) = X ^ (2 * j) := by
  rw [u_pow_eq, pow_mul, neg_one_sq, one_pow, map_one, one_mul]

private lemma u_pow_odd (j : ℕ) : -u ^ (2 * j + 1) = X ^ (2 * j + 1) := by
  rw [pow_succ, u_pow_even, u, mul_neg, neg_neg, ← pow_succ]

private lemma P_even_mul_W (N : ℕ) : P_even N * W (2 * N + 1) = P_odd N := by
  induction N with
  | zero => simp [P_even, P_odd, W_one]
  | succ N ih =>
    have hpe : P_even (N + 1) = P_even N * (1 - X ^ (2 * N + 2)) := by
      unfold P_even
      rw [Finset.prod_Icc_succ_top (by omega), show 2 * (N + 1) = 2 * N + 2 by ring,
        ← show 2 * (N + 1) = 2 * N + 2 by ring, u_pow_even]
    have hpo : P_odd (N + 1) = P_odd N * (1 + X ^ (2 * N + 3)) := by
      unfold P_odd
      rw [Finset.prod_Icc_succ_top (by omega)]
      have : 1 - u ^ (2 * (N + 1) + 1) = 1 + X ^ (2 * N + 3) := by
        rw [sub_eq_add_neg, u_pow_odd]
        ring_nf
      rw [this]
    have hodd : W (2 * (N + 1) + 1) = (1 + X ^ (2 * N + 3)) * W (2 * N + 2) := by
      simpa [show 2 * (N + 1) + 1 = (2 * N + 2) + 1 by ring] using
        W_odd_step (2 * N + 2) (by omega) (by omega)
    have heven : (1 - X ^ (2 * N + 2)) * W (2 * N + 2) = W (2 * N + 1) := by
      simpa [show 2 * N + 2 = (2 * N + 1) + 1 by ring] using
        W_even_step (2 * N + 1) (by omega) (by omega)
    rw [hpe, hpo, hodd]
    calc P_even N * (1 - X ^ (2 * N + 2)) * ((1 + X ^ (2 * N + 3)) * W (2 * N + 2))
        = P_even N * ((1 - X ^ (2 * N + 2)) * W (2 * N + 2)) * (1 + X ^ (2 * N + 3)) := by ring
      _ = P_even N * W (2 * N + 1) * (1 + X ^ (2 * N + 3)) := by rw [heven]
      _ = P_odd N * (1 + X ^ (2 * N + 3)) := by rw [ih]

/-! ### Part 3: Gauss triangular number identity via finite q-binomials -/

private noncomputable def qbinom : ℕ → ℕ → PowerSeries ℚ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => qbinom n (k + 1) + u ^ (n - k) * qbinom n k

private lemma qbinom_of_lt {n k : ℕ} (h : n < k) : qbinom n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [qbinom, ih (by omega), ih (by omega), mul_zero, add_zero]

private lemma qbinom_self (n : ℕ) : qbinom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [qbinom, qbinom_of_lt (Nat.lt_succ_self n), ih]

private lemma qbinom_pascal2 (n k : ℕ) :
    qbinom (n + 1) (k + 1) = u ^ (k + 1) * qbinom n (k + 1) + qbinom n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [qbinom]
    | succ k => simp [qbinom]
  | succ n ih =>
    cases k with
    | zero =>
      have hl : qbinom (n + 2) 1 = qbinom (n + 1) 1 + u ^ (n + 1) * qbinom (n + 1) 0 := rfl
      have hr : qbinom (n + 1) 1 = qbinom n 1 + u ^ n * qbinom n 0 := rfl
      calc qbinom (n + 2) 1
          = qbinom (n + 1) 1 + u ^ (n + 1) * qbinom (n + 1) 0 := hl
        _ = (u ^ 1 * qbinom n 1 + qbinom n 0) + u ^ (n + 1) * 1 := by
            rw [ih 0]; rfl
        _ = u ^ 1 * (qbinom n 1 + u ^ n * 1) + 1 := by
            simp only [qbinom, pow_one]; ring
        _ = u ^ 1 * qbinom (n + 1) 1 + qbinom (n + 1) 0 := by
            rw [hr]; simp [qbinom]
    | succ k =>
      by_cases hkn : k ≤ n
      · have hl : qbinom (n + 2) (k + 2) =
            qbinom (n + 1) (k + 2) + u ^ (n - k) * qbinom (n + 1) (k + 1) := by
          simp [qbinom]
        have hr1 : qbinom (n + 1) (k + 2) =
            qbinom n (k + 2) + u ^ (n - (k + 1)) * qbinom n (k + 1) := by
          simp [qbinom]
        have hr2 : qbinom (n + 1) (k + 1) =
            qbinom n (k + 1) + u ^ (n - k) * qbinom n k := by
          simp [qbinom]
        by_cases hlt : k < n
        · have hexp : u ^ (n - k) * u ^ (k + 1) = u ^ (k + 2) * u ^ (n - (k + 1)) := by
            rw [← pow_add, ← pow_add]
            congr 1
            omega
          calc qbinom (n + 2) (k + 2)
              = qbinom (n + 1) (k + 2) + u ^ (n - k) * qbinom (n + 1) (k + 1) := hl
            _ = (u ^ (k + 2) * qbinom n (k + 2) + qbinom n (k + 1)) +
                u ^ (n - k) * (u ^ (k + 1) * qbinom n (k + 1) + qbinom n k) := by
                  rw [ih (k + 1), ih k]
            _ = u ^ (k + 2) * qbinom n (k + 2) + (u ^ (n - k) * u ^ (k + 1)) * qbinom n (k + 1) +
                (qbinom n (k + 1) + u ^ (n - k) * qbinom n k) := by ring
            _ = u ^ (k + 2) * (qbinom n (k + 2) + u ^ (n - (k + 1)) * qbinom n (k + 1)) +
                (qbinom n (k + 1) + u ^ (n - k) * qbinom n k) := by rw [hexp]; ring
            _ = u ^ (k + 2) * qbinom (n + 1) (k + 2) + qbinom (n + 1) (k + 1) := by
                  rw [← hr1, ← hr2]
        · have heq : k = n := by omega
          subst heq
          simp [qbinom_self, qbinom_of_lt (by omega : k + 1 < k + 2)]
      · simp [qbinom_of_lt (by omega : n + 2 < k + 2),
          qbinom_of_lt (by omega : n + 1 < k + 2), qbinom_of_lt (by omega : n + 1 < k + 1)]

private noncomputable def qfac (m : ℕ) : PowerSeries ℚ :=
  ∏ k ∈ Finset.Icc 1 m, (1 - u ^ k)

private lemma constantCoeff_qfac (m : ℕ) : constantCoeff (qfac m) = 1 := by
  unfold qfac
  rw [map_prod]
  apply Finset.prod_eq_one
  intro k hk
  simp only [Finset.mem_Icc] at hk
  rw [map_sub, map_one, constantCoeff_u_pow _ (by omega), sub_zero]

private lemma qfac_succ (m : ℕ) : qfac (m + 1) = qfac m * (1 - u ^ (m + 1)) := by
  unfold qfac
  rw [Finset.prod_Icc_succ_top (by omega)]

private lemma qbinom_mul_qfac (n k : ℕ) (h : k ≤ n) :
    qbinom n k * qfac k * qfac (n - k) = qfac n := by
  induction n generalizing k with
  | zero =>
    have hk : k = 0 := by omega
    subst hk
    simp [qbinom, qfac]
  | succ n ih =>
    cases k with
    | zero => simp [qbinom, qfac]
    | succ k =>
      by_cases hkn : k = n
      · subst hkn
        simp [qbinom_self, qfac]
      · have hle1 : k + 1 ≤ n := by omega
        have hle2 : k ≤ n := by omega
        have hsub : n - k = (n - (k + 1)) + 1 := by omega
        rw [Nat.succ_sub_succ_eq_sub, qbinom, add_mul, add_mul]
        have t1 : qbinom n (k + 1) * qfac (k + 1) * qfac (n - k) =
            (1 - u ^ (n - k)) * qfac n := by
          rw [hsub, qfac_succ (n - (k + 1)), ← mul_assoc, ih (k + 1) hle1]
          rw [← hsub]
          ring
        have t2 : u ^ (n - k) * qbinom n k * qfac (k + 1) * qfac (n - k) =
            u ^ (n - k) * (1 - u ^ (k + 1)) * qfac n := by
          rw [qfac_succ k]
          calc u ^ (n - k) * qbinom n k * (qfac k * (1 - u ^ (k + 1))) * qfac (n - k)
              = u ^ (n - k) * (1 - u ^ (k + 1)) * (qbinom n k * qfac k * qfac (n - k)) := by ring
            _ = u ^ (n - k) * (1 - u ^ (k + 1)) * qfac n := by rw [ih k hle2]
        rw [t1, t2, qfac_succ n]
        have hexp : u ^ (n - k) * u ^ (k + 1) = u ^ (n + 1) := by
          rw [← pow_add]
          congr 1
          omega
        calc (1 - u ^ (n - k)) * qfac n + u ^ (n - k) * (1 - u ^ (k + 1)) * qfac n
            = (1 - u ^ (n - k) * u ^ (k + 1)) * qfac n := by ring
          _ = qfac n * (1 - u ^ (n + 1)) := by rw [hexp]; ring

private def triShift (M j : ℕ) : ℕ :=
  if M ≤ j then (j - M) * (j - M - 1) / 2 else (M - j) * (M - j + 1) / 2

private lemma triShift_succ_succ (M j : ℕ) : triShift (M + 1) (j + 1) = triShift M j := by
  unfold triShift
  by_cases h : M ≤ j
  · rw [if_pos (by omega), if_pos h]
    have : j + 1 - (M + 1) = j - M := by omega
    rw [this]
  · rw [if_neg (by omega), if_neg h]
    have : M + 1 - (j + 1) = M - j := by omega
    rw [this]

private lemma triShift_add_M_add_one (M j : ℕ) :
    triShift M (j + 1) + M + 1 = triShift M j + (j + 1) := by
  unfold triShift
  by_cases h1 : M ≤ j
  · rw [if_pos (by omega), if_pos h1]
    set m := j - M
    have hm : j + 1 - M = m + 1 := by omega
    rw [hm]
    have htri : (m + 1) * m / 2 = m * (m - 1) / 2 + m := by
      cases m with
      | zero => simp
      | succ m =>
        have : (m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
        rw [this, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
        simp
    have hsub1 : m + 1 - 1 = m := by omega
    rw [hsub1, htri]
    omega
  · by_cases h2 : M ≤ j + 1
    · have hjeq : j + 1 = M := by omega
      rw [if_pos h2, if_neg h1, hjeq]
      have : M - j = 1 := by omega
      rw [this]
      simp
      omega
    · rw [if_neg h2, if_neg h1]
      set m := M - (j + 1)
      have hm : M - j = m + 1 := by omega
      rw [hm]
      have htri : (m + 1) * (m + 2) / 2 = m * (m + 1) / 2 + m + 1 := by
        have := tri_succ m
        unfold tri at this
        exact this
      rw [htri]
      omega

private lemma triShift_zero_succ (M : ℕ) :
    triShift (M + 1) 0 = triShift M 0 + M + 1 := by
  unfold triShift
  rw [if_neg (by omega)]
  cases M with
  | zero => simp
  | succ M =>
    rw [if_neg (by omega)]
    simpa [tri] using tri_succ (M + 1)

private lemma triShift_pascal1 (M j : ℕ) (hj : j ≤ 2 * M + 1) :
    triShift (M + 1) j + M = triShift (M + 1) (j + 1) + (2 * M + 1 - j) := by
  have h := triShift_add_M_add_one (M + 1) j
  omega

private lemma finite_jacobi_poly (M : ℕ) :
    (∏ k ∈ Finset.range M,
      (1 + Polynomial.C (u ^ k) * Polynomial.X) * (Polynomial.X + Polynomial.C (u ^ (k + 1)))) =
    ∑ j ∈ Finset.range (2 * M + 1),
      Polynomial.C (u ^ triShift M j * qbinom (2 * M) j) * Polynomial.X ^ j := by
  induction M with
  | zero => simp [triShift, qbinom]
  | succ M ih =>
    rw [Finset.prod_range_succ, ih]
    set P : Polynomial (PowerSeries ℚ) :=
      ∑ j ∈ Finset.range (2 * M + 1),
        Polynomial.C (u ^ triShift M j * qbinom (2 * M) j) * Polynomial.X ^ j
    set Q : Polynomial (PowerSeries ℚ) :=
      ∑ j ∈ Finset.range (2 * M + 2),
        Polynomial.C (u ^ triShift (M + 1) j * qbinom (2 * M + 1) j) * Polynomial.X ^ j
    have hcoeffP : ∀ i, P.coeff i =
        if i < 2 * M + 1 then u ^ triShift M i * qbinom (2 * M) i else 0 := by
      intro i
      dsimp only [P]
      rw [Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq]
      simp [Finset.mem_range]
    have hcoeffQ : ∀ i, Q.coeff i =
        if i < 2 * M + 2 then u ^ triShift (M + 1) i * qbinom (2 * M + 1) i else 0 := by
      intro i
      dsimp only [Q]
      rw [Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq]
      simp [Finset.mem_range]
    have hstep1 : P * (Polynomial.X + Polynomial.C (u ^ (M + 1))) = Q := by
      apply Polynomial.ext
      intro j
      rw [mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C, hcoeffQ]
      cases j with
      | zero =>
        rw [Polynomial.coeff_mul_X_zero, zero_add, hcoeffP]
        simp only [Nat.zero_lt_succ, ↓reduceIte, qbinom, mul_one]
        rw [triShift_zero_succ, pow_add, pow_add]
        ring
      | succ j =>
        rw [Polynomial.coeff_mul_X, hcoeffP, hcoeffP]
        by_cases hj : j + 1 < 2 * M + 2
        · rw [if_pos hj, if_pos (by omega : j < 2 * M + 1)]
          by_cases hj2 : j + 1 < 2 * M + 1
          · rw [if_pos hj2, qbinom_pascal2, triShift_succ_succ]
            have hexp : u ^ triShift M (j + 1) * u ^ (M + 1) =
                u ^ triShift M j * u ^ (j + 1) := by
              rw [← pow_add, ← pow_add]
              congr 1
              have := triShift_add_M_add_one M j
              omega
            calc u ^ triShift M j * qbinom (2 * M) j +
                  u ^ triShift M (j + 1) * qbinom (2 * M) (j + 1) * u ^ (M + 1)
                = u ^ triShift M j * qbinom (2 * M) j +
                  (u ^ triShift M (j + 1) * u ^ (M + 1)) * qbinom (2 * M) (j + 1) := by ring
              _ = u ^ triShift M j * (u ^ (j + 1) * qbinom (2 * M) (j + 1) +
                  qbinom (2 * M) j) := by rw [hexp]; ring
          · have hjeq : j = 2 * M := by omega
            subst hjeq
            rw [if_neg hj2, zero_mul, add_zero, triShift_succ_succ, qbinom_self, qbinom_self]
        · rw [if_neg hj, if_neg (by omega : ¬ j < 2 * M + 1), if_neg (by omega : ¬ j + 1 < 2 * M + 1)]
          simp
    have hstep2 : Q * (1 + Polynomial.C (u ^ M) * Polynomial.X) =
        ∑ j ∈ Finset.range (2 * (M + 1) + 1),
          Polynomial.C (u ^ triShift (M + 1) j * qbinom (2 * (M + 1)) j) * Polynomial.X ^ j := by
      apply Polynomial.ext
      intro j
      rw [mul_add, mul_one, Polynomial.coeff_add]
      have hmulCX : (Q * (Polynomial.C (u ^ M) * Polynomial.X)).coeff j =
          (Q * Polynomial.X).coeff j * u ^ M := by
        have : Q * (Polynomial.C (u ^ M) * Polynomial.X) =
            (Q * Polynomial.X) * Polynomial.C (u ^ M) := by ring
        rw [this, Polynomial.coeff_mul_C]
      rw [hmulCX]
      have hcoeffR : (∑ i ∈ Finset.range (2 * (M + 1) + 1),
          Polynomial.C (u ^ triShift (M + 1) i * qbinom (2 * (M + 1)) i) * Polynomial.X ^ i).coeff j =
          if j < 2 * M + 3 then u ^ triShift (M + 1) j * qbinom (2 * M + 2) j else 0 := by
        rw [Polynomial.finsetSum_coeff]
        simp only [Polynomial.coeff_C_mul_X_pow]
        rw [Finset.sum_ite_eq]
        simp only [Finset.mem_range, show 2 * (M + 1) = 2 * M + 2 by ring]
      rw [hcoeffR]
      cases j with
      | zero =>
        rw [Polynomial.coeff_mul_X_zero, zero_mul, add_zero, hcoeffQ]
        simp [qbinom]
      | succ j =>
        rw [Polynomial.coeff_mul_X, hcoeffQ, hcoeffQ]
        by_cases hj : j + 1 < 2 * M + 3
        · rw [if_pos hj, if_pos (by omega : j < 2 * M + 2)]
          by_cases hj2 : j + 1 < 2 * M + 2
          · rw [if_pos hj2, show 2 * M + 2 = (2 * M + 1) + 1 by ring, qbinom]
            have hexp : u ^ triShift (M + 1) j * u ^ M =
                u ^ triShift (M + 1) (j + 1) * u ^ (2 * M + 1 - j) := by
              rw [← pow_add, ← pow_add]
              congr 1
              exact triShift_pascal1 M j (by omega)
            calc u ^ triShift (M + 1) (j + 1) * qbinom (2 * M + 1) (j + 1) +
                  u ^ triShift (M + 1) j * qbinom (2 * M + 1) j * u ^ M
                = u ^ triShift (M + 1) (j + 1) * qbinom (2 * M + 1) (j + 1) +
                  (u ^ triShift (M + 1) j * u ^ M) * qbinom (2 * M + 1) j := by ring
              _ = u ^ triShift (M + 1) (j + 1) *
                  (qbinom (2 * M + 1) (j + 1) + u ^ (2 * M + 1 - j) * qbinom (2 * M + 1) j) := by
                rw [hexp]; ring
          · have hjeq : j = 2 * M + 1 := by omega
            subst hjeq
            rw [if_neg hj2, zero_add, qbinom_self, qbinom_self, mul_one, mul_one]
            have hexp := triShift_pascal1 M (2 * M + 1) (le_refl _)
            simp only [Nat.sub_self, add_zero] at hexp
            rw [← pow_add, hexp]
        · rw [if_neg hj, if_neg (by omega : ¬ j + 1 < 2 * M + 2), if_neg (by omega : ¬ j < 2 * M + 2)]
          simp
    calc P * ((1 + Polynomial.C (u ^ M) * Polynomial.X) * (Polynomial.X + Polynomial.C (u ^ (M + 1))))
        = (P * (Polynomial.X + Polynomial.C (u ^ (M + 1)))) *
          (1 + Polynomial.C (u ^ M) * Polynomial.X) := by ring
      _ = Q * (1 + Polynomial.C (u ^ M) * Polynomial.X) := by rw [hstep1]
      _ = _ := hstep2

private lemma finite_jacobi_eval (M : ℕ) :
    (∏ k ∈ Finset.range M, (1 + u ^ k) * (1 + u ^ (k + 1))) =
    ∑ j ∈ Finset.range (2 * M + 1), u ^ triShift M j * qbinom (2 * M) j := by
  have h := congrArg (Polynomial.eval (1 : PowerSeries ℚ)) (finite_jacobi_poly M)
  simpa [Polynomial.eval_prod, Polynomial.eval_finsetSum] using h

private lemma agree_one_add_u_pow {N r : ℕ} (h : N ≤ r) : Agree N (1 + u ^ r) 1 := by
  simpa using agree_add (agree_refl N 1) (agree_mono h (agree_u_pow_zero r 1))

private lemma agree_one_sub_u_pow {N r : ℕ} (h : N ≤ r) : Agree N (1 - u ^ r) 1 := by
  simpa using agree_sub (agree_refl N 1) (agree_mono h (agree_u_pow_zero r 1))

private lemma agree_prod_Icc_tail {N A B : ℕ} (f : ℕ → PowerSeries ℚ)
    (hAB : A ≤ B) (hf : ∀ k, A < k → k ≤ B → Agree N (f k) 1) :
    Agree N (∏ k ∈ Finset.Icc 1 B, f k) (∏ k ∈ Finset.Icc 1 A, f k) := by
  induction B with
  | zero =>
    have hA : A = 0 := by omega
    subst hA
    exact agree_refl N _
  | succ B ih =>
    by_cases h : A = B + 1
    · subst h
      exact agree_refl N _
    · rw [Finset.prod_Icc_succ_top (by omega)]
      have h1 := ih (by omega) (fun k hk1 hk2 => hf k hk1 (by omega))
      have h2 := hf (B + 1) (by omega) (le_refl _)
      simpa using agree_mul h1 h2

private lemma agree_qfac {N A B : ℕ} (hA : N ≤ A) (hB : N ≤ B) :
    Agree N (qfac A) (qfac B) := by
  have h1 : Agree N (qfac A) (qfac N) :=
    agree_prod_Icc_tail (fun k => 1 - u ^ k) hA (fun k hk _ => agree_one_sub_u_pow (by omega))
  have h2 : Agree N (qfac B) (qfac N) :=
    agree_prod_Icc_tail (fun k => 1 - u ^ k) hB (fun k hk _ => agree_one_sub_u_pow (by omega))
  exact agree_trans h1 (agree_symm h2)

private lemma qfac_two_mul_split (R : ℕ) :
    qfac (2 * (R + 1)) = P_even (R + 1) * ((1 - u) * P_odd R) := by
  induction R with
  | zero =>
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    simp only [Nat.zero_add, mul_one, qfac, P_even, P_odd, Finset.Icc_self, Finset.prod_singleton,
      Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0), Finset.prod_empty, mul_one]
    rw [hIcc, Finset.prod_pair (by decide), pow_one, mul_comm]
  | succ R ih =>
    have h2 : 2 * (R + 2) = 2 * (R + 1) + 2 := by ring
    rw [h2, qfac_succ, qfac_succ, ih]
    have hpe : P_even (R + 2) = P_even (R + 1) * (1 - u ^ (2 * (R + 1) + 2)) := by
      unfold P_even
      rw [Finset.prod_Icc_succ_top (by omega)]
      rfl
    have hpo : P_odd (R + 1) = P_odd R * (1 - u ^ (2 * (R + 1) + 1)) := by
      unfold P_odd
      rw [Finset.prod_Icc_succ_top (by omega)]
    rw [hpe, hpo]
    ring

private lemma euler_odd_distinct (n M : ℕ) (hM : n + 2 ≤ M) :
    Agree (n + 1) (((1 - u) * P_odd M) * ∏ k ∈ Finset.Icc 1 (M - 1), (1 + u ^ k)) 1 := by
  set R := n + 1
  have h1 : qfac (2 * (R + 1)) * ∏ k ∈ Finset.Icc 1 (2 * (R + 1)), (1 + u ^ k) =
      P_even (2 * (R + 1)) := by
    unfold qfac P_even
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro k _
    rw [pow_mul', sq]
    ring
  rw [qfac_two_mul_split R] at h1
  have hpe : Agree (n + 1) (P_even (2 * (R + 1))) (P_even (R + 1)) :=
    agree_prod_Icc_tail (fun j => 1 - u ^ (2 * j)) (by omega)
      (fun j hj _ => agree_one_sub_u_pow (by omega))
  have hpo : Agree (n + 1) ((1 - u) * P_odd M) ((1 - u) * P_odd R) := by
    have htail : Agree (n + 1) (P_odd M) (P_odd R) :=
      agree_prod_Icc_tail (fun j => 1 - u ^ (2 * j + 1)) (by omega)
        (fun j hj _ => agree_one_sub_u_pow (by omega))
    exact agree_mul (agree_refl _ _) htail
  have hplus : Agree (n + 1) (∏ k ∈ Finset.Icc 1 (M - 1), (1 + u ^ k))
      (∏ k ∈ Finset.Icc 1 (2 * (R + 1)), (1 + u ^ k)) := by
    have hA : Agree (n + 1) (∏ k ∈ Finset.Icc 1 (M - 1), (1 + u ^ k))
        (∏ k ∈ Finset.Icc 1 (n + 1), (1 + u ^ k)) :=
      agree_prod_Icc_tail (fun k => 1 + u ^ k) (by omega)
        (fun k hk _ => agree_one_add_u_pow (by omega))
    have hB : Agree (n + 1) (∏ k ∈ Finset.Icc 1 (2 * (R + 1)), (1 + u ^ k))
        (∏ k ∈ Finset.Icc 1 (n + 1), (1 + u ^ k)) :=
      agree_prod_Icc_tail (fun k => 1 + u ^ k) (by omega)
        (fun k hk _ => agree_one_add_u_pow (by omega))
    exact agree_trans hA (agree_symm hB)
  have hmul : Agree (n + 1)
      (P_even (R + 1) * (((1 - u) * P_odd M) * ∏ k ∈ Finset.Icc 1 (M - 1), (1 + u ^ k)))
      (P_even (R + 1) * 1) := by
    have hstep1 : Agree (n + 1)
        (P_even (R + 1) * (((1 - u) * P_odd M) * ∏ k ∈ Finset.Icc 1 (M - 1), (1 + u ^ k)))
        (P_even (R + 1) * (((1 - u) * P_odd R) * ∏ k ∈ Finset.Icc 1 (2 * (R + 1)), (1 + u ^ k))) :=
      agree_mul (agree_refl _ _) (agree_mul hpo hplus)
    have hstep2 :
        P_even (R + 1) * (((1 - u) * P_odd R) * ∏ k ∈ Finset.Icc 1 (2 * (R + 1)), (1 + u ^ k)) =
        P_even (2 * (R + 1)) := by
      rw [← mul_assoc, h1]
    rw [hstep2] at hstep1
    simpa [mul_one] using agree_trans hstep1 hpe
  exact agree_cancel_left (by rw [constantCoeff_P_even]; norm_num) hmul

private lemma agree_sum_tri (n R : ℕ) (hR : n + 1 ≤ R) :
    Agree (n + 1) (∑ m ∈ Finset.range R, u ^ tri m) T0 := by
  intro k hk
  rw [map_sum, T0, coeff_mk, tCoeff_eq_sum_range (B := R) (by omega), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [coeff_u_pow]
  split_ifs with h
  · subst h; ring
  · ring

private lemma sum_triShift_eq (M : ℕ) :
    (∑ j ∈ Finset.range (2 * M + 1), u ^ triShift M j) =
    (∑ m ∈ Finset.range (M + 1), u ^ tri m) + (∑ m ∈ Finset.range M, u ^ tri m) := by
  have hsplit : 2 * M + 1 = (M + 1) + M := by omega
  rw [hsplit, Finset.sum_range_add]
  congr 1
  · rw [← Finset.sum_range_reflect (fun m => u ^ tri m) (M + 1)]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Finset.mem_range] at hj
    have hsub : M + 1 - 1 - j = M - j := by omega
    rw [hsub]
    unfold triShift tri
    by_cases h : M ≤ j
    · have hjeq : j = M := by omega
      subst hjeq
      simp
    · rw [if_neg h]
  · apply Finset.sum_congr rfl
    intro m _
    unfold triShift tri
    rw [if_pos (by omega : M ≤ M + 1 + m)]
    have h1 : M + 1 + m - M = m + 1 := by omega
    have h2 : m + 1 - 1 = m := by omega
    rw [h1, h2, mul_comm]

private lemma gauss_triangular_agree (n : ℕ) :
    Agree (n + 1) (P_even (2 * n + 4)) (((1 - u) * T0) * P_odd (2 * n + 4)) := by
  set M := 2 * n + 4
  have hjac := congrArg (fun x => x * qfac M * ((1 - u) * P_odd M)) (finite_jacobi_eval M)
  have hlhs_eq :
      (∏ k ∈ Finset.range M, (1 + u ^ k) * (1 + u ^ (k + 1))) * qfac M * ((1 - u) * P_odd M) =
      2 * P_even M * (((1 - u) * P_odd M) * ∏ k ∈ Finset.Icc 1 (M - 1), (1 + u ^ k)) := by
    rw [Finset.prod_mul_distrib]
    have hfirst : ∏ k ∈ Finset.range M, (1 + u ^ k) =
        2 * ∏ k ∈ Finset.Icc 1 (M - 1), (1 + u ^ k) := by
      have hMpos : M = (M - 1) + 1 := by omega
      rw [hMpos, Finset.prod_range_succ']
      simp only [pow_zero]
      have h2 : (1 : PowerSeries ℚ) + 1 = 2 := by ring
      rw [h2, mul_comm]
      congr 1
      refine Finset.prod_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢
        omega
      · intro k1 _ k2 _ h; omega
      · intro k hk
        simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢
        exact ⟨k - 1, by omega, by omega⟩
      · intro k _; rfl
    have hsecond : (∏ k ∈ Finset.range M, (1 + u ^ (k + 1))) * qfac M = P_even M := by
      have hbij : ∏ k ∈ Finset.range M, (1 + u ^ (k + 1)) =
          ∏ k ∈ Finset.Icc 1 M, (1 + u ^ k) := by
        refine Finset.prod_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢
          omega
        · intro k1 _ k2 _ h; omega
        · intro k hk
          simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢
          exact ⟨k - 1, by omega, by omega⟩
        · intro k _; rfl
      rw [hbij]
      unfold qfac P_even
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro k _
      rw [pow_mul', sq]
      ring
    calc (∏ k ∈ Finset.range M, (1 + u ^ k)) * (∏ k ∈ Finset.range M, (1 + u ^ (k + 1))) *
            qfac M * ((1 - u) * P_odd M)
        = (∏ k ∈ Finset.range M, (1 + u ^ k)) *
            ((∏ k ∈ Finset.range M, (1 + u ^ (k + 1))) * qfac M) * ((1 - u) * P_odd M) := by ring
      _ = (2 * ∏ k ∈ Finset.Icc 1 (M - 1), (1 + u ^ k)) * P_even M * ((1 - u) * P_odd M) := by
            rw [hfirst, hsecond]
      _ = 2 * P_even M * (((1 - u) * P_odd M) * ∏ k ∈ Finset.Icc 1 (M - 1), (1 + u ^ k)) := by
            ring
  have hlhs_agree : Agree (n + 1)
      ((∏ k ∈ Finset.range M, (1 + u ^ k) * (1 + u ^ (k + 1))) * qfac M * ((1 - u) * P_odd M))
      (2 * P_even M) := by
    rw [hlhs_eq]
    simpa [mul_one] using agree_mul (agree_refl (n + 1) (2 * P_even M))
      (euler_odd_distinct n M (by omega))
  have hrhs_sum : Agree (n + 1)
      ((∑ j ∈ Finset.range (2 * M + 1), u ^ triShift M j * qbinom (2 * M) j) * qfac M)
      (2 * T0) := by
    rw [Finset.sum_mul]
    have hterm : Agree (n + 1)
        (∑ j ∈ Finset.range (2 * M + 1), u ^ triShift M j * qbinom (2 * M) j * qfac M)
        (∑ j ∈ Finset.range (2 * M + 1), u ^ triShift M j) := by
      apply agree_sum
      intro j hj
      simp only [Finset.mem_range] at hj
      by_cases hts : n + 1 ≤ triShift M j
      · have h1 : Agree (n + 1) (u ^ triShift M j * (qbinom (2 * M) j * qfac M)) 0 :=
          agree_mono hts (agree_u_pow_zero _ _)
        have h2 : Agree (n + 1) (u ^ triShift M j * 1) 0 :=
          agree_mono hts (agree_u_pow_zero _ _)
        rw [mul_assoc]
        exact agree_trans h1 (agree_symm (by simpa using h2))
      · have hj_ge : n + 1 ≤ j := by
          unfold triShift at hts
          by_cases hMj : M ≤ j
          · omega
          · rw [if_neg hMj] at hts
            have htri := tri_ge (M - j)
            unfold tri at htri
            omega
        have h2Mj_ge : n + 1 ≤ 2 * M - j := by
          unfold triShift at hts
          by_cases hMj : M ≤ j
          · rw [if_pos hMj] at hts
            set m := j - M
            have htri : m - 1 ≤ m * (m - 1) / 2 := by
              cases m with
              | zero => simp
              | succ m =>
                have := tri_ge m
                unfold tri at this
                rw [mul_comm]
                simpa using this
            omega
          · omega
        have hqf := qbinom_mul_qfac (2 * M) j (by omega)
        have hq1 : Agree (n + 1) (qfac j) (qfac M) := agree_qfac hj_ge (by omega)
        have hq2 : Agree (n + 1) (qfac (2 * M - j)) (qfac (n + 1)) := agree_qfac h2Mj_ge (le_refl _)
        have hq3 : Agree (n + 1) (qfac (2 * M)) (qfac (n + 1)) := agree_qfac (by omega) (le_refl _)
        have hqb : Agree (n + 1) (qfac (n + 1) * (qbinom (2 * M) j * qfac M)) (qfac (n + 1) * 1) := by
          have ha : Agree (n + 1)
              (qbinom (2 * M) j * qfac j * qfac (2 * M - j))
              (qbinom (2 * M) j * qfac M * qfac (n + 1)) :=
            agree_mul (agree_mul (agree_refl _ _) hq1) hq2
          rw [hqf] at ha
          have hb := agree_trans (agree_symm ha) hq3
          simpa [mul_comm, mul_assoc] using hb
        have hqb1 : Agree (n + 1) (qbinom (2 * M) j * qfac M) 1 :=
          agree_cancel_left (by rw [constantCoeff_qfac]; norm_num) hqb
        rw [mul_assoc]
        simpa [mul_one] using agree_mul (agree_refl (n + 1) (u ^ triShift M j)) hqb1
    have hsumT : Agree (n + 1) (∑ j ∈ Finset.range (2 * M + 1), u ^ triShift M j) (2 * T0) := by
      rw [sum_triShift_eq]
      have h1 := agree_sum_tri n (M + 1) (by omega)
      have h2 := agree_sum_tri n M (by omega)
      have hadd := agree_add h1 h2
      simpa [two_mul] using hadd
    exact agree_trans hterm hsumT
  have hrhs_agree : Agree (n + 1)
      ((∑ j ∈ Finset.range (2 * M + 1), u ^ triShift M j * qbinom (2 * M) j) * qfac M *
        ((1 - u) * P_odd M))
      (2 * (((1 - u) * T0) * P_odd M)) := by
    have h := agree_mul hrhs_sum (agree_refl (n + 1) ((1 - u) * P_odd M))
    have heq : 2 * T0 * ((1 - u) * P_odd M) = 2 * (((1 - u) * T0) * P_odd M) := by ring
    rwa [heq] at h
  rw [hjac] at hlhs_agree
  have h2agree : Agree (n + 1) (2 * P_even M) (2 * (((1 - u) * T0) * P_odd M)) :=
    agree_trans (agree_symm hlhs_agree) hrhs_agree
  intro k hk
  have hk2 := h2agree k hk
  have h2c : ∀ f : PowerSeries ℚ, coeff k (2 * f) = 2 * coeff k f := by
    intro f
    rw [show (2 : PowerSeries ℚ) = C 2 by rw [map_ofNat], coeff_C_mul]
  rw [h2c, h2c] at hk2
  linarith

private lemma main_proof : ∀ n : ℕ, (a n : ℚ) =
    PowerSeries.coeff n ((q 0 (n + 1) - 1)⁻¹) := by
  intro n
  set M := 2 * n + 4
  have hgauss : Agree (n + 1) (P_even M) (((1 - u) * T0) * P_odd M) :=
    gauss_triangular_agree n
  have hmulW : Agree (n + 1) (P_even M * W (2 * M + 1))
      ((((1 - u) * T0) * P_odd M) * W (2 * M + 1)) :=
    agree_mul hgauss (agree_refl (n + 1) (W (2 * M + 1)))
  rw [P_even_mul_W M] at hmulW
  have hcancel : Agree (n + 1) (P_odd M * 1) (P_odd M * (((1 - u) * T0) * W (2 * M + 1))) := by
    have heq : (((1 - u) * T0) * P_odd M) * W (2 * M + 1) =
        P_odd M * (((1 - u) * T0) * W (2 * M + 1)) := by ring
    rw [mul_one, ← heq]
    exact hmulW
  have h1 : Agree (n + 1) 1 (((1 - u) * T0) * W (2 * M + 1)) :=
    agree_cancel_left (by rw [constantCoeff_P_odd]; norm_num) hcancel
  have hW_agree : Agree (n + 1) (((1 - u) * T0)⁻¹) (W (2 * M + 1)) := by
    have hmul := agree_mul (agree_refl (n + 1) (((1 - u) * T0)⁻¹)) h1
    rw [mul_one, ← mul_assoc, inv_mul_cancel_of_cc constantCoeff_one_sub_u_mul_T0, one_mul] at hmul
    exact hmul
  have hq_agree := q0_inv_agree n
  have hfinal := agree_trans (agree_symm hW_agree) (agree_symm hq_agree)
  have hcoeff := hfinal n (Nat.lt_succ_self n)
  rw [W, PowerSeries.coeff_mk, ways_eq_a (by omega)] at hcoeff
  exact hcoeff

end OMA.S_oeis_a059777.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a059777.main :=
  OMA.S_oeis_a059777.Proof.main_proof
