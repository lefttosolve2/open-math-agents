import OMAStatements.S_mo_88084

namespace OMA.P_mo_88084

open OMA.S_mo_88084

/-! ### Section 1: Finite sums and formal power series algebra -/

private lemma finSum_congr {R : Type*} [AddCommMonoid R] {f g : ℕ → R} {n : ℕ}
    (h : ∀ i, i < n → f i = g i) : finSum f n = finSum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private lemma finSum_zero {R : Type*} [AddCommMonoid R] {f : ℕ → R} {n : ℕ}
    (h : ∀ i, i < n → f i = 0) : finSum f n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n), add_zero]

private lemma finSum_add {R : Type*} [AddCommMonoid R] (f g : ℕ → R) (n : ℕ) :
    finSum (fun i => f i + g i) n = finSum f n + finSum g n := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum, ih]
    rw [add_assoc, add_left_comm (finSum g n), ← add_assoc]

private lemma finSum_neg {R : Type*} [AddCommGroup R] (f : ℕ → R) (n : ℕ) :
    finSum (fun i => -f i) n = -finSum f n := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => simp only [finSum, ih, neg_add]

private lemma finSum_sub {R : Type*} [AddCommGroup R] (f g : ℕ → R) (n : ℕ) :
    finSum (fun i => f i - g i) n = finSum f n - finSum g n := by
  simp only [sub_eq_add_neg, finSum_add, finSum_neg]

private lemma finSum_mul_left {R : Type*} [CommRing R] (c : R) (f : ℕ → R) (n : ℕ) :
    finSum (fun i => c * f i) n = c * finSum f n := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => simp only [finSum, ih, mul_add]

private lemma finSum_mul_right {R : Type*} [CommRing R] (f : ℕ → R) (c : R) (n : ℕ) :
    finSum (fun i => f i * c) n = finSum f n * c := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => simp only [finSum, ih, add_mul]

private lemma finSum_succ_first {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    finSum f (n + 1) = f 0 + finSum (fun i => f (i + 1)) n := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    rw [finSum, ih, finSum, add_assoc]

private lemma finSum_rev {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    finSum (fun i => f (n - 1 - i)) n = finSum f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [finSum_succ_first]
    have h0 : n + 1 - 1 - 0 = n := by omega
    rw [h0, add_comm]
    simp only [finSum]
    congr 1
    have hcongr : finSum (fun i => f (n + 1 - 1 - (i + 1))) n =
        finSum (fun i => f (n - 1 - i)) n := by
      refine finSum_congr (fun i hi => ?_)
      have : n + 1 - 1 - (i + 1) = n - 1 - i := by omega
      rw [this]
    rw [hcongr, ih]

private lemma finSum_single {R : Type*} [AddCommMonoid R] (f : ℕ → R) {n k : ℕ}
    (hk : k < n) (h0 : ∀ i, i < n → i ≠ k → f i = 0) :
    finSum f n = f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [finSum]
    by_cases hkn : k = n
    · subst hkn
      have hpre : finSum f k = 0 :=
        finSum_zero (fun i hi => h0 i (Nat.lt_succ_of_lt hi) (by omega))
      rw [hpre, zero_add]
    · have hk' : k < n := by omega
      rw [ih hk' (fun i hi hne => h0 i (Nat.lt_succ_of_lt hi) hne),
        h0 n (Nat.lt_succ_self n) (fun h => hkn h.symm), add_zero]

private lemma triSum_swap {R : Type*} [AddCommMonoid R] (T : ℕ → ℕ → R) :
    ∀ m : ℕ,
      finSum (fun a => finSum (fun b => T a b) (m - a)) m =
      finSum (fun b => finSum (fun a => T a b) (m - b)) m := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    have hL : finSum (fun a => finSum (fun b => T a b) (m + 1 - a)) (m + 1) =
        finSum (fun a => finSum (fun b => T a b) (m - a)) m +
        finSum (fun a => T a (m - a)) (m + 1) := by
      simp only [finSum]
      have h1 : m + 1 - m = 1 := by omega
      rw [h1]
      simp only [finSum, zero_add]
      have hcongr : finSum (fun a => finSum (fun b => T a b) (m + 1 - a)) m =
          finSum (fun a => finSum (fun b => T a b) (m - a) + T a (m - a)) m := by
        refine finSum_congr (fun a ha => ?_)
        have hs : m + 1 - a = (m - a) + 1 := by omega
        rw [hs, finSum]
      rw [hcongr, finSum_add, add_assoc]
      have hlast : T m 0 = T m (m - m) := by simp
      rw [hlast]
    have hR : finSum (fun b => finSum (fun a => T a b) (m + 1 - b)) (m + 1) =
        finSum (fun b => finSum (fun a => T a b) (m - b)) m +
        finSum (fun b => T (m - b) b) (m + 1) := by
      simp only [finSum]
      have h1 : m + 1 - m = 1 := by omega
      rw [h1]
      simp only [finSum, zero_add]
      have hcongr : finSum (fun b => finSum (fun a => T a b) (m + 1 - b)) m =
          finSum (fun b => finSum (fun a => T a b) (m - b) + T (m - b) b) m := by
        refine finSum_congr (fun b hb => ?_)
        have hs : m + 1 - b = (m - b) + 1 := by omega
        rw [hs, finSum]
      rw [hcongr, finSum_add, add_assoc]
      have hlast : T 0 m = T (m - m) m := by simp
      rw [hlast]
    rw [hL, hR, ih]
    congr 1
    have hrev := finSum_rev (fun a => T a (m - a)) (m + 1)
    rw [← hrev]
    refine finSum_congr (fun b hb => ?_)
    have hsub1 : m + 1 - 1 - b = m - b := by omega
    have hsub2 : m - (m - b) = b := by omega
    rw [hsub1, hsub2]

private lemma fpsMul_comm {R : Type*} [CommRing R] (f g : ℕ → R) (n : ℕ) :
    fpsMul f g n = fpsMul g f n := by
  unfold fpsMul
  rw [← finSum_rev (fun i => f i * g (n - i)) (n + 1)]
  refine finSum_congr (fun i hi => ?_)
  have h1 : n + 1 - 1 - i = n - i := by omega
  have h2 : n - (n - i) = i := by omega
  rw [h1, h2, mul_comm]

private lemma fpsMul_assoc {R : Type*} [CommRing R] (f g h : ℕ → R) (n : ℕ) :
    fpsMul (fpsMul f g) h n = fpsMul f (fpsMul g h) n := by
  unfold fpsMul
  have hL : finSum (fun i => finSum (fun j => f j * g (i - j)) (i + 1) * h (n - i)) (n + 1) =
      finSum (fun i => finSum (fun j => f j * g (i - j) * h (n - i)) (i + 1)) (n + 1) := by
    refine finSum_congr (fun i _ => ?_)
    rw [← finSum_mul_right]
  have hL2 : finSum (fun i => finSum (fun j => f j * g (i - j) * h (n - i)) (i + 1)) (n + 1) =
      finSum (fun k => finSum (fun j => f j * g (n - k - j) * h k) (n + 1 - k)) (n + 1) := by
    rw [← finSum_rev (fun i => finSum (fun j => f j * g (i - j) * h (n - i)) (i + 1)) (n + 1)]
    refine finSum_congr (fun k hk => ?_)
    have h1 : n + 1 - 1 - k = n - k := by omega
    have h2 : n - (n - k) = k := by omega
    have h3 : n - k + 1 = n + 1 - k := by omega
    rw [h1, h2, h3]
  have hR : finSum (fun j => f j * finSum (fun k => g k * h (n - j - k)) (n - j + 1)) (n + 1) =
      finSum (fun j => finSum (fun k => f j * (g (n - j - k) * h k)) (n + 1 - j)) (n + 1) := by
    refine finSum_congr (fun j hj => ?_)
    rw [← finSum_mul_left]
    rw [← finSum_rev (fun k => f j * (g k * h (n - j - k))) (n - j + 1)]
    have hlen : n - j + 1 = n + 1 - j := by omega
    rw [hlen]
    refine finSum_congr (fun k hk => ?_)
    have h1 : n + 1 - j - 1 - k = n - j - k := by omega
    have h2 : n - j - (n - j - k) = k := by omega
    rw [h1, h2]
  rw [hL, hL2, hR, triSum_swap (fun k j => f j * g (n - k - j) * h k) (n + 1)]
  refine finSum_congr (fun j hj => ?_)
  refine finSum_congr (fun k hk => ?_)
  have hsub : n - k - j = n - j - k := by omega
  rw [hsub, mul_assoc]

private lemma fpsMul_add_left {R : Type*} [CommRing R] (f₁ f₂ g : ℕ → R) (n : ℕ) :
    fpsMul (fun k => f₁ k + f₂ k) g n = fpsMul f₁ g n + fpsMul f₂ g n := by
  unfold fpsMul
  rw [← finSum_add]
  refine finSum_congr (fun i _ => add_mul _ _ _)

private lemma fpsMul_add_right {R : Type*} [CommRing R] (f g₁ g₂ : ℕ → R) (n : ℕ) :
    fpsMul f (fun k => g₁ k + g₂ k) n = fpsMul f g₁ n + fpsMul f g₂ n := by
  unfold fpsMul
  rw [← finSum_add]
  refine finSum_congr (fun i _ => mul_add _ _ _)

private lemma fpsMul_sub_left {R : Type*} [CommRing R] (f₁ f₂ g : ℕ → R) (n : ℕ) :
    fpsMul (fun k => f₁ k - f₂ k) g n = fpsMul f₁ g n - fpsMul f₂ g n := by
  unfold fpsMul
  rw [← finSum_sub]
  refine finSum_congr (fun i _ => sub_mul _ _ _)

private lemma fpsMul_congr_left {R : Type*} [CommRing R] {f₁ f₂ g : ℕ → R}
    (h : ∀ k, f₁ k = f₂ k) (n : ℕ) : fpsMul f₁ g n = fpsMul f₂ g n := by
  unfold fpsMul
  refine finSum_congr (fun i _ => by rw [h i])

private lemma fpsMul_congr_right {R : Type*} [CommRing R] {f g₁ g₂ : ℕ → R}
    (h : ∀ k, g₁ k = g₂ k) (n : ℕ) : fpsMul f g₁ n = fpsMul f g₂ n := by
  unfold fpsMul
  refine finSum_congr (fun i _ => by rw [h (n - i)])

private lemma altSeries_fpsMul {R : Type*} [CommRing R] (f g : ℕ → R) (n : ℕ) :
    altSeries (fpsMul f g) n = fpsMul (altSeries f) (altSeries g) n := by
  unfold altSeries fpsMul
  rw [← finSum_mul_left]
  refine finSum_congr (fun i hi => ?_)
  have hadd : i + (n - i) = n := by omega
  calc
    (-1 : R) ^ n * (f i * g (n - i))
        = (-1 : R) ^ (i + (n - i)) * (f i * g (n - i)) := by rw [hadd]
    _ = ((-1 : R) ^ i * f i) * ((-1 : R) ^ (n - i) * g (n - i)) := by
          rw [pow_add]; ring

private lemma fpsDeriv_mul {R : Type*} [CommRing R] (f g : ℕ → R) (n : ℕ) :
    (n : R) * fpsMul f g n =
      fpsMul (fun i => (i : R) * f i) g n + fpsMul f (fun j => (j : R) * g j) n := by
  unfold fpsMul
  rw [← finSum_mul_left, ← finSum_add]
  refine finSum_congr (fun i hi => ?_)
  have hnat : i + (n - i) = n := by omega
  have hcast : (n : R) = (i : R) + ((n - i : ℕ) : R) := by
    have : ((i + (n - i) : ℕ) : R) = (n : R) := congrArg Nat.cast hnat
    rw [Nat.cast_add] at this
    exact this.symm
  rw [hcast]
  ring

/-! ### Section 2: Proof of Part 1 (GRR Todd-Chern parity theorem in Q[[x]]) -/

private def oneSeries : ℕ → ℚ
  | 0 => 1
  | _ + 1 => 0

private def xSeries : ℕ → ℚ
  | 1 => 1
  | _ => 0

private lemma fact_pos (n : ℕ) : 0 < fact n := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih =>
    simp only [fact]
    exact Nat.mul_pos (Nat.succ_pos n) ih

private lemma fact_cast_ne_zero (n : ℕ) : (fact n : ℚ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.ne_of_gt (fact_pos n))

private lemma fpsMul_one_right (f : ℕ → ℚ) (n : ℕ) : fpsMul f oneSeries n = f n := by
  unfold fpsMul
  rw [finSum_single (k := n) (hk := Nat.lt_succ_self n)]
  · simp [oneSeries]
  · intro i hi hne
    have hgt : 1 ≤ n - i := by omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hgt
    rw [hm]
    simp [oneSeries]

private lemma fpsMul_one_left (f : ℕ → ℚ) (n : ℕ) : fpsMul oneSeries f n = f n := by
  rw [fpsMul_comm, fpsMul_one_right]

private lemma fpsMul_xSeries_left (f : ℕ → ℚ) (n : ℕ) :
    fpsMul xSeries f n = match n with | 0 => 0 | k + 1 => f k := by
  cases n with
  | zero => simp [fpsMul, finSum, xSeries]
  | succ k =>
    unfold fpsMul
    rw [finSum_single (k := 1) (hk := by omega)]
    · simp [xSeries]
    · intro i hi hne
      have hx : xSeries i = 0 := by
        cases i with
        | zero => rfl
        | succ m =>
          cases m with
          | zero => exact False.elim (hne rfl)
          | succ _ => rfl
      rw [hx, zero_mul]

private lemma xSeries_mul_toddDenom (n : ℕ) :
    fpsMul xSeries toddDenom n = expSeries n - oneSeries n := by
  rw [fpsMul_xSeries_left]
  cases n with
  | zero => simp [expSeries, oneSeries, fact]
  | succ k => simp [toddDenom, expSeries, oneSeries]

private lemma xSeries_mul_alt_toddDenom (n : ℕ) :
    fpsMul xSeries (altSeries toddDenom) n = oneSeries n - altSeries expSeries n := by
  rw [fpsMul_xSeries_left]
  cases n with
  | zero => simp [altSeries, expSeries, oneSeries, fact]
  | succ k =>
    simp only [altSeries, toddDenom, expSeries, oneSeries, zero_sub, pow_succ]
    ring

private lemma alt_exp_mul_exp : ∀ n : ℕ, fpsMul (altSeries expSeries) expSeries n = oneSeries n := by
  intro n
  cases n with
  | zero => simp [fpsMul, finSum, altSeries, expSeries, oneSeries, fact]
  | succ k =>
    have hderiv := fpsDeriv_mul (altSeries expSeries) expSeries (k + 1)
    have hL : fpsMul (fun i => (i : ℚ) * altSeries expSeries i) expSeries (k + 1) =
        -fpsMul (altSeries expSeries) expSeries k := by
      unfold fpsMul
      rw [finSum_succ_first]
      simp only [Nat.cast_zero, zero_mul, zero_add]
      rw [← finSum_neg]
      refine finSum_congr (fun i hi => ?_)
      have hsub : k + 1 - (i + 1) = k - i := by omega
      rw [hsub]
      simp only [altSeries, expSeries, fact, pow_succ]
      have hfi : (fact i : ℚ) ≠ 0 := fact_cast_ne_zero i
      have hi1 : ((i + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
      push_cast
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      calc
        ((i : ℚ) + 1) * ((-1) ^ i * (-1) * (1 * (((i : ℚ) + 1)⁻¹ * (fact i : ℚ)⁻¹))) *
            (1 / (fact (k - i) : ℚ))
            = -(((-1) ^ i * (1 * (fact i : ℚ)⁻¹)) * (1 / (fact (k - i) : ℚ))) *
                (((i : ℚ) + 1) * ((i : ℚ) + 1)⁻¹) := by ring
        _ = -(((-1) ^ i * (1 * (fact i : ℚ)⁻¹)) * (1 / (fact (k - i) : ℚ))) := by
              rw [mul_inv_cancel₀ (by exact_mod_cast hi1), mul_one]
    have hR : fpsMul (altSeries expSeries) (fun j => (j : ℚ) * expSeries j) (k + 1) =
        fpsMul (altSeries expSeries) expSeries k := by
      unfold fpsMul
      rw [finSum]
      have hlast : k + 1 - (k + 1) = 0 := by omega
      rw [hlast]
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
      refine finSum_congr (fun i hi => ?_)
      have hpos : 1 ≤ k + 1 - i := by omega
      have hsub : k + 1 - i = (k - i) + 1 := by omega
      rw [hsub]
      simp only [expSeries, fact]
      have hfi : (fact (k - i) : ℚ) ≠ 0 := fact_cast_ne_zero (k - i)
      have hj1 : ((k - i + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (k - i))
      push_cast
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      calc
        altSeries expSeries i *
            (((k - i : ℕ) + 1 : ℚ) * (1 * ((((k - i : ℕ) + 1 : ℚ)⁻¹) * (fact (k - i) : ℚ)⁻¹)))
            = altSeries expSeries i * (1 * (fact (k - i) : ℚ)⁻¹) *
                (((k - i : ℕ) + 1 : ℚ) * ((k - i : ℕ) + 1 : ℚ)⁻¹) := by ring
        _ = altSeries expSeries i * (1 * (fact (k - i) : ℚ)⁻¹) := by
              rw [mul_inv_cancel₀ (by exact_mod_cast hj1), mul_one]
    rw [hL, hR, neg_add_cancel] at hderiv
    have hk0 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hval : fpsMul (altSeries expSeries) expSeries (k + 1) = 0 := by
      calc
        fpsMul (altSeries expSeries) expSeries (k + 1)
            = ((k + 1 : ℕ) : ℚ)⁻¹ * (((k + 1 : ℕ) : ℚ) *
                fpsMul (altSeries expSeries) expSeries (k + 1)) := by
                  rw [← mul_assoc, inv_mul_cancel₀ hk0, one_mul]
        _ = 0 := by rw [hderiv, mul_zero]
    exact hval

private lemma alt_toddDenom_mul_exp (n : ℕ) :
    fpsMul (altSeries toddDenom) expSeries n = toddDenom n := by
  have hx : fpsMul xSeries (fpsMul (altSeries toddDenom) expSeries) (n + 1) =
      fpsMul xSeries toddDenom (n + 1) := by
    rw [← fpsMul_assoc, fpsMul_congr_left xSeries_mul_alt_toddDenom, fpsMul_sub_left,
      fpsMul_one_left, alt_exp_mul_exp, xSeries_mul_toddDenom]
  rw [fpsMul_xSeries_left, fpsMul_xSeries_left] at hx
  exact hx

private lemma fpsMul_cancel_toddDenom {g : ℕ → ℚ}
    (h : ∀ n, fpsMul g toddDenom n = 0) : ∀ n, g n = 0 := by
  intro n
  refine Nat.strongRecOn n (fun n ih => ?_)
  have hn := h n
  unfold fpsMul at hn
  simp only [finSum] at hn
  have hpre : finSum (fun i => g i * toddDenom (n - i)) n = 0 :=
    finSum_zero (fun i hi => by rw [ih i hi, zero_mul])
  rw [hpre, zero_add, Nat.sub_self] at hn
  have ht0 : toddDenom 0 = 1 := by simp [toddDenom, fact]
  rw [ht0, mul_one] at hn
  exact hn

private lemma part1_proof : Part1 := by
  intro F hF
  have hF_alt : ∀ n, fpsMul (altSeries F) toddDenom n = oneSeries n := by
    intro n
    calc
      fpsMul (altSeries F) toddDenom n
          = fpsMul (altSeries F) (fpsMul (altSeries toddDenom) expSeries) n :=
              fpsMul_congr_right (fun k => (alt_toddDenom_mul_exp k).symm) n
      _ = fpsMul (fpsMul (altSeries F) (altSeries toddDenom)) expSeries n :=
              (fpsMul_assoc _ _ _ n).symm
      _ = fpsMul (altSeries (fpsMul F toddDenom)) expSeries n :=
              fpsMul_congr_left (fun k => (altSeries_fpsMul F toddDenom k).symm) n
      _ = fpsMul (altSeries expSeries) expSeries n :=
              fpsMul_congr_left (fun k => by unfold altSeries; rw [hF k]) n
      _ = oneSeries n := alt_exp_mul_exp n
  have hdiff_zero : ∀ n,
      fpsMul (fun k => F k - altSeries F k - xSeries k) toddDenom n = 0 := by
    intro n
    rw [fpsMul_sub_left, fpsMul_sub_left, hF n, hF_alt n, xSeries_mul_toddDenom n]
    ring
  have hparity : ∀ n, F n - (-1 : ℚ) ^ n * F n = xSeries n := by
    intro n
    have h0 := fpsMul_cancel_toddDenom hdiff_zero n
    unfold altSeries at h0
    calc
      F n - (-1 : ℚ) ^ n * F n = (F n - (-1 : ℚ) ^ n * F n - xSeries n) + xSeries n := by ring
      _ = xSeries n := by rw [h0, zero_add]
  have hF0 : F 0 = 1 := by
    have h0 := hF 0
    simp [fpsMul, finSum, toddDenom, expSeries, fact] at h0
    exact h0
  have hF1 : F 1 = 1 / 2 := by
    have h1 := hparity 1
    simp only [xSeries, pow_one] at h1
    calc
      F 1 = (F 1 - -1 * F 1) / 2 := by ring
      _ = 1 / 2 := by rw [h1]
  have hF2 : F 2 = 1 / 12 := by
    have h2 := hF 2
    simp only [fpsMul, finSum, toddDenom, expSeries, fact] at h2
    rw [hF0, hF1] at h2
    norm_num [fact] at h2
    calc
      F 2 = (5 / 12 + F 2) - 5 / 12 := by ring
      _ = 1 / 2 - 5 / 12 := by rw [h2]
      _ = 1 / 12 := by norm_num
  have hodd : ∀ m : ℕ, 1 ≤ m → F (2 * m + 1) = 0 := by
    intro m hm
    have hp := hparity (2 * m + 1)
    have hx : xSeries (2 * m + 1) = 0 := by
      cases m with
      | zero => omega
      | succ m' => rfl
    have hpow : (-1 : ℚ) ^ (2 * m + 1) = -1 := by
      rw [pow_succ, pow_mul]
      norm_num
    rw [hpow, hx] at hp
    calc
      F (2 * m + 1) = (F (2 * m + 1) - -1 * F (2 * m + 1)) / 2 := by ring
      _ = 0 := by rw [hp, zero_div]
  exact ⟨hF0, hF1, hF2, hodd 1 (le_refl 1), hodd⟩

/-! ### Section 3: Proof of Part 2 (Newton identities <-> Mumford relations) -/

private lemma neg_one_pow_add_sub {R : Type*} [CommRing R] (m i : ℕ) (hi : i ≤ 2 * m + 1) :
    (-1 : R) ^ (2 * m + 1 - i) = -((-1 : R) ^ i) := by
  have h1 : (-1 : R) ^ (2 * m + 1) = -1 := by
    rw [pow_succ, pow_mul]
    ring
  have h2 : (-1 : R) ^ i * (-1 : R) ^ i = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    ring
  have hadd : i + (2 * m + 1 - i) = 2 * m + 1 := by omega
  calc
    (-1 : R) ^ (2 * m + 1 - i)
        = (-1 : R) ^ i * ((-1 : R) ^ i * (-1 : R) ^ (2 * m + 1 - i)) := by
            rw [← mul_assoc, h2, one_mul]
    _ = (-1 : R) ^ i * (-1 : R) ^ (2 * m + 1) := by rw [← pow_add, hadd]
    _ = -((-1 : R) ^ i) := by rw [h1]; ring

private lemma mumfordRel_odd_zero {R : Type*} [CommRing R] (lam : ℕ → R)
    (htf : ∀ n : ℕ, n ≠ 0 → ∀ x : R, (n : R) * x = 0 → x = 0) (m : ℕ) :
    mumfordRel lam (2 * m + 1) = 0 := by
  have hneg : mumfordRel lam (2 * m + 1) = -mumfordRel lam (2 * m + 1) := by
    unfold mumfordRel fpsMul altSeries
    conv_lhs =>
      rw [← finSum_rev (fun i => (-1 : R) ^ i * lam i * lam (2 * m + 1 - i)) (2 * m + 2)]
    rw [← finSum_neg]
    refine finSum_congr (fun i hi => ?_)
    have h1 : 2 * m + 2 - 1 - i = 2 * m + 1 - i := by omega
    have h2 : 2 * m + 1 - (2 * m + 1 - i) = i := by omega
    rw [h1, h2, neg_one_pow_add_sub m i (by omega)]
    ring
  have h2 : ((2 : ℕ) : R) * mumfordRel lam (2 * m + 1) = 0 := by
    have : ((2 : ℕ) : R) * mumfordRel lam (2 * m + 1) =
        mumfordRel lam (2 * m + 1) + mumfordRel lam (2 * m + 1) := by
      push_cast; ring
    rw [this]
    conv_lhs => rhs; rw [hneg]
    exact add_neg_cancel _
  exact htf 2 (by decide) _ h2

private lemma newtonCoeff_add_alt {R : Type*} [CommRing R] (p : ℕ → R) (n : ℕ) :
    newtonCoeff p n + altSeries (newtonCoeff p) n = evenNegTwo p n := by
  cases n with
  | zero => simp [newtonCoeff, altSeries, evenNegTwo]
  | succ k =>
    unfold newtonCoeff altSeries evenNegTwo
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    by_cases heven : (k + 1) % 2 = 0
    · rw [if_pos heven]
      have hmk : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
      rcases hmk with ⟨m, rfl⟩
      have hpk : (-1 : R) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; ring
      have hpk2 : (-1 : R) ^ (2 * m + 1 + 1) = 1 := by
        have : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
        rw [this, pow_mul]; ring
      rw [hpk, hpk2]
      ring
    · rw [if_neg heven]
      have hmk : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
      rcases hmk with ⟨m, rfl⟩
      have hpk : (-1 : R) ^ (2 * m) = 1 := by rw [pow_mul]; ring
      have hpk1 : (-1 : R) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; ring
      rw [hpk, hpk1]
      ring

private lemma part2_proof : Part2 := by
  intro R _ lam p htf hlam0 hnewt
  have hodd := mumfordRel_odd_zero lam htf
  have hM0 : mumfordRel lam 0 = 1 := by
    simp [mumfordRel, fpsMul, finSum, altSeries, hlam0]
  have hlog : ∀ k : ℕ, (k : R) * mumfordRel lam k = fpsMul (mumfordRel lam) (evenNegTwo p) k := by
    intro k
    unfold mumfordRel
    rw [fpsDeriv_mul]
    have h1 : fpsMul (fun i => (i : R) * altSeries lam i) lam k =
        fpsMul (fpsMul (altSeries lam) lam) (altSeries (newtonCoeff p)) k := by
      have hcongr : ∀ i : ℕ, (i : R) * altSeries lam i =
          fpsMul (altSeries lam) (altSeries (newtonCoeff p)) i := by
        intro i
        rw [← altSeries_fpsMul]
        unfold altSeries
        rw [← hnewt i]
        ring
      rw [fpsMul_congr_left hcongr, fpsMul_assoc,
        fpsMul_congr_right (fun j => fpsMul_comm (altSeries (newtonCoeff p)) lam j),
        ← fpsMul_assoc]
    have h2 : fpsMul (altSeries lam) (fun j => (j : R) * lam j) k =
        fpsMul (fpsMul (altSeries lam) lam) (newtonCoeff p) k := by
      rw [fpsMul_congr_right hnewt, ← fpsMul_assoc]
    rw [h1, h2, ← fpsMul_add_right]
    refine fpsMul_congr_right (fun j => ?_) k
    rw [add_comm, newtonCoeff_add_alt]
  have heq1 : (∀ m : ℕ, 1 ≤ m → p (2 * m) = 0) ↔ (∀ k : ℕ, 1 ≤ k → mumfordRel lam k = 0) := by
    constructor
    · intro hp k hk
      refine Nat.strongRecOn k (fun k ih hk => ?_) hk
      have hlk := hlog k
      have hrhs : fpsMul (mumfordRel lam) (evenNegTwo p) k = 0 := by
        unfold fpsMul
        refine finSum_zero (fun i hi => ?_)
        by_cases hki : k - i = 0
        · rw [hki]; simp [evenNegTwo]
        · by_cases hev : (k - i) % 2 = 0
          · have h2m : k - i = 2 * ((k - i) / 2) := by omega
            have hm1 : 1 ≤ (k - i) / 2 := by omega
            have hpe : evenNegTwo p (k - i) = 0 := by
              unfold evenNegTwo
              rw [if_neg hki, if_pos hev, h2m, hp _ hm1, mul_zero]
            rw [hpe, mul_zero]
          · have hpe : evenNegTwo p (k - i) = 0 := by
              unfold evenNegTwo
              rw [if_neg hki, if_neg hev]
            rw [hpe, mul_zero]
      rw [hrhs] at hlk
      exact htf k (by omega) _ hlk
    · intro hM m hm
      have hlk := hlog (2 * m)
      rw [hM (2 * m) (by omega), mul_zero] at hlk
      have hrhs : fpsMul (mumfordRel lam) (evenNegTwo p) (2 * m) =
          -(2 : R) * p (2 * m) := by
        unfold fpsMul
        rw [finSum_single (k := 0) (hk := by omega)]
        · rw [Nat.sub_zero, hM0, one_mul]
          unfold evenNegTwo
          rw [if_neg (by omega), if_pos (by omega)]
        · intro i hi hne
          rw [hM i (by omega), zero_mul]
      rw [hrhs] at hlk
      have h2p : ((2 : ℕ) : R) * p (2 * m) = 0 := by
        push_cast
        calc
          (2 : R) * p (2 * m) = -(-(2 : R) * p (2 * m)) := by ring
          _ = -0 := by rw [← hlk]
          _ = 0 := neg_zero
      exact htf 2 (by decide) _ h2p
  have heq2 : (∀ m : ℕ, 1 ≤ m → p (2 * m) = 0) ↔
      (∀ m : ℕ, 1 ≤ m → mumfordRel lam (2 * m) = 0) := by
    rw [heq1]
    constructor
    · intro hM m hm; exact hM (2 * m) (by omega)
    · intro hMeven k hk
      by_cases hev : k % 2 = 0
      · have h2m : k = 2 * (k / 2) := by omega
        rw [h2m]
        exact hMeven (k / 2) (by omega)
      · have h2m1 : k = 2 * (k / 2) + 1 := by omega
        rw [h2m1]
        exact hodd (k / 2)
  exact ⟨hodd, hlog, heq1, heq2⟩

/-! ### Section 4: Proof of Part 3 (Low-degree relations & odd-class generation) -/

private lemma inOddGen_mono {R : Type*} [CommRing R] {lam : ℕ → R} {half : R}
    {b₁ b₂ : ℕ} (hle : b₁ ≤ b₂) {x : R} (hx : InOddGen lam half b₁ x) :
    InOddGen lam half b₂ x := by
  induction hx with
  | of_zero => exact InOddGen.of_zero
  | of_one => exact InOddGen.of_one
  | of_half => exact InOddGen.of_half
  | of_odd j hj => exact InOddGen.of_odd j (le_trans hj hle)
  | neg _ ih => exact InOddGen.neg ih
  | add _ _ ih1 ih2 => exact InOddGen.add ih1 ih2
  | mul _ _ ih1 ih2 => exact InOddGen.mul ih1 ih2

private lemma inOddGen_finSum {R : Type*} [CommRing R] {lam : ℕ → R} {half : R} {b : ℕ}
    {f : ℕ → R} (n : ℕ) (hf : ∀ i, i < n → InOddGen lam half b (f i)) :
    InOddGen lam half b (finSum f n) := by
  induction n with
  | zero => exact InOddGen.of_zero
  | succ n ih =>
    simp only [finSum]
    exact InOddGen.add (ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))) (hf n (Nat.lt_succ_self n))

private lemma inOddGen_neg_one_pow {R : Type*} [CommRing R] (lam : ℕ → R) (half : R) (b : ℕ) :
    ∀ k : ℕ, InOddGen lam half b ((-1 : R) ^ k) := by
  intro k
  induction k with
  | zero => simpa using InOddGen.of_one
  | succ k ih =>
    rw [pow_succ]
    exact InOddGen.mul ih (InOddGen.neg InOddGen.of_one)

private lemma part3_proof : Part3 := by
  intro R _ lam half hhalf hlam0 hM
  have hM2 : mumfordRel lam 2 = 0 := hM 1 (le_refl 1)
  have hM4 : mumfordRel lam 4 = 0 := hM 2 (by omega)
  have hM6 : mumfordRel lam 6 = 0 := hM 3 (by omega)
  simp only [mumfordRel, fpsMul, finSum, altSeries, hlam0] at hM2 hM4 hM6
  have hrel2 : lam 1 ^ 2 = 2 * lam 2 := by
    calc
      lam 1 ^ 2 = 2 * lam 2 -
          (0 + (-1 : R) ^ 0 * 1 * lam 2 + (-1 : R) ^ 1 * lam 1 * lam 1 +
            (-1 : R) ^ 2 * lam 2 * 1) := by ring
      _ = 2 * lam 2 := by rw [hM2]; ring
  have hrel4 : lam 2 ^ 2 - 2 * lam 1 * lam 3 + 2 * lam 4 = 0 := by
    calc
      lam 2 ^ 2 - 2 * lam 1 * lam 3 + 2 * lam 4
          = 0 + (-1 : R) ^ 0 * 1 * lam 4 + (-1 : R) ^ 1 * lam 1 * lam 3 +
              (-1 : R) ^ 2 * lam 2 * lam 2 + (-1 : R) ^ 3 * lam 3 * lam 1 +
              (-1 : R) ^ 4 * lam 4 * 1 := by ring
      _ = 0 := hM4
  have hrel4' : 8 * lam 4 = 8 * lam 1 * lam 3 - lam 1 ^ 4 := by
    calc
      8 * lam 4 = 8 * lam 1 * lam 3 - (2 * lam 2) ^ 2 +
          4 * (lam 2 ^ 2 - 2 * lam 1 * lam 3 + 2 * lam 4) := by ring
      _ = 8 * lam 1 * lam 3 - lam 1 ^ 4 := by rw [← hrel2, hrel4]; ring
  have hrel6 : lam 3 ^ 2 - 2 * lam 2 * lam 4 + 2 * lam 1 * lam 5 - 2 * lam 6 = 0 := by
    calc
      lam 3 ^ 2 - 2 * lam 2 * lam 4 + 2 * lam 1 * lam 5 - 2 * lam 6
          = -(0 + (-1 : R) ^ 0 * 1 * lam 6 + (-1 : R) ^ 1 * lam 1 * lam 5 +
              (-1 : R) ^ 2 * lam 2 * lam 4 + (-1 : R) ^ 3 * lam 3 * lam 3 +
              (-1 : R) ^ 4 * lam 4 * lam 2 + (-1 : R) ^ 5 * lam 5 * lam 1 +
              (-1 : R) ^ 6 * lam 6 * 1) := by ring
      _ = 0 := by rw [hM6, neg_zero]
  have hoddGen : ∀ k : ℕ, InOddGen lam half k (lam k) := by
    intro k
    refine Nat.strongRecOn k (fun k ih => ?_)
    cases k with
    | zero =>
      rw [hlam0]
      exact InOddGen.of_one
    | succ k' =>
      by_cases hev : (k' + 1) % 2 = 0
      · set m := (k' + 1) / 2
        have h2m : k' + 1 = 2 * m := by omega
        have hm1 : 1 ≤ m := by omega
        have hMm : mumfordRel lam (2 * m) = 0 := hM m hm1
        unfold mumfordRel fpsMul altSeries at hMm
        have hpow2m : (-1 : R) ^ (2 * m) = 1 := by rw [pow_mul]; ring
        have hsum_eq : 2 * lam (2 * m) +
            finSum (fun i => (-1 : R) ^ (i + 1) * lam (i + 1) * lam (2 * m - (i + 1))) (2 * m - 1) = 0 := by
          have hstep : 2 * m = (2 * m - 1) + 1 := by omega
          have hMm' := hMm
          rw [finSum_succ_first] at hMm'
          have hsplit : finSum (fun i => (-1 : R) ^ (i + 1) * lam (i + 1) * lam (2 * m - (i + 1))) (2 * m) =
              finSum (fun i => (-1 : R) ^ (i + 1) * lam (i + 1) * lam (2 * m - (i + 1))) (2 * m - 1) +
                (-1 : R) ^ (2 * m - 1 + 1) * lam (2 * m - 1 + 1) * lam (2 * m - (2 * m - 1 + 1)) := by
            conv => lhs; arg 2; rw [hstep]
            rfl
          have h0term : (-1 : R) ^ 0 * lam 0 * lam (2 * m - 0) = lam (2 * m) := by
            simp [hlam0]
          have hlastterm : (-1 : R) ^ (2 * m - 1 + 1) * lam (2 * m - 1 + 1) *
              lam (2 * m - (2 * m - 1 + 1)) = lam (2 * m) := by
            rw [← hstep, Nat.sub_self, hlam0, hpow2m]; ring
          rw [hsplit, h0term, hlastterm] at hMm'
          calc
            2 * lam (2 * m) +
                finSum (fun i => (-1 : R) ^ (i + 1) * lam (i + 1) * lam (2 * m - (i + 1))) (2 * m - 1)
                = lam (2 * m) +
                    (finSum (fun i => (-1 : R) ^ (i + 1) * lam (i + 1) * lam (2 * m - (i + 1))) (2 * m - 1) +
                      lam (2 * m)) := by ring
            _ = 0 := hMm'
        have hlam_expr : lam (2 * m) = -(half *
            finSum (fun i => (-1 : R) ^ (i + 1) * lam (i + 1) * lam (2 * m - (i + 1))) (2 * m - 1)) := by
          calc
            lam (2 * m) = (2 * half) * lam (2 * m) := by rw [hhalf, one_mul]
            _ = half * (2 * lam (2 * m) +
                  finSum (fun i => (-1 : R) ^ (i + 1) * lam (i + 1) * lam (2 * m - (i + 1))) (2 * m - 1)) -
                half * finSum (fun i => (-1 : R) ^ (i + 1) * lam (i + 1) * lam (2 * m - (i + 1))) (2 * m - 1) := by
                  ring
            _ = -(half * finSum (fun i => (-1 : R) ^ (i + 1) * lam (i + 1) * lam (2 * m - (i + 1))) (2 * m - 1)) := by
                  rw [hsum_eq, mul_zero, zero_sub]
        rw [h2m, hlam_expr]
        refine InOddGen.neg (InOddGen.mul InOddGen.of_half (inOddGen_finSum (2 * m - 1) (fun i hi => ?_)))
        have hlt1 : i + 1 < k' + 1 := by omega
        have hlt2 : 2 * m - (i + 1) < k' + 1 := by omega
        have h1 : InOddGen lam half (2 * m) (lam (i + 1)) :=
          inOddGen_mono (by omega) (ih (i + 1) hlt1)
        have h2 : InOddGen lam half (2 * m) (lam (2 * m - (i + 1))) :=
          inOddGen_mono (by omega) (ih (2 * m - (i + 1)) hlt2)
        exact InOddGen.mul (InOddGen.mul (inOddGen_neg_one_pow lam half (2 * m) (i + 1)) h1) h2
      · have hodd_idx : k' + 1 = 2 * ((k' + 1) / 2) + 1 := by omega
        rw [hodd_idx]
        exact InOddGen.of_odd ((k' + 1) / 2) (le_refl _)
  exact ⟨hrel2, hrel4, hrel4', hrel6, hoddGen⟩

/-! ### Section 5: Proof of Part 4 (Rank-g cutoff and universal nilpotency) -/

private def binom : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

private lemma add_pow_expand {R : Type*} [CommRing R] (x y : R) :
    ∀ n : ℕ, (x + y) ^ n = finSum (fun i => (binom n i : R) * x ^ i * y ^ (n - i)) (n + 1) := by
  intro n
  induction n with
  | zero => simp [finSum, binom]
  | succ n ih =>
    rw [pow_succ, ih, mul_add]
    rw [← finSum_mul_right, ← finSum_mul_right]
    have hR : finSum (fun i => (binom (n + 1) i : R) * x ^ i * y ^ (n + 1 - i)) (n + 2) =
        finSum (fun i => (binom n i : R) * x ^ i * y ^ (n - i) * x) (n + 1) +
        finSum (fun i => (binom n i : R) * x ^ i * y ^ (n - i) * y) (n + 1) := by
      have hL1 : finSum (fun i => (binom (n + 1) i : R) * x ^ i * y ^ (n + 1 - i)) (n + 2) =
          (binom (n + 1) 0 : R) * x ^ 0 * y ^ (n + 1 - 0) +
          (finSum (fun i => (binom (n + 1) (i + 1) : R) * x ^ (i + 1) * y ^ (n + 1 - (i + 1))) n +
            (binom (n + 1) (n + 1) : R) * x ^ (n + 1) * y ^ (n + 1 - (n + 1))) := by
        rw [finSum_succ_first (n := n + 1), finSum]
      have h0 : (binom (n + 1) 0 : R) * x ^ 0 * y ^ (n + 1 - 0) =
          (binom n 0 : R) * x ^ 0 * y ^ (n - 0) * y := by
        simp [binom, pow_succ]
      have hlast : (binom (n + 1) (n + 1) : R) * x ^ (n + 1) * y ^ (n + 1 - (n + 1)) =
          (binom n n : R) * x ^ n * y ^ (n - n) * x := by
        have hb0 : ∀ m k, m < k → binom m k = 0 := by
          intro m
          induction m with
          | zero =>
            intro k hk
            cases k with
            | zero => omega
            | succ k' => rfl
          | succ m ihm =>
            intro k hk
            cases k with
            | zero => omega
            | succ k' =>
              simp only [binom]
              rw [ihm k' (by omega), ihm (k' + 1) (by omega)]
        have hb : binom (n + 1) (n + 1) = binom n n := by
          simp [binom, hb0 n (n + 1) (Nat.lt_succ_self n)]
        rw [hb, Nat.sub_self, Nat.sub_self, pow_succ]
        ring
      have hmid : finSum (fun i => (binom (n + 1) (i + 1) : R) * x ^ (i + 1) * y ^ (n + 1 - (i + 1))) n =
          finSum (fun i => (binom n i : R) * x ^ i * y ^ (n - i) * x) n +
          finSum (fun i => (binom n (i + 1) : R) * x ^ (i + 1) * y ^ (n - (i + 1)) * y) n := by
        rw [← finSum_add]
        refine finSum_congr (fun i hi => ?_)
        have hs1 : n + 1 - (i + 1) = n - i := by omega
        have hs2 : n - i = (n - (i + 1)) + 1 := by omega
        rw [hs1]
        simp only [binom, Nat.cast_add]
        conv_lhs => rw [add_mul, add_mul]
        congr 1
        · rw [pow_succ]; ring
        · rw [hs2, pow_succ]; ring
      have hX : finSum (fun i => (binom n i : R) * x ^ i * y ^ (n - i) * x) (n + 1) =
          finSum (fun i => (binom n i : R) * x ^ i * y ^ (n - i) * x) n +
          (binom n n : R) * x ^ n * y ^ (n - n) * x := rfl
      have hY : finSum (fun i => (binom n i : R) * x ^ i * y ^ (n - i) * y) (n + 1) =
          (binom n 0 : R) * x ^ 0 * y ^ (n - 0) * y +
          finSum (fun i => (binom n (i + 1) : R) * x ^ (i + 1) * y ^ (n - (i + 1)) * y) n :=
        finSum_succ_first _ n
      rw [hL1, h0, hlast, hmid, hX, hY]
      ring
    rw [hR]

private lemma nilp_add {R : Type*} [CommRing R] {x y : R}
    (hx : ∃ a : ℕ, x ^ a = 0) (hy : ∃ b : ℕ, y ^ b = 0) :
    ∃ c : ℕ, (x + y) ^ c = 0 := by
  rcases hx with ⟨a, ha⟩
  rcases hy with ⟨b, hb⟩
  refine ⟨a + b, ?_⟩
  rw [add_pow_expand]
  refine finSum_zero (fun i hi => ?_)
  by_cases hia : a ≤ i
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hia
    rw [pow_add, ha, zero_mul, mul_zero, zero_mul]
  · have hib : b ≤ a + b - i := by omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hib
    rw [hd, pow_add, hb, zero_mul, mul_zero]

private lemma nilp_mul_left {R : Type*} [CommRing R] (c : R) {x : R}
    (hx : ∃ a : ℕ, x ^ a = 0) : ∃ a : ℕ, (c * x) ^ a = 0 := by
  rcases hx with ⟨a, ha⟩
  exact ⟨a, by rw [mul_pow, ha, mul_zero]⟩

private lemma nilp_mul_right {R : Type*} [CommRing R] {x : R} (c : R)
    (hx : ∃ a : ℕ, x ^ a = 0) : ∃ a : ℕ, (x * c) ^ a = 0 := by
  rw [mul_comm]
  exact nilp_mul_left c hx

private lemma nilp_neg {R : Type*} [CommRing R] {x : R}
    (hx : ∃ a : ℕ, x ^ a = 0) : ∃ a : ℕ, (-x) ^ a = 0 := by
  have : -x = (-1 : R) * x := by ring
  rw [this]
  exact nilp_mul_left (-1) hx

private lemma nilp_finSum {R : Type*} [CommRing R] {f : ℕ → R} (n : ℕ)
    (hf : ∀ i, i < n → ∃ a : ℕ, f i ^ a = 0) :
    ∃ a : ℕ, finSum f n ^ a = 0 := by
  induction n with
  | zero => exact ⟨1, by simp [finSum]⟩
  | succ n ih =>
    simp only [finSum]
    exact nilp_add (ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))) (hf n (Nat.lt_succ_self n))

private lemma finSum_extract_term {R : Type*} [CommRing R] (f : ℕ → R) {n k : ℕ} (hk : k < n) :
    finSum f n = f k + finSum (fun i => if i = k then 0 else f i) n := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [finSum]
    by_cases hkn : k = n
    · subst hkn
      have hcongr : finSum (fun i => if i = k then 0 else f i) k = finSum f k :=
        finSum_congr (fun i hi => if_neg (by omega))
      rw [hcongr, if_pos rfl, add_zero, add_comm]
    · rw [ih (by omega), if_neg (fun h => hkn h.symm), add_assoc]

private lemma part4_proof : Part4 := by
  intro R _ g lam hlam0 hM hcut
  have hlg2 : 1 ≤ g → lam g ^ 2 = 0 := by
    intro hg
    have hMg := hM g hg
    unfold mumfordRel fpsMul altSeries at hMg
    rw [finSum_single (k := g) (hk := by omega)] at hMg
    · have hsub : 2 * g - g = g := by omega
      rw [hsub] at hMg
      have hsq : (-1 : R) ^ g * (-1 : R) ^ g = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; ring
      calc
        lam g ^ 2 = ((-1 : R) ^ g * (-1 : R) ^ g) * (lam g * lam g) := by
          rw [hsq, one_mul, pow_two]
        _ = (-1 : R) ^ g * ((-1 : R) ^ g * lam g * lam g) := by ring
        _ = 0 := by rw [hMg, mul_zero]
    · intro i hi hne
      by_cases hgt : g < i
      · rw [hcut i hgt, mul_zero, zero_mul]
      · have hgt2 : g < 2 * g - i := by omega
        rw [hcut (2 * g - i) hgt2, mul_zero]
  have hg1 : g = 1 → lam 1 ^ 2 = 0 := by
    intro h; subst h; exact hlg2 (le_refl 1)
  have hg2 : g = 2 → lam 2 ^ 2 = 0 ∧ lam 1 ^ 4 = 0 := by
    intro h; subst h
    have h2 : lam 2 ^ 2 = 0 := hlg2 (by omega)
    have hM2 := hM 1 (le_refl 1)
    simp only [mumfordRel, fpsMul, finSum, altSeries, hlam0] at hM2
    have hrel2 : lam 1 ^ 2 = 2 * lam 2 := by
      calc
        lam 1 ^ 2 = 2 * lam 2 -
            (0 + (-1 : R) ^ 0 * 1 * lam 2 + (-1 : R) ^ 1 * lam 1 * lam 1 +
              (-1 : R) ^ 2 * lam 2 * 1) := by ring
        _ = 2 * lam 2 := by rw [hM2]; ring
    have h14 : lam 1 ^ 4 = 0 := by
      calc
        lam 1 ^ 4 = (lam 1 ^ 2) ^ 2 := by ring
        _ = (2 * lam 2) ^ 2 := by rw [hrel2]
        _ = 4 * lam 2 ^ 2 := by ring
        _ = 0 := by rw [h2, mul_zero]
    exact ⟨h2, h14⟩
  have hnilp : ∀ d : ℕ, ∀ k : ℕ, 1 ≤ k → g ≤ k + d → ∃ N : ℕ, lam k ^ N = 0 := by
    intro d
    induction d with
    | zero =>
      intro k hk hgk
      by_cases hgt : g < k
      · exact ⟨1, by rw [pow_one]; exact hcut k hgt⟩
      · have hkeq : k = g := by omega
        subst hkeq
        exact ⟨2, hlg2 hk⟩
    | succ d ih =>
      intro k hk hgk
      by_cases hgt : g < k
      · exact ⟨1, by rw [pow_one]; exact hcut k hgt⟩
      · have hMk := hM k hk
        unfold mumfordRel fpsMul altSeries at hMk
        rw [finSum_extract_term (k := k) (hk := by omega)] at hMk
        have hsubk : 2 * k - k = k := by omega
        rw [hsubk] at hMk
        have hsq : (-1 : R) ^ k * (-1 : R) ^ k = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; ring
        have hlamk2 : lam k ^ 2 =
            -((-1 : R) ^ k * finSum
              (fun i => if i = k then 0 else (-1 : R) ^ i * lam i * lam (2 * k - i)) (2 * k + 1)) := by
          calc
            lam k ^ 2 = ((-1 : R) ^ k * (-1 : R) ^ k) * (lam k * lam k) := by
              rw [hsq, one_mul, pow_two]
            _ = (-1 : R) ^ k * ((-1 : R) ^ k * lam k * lam k +
                  finSum (fun i => if i = k then 0 else (-1 : R) ^ i * lam i * lam (2 * k - i)) (2 * k + 1)) -
                (-1 : R) ^ k * finSum
                  (fun i => if i = k then 0 else (-1 : R) ^ i * lam i * lam (2 * k - i)) (2 * k + 1) := by
                    ring
            _ = -((-1 : R) ^ k * finSum
                  (fun i => if i = k then 0 else (-1 : R) ^ i * lam i * lam (2 * k - i)) (2 * k + 1)) := by
                    rw [hMk, mul_zero, zero_sub]
        have hsum_nilp : ∃ N : ℕ,
            finSum (fun i => if i = k then 0 else (-1 : R) ^ i * lam i * lam (2 * k - i)) (2 * k + 1) ^ N = 0 := by
          refine nilp_finSum (2 * k + 1) (fun i hi => ?_)
          by_cases hik : i = k
          · rw [if_pos hik]; exact ⟨1, by simp⟩
          · rw [if_neg hik]
            by_cases hgt_i : k < i
            · have hi_nilp : ∃ N : ℕ, lam i ^ N = 0 := ih i (by omega) (by omega)
              exact nilp_mul_right (lam (2 * k - i)) (nilp_mul_left ((-1 : R) ^ i) hi_nilp)
            · have hgt_j : k < 2 * k - i := by omega
              have hj_nilp : ∃ N : ℕ, lam (2 * k - i) ^ N = 0 := ih (2 * k - i) (by omega) (by omega)
              exact nilp_mul_left ((-1 : R) ^ i * lam i) hj_nilp
        rcases nilp_neg (nilp_mul_left ((-1 : R) ^ k) hsum_nilp) with ⟨N, hN⟩
        rw [← hlamk2] at hN
        exact ⟨2 * N, by rw [pow_mul]; exact hN⟩
  exact ⟨hlg2, hg1, hg2, fun k hk => hnilp g k hk (by omega)⟩

end OMA.P_mo_88084

theorem OMA.solution : type_of% @OMA.S_mo_88084.main :=
  ⟨OMA.P_mo_88084.part1_proof, OMA.P_mo_88084.part2_proof,
   OMA.P_mo_88084.part3_proof, OMA.P_mo_88084.part4_proof⟩
