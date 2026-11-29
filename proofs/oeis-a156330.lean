import OMAStatements.S_oeis_a156330
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-!
# Proof of OEIS A156330

We prove Sergei N. Gladkovskii's continued-fraction generating function for OEIS A156330,
the numerator of `Euler(n, 1/12)`:

1. We define the integer recurrence `f n` with `eulerVal (1 / 12) n = f n / 12 ^ n` and
   `f n % 6 = 1`, which implies `Nat.Coprime (f n).natAbs (12 ^ n)` and thus
   `oeis_a156330Val n = f n`.
2. Using formal exponential generating functions and the Stieltjes array `b n k` (the Taylor
   coefficients of `sech t * tanh^k t`), we show `ch * EGF (b · 0) = 1` and deduce the
   binomial-shift identity `(f n : ℚ) = ∑ k ≤ n, C(n, k) * (-5)^(n - k) * 6^k * b k 0`.
3. Passing to the ordinary generating functions `U k`, their ratios `V k = U k / U (k - 1)`
   satisfy the Stieltjes continued fraction `invUnit1 (V k) = 1 + (k + 1)^2 * X^2 * V (k + 1)`.
4. Substituting `y = 6 * X / (1 + 5 * X)` yields `W k = subY (V k)` satisfying the exact
   Gladkovskii step `gladStep k (W (k + 1)) = W k`. By induction on depth `d`,
   `gladFold k d 1` agrees with `W k` modulo `X ^ (2 * d + 2)`, and the coefficient of
   `W 0 / (1 + 5 * X)` at degree `n` equals `(f n : ℚ)`.
-/

namespace OMA.A156330Proof

open OMA.S_oeis_a156330
open scoped BigOperators

/-! ### Part 1: Exact integer formula for `oeis_a156330Val n` -/

private def f : ℕ → ℤ
  | 0 => 1
  | n + 1 =>
      1 - ∑ k : Fin (n + 1),
        (Nat.choose (n + 1) k.val : ℤ) * 6 * 12 ^ (n - k.val) * f k.val

private lemma eulerVal_eq_f :
    ∀ n : ℕ, eulerVal (1 / 12 : ℚ) n = (f n : ℚ) / (12 : ℚ) ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [eulerVal, f]
    | succ m =>
      rw [eulerVal, f]
      have hterm :
          ∑ k : Fin (m + 1), ((Nat.choose (m + 1) k.val : ℕ) : ℚ) * eulerVal (1 / 12 : ℚ) k.val =
          (∑ k : Fin (m + 1), ((Nat.choose (m + 1) k.val : ℚ) * 12 * (12 : ℚ) ^ (m - k.val) * (f k.val : ℚ))) /
            (12 : ℚ) ^ (m + 1) := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro k _
        rw [ih k.val k.isLt]
        have hk : k.val ≤ m := Nat.lt_succ_iff.mp k.isLt
        have hpow : (12 : ℚ) ^ (m + 1) = 12 * (12 : ℚ) ^ (m - k.val) * (12 : ℚ) ^ k.val := by
          rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hk, pow_succ']
        rw [hpow]
        have h12 : (12 : ℚ) ≠ 0 := by norm_num
        field_simp [h12]
      rw [hterm]
      have h12 : (12 : ℚ) ^ (m + 1) ≠ 0 := by positivity
      have h12inv : (1 / 12 : ℚ) ^ (m + 1) * (12 : ℚ) ^ (m + 1) = 1 := by
        rw [← mul_pow]; norm_num
      push_cast
      field_simp [h12]
      rw [mul_sub, Finset.mul_sum]
      have hleft : (1 / 12 : ℚ) ^ (m + 1) * 2 * (12 : ℚ) ^ (m + 1) = 2 := by
        linear_combination 2 * h12inv
      rw [hleft, mul_one]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      ring

private lemma f_mod_six (n : ℕ) : f n % 6 = 1 := by
  cases n with
  | zero => simp [f]
  | succ m =>
    rw [f]
    have hdvd : (6 : ℤ) ∣ ∑ k : Fin (m + 1),
        (Nat.choose (m + 1) k.val : ℤ) * 6 * 12 ^ (m - k.val) * f k.val := by
      apply Finset.dvd_sum
      intro k _
      refine ⟨(Nat.choose (m + 1) k.val : ℤ) * 12 ^ (m - k.val) * f k.val, ?_⟩
      ring
    rcases hdvd with ⟨q, hq⟩
    rw [hq]
    omega

private lemma f_coprime_twelve_pow (n : ℕ) : Nat.Coprime (f n).natAbs (12 ^ n) := by
  have h6 : f n % 6 = 1 := f_mod_six n
  have h2 : Nat.Coprime (f n).natAbs 2 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    intro hd
    have h2z : (2 : ℤ) ∣ f n := Int.natCast_dvd.mpr hd
    omega
  have h3 : Nat.Coprime (f n).natAbs 3 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    intro hd
    have h3z : (3 : ℤ) ∣ f n := Int.natCast_dvd.mpr hd
    omega
  have h12 : Nat.Coprime (f n).natAbs 12 := by
    have : (12 : ℕ) = 2 * 2 * 3 := by norm_num
    rw [this]
    exact (h2.mul_right h2).mul_right h3
  exact h12.pow_right n

private lemma rat_num_eq_of_div {q : ℚ} {a : ℤ} {b : ℕ}
    (hb : 0 < b) (hcop : Nat.Coprime a.natAbs b) (hq : q = (a : ℚ) / (b : ℚ)) :
    q.num = a := by
  have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hb)
  have hqden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hmul : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
    have h1 : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := by
      rw [q.num_div_den, hq]
    field_simp [hb0, hqden] at h1
    linarith
  have hmulZ : q.num * (b : ℤ) = a * (q.den : ℤ) := by exact_mod_cast hmul
  have hmulN : q.num.natAbs * b = a.natAbs * q.den := by
    have := congrArg Int.natAbs hmulZ
    simpa [Int.natAbs_mul] using this
  have hdvd1 : q.den ∣ b := by
    have : q.den ∣ q.num.natAbs * b := ⟨a.natAbs, by linarith⟩
    exact (q.reduced.symm).dvd_of_dvd_mul_left this
  have hdvd2 : b ∣ q.den := by
    have : b ∣ a.natAbs * q.den := ⟨q.num.natAbs, by linarith⟩
    exact (hcop.symm).dvd_of_dvd_mul_left this
  have hden : q.den = b := Nat.dvd_antisymm hdvd1 hdvd2
  rw [hden] at hmulZ
  exact mul_right_cancel₀ (Int.natCast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hb)) hmulZ

private lemma oeis_a156330Val_eq_f (n : ℕ) : oeis_a156330Val n = f n := by
  rw [oeis_a156330Val]
  refine rat_num_eq_of_div (b := 12 ^ n) (by positivity) (f_coprime_twelve_pow n) ?_
  rw [eulerVal_eq_f]
  push_cast
  rfl

/-! ### Part 2: Properties of `invUnit1` on `PowerSeries ℚ` -/

private lemma coeff_X_mul_succ (F : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff (n + 1) (PowerSeries.X * F) = PowerSeries.coeff n F := by
  rw [PowerSeries.coeff_succ_X_mul]

private lemma one_sub_X_mul_invOneSub (F : PowerSeries ℚ) :
    (1 - PowerSeries.X * F) * invOneSub F = 1 := by
  ext n
  cases n with
  | zero =>
    simp [invOneSub, invOneSubAux, PowerSeries.coeff_mul]
  | succ m =>
    rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_X_mul_succ, PowerSeries.coeff_one]
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (f := fun i j => PowerSeries.coeff i F * PowerSeries.coeff j (invOneSub F))]
    simp [invOneSub, invOneSubAux]

private lemma eq_one_sub_X_mul_of_constantCoeff_eq_one {F : PowerSeries ℚ}
    (hF : PowerSeries.constantCoeff F = 1) :
    F = 1 - PowerSeries.X * PowerSeries.mk (fun n => -PowerSeries.coeff (n + 1) F) := by
  ext n
  cases n with
  | zero =>
    simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hF
  | succ m =>
    rw [map_sub, coeff_X_mul_succ, PowerSeries.coeff_one, PowerSeries.coeff_mk]
    simp

private lemma mul_invUnit1 {F : PowerSeries ℚ} (hF : PowerSeries.constantCoeff F = 1) :
    F * invUnit1 F = 1 := by
  nth_rw 1 [eq_one_sub_X_mul_of_constantCoeff_eq_one hF]
  exact one_sub_X_mul_invOneSub _

private lemma invUnit1_mul {F : PowerSeries ℚ} (hF : PowerSeries.constantCoeff F = 1) :
    invUnit1 F * F = 1 := by
  rw [mul_comm]
  exact mul_invUnit1 hF

private lemma constantCoeff_invUnit1 (F : PowerSeries ℚ) :
    PowerSeries.constantCoeff (invUnit1 F) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  simp [invUnit1, invOneSub, invOneSubAux]

private lemma invUnit1_unique {F G : PowerSeries ℚ}
    (hF : PowerSeries.constantCoeff F = 1) (hFG : F * G = 1) :
    G = invUnit1 F := by
  calc
    G = 1 * G := (one_mul G).symm
    _ = (invUnit1 F * F) * G := by rw [invUnit1_mul hF]
    _ = invUnit1 F * (F * G) := mul_assoc _ _ _
    _ = invUnit1 F := by rw [hFG, mul_one]

private lemma invUnit1_invUnit1 {F : PowerSeries ℚ} (hF : PowerSeries.constantCoeff F = 1) :
    invUnit1 (invUnit1 F) = F :=
  (invUnit1_unique (constantCoeff_invUnit1 F) (invUnit1_mul hF)).symm

private lemma invUnit1_mul_eq {F G : PowerSeries ℚ}
    (hF : PowerSeries.constantCoeff F = 1) (hG : PowerSeries.constantCoeff G = 1) :
    invUnit1 (F * G) = invUnit1 F * invUnit1 G := by
  symm
  refine invUnit1_unique (by simp [hF, hG]) ?_
  calc
    (F * G) * (invUnit1 F * invUnit1 G)
      = (F * invUnit1 F) * (G * invUnit1 G) := by ring
    _ = 1 := by rw [mul_invUnit1 hF, mul_invUnit1 hG, mul_one]

/-! ### Part 3: Formal EGFs, the Stieltjes array `b n k`, and the binomial shift for `f n` -/

private noncomputable def egf (a : ℕ → ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => a n / (n.factorial : ℚ)

private noncomputable def psDeriv (F : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => ((n + 1 : ℕ) : ℚ) * PowerSeries.coeff (n + 1) F

private lemma psDeriv_add (F G : PowerSeries ℚ) :
    psDeriv (F + G) = psDeriv F + psDeriv G := by
  ext n
  simp [psDeriv, mul_add]

private lemma psDeriv_sub (F G : PowerSeries ℚ) :
    psDeriv (F - G) = psDeriv F - psDeriv G := by
  ext n
  simp [psDeriv, mul_sub]

private lemma psDeriv_mul (F G : PowerSeries ℚ) :
    psDeriv (F * G) = psDeriv F * G + F * psDeriv G := by
  ext n
  simp only [psDeriv, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (f := fun i j => PowerSeries.coeff i F * PowerSeries.coeff j G)]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (f := fun i j => ((i + 1 : ℕ) : ℚ) * PowerSeries.coeff (i + 1) F * PowerSeries.coeff j G)]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (f := fun i j => PowerSeries.coeff i F * (((j + 1 : ℕ) : ℚ) * PowerSeries.coeff (j + 1) G))]
  have h1 :
      ∑ k ∈ Finset.range (n + 2),
        ((n + 1 : ℕ) : ℚ) * (PowerSeries.coeff k F * PowerSeries.coeff (n + 1 - k) G) =
      ∑ k ∈ Finset.range (n + 2),
        ((k : ℚ) * PowerSeries.coeff k F * PowerSeries.coeff (n + 1 - k) G +
          PowerSeries.coeff k F * (((n + 1 - k : ℕ) : ℚ) * PowerSeries.coeff (n + 1 - k) G)) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hcast : ((n + 1 - k : ℕ) : ℚ) = ((n + 1 : ℕ) : ℚ) - (k : ℚ) := by
      exact Nat.cast_sub hkn
    rw [hcast]
    ring
  rw [Finset.mul_sum, h1, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    apply Finset.sum_congr rfl
    intro k _
    have : n + 1 - (k + 1) = n - k := Nat.succ_sub_succ_eq_sub n k
    rw [this]
  · rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have : n + 1 - k = n - k + 1 := Nat.sub_add_comm hkn
    rw [this]

private lemma psDeriv_eq_zero_iff {F : PowerSeries ℚ}
    (h0 : PowerSeries.constantCoeff F = 0) (hd : psDeriv F = 0) : F = 0 := by
  ext n
  cases n with
  | zero => simpa [PowerSeries.coeff_zero_eq_constantCoeff] using h0
  | succ m =>
    have h := congrArg (PowerSeries.coeff m) hd
    simp only [psDeriv, PowerSeries.coeff_mk, map_zero] at h
    have hm : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    exact (mul_eq_zero.mp h).resolve_left hm

private lemma egf_mul (a c : ℕ → ℚ) :
    egf a * egf c =
      egf (fun n => ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℚ) * a k * c (n - k)) := by
  ext n
  simp only [egf, PowerSeries.coeff_mul, PowerSeries.coeff_mk]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (f := fun i j => a i / (i.factorial : ℚ) * (c j / (j.factorial : ℚ))), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hch : (Nat.choose n k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) = (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hf1 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hf2 : ((n - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hf3 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hf1, hf2, hf3]
  linear_combination -a k * c (n - k) * hch

private noncomputable def ex (c : ℚ) : PowerSeries ℚ :=
  egf (fun n => c ^ n)

private lemma ex_zero : ex 0 = 1 := by
  ext n
  cases n with
  | zero => simp [ex, egf]
  | succ m => simp [ex, egf, PowerSeries.coeff_one]

private lemma ex_mul (a b : ℚ) : ex a * ex b = ex (a + b) := by
  rw [ex, ex, ex, egf_mul]
  congr 1
  ext n
  rw [add_pow]
  apply Finset.sum_congr rfl
  intro k _
  ring

private def b : ℕ → ℕ → ℚ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => -b n 1
  | n + 1, k + 1 => ((k + 1 : ℕ) : ℚ) * b n k - ((k + 2 : ℕ) : ℚ) * b n (k + 2)

private noncomputable def ch : PowerSeries ℚ :=
  egf (fun n => if n % 2 = 0 then 1 else 0)

private noncomputable def sh : PowerSeries ℚ :=
  egf (fun n => if n % 2 = 1 then 1 else 0)

private lemma psDeriv_ch : psDeriv ch = sh := by
  ext n
  simp only [psDeriv, ch, sh, egf, PowerSeries.coeff_mk]
  have hmod : ((n + 1) % 2 = 0) ↔ (n % 2 = 1) := by omega
  have hfac : ((n + 1).factorial : ℚ) = ((n + 1 : ℕ) : ℚ) * (n.factorial : ℚ) := by
    exact_mod_cast Nat.factorial_succ n
  have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  rw [hfac]
  simp only [hmod]
  split_ifs <;> field_simp [hn1]

private lemma psDeriv_sh : psDeriv sh = ch := by
  ext n
  simp only [psDeriv, ch, sh, egf, PowerSeries.coeff_mk]
  have hmod : ((n + 1) % 2 = 1) ↔ (n % 2 = 0) := by omega
  have hfac : ((n + 1).factorial : ℚ) = ((n + 1 : ℕ) : ℚ) * (n.factorial : ℚ) := by
    exact_mod_cast Nat.factorial_succ n
  have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  rw [hfac]
  simp only [hmod]
  split_ifs <;> field_simp [hn1]

private lemma constantCoeff_ch : PowerSeries.constantCoeff ch = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  simp [ch, egf]

private lemma constantCoeff_sh : PowerSeries.constantCoeff sh = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  simp [sh, egf]

private lemma ch_sq_sub_sh_sq : ch ^ 2 - sh ^ 2 = 1 := by
  have hdiff : ch ^ 2 - sh ^ 2 - 1 = 0 := by
    apply psDeriv_eq_zero_iff
    · simp [constantCoeff_ch, constantCoeff_sh]
    · rw [psDeriv_sub, psDeriv_sub]
      have h1 : psDeriv (1 : PowerSeries ℚ) = 0 := by
        ext n
        simp [psDeriv, PowerSeries.coeff_one]
      have hc : psDeriv (ch ^ 2) = ch * sh + ch * sh := by
        rw [sq, psDeriv_mul, psDeriv_ch]; ring
      have hs : psDeriv (sh ^ 2) = sh * ch + sh * ch := by
        rw [sq, psDeriv_mul, psDeriv_sh]; ring
      rw [h1, hc, hs]
      ring
  exact sub_eq_zero.mp hdiff

private lemma egf_b0_mul_ch : ch * egf (fun n => b n 0) = 1 := by
  let sech : PowerSeries ℚ := invUnit1 ch
  let tanh : PowerSeries ℚ := sh * sech
  let S : ℕ → PowerSeries ℚ := fun k => sech * tanh ^ k
  have hsech : ch * sech = 1 := mul_invUnit1 constantCoeff_ch
  have hd_sech : psDeriv sech = -sech * tanh := by
    have h0 : psDeriv (ch * sech) = 0 := by
      rw [hsech]
      ext n
      simp [psDeriv, PowerSeries.coeff_one]
    rw [psDeriv_mul, psDeriv_ch] at h0
    have h1 : ch * psDeriv sech = -(sh * sech) := eq_neg_of_add_eq_zero_right h0
    calc
      psDeriv sech = (sech * ch) * psDeriv sech := by rw [mul_comm sech ch, hsech, one_mul]
      _ = sech * (ch * psDeriv sech) := mul_assoc _ _ _
      _ = sech * -(sh * sech) := by rw [h1]
      _ = -sech * tanh := by ring
  have hd_tanh : psDeriv tanh = 1 - tanh ^ 2 := by
    have h1 : psDeriv tanh = sech ^ 2 := by
      change psDeriv (sh * sech) = sech ^ 2
      rw [psDeriv_mul, psDeriv_sh, hd_sech]
      calc
        ch * sech + sh * (-sech * (sh * sech))
          = (ch ^ 2 - sh ^ 2) * sech ^ 2 := by
              have : ch * sech = ch ^ 2 * sech ^ 2 := by
                calc
                  ch * sech = 1 := hsech
                  _ = (ch * sech) ^ 2 := by rw [hsech, one_pow]
                  _ = ch ^ 2 * sech ^ 2 := by ring
              rw [this]; ring
        _ = sech ^ 2 := by rw [ch_sq_sub_sh_sq, one_mul]
    rw [h1]
    have h2 : (ch ^ 2 - sh ^ 2) * sech ^ 2 = 1 - tanh ^ 2 := by
      calc
        (ch ^ 2 - sh ^ 2) * sech ^ 2 = (ch * sech) ^ 2 - (sh * sech) ^ 2 := by ring
        _ = 1 - tanh ^ 2 := by rw [hsech, one_pow]
    rw [← h2, ch_sq_sub_sh_sq, one_mul]
  have hd_S0 : psDeriv (S 0) = -S 1 := by
    simp only [S, pow_zero, mul_one, pow_one, hd_sech]
    ring
  have hd_Ssucc : ∀ k, psDeriv (S (k + 1)) =
      ((k + 1 : ℕ) : ℚ) • S k - ((k + 2 : ℕ) : ℚ) • S (k + 2) := by
    intro k
    have hpow_d : ∀ m : ℕ, psDeriv (tanh ^ m) = (m : ℚ) • (tanh ^ (m - 1) * (1 - tanh ^ 2)) := by
      intro m
      induction m with
      | zero =>
        ext n
        simp [psDeriv, PowerSeries.coeff_one]
      | succ r ihr =>
        rw [pow_succ, psDeriv_mul, ihr, hd_tanh]
        cases r with
        | zero =>
          simp
        | succ s =>
          simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
          ext n
          have haux :
              ((s : ℚ) + 1) • (tanh ^ s * (1 - tanh ^ 2)) * tanh + tanh ^ (s + 1) * (1 - tanh ^ 2) =
              ((s : ℚ) + 1 + 1) • (tanh ^ (s + 1) * (1 - tanh ^ 2)) := by
            ext m
            simp only [map_add, PowerSeries.coeff_smul, smul_eq_mul]
            have heq : tanh ^ s * (1 - tanh ^ 2) * tanh = tanh ^ (s + 1) * (1 - tanh ^ 2) := by
              rw [pow_succ]; ring
            have hsmul : ((s : ℚ) + 1) • (tanh ^ s * (1 - tanh ^ 2)) * tanh =
                ((s : ℚ) + 1) • (tanh ^ (s + 1) * (1 - tanh ^ 2)) := by
              rw [smul_mul_assoc, heq]
            rw [hsmul, PowerSeries.coeff_smul, smul_eq_mul]
            ring
          exact congrArg (PowerSeries.coeff n) haux
    change psDeriv (sech * tanh ^ (k + 1)) = _
    rw [psDeriv_mul, hd_sech, hpow_d (k + 1)]
    simp only [Nat.add_sub_cancel]
    ext n
    have h1 : -sech * tanh * tanh ^ (k + 1) = -S (k + 2) := by
      simp only [S, pow_succ]; ring
    have h2 : sech * (((k + 1 : ℕ) : ℚ) • (tanh ^ k * (1 - tanh ^ 2))) =
        ((k + 1 : ℕ) : ℚ) • S k - ((k + 1 : ℕ) : ℚ) • S (k + 2) := by
      rw [mul_smul_comm]
      have : sech * (tanh ^ k * (1 - tanh ^ 2)) = S k - S (k + 2) := by
        simp only [S, pow_succ]; ring
      rw [this, smul_sub]
    rw [h1, h2]
    simp only [map_add, map_sub, map_neg, PowerSeries.coeff_smul, smul_eq_mul, Nat.cast_add,
      Nat.cast_one]
    ring
  have hcoeff : ∀ n k, PowerSeries.coeff n (S k) = b n k / (n.factorial : ℚ) := by
    intro n
    induction n with
    | zero =>
      intro k
      cases k with
      | zero =>
        simp only [S, pow_zero, mul_one, b, Nat.factorial_zero, Nat.cast_one, div_one,
          PowerSeries.coeff_zero_eq_constantCoeff]
        exact constantCoeff_invUnit1 ch
      | succ j =>
        simp only [S, b, Nat.factorial_zero, Nat.cast_one, div_one,
          PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_pow, tanh, constantCoeff_sh,
          zero_mul, zero_pow (Nat.succ_ne_zero j), mul_zero]
    | succ m ih =>
      intro k
      have hderiv : ((m + 1 : ℕ) : ℚ) * PowerSeries.coeff (m + 1) (S k) =
          PowerSeries.coeff m (psDeriv (S k)) := by
        simp [psDeriv]
      have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hfac : ((m + 1).factorial : ℚ) = ((m + 1 : ℕ) : ℚ) * (m.factorial : ℚ) := by
        exact_mod_cast Nat.factorial_succ m
      cases k with
      | zero =>
        rw [hd_S0, map_neg, ih 1] at hderiv
        rw [b, hfac]
        field_simp [hm1] at hderiv ⊢
        linarith
      | succ j =>
        rw [hd_Ssucc j, map_sub, PowerSeries.coeff_smul, PowerSeries.coeff_smul,
          smul_eq_mul, smul_eq_mul, ih j, ih (j + 2)] at hderiv
        rw [b, hfac]
        field_simp [hm1] at hderiv ⊢
        linarith
  have hS0 : sech = egf (fun n => b n 0) := by
    ext n
    have h := hcoeff n 0
    simpa [S, egf] using h
  rw [← hS0]
  exact hsech

private lemma f_eq_sum_b (n : ℕ) :
    (f n : ℚ) =
      ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : ℚ) * (-5 : ℚ) ^ (n - k) * (6 : ℚ) ^ k * b k 0 := by
  let F : PowerSeries ℚ := egf (fun m => (f m : ℚ))
  have hFEq : F * (1 + ex 12) = (2 : ℚ) • ex 1 := by
    ext m
    rw [mul_add, mul_one, map_add, PowerSeries.coeff_smul, smul_eq_mul]
    dsimp only [F]
    rw [ex, egf_mul]
    simp only [ex, egf, PowerSeries.coeff_mk, one_pow]
    rw [← add_div, ← mul_div_assoc]
    congr 1
    cases m with
    | zero =>
      simp [f]
      norm_num
    | succ r =>
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, one_mul,
        mul_one]
      have hsum :
          ∑ k ∈ Finset.range (r + 1), (Nat.choose (r + 1) k : ℚ) * (f k : ℚ) * (12 : ℚ) ^ (r + 1 - k) =
          2 * ∑ k : Fin (r + 1),
            ((Nat.choose (r + 1) k.val : ℚ) * 6 * (12 : ℚ) ^ (r - k.val) * (f k.val : ℚ)) := by
        rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
        apply Finset.sum_congr rfl
        intro k _
        have hk : k.val ≤ r := Nat.lt_succ_iff.mp k.isLt
        have hpow : (12 : ℚ) ^ (r + 1 - k.val) = 12 * (12 : ℚ) ^ (r - k.val) := by
          rw [Nat.sub_add_comm hk, pow_succ']
        rw [hpow]
        ring
      have hfrec : (f (r + 1) : ℚ) =
          1 - ∑ k : Fin (r + 1),
            ((Nat.choose (r + 1) k.val : ℚ) * 6 * (12 : ℚ) ^ (r - k.val) * (f k.val : ℚ)) := by
        rw [f]
        push_cast
        rfl
      linarith
  let ch6 : PowerSeries ℚ := egf (fun m => if m % 2 = 0 then (6 : ℚ) ^ m else 0)
  let sech6 : PowerSeries ℚ := egf (fun m => (6 : ℚ) ^ m * b m 0)
  have hch6_eq : (2 : ℚ) • ch6 = ex (-6) + ex 6 := by
    ext m
    simp only [PowerSeries.coeff_smul, smul_eq_mul, map_add, ch6, ex, egf, PowerSeries.coeff_mk]
    rw [← add_div, ← mul_div_assoc]
    congr 1
    rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have hmod : (r + r) % 2 = 0 := by omega
      rw [if_pos hmod, ← two_mul, Even.neg_pow ⟨r, by ring⟩]
      ring
    · have hmod : (2 * r + 1) % 2 ≠ 0 := by omega
      rw [if_neg hmod, Odd.neg_pow ⟨r, rfl⟩]
      ring
  have hch6_mul_F : ch6 * F = ex (-5) := by
    have hFEq' : (1 + ex 12) * F = (2 : ℚ) • ex 1 := by rwa [mul_comm] at hFEq
    have h1 : ex (-6) * ((1 + ex 12) * F) = ex (-6) * ((2 : ℚ) • ex 1) :=
      congrArg (fun p => ex (-6) * p) hFEq'
    have h2 : ex (-6) * (1 + ex 12) = (2 : ℚ) • ch6 := by
      rw [mul_add, mul_one, ex_mul, show (-6 : ℚ) + 12 = 6 by norm_num, hch6_eq]
    have h3 : ex (-6) * ((2 : ℚ) • ex 1) = (2 : ℚ) • ex (-5) := by
      rw [mul_smul_comm, ex_mul, show (-6 : ℚ) + 1 = -5 by norm_num]
    rw [← mul_assoc, h2, h3, smul_mul_assoc] at h1
    have h2ne : (2 : ℚ) ≠ 0 := by norm_num
    ext m
    have hm := congrArg (PowerSeries.coeff m) h1
    simp only [PowerSeries.coeff_smul, smul_eq_mul] at hm
    exact mul_left_cancel₀ h2ne hm
  have hch6_sech6 : ch6 * sech6 = 1 := by
    ext m
    have hbase := congrArg (PowerSeries.coeff m) egf_b0_mul_ch
    simp only [ch6, sech6, ch, egf, PowerSeries.coeff_mul, PowerSeries.coeff_mk,
      PowerSeries.coeff_one] at hbase ⊢
    have hscale :
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
          ((if p.1 % 2 = 0 then (6 : ℚ) ^ p.1 else 0) / (p.1.factorial : ℚ)) *
            ((6 : ℚ) ^ p.2 * b p.2 0 / (p.2.factorial : ℚ)) =
        (6 : ℚ) ^ m *
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
            ((if p.1 % 2 = 0 then (1 : ℚ) else 0) / (p.1.factorial : ℚ)) *
              (b p.2 0 / (p.2.factorial : ℚ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      have hp' : p.1 + p.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      rw [← hp', pow_add]
      split_ifs <;> ring
    rw [hscale, hbase]
    split_ifs with hm
    · subst hm; simp
    · simp
  have hF_sol : F = ex (-5) * sech6 := by
    calc
      F = (ch6 * sech6) * F := by rw [hch6_sech6, one_mul]
      _ = sech6 * (ch6 * F) := by ring
      _ = sech6 * ex (-5) := by rw [hch6_mul_F]
      _ = ex (-5) * sech6 := mul_comm _ _
  have hcoeff := congrArg (PowerSeries.coeff n) hF_sol
  dsimp only [F, sech6] at hcoeff
  rw [ex, egf_mul] at hcoeff
  simp only [egf, PowerSeries.coeff_mk] at hcoeff
  have hfac : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hres := div_left_inj' hfac |>.mp hcoeff
  rw [hres, ← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [Nat.add_sub_cancel]
  rw [Nat.choose_symm hkn, Nat.sub_sub_self hkn]
  ring

/-! ### Part 4: OGFs `U k`, ratios `V k`, and Stieltjes continued fraction -/

private lemma b_eq_zero_of_lt : ∀ n k : ℕ, n < k → b n k = 0 := by
  intro n
  induction n with
  | zero =>
    intro k hk
    cases k with
    | zero => omega
    | succ j => rfl
  | succ m ih =>
    intro k hk
    cases k with
    | zero => omega
    | succ j =>
      rw [b, ih j (by omega), ih (j + 2) (by omega)]
      ring

private lemma b_diag (k : ℕ) : b k k = (k.factorial : ℚ) := by
  induction k with
  | zero => simp [b]
  | succ j ih =>
    rw [b, ih, b_eq_zero_of_lt j (j + 2) (by omega)]
    rw [Nat.factorial_succ]
    push_cast
    ring

private noncomputable def U (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => b (n + k) k / (k.factorial : ℚ)

private noncomputable def Uprev : ℕ → PowerSeries ℚ
  | 0 => 1
  | k + 1 => U k

private lemma constantCoeff_U (k : ℕ) : PowerSeries.constantCoeff (U k) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, U, PowerSeries.coeff_mk, zero_add, b_diag]
  exact div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))

private lemma constantCoeff_Uprev (k : ℕ) : PowerSeries.constantCoeff (Uprev k) = 1 := by
  cases k with
  | zero => simp [Uprev]
  | succ j => exact constantCoeff_U j

private lemma coeff_X_sq_mul (F : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X ^ 2 * F) =
      if n < 2 then 0 else PowerSeries.coeff (n - 2) F := by
  match n with
  | 0 =>
    simp [sq, mul_assoc]
  | 1 =>
    simp [sq, mul_assoc]
  | m + 2 =>
    simp only [show ¬(m + 2 < 2) by omega, ↓reduceIte, Nat.add_sub_cancel]
    rw [sq, mul_assoc, coeff_X_mul_succ, coeff_X_mul_succ]

private lemma U_rec (k : ℕ) :
    U k = Uprev k - PowerSeries.C (((k + 1) ^ 2 : ℕ) : ℚ) * PowerSeries.X ^ 2 * U (k + 1) := by
  ext n
  rw [map_sub, mul_assoc, PowerSeries.coeff_C_mul, coeff_X_sq_mul]
  cases k with
  | zero =>
    match n with
    | 0 =>
      simp [U, Uprev, b]
    | 1 =>
      simp [U, Uprev, b, PowerSeries.coeff_one]
    | m + 2 =>
      simp only [U, Uprev, PowerSeries.coeff_mk, PowerSeries.coeff_one, Nat.add_eq_zero_iff,
        OfNat.ofNat_ne_zero, and_false, ↓reduceIte, show ¬(m + 2 < 2) by omega,
        Nat.add_sub_cancel, add_zero, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one,
        div_one, zero_add, one_pow, one_mul, zero_sub]
      rw [show m + 2 = (m + 1) + 1 by omega, b]
  | succ j =>
    have hfj : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hfj1 : ((j + 1).factorial : ℚ) = ((j + 1 : ℕ) : ℚ) * (j.factorial : ℚ) := by
      exact_mod_cast Nat.factorial_succ j
    have hfj2 : ((j + 2).factorial : ℚ) = ((j + 2 : ℕ) : ℚ) * ((j + 1).factorial : ℚ) := by
      exact_mod_cast Nat.factorial_succ (j + 1)
    have hj1 : ((j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hj2 : ((j + 2 : ℕ) : ℚ) ≠ 0 := by positivity
    match n with
    | 0 =>
      simp only [U, Uprev, PowerSeries.coeff_mk, zero_add, b_diag, show (0 : ℕ) < 2 by omega,
        ↓reduceIte, mul_zero, sub_zero]
      rw [div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j + 1))),
        div_self hfj]
    | 1 =>
      simp only [U, Uprev, PowerSeries.coeff_mk, show (1 : ℕ) < 2 by omega, ↓reduceIte, mul_zero,
        sub_zero]
      rw [show 1 + (j + 1) = (1 + j) + 1 by omega, b, b_eq_zero_of_lt (1 + j) (j + 2) (by omega),
        mul_zero, sub_zero, hfj1]
      field_simp [hj1, hfj]
    | m + 2 =>
      simp only [U, Uprev, PowerSeries.coeff_mk, show ¬(m + 2 < 2) by omega, ↓reduceIte,
        Nat.add_sub_cancel]
      rw [show m + 2 + (j + 1) = (m + 2 + j) + 1 by omega, b,
        show m + (j + 1 + 1) = m + 2 + j by omega, hfj2, hfj1]
      push_cast
      field_simp [hj1, hj2, hfj]
      ring

private noncomputable def V (k : ℕ) : PowerSeries ℚ :=
  U k * invUnit1 (Uprev k)

private lemma constantCoeff_V (k : ℕ) : PowerSeries.constantCoeff (V k) = 1 := by
  simp [V, constantCoeff_U, constantCoeff_invUnit1]

private lemma invUnit1_V_eq (k : ℕ) :
    invUnit1 (V k) =
      1 + PowerSeries.C (((k + 1) ^ 2 : ℕ) : ℚ) * PowerSeries.X ^ 2 * V (k + 1) := by
  have h1 : V k * (1 + PowerSeries.C (((k + 1) ^ 2 : ℕ) : ℚ) * PowerSeries.X ^ 2 * V (k + 1)) = 1 := by
    have hV1 : U k * V (k + 1) = U (k + 1) := by
      simp only [V, Uprev]
      rw [mul_comm (U (k + 1)), ← mul_assoc, mul_invUnit1 (constantCoeff_U k), one_mul]
    calc
      V k * (1 + PowerSeries.C (((k + 1) ^ 2 : ℕ) : ℚ) * PowerSeries.X ^ 2 * V (k + 1))
        = (U k + PowerSeries.C (((k + 1) ^ 2 : ℕ) : ℚ) * PowerSeries.X ^ 2 * (U k * V (k + 1))) *
            invUnit1 (Uprev k) := by
            simp only [V]; ring
      _ = (U k + PowerSeries.C (((k + 1) ^ 2 : ℕ) : ℚ) * PowerSeries.X ^ 2 * U (k + 1)) *
            invUnit1 (Uprev k) := by rw [hV1]
      _ = Uprev k * invUnit1 (Uprev k) := by
            congr 1
            have := U_rec k
            linear_combination this
      _ = 1 := mul_invUnit1 (constantCoeff_Uprev k)
  exact (invUnit1_unique (constantCoeff_V k) h1).symm

/-! ### Part 5: Substitution `y = 6 * X / (1 + 5 * X)` and binomial series -/

private noncomputable def q15 : PowerSeries ℚ :=
  invUnit1 (1 + PowerSeries.C (5 : ℚ) * PowerSeries.X)

private noncomputable def y : PowerSeries ℚ :=
  PowerSeries.C (6 : ℚ) * PowerSeries.X * q15

private lemma constantCoeff_one_add_five_X :
    PowerSeries.constantCoeff (1 + PowerSeries.C (5 : ℚ) * PowerSeries.X) = 1 := by
  simp

private lemma q15_eq_geom : q15 = PowerSeries.mk (fun n => (-5 : ℚ) ^ n) := by
  symm
  refine invUnit1_unique constantCoeff_one_add_five_X ?_
  ext n
  rw [add_mul, one_mul, map_add, mul_assoc, PowerSeries.coeff_C_mul]
  cases n with
  | zero =>
    simp [PowerSeries.coeff_one]
  | succ m =>
    rw [coeff_X_mul_succ, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    simp only [Nat.succ_ne_zero, ↓reduceIte, pow_succ]
    ring

private lemma coeff_q15_pow (k n : ℕ) :
    PowerSeries.coeff n (q15 ^ (k + 1)) = (Nat.choose (n + k) k : ℚ) * (-5 : ℚ) ^ n := by
  induction k generalizing n with
  | zero =>
    simp [q15_eq_geom]
  | succ j ih =>
    rw [pow_succ, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (f := fun i k => PowerSeries.coeff i (q15 ^ (j + 1)) * PowerSeries.coeff k q15)]
    have hsum :
        ∑ i ∈ Finset.range (n + 1),
          PowerSeries.coeff i (q15 ^ (j + 1)) * PowerSeries.coeff (n - i) q15 =
        (-5 : ℚ) ^ n * ∑ i ∈ Finset.range (n + 1), (Nat.choose (i + j) j : ℚ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [ih i, q15_eq_geom, PowerSeries.coeff_mk]
      have hpow : (-5 : ℚ) ^ i * (-5 : ℚ) ^ (n - i) = (-5 : ℚ) ^ n := by
        rw [← pow_add, Nat.add_sub_cancel' hin]
      calc
        (Nat.choose (i + j) j : ℚ) * (-5 : ℚ) ^ i * (-5 : ℚ) ^ (n - i)
          = (Nat.choose (i + j) j : ℚ) * ((-5 : ℚ) ^ i * (-5 : ℚ) ^ (n - i)) := mul_assoc _ _ _
        _ = (-5 : ℚ) ^ n * (Nat.choose (i + j) j : ℚ) := by rw [hpow, mul_comm]
    rw [hsum]
    have hockey : ∀ m : ℕ,
        ∑ i ∈ Finset.range (m + 1), Nat.choose (i + j) j = Nat.choose (m + (j + 1)) (j + 1) := by
      intro m
      induction m with
      | zero => simp
      | succ r ihr =>
        rw [Finset.sum_range_succ, ihr,
          show r + 1 + (j + 1) = (r + j + 1) + 1 by omega,
          show r + (j + 1) = r + j + 1 by omega,
          show r + 1 + j = r + j + 1 by omega,
          Nat.choose_succ_succ (r + j + 1) j]
        ring
    have hockeyQ :
        ∑ i ∈ Finset.range (n + 1), (Nat.choose (i + j) j : ℚ) =
        (Nat.choose (n + (j + 1)) (j + 1) : ℚ) := by
      exact_mod_cast hockey n
    rw [hockeyQ, mul_comm]

private lemma coeff_y_pow_of_lt {m n : ℕ} (h : n < m) :
    PowerSeries.coeff n (y ^ m) = 0 := by
  have hy : y ^ m = PowerSeries.X ^ m * (PowerSeries.C (6 : ℚ) * q15) ^ m := by
    simp only [y]
    ring
  rw [hy, PowerSeries.coeff_X_pow_mul']
  simp [show ¬(m ≤ n) by omega]

private lemma coeff_y_pow_mul_q15 (k n : ℕ) :
    PowerSeries.coeff n (y ^ k * q15) =
      if k ≤ n then (Nat.choose n k : ℚ) * (-5 : ℚ) ^ (n - k) * (6 : ℚ) ^ k else 0 := by
  have hy : y ^ k * q15 = PowerSeries.X ^ k * (PowerSeries.C ((6 : ℚ) ^ k) * q15 ^ (k + 1)) := by
    simp only [y, map_pow]
    ring
  rw [hy, PowerSeries.coeff_X_pow_mul']
  split_ifs with hkn
  · rw [PowerSeries.coeff_C_mul, coeff_q15_pow, Nat.sub_add_cancel hkn]
    ring
  · rfl

private noncomputable def subY (F : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    ∑ m ∈ Finset.range (n + 1), PowerSeries.coeff m F * PowerSeries.coeff n (y ^ m)

private lemma subY_zero : subY 0 = 0 := by
  ext n; simp [subY]

private lemma subY_one : subY 1 = 1 := by
  ext n
  simp only [subY, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  rw [Finset.sum_eq_single 0]
  · simp [PowerSeries.coeff_one]
  · intro m _ hm; simp [hm]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h

private lemma subY_C (c : ℚ) : subY (PowerSeries.C c) = PowerSeries.C c := by
  ext n
  simp only [subY, PowerSeries.coeff_mk, PowerSeries.coeff_C]
  rw [Finset.sum_eq_single 0]
  · simp [PowerSeries.coeff_one]
  · intro m _ hm; simp [hm]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h

private lemma subY_X : subY PowerSeries.X = y := by
  ext n
  simp only [subY, PowerSeries.coeff_mk]
  cases n with
  | zero =>
    simp [y]
  | succ m =>
    rw [Finset.sum_eq_single 1]
    · simp
    · intro k _ hk
      rw [PowerSeries.coeff_X]
      simp [hk]
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h

private lemma subY_add (F G : PowerSeries ℚ) : subY (F + G) = subY F + subY G := by
  ext n
  simp [subY, add_mul, Finset.sum_add_distrib]

private lemma subY_mul (F G : PowerSeries ℚ) : subY (F * G) = subY F * subY G := by
  ext n
  simp only [subY, PowerSeries.coeff_mul, PowerSeries.coeff_mk]
  have h1 :
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        (∑ i ∈ Finset.range (p.1 + 1), PowerSeries.coeff i F * PowerSeries.coeff p.1 (y ^ i)) *
        (∑ j ∈ Finset.range (p.2 + 1), PowerSeries.coeff j G * PowerSeries.coeff p.2 (y ^ j)) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        (∑ i ∈ Finset.range (n + 1), PowerSeries.coeff i F * PowerSeries.coeff p.1 (y ^ i)) *
        (∑ j ∈ Finset.range (n + 1), PowerSeries.coeff j G * PowerSeries.coeff p.2 (y ^ j)) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hp1 : p.1 ≤ n := by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp; omega
    have hp2 : p.2 ≤ n := by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp; omega
    congr 1
    · exact Finset.sum_subset (Finset.range_mono (by omega)) (fun i _ hi => by
        rw [coeff_y_pow_of_lt (by simp only [Finset.mem_range] at hi; omega), mul_zero])
    · exact Finset.sum_subset (Finset.range_mono (by omega)) (fun j _ hj => by
        rw [coeff_y_pow_of_lt (by simp only [Finset.mem_range] at hj; omega), mul_zero])
  rw [h1]
  have h2 :
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        (∑ i ∈ Finset.range (n + 1), PowerSeries.coeff i F * PowerSeries.coeff p.1 (y ^ i)) *
        (∑ j ∈ Finset.range (n + 1), PowerSeries.coeff j G * PowerSeries.coeff p.2 (y ^ j)) =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        PowerSeries.coeff i F * PowerSeries.coeff j G * PowerSeries.coeff n (y ^ (i + j)) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_add, PowerSeries.coeff_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [h2]
  have h3 :
      ∑ m ∈ Finset.range (n + 1),
        (∑ q ∈ Finset.HasAntidiagonal.antidiagonal m, PowerSeries.coeff q.1 F * PowerSeries.coeff q.2 G) *
          PowerSeries.coeff n (y ^ m) =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        PowerSeries.coeff i F * PowerSeries.coeff j G * PowerSeries.coeff n (y ^ (i + j)) := by
    symm
    have hsplit :
        ∀ i ∈ Finset.range (n + 1),
          ∑ j ∈ Finset.range (n + 1),
            PowerSeries.coeff i F * PowerSeries.coeff j G * PowerSeries.coeff n (y ^ (i + j)) =
          ∑ j ∈ Finset.range (n + 1 - i),
            PowerSeries.coeff i F * PowerSeries.coeff j G * PowerSeries.coeff n (y ^ (i + j)) := by
      intro i _
      symm
      exact Finset.sum_subset (Finset.range_mono (by omega)) (fun j _ hj => by
        rw [coeff_y_pow_of_lt (by simp only [Finset.mem_range] at hj; omega), mul_zero])
    rw [Finset.sum_congr rfl hsplit]
    have hbi :
        ∑ m ∈ Finset.range (n + 1),
          ∑ q ∈ Finset.HasAntidiagonal.antidiagonal m,
            PowerSeries.coeff q.1 F * PowerSeries.coeff q.2 G * PowerSeries.coeff n (y ^ m) =
        ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1 - i),
          PowerSeries.coeff i F * PowerSeries.coeff j G * PowerSeries.coeff n (y ^ (i + j)) := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ => ⟨x.2.1, x.2.2⟩) ?_ ?_ ?_ ?_
      · intro ⟨m, ⟨i, j⟩⟩ hx
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢
        omega
      · intro ⟨m1, ⟨i1, j1⟩⟩ hx1 ⟨m2, ⟨i2, j2⟩⟩ hx2 heq
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal] at hx1 hx2
        rcases heq with ⟨rfl, rfl⟩
        have : m1 = m2 := by omega
        subst this
        rfl
      · intro ⟨i, j⟩ hx
        simp only [Finset.mem_sigma, Finset.mem_range] at hx
        refine ⟨⟨i + j, ⟨i, j⟩⟩, ?_, rfl⟩
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal]
        exact ⟨by omega, trivial⟩
      · intro ⟨m, ⟨i, j⟩⟩ hx
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal] at hx
        rw [hx.2]
    rw [← hbi]
    apply Finset.sum_congr rfl
    intro m _
    rw [Finset.sum_mul]
  exact h3

private lemma constantCoeff_subY (F : PowerSeries ℚ) :
    PowerSeries.constantCoeff (subY F) = PowerSeries.constantCoeff F := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  simp [subY]

private lemma subY_invUnit1 {F : PowerSeries ℚ} (hF : PowerSeries.constantCoeff F = 1) :
    subY (invUnit1 F) = invUnit1 (subY F) := by
  refine invUnit1_unique (by rw [constantCoeff_subY, hF]) ?_
  rw [← subY_mul, mul_invUnit1 hF, subY_one]

private lemma coeff_subY_U0_mul_q15 (n : ℕ) :
    PowerSeries.coeff n (subY (U 0) * q15) = (f n : ℚ) := by
  rw [PowerSeries.coeff_mul]
  have h1 :
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        PowerSeries.coeff p.1 (subY (U 0)) * PowerSeries.coeff p.2 q15 =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        (∑ k ∈ Finset.range (n + 1), b k 0 * PowerSeries.coeff p.1 (y ^ k)) *
          PowerSeries.coeff p.2 q15 := by
    apply Finset.sum_congr rfl
    intro p hp
    have hp1 : p.1 ≤ n := by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp; omega
    congr 1
    simp only [subY, U, PowerSeries.coeff_mk, add_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    exact Finset.sum_subset (Finset.range_mono (by omega)) (fun k _ hk => by
      rw [coeff_y_pow_of_lt (by simp only [Finset.mem_range] at hk; omega), mul_zero])
  rw [h1]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [f_eq_sum_b]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h2 :
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, b k 0 * PowerSeries.coeff p.1 (y ^ k) * PowerSeries.coeff p.2 q15 =
      b k 0 * PowerSeries.coeff n (y ^ k * q15) := by
    rw [PowerSeries.coeff_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [h2, coeff_y_pow_mul_q15, if_pos hkn]
  ring

/-! ### Part 6: Gladkovskii continued fraction `W k` and truncation agreement -/

private noncomputable def W (k : ℕ) : PowerSeries ℚ :=
  subY (V k)

private lemma constantCoeff_W (k : ℕ) : PowerSeries.constantCoeff (W k) = 1 := by
  rw [W, constantCoeff_subY, constantCoeff_V]

private lemma gladStep_W (k : ℕ) : gladStep k (W (k + 1)) = W k := by
  let a : PowerSeries ℚ := PowerSeries.C ((36 * (k + 1) ^ 2 : ℕ) : ℚ) * PowerSeries.X ^ 2
  let b15 : PowerSeries ℚ := (1 + PowerSeries.C (5 : ℚ) * PowerSeries.X) ^ 2
  have hb15_c : PowerSeries.constantCoeff b15 = 1 := by simp [b15]
  have hb15_inv : invUnit1 b15 = q15 ^ 2 := by
    symm
    refine invUnit1_unique hb15_c ?_
    calc
      b15 * q15 ^ 2 = ((1 + PowerSeries.C (5 : ℚ) * PowerSeries.X) * q15) ^ 2 := by
        simp only [b15]; ring
      _ = 1 := by
        dsimp only [q15]
        rw [mul_invUnit1 constantCoeff_one_add_five_X, one_pow]
  have hWk_inv : invUnit1 (W k) = 1 + a * q15 ^ 2 * W (k + 1) := by
    rw [W, ← subY_invUnit1 (constantCoeff_V k), invUnit1_V_eq k]
    rw [subY_add, subY_one, subY_mul, subY_mul, subY_C,
      show PowerSeries.X ^ 2 = PowerSeries.X * PowerSeries.X from sq PowerSeries.X,
      subY_mul, subY_X]
    simp only [a, y, W, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_add, Nat.cast_one,
      map_mul, map_pow, map_add, map_one]
    have hC36 : PowerSeries.C (36 : ℚ) = PowerSeries.C (6 : ℚ) * PowerSeries.C (6 : ℚ) := by
      rw [← map_mul]; norm_num
    rw [hC36]
    ring
  let D : PowerSeries ℚ := a + b15 * invUnit1 (W (k + 1))
  have hD_c : PowerSeries.constantCoeff D = 1 := by
    simp [D, a, b15, constantCoeff_invUnit1]
  have hD_mul : D * (q15 ^ 2 * W (k + 1)) = invUnit1 (W k) := by
    rw [hWk_inv]
    have hbq : b15 * q15 ^ 2 = 1 := by
      rw [← hb15_inv, mul_invUnit1 hb15_c]
    calc
      D * (q15 ^ 2 * W (k + 1))
        = a * q15 ^ 2 * W (k + 1) + (b15 * q15 ^ 2) * (invUnit1 (W (k + 1)) * W (k + 1)) := by
            simp only [D]; ring
      _ = 1 + a * q15 ^ 2 * W (k + 1) := by
            rw [hbq, invUnit1_mul (constantCoeff_W (k + 1))]; ring
  have hWD : W k * D = D - a := by
    have h1 : W k * D * (q15 ^ 2 * W (k + 1)) = 1 := by
      rw [mul_assoc, hD_mul, mul_invUnit1 (constantCoeff_W k)]
    have h2 : (q15 ^ 2 * W (k + 1)) * (b15 * invUnit1 (W (k + 1))) = 1 := by
      have hbq : q15 ^ 2 * b15 = 1 := by rw [← hb15_inv, invUnit1_mul hb15_c]
      calc
        (q15 ^ 2 * W (k + 1)) * (b15 * invUnit1 (W (k + 1)))
          = (q15 ^ 2 * b15) * (W (k + 1) * invUnit1 (W (k + 1))) := by ring
        _ = 1 := by rw [hbq, mul_invUnit1 (constantCoeff_W (k + 1)), mul_one]
    calc
      W k * D = (W k * D) * ((q15 ^ 2 * W (k + 1)) * (b15 * invUnit1 (W (k + 1)))) := by
          rw [h2, mul_one]
      _ = (W k * D * (q15 ^ 2 * W (k + 1))) * (b15 * invUnit1 (W (k + 1))) := by ring
      _ = b15 * invUnit1 (W (k + 1)) := by rw [h1, one_mul]
      _ = D - a := by simp only [D]; ring
  change 1 - a * invUnit1 D = W k
  calc
    1 - a * invUnit1 D = (D - a) * invUnit1 D := by
      rw [sub_mul, mul_invUnit1 hD_c]
    _ = (W k * D) * invUnit1 D := by rw [hWD]
    _ = W k * (D * invUnit1 D) := mul_assoc _ _ _
    _ = W k := by rw [mul_invUnit1 hD_c, mul_one]

private def EqMod (m : ℕ) (F G : PowerSeries ℚ) : Prop :=
  ∀ j < m, PowerSeries.coeff j F = PowerSeries.coeff j G

private lemma EqMod_add {m : ℕ} {F₁ F₂ G₁ G₂ : PowerSeries ℚ}
    (hF : EqMod m F₁ F₂) (hG : EqMod m G₁ G₂) : EqMod m (F₁ + G₁) (F₂ + G₂) := by
  intro j hj
  simp [hF j hj, hG j hj]

private lemma EqMod_sub {m : ℕ} {F₁ F₂ G₁ G₂ : PowerSeries ℚ}
    (hF : EqMod m F₁ F₂) (hG : EqMod m G₁ G₂) : EqMod m (F₁ - G₁) (F₂ - G₂) := by
  intro j hj
  simp [hF j hj, hG j hj]

private lemma EqMod_mul {m : ℕ} {F₁ F₂ G₁ G₂ : PowerSeries ℚ}
    (hF : EqMod m F₁ F₂) (hG : EqMod m G₁ G₂) : EqMod m (F₁ * G₁) (F₂ * G₂) := by
  intro j hj
  simp only [PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [hF p.1 (by omega), hG p.2 (by omega)]

private lemma EqMod_invUnit1 {m : ℕ} {F₁ F₂ : PowerSeries ℚ}
    (hF : EqMod m F₁ F₂) : EqMod m (invUnit1 F₁) (invUnit1 F₂) := by
  have haux : ∀ j < m,
      invOneSubAux (PowerSeries.mk fun n => -PowerSeries.coeff (n + 1) F₁) j =
      invOneSubAux (PowerSeries.mk fun n => -PowerSeries.coeff (n + 1) F₂) j := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      cases j with
      | zero => simp [invOneSubAux]
      | succ r =>
        simp only [invOneSubAux, PowerSeries.coeff_mk]
        apply Finset.sum_congr rfl
        intro i hi
        have hir : i < r + 1 := Finset.mem_range.mp hi
        rw [hF (i + 1) (by omega), ih (r - i) (by omega) (by omega)]
  intro j hj
  simpa [invUnit1, invOneSub] using haux j hj

private lemma EqMod_X_sq_mul {m : ℕ} {F₁ F₂ : PowerSeries ℚ}
    (hF : EqMod m F₁ F₂) : EqMod (m + 2) (PowerSeries.X ^ 2 * F₁) (PowerSeries.X ^ 2 * F₂) := by
  intro j hj
  rw [coeff_X_sq_mul, coeff_X_sq_mul]
  split_ifs with hj2
  · rfl
  · exact hF (j - 2) (by omega)

private lemma EqMod_gladStep {m : ℕ} {k : ℕ} {t₁ t₂ : PowerSeries ℚ}
    (ht : EqMod m t₁ t₂) : EqMod (m + 2) (gladStep k t₁) (gladStep k t₂) := by
  simp only [gladStep]
  apply EqMod_sub (fun _ _ => rfl)
  rw [mul_assoc, mul_assoc]
  apply EqMod_mul (fun _ _ => rfl)
  apply EqMod_X_sq_mul
  apply EqMod_invUnit1
  apply EqMod_add (fun _ _ => rfl)
  apply EqMod_mul (fun _ _ => rfl)
  exact EqMod_invUnit1 ht

private lemma EqMod_one_W (k : ℕ) : EqMod 2 1 (W k) := by
  rw [← gladStep_W k]
  intro j hj
  simp only [gladStep, map_sub, mul_assoc, PowerSeries.coeff_C_mul, coeff_X_sq_mul, hj, ↓reduceIte,
    mul_zero, sub_zero]

private lemma EqMod_gladFold (d : ℕ) : ∀ k : ℕ, EqMod (2 * d + 2) (gladFold k d 1) (W k) := by
  induction d with
  | zero =>
    intro k
    simpa [gladFold] using EqMod_one_W k
  | succ r ih =>
    intro k
    rw [gladFold, ← gladStep_W k]
    have h := EqMod_gladStep (k := k) (ih (k + 1))
    simpa [show 2 * (r + 1) + 2 = 2 * r + 2 + 2 by omega] using h

private theorem main_proof :
    ∀ n N : ℕ, n ≤ 2 * N → PowerSeries.coeff n (gladGF N) = (oeis_a156330Val n : ℚ) := by
  intro n N hN
  have hfold : EqMod (2 * N + 2) (gladFold 0 N 1) (W 0) := EqMod_gladFold N 0
  have hgf : EqMod (2 * N + 2) (gladGF N) (W 0 * q15) := by
    exact EqMod_mul hfold (fun _ _ => rfl)
  have hV0 : V 0 = U 0 := by
    have h1 : invUnit1 (1 : PowerSeries ℚ) = 1 :=
      (invUnit1_unique (by simp) (one_mul 1)).symm
    simp [V, Uprev, h1]
  rw [hgf n (by omega), W, hV0, coeff_subY_U0_mul_q15, oeis_a156330Val_eq_f]

end OMA.A156330Proof

open OMA.A156330Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a156330.main :=
  main_proof
