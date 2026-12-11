import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2
import Mathlib

/-!
# Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H1

We show vacuously that no odd primitive abundant integer `n < 10 ^ 21` has 8 distinct prime
factors with `3 ^ 22 ∣ n`. Writing `n = 3 ^ a * m` with `3 ∤ m`, the gap between
`n.Abundant` and `(n / 3).Deficient` forces `a = 22` and `1 ≤ 3 * σ(m) - 4 * m ≤ 4`.
Since `m` has 7 odd prime factors `≥ 5` and `m < 10 ^ 21 / 3 ^ 22`, at least two prime
factors of `m` have odd exponent, forcing `4 ∣ σ(m)`, hence `3 * σ(m) = 4 * m + 4` and
`3 ^ 22 ≤ m ≤ 31866355453`. A certified branch-and-bound search over the 7 prime factors
of `m` (with exact linear resolution for the 7th prime) eliminates all possibilities.
-/

namespace OMA.E470H3R2H1

open Finset

private abbrev sigma (n : ℕ) : ℕ := ArithmeticFunction.sigma 1 n

private def MAX_M : ℕ := 31866355453
private def MIN_M : ℕ := 31381059609

private def sigPow (p e : ℕ) : ℕ := ∑ i ∈ range (e + 1), p ^ i

private def listProd : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: xs => p ^ e * listProd xs

private def listSig : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: xs => sigPow p e * listSig xs

private def TailValid : ℕ → List (ℕ × ℕ) → Prop
  | _, [] => True
  | nextP, (p, e) :: xs =>
    nextP ≤ p ∧ p.Prime ∧ Odd p ∧ 0 < e ∧ TailValid (p + 2) xs

private lemma sigma_eq_sum_divisors (n : ℕ) : sigma n = ∑ d ∈ n.divisors, d := by
  simp [sigma, ArithmeticFunction.sigma_apply]

private lemma sigma_abundant_iff {n : ℕ} :
    n.Abundant ↔ 2 * n < sigma n := by
  rw [Nat.Abundant, sigma_eq_sum_divisors, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private lemma sigma_deficient_iff {n : ℕ} :
    n.Deficient ↔ sigma n < 2 * n := by
  rw [Nat.Deficient, sigma_eq_sum_divisors, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private lemma sigma_mul_of_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    sigma (a * b) = sigma a * sigma b :=
  ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h

private lemma sigma_prime_pow_eq {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma (p ^ e) = sigPow p e := by
  simp [sigma, sigPow, ArithmeticFunction.sigma_apply_prime_pow hp]

private lemma sigPow_succ (p e : ℕ) : sigPow p (e + 1) = sigPow p e + p ^ (e + 1) := by
  simp [sigPow, Finset.sum_range_succ]

private lemma sigPow_one (p : ℕ) : sigPow p 1 = 1 + p := by
  simp [sigPow, Finset.sum_range_succ]

private lemma sigPow_mul_pred (p e : ℕ) (hp : 1 ≤ p) :
    sigPow p e * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero =>
    simp [sigPow]
    omega
  | succ e ih =>
    rw [sigPow_succ, add_mul]
    have h1 : p ^ (e + 1) * (p - 1) + p ^ (e + 1) = p ^ (e + 2) := by
      have : p ^ (e + 1) * (p - 1 + 1) = p ^ (e + 2) := by
        rw [Nat.sub_add_cancel hp]; ring
      linarith
    linarith

private lemma two_mul_sigma_three_pow (a : ℕ) :
    2 * sigma (3 ^ a) + 1 = 3 ^ (a + 1) := by
  rw [sigma_prime_pow_eq (by decide : Nat.Prime 3)]
  have h := sigPow_mul_pred 3 a (by decide)
  linarith

private lemma sigPow_mul_pred_lt {p q e : ℕ} (hq : 2 ≤ q) (hqp : q ≤ p) :
    sigPow p e * (q - 1) < p ^ e * q := by
  have h1 := sigPow_mul_pred p e (by omega)
  have h2 : sigPow p e * (p - 1) < p ^ e * p := by
    rw [← pow_succ]
    omega
  have h3 : (q - 1) * p ≤ q * (p - 1) := by
    have : (q - 1) * p + p = q * p := by
      rw [← add_one_mul, Nat.sub_add_cancel (by omega)]
    have : q * (p - 1) + q = q * p := by
      rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
    omega
  have hp0 : 0 < p := by omega
  nlinarith

private lemma sigPow_ge_succ {p e : ℕ} (he : 0 < e) :
    p ^ e + 1 ≤ sigPow p e := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  rw [Nat.succ_eq_add_one, sigPow_succ]
  have h1 : 1 ≤ sigPow p k := by
    induction k with
    | zero => simp [sigPow]
    | succ j ih => rw [sigPow_succ]; omega
  omega

private lemma even_sigPow_of_odd {p e : ℕ} (hpo : Odd p) (he : Odd e) :
    2 ∣ sigPow p e := by
  obtain ⟨k, rfl⟩ := he
  induction k with
  | zero =>
    obtain ⟨t, rfl⟩ := hpo
    change 2 ∣ sigPow (2 * t + 1) 1
    rw [sigPow_one]
    exact ⟨t + 1, by ring⟩
  | succ k ih =>
    have hstep : sigPow p (2 * (k + 1) + 1) =
        sigPow p (2 * k + 1) + p ^ (2 * k + 2) + p ^ (2 * k + 3) := by
      have h1 : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by omega
      have h2 : 2 * k + 2 = (2 * k + 1) + 1 := by omega
      rw [h1, sigPow_succ, h2, sigPow_succ]
    rw [hstep, add_assoc]
    apply dvd_add ih
    have ho1 : Odd (p ^ (2 * k + 2)) := hpo.pow
    have ho2 : Odd (p ^ (2 * k + 3)) := hpo.pow
    obtain ⟨a, ha⟩ := ho1
    obtain ⟨b, hb⟩ := ho2
    rw [ha, hb]
    exact ⟨a + b + 1, by ring⟩

private lemma listProd_pos : ∀ {b : ℕ} {xs : List (ℕ × ℕ)}, TailValid b xs → 0 < listProd xs
  | _, [], _ => by simp [listProd]
  | _, (p, e) :: xs, ⟨_, hp, _, _, htail⟩ => by
    simp only [listProd]
    exact Nat.mul_pos (pow_pos hp.pos e) (listProd_pos htail)

private lemma listProd_gt_one {b : ℕ} {xs : List (ℕ × ℕ)} (hv : TailValid b xs) (hne : xs ≠ []) :
    1 < listProd xs := by
  cases xs with
  | nil => exact (hne rfl).elim
  | cons x xs =>
    obtain ⟨p, e⟩ := x
    obtain ⟨_, hp, _, he, htail⟩ := hv
    have hpe : 1 < p ^ e := one_lt_pow₀ hp.one_lt he.ne'
    have hpos : 0 < listProd xs := listProd_pos htail
    simp only [listProd]
    nlinarith

private lemma listSig_ge_succ {b : ℕ} {xs : List (ℕ × ℕ)} (hv : TailValid b xs) (hne : xs ≠ []) :
    listProd xs + 1 ≤ listSig xs := by
  induction xs generalizing b with
  | nil => exact (hne rfl).elim
  | cons x xs ih =>
    obtain ⟨p, e⟩ := x
    obtain ⟨_, hp, _, he, htail⟩ := hv
    simp only [listProd, listSig]
    have hpe : p ^ e + 1 ≤ sigPow p e := sigPow_ge_succ he
    cases xs with
    | nil =>
      simp only [listProd, listSig, mul_one]
      exact hpe
    | cons y ys =>
      have hrest := ih htail (by simp)
      have hp1 : 1 ≤ p ^ e := Nat.one_le_pow e p hp.pos
      have hl1 : 1 ≤ listProd (y :: ys) := listProd_pos htail
      nlinarith

private lemma tailValid_mono {a b : ℕ} {xs : List (ℕ × ℕ)} (hab : a ≤ b) (hv : TailValid b xs) :
    TailValid a xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    obtain ⟨p, e⟩ := x
    exact ⟨hab.trans hv.1, hv.2⟩

private lemma not_dvd_listProd_of_lt :
    ∀ {b p : ℕ} {xs : List (ℕ × ℕ)}, TailValid b xs → p.Prime → p < b → ¬ p ∣ listProd xs
  | _, _, [], _, hp, _ => by
    simp [listProd]
    exact hp.ne_one
  | _, p, (q, e) :: xs, ⟨hbq, hq, _, _, htail⟩, hp, hpb => by
    simp only [listProd]
    intro hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · have hpq : p ∣ q := hp.dvd_of_dvd_pow h1
      have := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
      omega
    · exact not_dvd_listProd_of_lt htail hp (by omega) h2

private lemma sigma_listProd_eq_listSig :
    ∀ {b : ℕ} {xs : List (ℕ × ℕ)}, TailValid b xs → sigma (listProd xs) = listSig xs
  | _, [], _ => by simp [sigma, listProd, listSig]
  | _, (p, e) :: xs, ⟨_, hp, _, _, htail⟩ => by
    simp only [listProd, listSig]
    have hndvd : ¬ p ∣ listProd xs := not_dvd_listProd_of_lt htail hp (by omega)
    have hcop : Nat.Coprime (p ^ e) (listProd xs) :=
      (hp.coprime_iff_not_dvd.mpr hndvd).pow_left e
    rw [sigma_mul_of_coprime hcop, sigma_prime_pow_eq hp e, sigma_listProd_eq_listSig htail]

private lemma tailValid_append {b : ℕ} {xs ys : List (ℕ × ℕ)} (hv : TailValid b (xs ++ ys)) :
    TailValid b xs ∧ ∃ c, TailValid c ys := by
  induction xs generalizing b with
  | nil => exact ⟨trivial, b, hv⟩
  | cons x xs ih =>
    obtain ⟨p, e⟩ := x
    obtain ⟨h1, h2, h3, h4, htail⟩ := hv
    obtain ⟨hxs, c, hys⟩ := ih htail
    exact ⟨⟨h1, h2, h3, h4, hxs⟩, c, hys⟩

private lemma listProd_append (xs ys : List (ℕ × ℕ)) :
    listProd (xs ++ ys) = listProd xs * listProd ys := by
  induction xs with
  | nil => simp [listProd]
  | cons x xs ih =>
    obtain ⟨p, e⟩ := x
    simp [listProd, ih, mul_assoc]

private lemma listSig_append (xs ys : List (ℕ × ℕ)) :
    listSig (xs ++ ys) = listSig xs * listSig ys := by
  induction xs with
  | nil => simp [listSig]
  | cons x xs ih =>
    obtain ⟨p, e⟩ := x
    simp [listSig, ih, mul_assoc]

private def hasSmallFactor (n : ℕ) : Bool :=
  (3 < n && n % 3 == 0) ||
  (5 < n && n % 5 == 0) ||
  (7 < n && n % 7 == 0) ||
  (11 < n && n % 11 == 0)

private lemma not_prime_of_hasSmallFactor {n : ℕ} (h : hasSmallFactor n = true) : ¬ n.Prime := by
  intro hp
  unfold hasSmallFactor at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with (((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩)
  · rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h2) with h3 | h3 <;> omega
  · rcases hp.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h2) with h3 | h3 <;> omega
  · rcases hp.eq_one_or_self_of_dvd 7 (Nat.dvd_of_mod_eq_zero h2) with h3 | h3 <;> omega
  · rcases hp.eq_one_or_self_of_dvd 11 (Nat.dvd_of_mod_eq_zero h2) with h3 | h3 <;> omega

private def tailMinProd (nextP : ℕ) : ℕ → ℕ
  | 0 => 1
  | r + 1 => nextP * tailMinProd (nextP + 2) r

private def tailUbNum (nextP : ℕ) : ℕ → ℕ
  | 0 => 1
  | r + 1 => nextP * tailUbNum (nextP + 2) r

private def tailUbDen (nextP : ℕ) : ℕ → ℕ
  | 0 => 1
  | r + 1 => (nextP - 1) * tailUbDen (nextP + 2) r

private lemma tailMinProd_le_listProd :
    ∀ {nextP : ℕ} {xs : List (ℕ × ℕ)}, TailValid nextP xs →
      tailMinProd nextP xs.length ≤ listProd xs
  | _, [], _ => by simp [tailMinProd, listProd]
  | nextP, (p, e) :: xs, ⟨hnp, hp, _, he, htail⟩ => by
    simp only [List.length_cons, tailMinProd, listProd]
    have hpe : nextP ≤ p ^ e := hnp.trans (Nat.le_self_pow he.ne' p)
    have hrest : tailMinProd (nextP + 2) xs.length ≤ listProd xs :=
      tailMinProd_le_listProd (tailValid_mono (by omega) htail)
    exact Nat.mul_le_mul hpe hrest

private lemma listSig_mul_tailUbDen_lt :
    ∀ {nextP : ℕ} {xs : List (ℕ × ℕ)}, 2 ≤ nextP → TailValid nextP xs → xs ≠ [] →
      listSig xs * tailUbDen nextP xs.length < listProd xs * tailUbNum nextP xs.length
  | _, [], _, _, hne => (hne rfl).elim
  | nextP, (p, e) :: xs, h2, ⟨hnp, hp, _, he, htail⟩, _ => by
    simp only [List.length_cons, listSig, listProd, tailUbDen, tailUbNum]
    have hhead : sigPow p e * (nextP - 1) < p ^ e * nextP := sigPow_mul_pred_lt h2 hnp
    cases xs with
    | nil =>
      simp only [List.length_nil, listSig, listProd, tailUbDen, tailUbNum, mul_one]
      exact hhead
    | cons y ys =>
      have hrest := listSig_mul_tailUbDen_lt (by omega : 2 ≤ nextP + 2)
        (tailValid_mono (by omega) htail) (by simp)
      have hpos1 : 0 < listSig (y :: ys) * tailUbDen (nextP + 2) (y :: ys).length := by
        have hls : 0 < listSig (y :: ys) := by
          have := listSig_ge_succ htail (by simp)
          omega
        have hden : ∀ (a k : ℕ), 2 ≤ a → 0 < tailUbDen a k := by
          intro a k ha
          induction k generalizing a with
          | zero => simp [tailUbDen]
          | succ k ih =>
            simp only [tailUbDen]
            exact Nat.mul_pos (by omega) (ih (a + 2) (by omega))
        exact Nat.mul_pos hls (hden (nextP + 2) (y :: ys).length (by omega))
      have hpos2 : 0 < p ^ e * nextP := Nat.mul_pos (pow_pos hp.pos e) (by omega)
      have hmul : (sigPow p e * (nextP - 1)) * (listSig (y :: ys) * tailUbDen (nextP + 2) (y :: ys).length) <
          (p ^ e * nextP) * (listProd (y :: ys) * tailUbNum (nextP + 2) (y :: ys).length) :=
        Nat.mul_lt_mul_of_lt_of_lt hhead hrest
      calc sigPow p e * listSig (y :: ys) * ((nextP - 1) * tailUbDen (nextP + 2) (y :: ys).length)
          = (sigPow p e * (nextP - 1)) * (listSig (y :: ys) * tailUbDen (nextP + 2) (y :: ys).length) := by ring
        _ < (p ^ e * nextP) * (listProd (y :: ys) * tailUbNum (nextP + 2) (y :: ys).length) := hmul
        _ = p ^ e * listProd (y :: ys) * (nextP * tailUbNum (nextP + 2) (y :: ys).length) := by ring

private lemma tailUbDen_pos (a k : ℕ) (ha : 2 ≤ a) : 0 < tailUbDen a k := by
  induction k generalizing a with
  | zero => simp [tailUbDen]
  | succ k ih =>
    simp only [tailUbDen]
    exact Nat.mul_pos (by omega) (ih (a + 2) (by omega))

private def checkBase (nextP curM curSig : ℕ) : Bool :=
  if curM * nextP * nextP ≤ MAX_M then false
  else
    let d := 4 * curM - 3 * curSig
    let rhs := 3 * curSig - 4
    if d == 0 then false
    else if rhs % d == 0 then
      let p := rhs / d
      !(nextP ≤ p && MIN_M ≤ curM * p && curM * p ≤ MAX_M)
    else true

private lemma checkBase_sound {nextP curM curSig p e : ℕ}
    (hchk : checkBase nextP curM curSig = true)
    (hlt : 3 * curSig < 4 * curM)
    (hnp : nextP ≤ p) (he : 0 < e)
    (hmin : MIN_M ≤ curM * p ^ e) (hmax : curM * p ^ e ≤ MAX_M)
    (heq : 3 * (curSig * sigPow p e) = 4 * (curM * p ^ e) + 4) : False := by
  unfold checkBase at hchk
  by_cases hsq : curM * nextP * nextP ≤ MAX_M
  · simp [hsq] at hchk
  · have hno2 : MAX_M < curM * nextP * nextP := by omega
    have hp1 : 1 ≤ p := by
      by_contra h0
      have hp0 : p = 0 := by omega
      rw [hp0, zero_pow he.ne', mul_zero] at hmin
      norm_num [MIN_M] at hmin
    have he1 : e = 1 := by
      by_contra hne
      have hge2 : 2 ≤ e := by omega
      have hp2 : nextP * nextP ≤ p ^ e := by
        calc nextP * nextP ≤ p * p := Nat.mul_le_mul hnp hnp
          _ = p ^ 2 := by ring
          _ ≤ p ^ e := Nat.pow_le_pow_right hp1 hge2
      have hle : curM * nextP * nextP ≤ curM * p ^ e := by
        calc curM * nextP * nextP = curM * (nextP * nextP) := by ring
          _ ≤ curM * p ^ e := Nat.mul_le_mul_left curM hp2
      omega
    subst he1
    rw [pow_one] at hmin hmax heq
    rw [sigPow_one] at heq
    have hd_pos : 0 < 4 * curM - 3 * curSig := by omega
    have hsig_ge : 4 ≤ 3 * curSig := by
      by_contra hlt4
      have h0 : curSig ≤ 1 := by omega
      have hcm : 1 ≤ curM := by omega
      nlinarith
    have hrhs : (4 * curM - 3 * curSig) * p = 3 * curSig - 4 := by
      have hmul : (4 * curM - 3 * curSig) * p + 3 * curSig * p = 4 * curM * p := by
        rw [← add_mul, Nat.sub_add_cancel (by omega)]
      have heq1 : 3 * (curSig * (1 + p)) = 3 * curSig + 3 * curSig * p := by ring
      have heq2 : 4 * (curM * p) = 4 * curM * p := by ring
      omega
    have hrem : (3 * curSig - 4) % (4 * curM - 3 * curSig) = 0 := by
      rw [← hrhs, Nat.mul_mod_right]
    have hp_eq : (3 * curSig - 4) / (4 * curM - 3 * curSig) = p := by
      rw [← hrhs, Nat.mul_div_cancel_left p hd_pos]
    simp only [hsq, ↓reduceIte, hd_pos.ne', beq_iff_eq, hrem, hp_eq,
      Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_le] at hchk
    rcases hchk with (h1 | h2) | h3 <;> omega

private def checkPow (f : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _, _ => false
  | expFuel + 1, rem, p, nextP, curM, curSig, pe, sigPe =>
    if MAX_M < curM * pe * tailMinProd nextP rem then true
    else
      f (curM * pe) (curSig * sigPe) &&
      checkPow f expFuel rem p nextP curM curSig (pe * p) (sigPe + pe * p)

private lemma checkPow_sound {f : ℕ → ℕ → Bool} {expFuel rem p nextP curM curSig k : ℕ}
    {ys : List (ℕ × ℕ)} (hp : 1 ≤ p) (hrem : ys.length = rem) (hvy : TailValid nextP ys)
    (hf : f (curM * p ^ k) (curSig * sigPow p k) = true →
      curM * p ^ k * listProd ys ≤ MAX_M → False) :
    ∀ e, 1 ≤ e → e ≤ k →
      checkPow f expFuel rem p nextP curM curSig (p ^ e) (sigPow p e) = true →
      curM * p ^ k * listProd ys ≤ MAX_M → False := by
  induction expFuel with
  | zero =>
    intro e _ _ hchk _
    exact Bool.false_ne_true hchk
  | succ expFuel ih =>
    intro e he hek hchk hmax
    unfold checkPow at hchk
    split_ifs at hchk with hbig
    · have hpow : p ^ e ≤ p ^ k := Nat.pow_le_pow_right hp hek
      have htail : tailMinProd nextP rem ≤ listProd ys := by
        rw [← hrem]
        exact tailMinProd_le_listProd hvy
      have hle1 : curM * p ^ e ≤ curM * p ^ k := Nat.mul_le_mul_left curM hpow
      have hle2 : curM * p ^ e * tailMinProd nextP rem ≤ curM * p ^ k * listProd ys :=
        Nat.mul_le_mul hle1 htail
      omega
    · simp only [Bool.and_eq_true] at hchk
      rcases Nat.eq_or_lt_of_le hek with rfl | hlt
      · exact hf hchk.1 hmax
      · have hpe : p ^ e * p = p ^ (e + 1) := (pow_succ p e).symm
        rw [hpe, ← sigPow_succ] at hchk
        exact ih (e + 1) (by omega) (by omega) hchk.2 hmax

private def checkBox : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, rem, nextP, curM, curSig =>
    if 4 * curM ≤ 3 * curSig then true
    else if MAX_M < curM * tailMinProd nextP rem then true
    else if 3 * curSig * tailUbNum nextP rem ≤ 4 * curM * tailUbDen nextP rem then true
    else if rem == 1 then checkBase nextP curM curSig
    else if hasSmallFactor nextP then
      checkBox fuel rem (nextP + 2) curM curSig
    else
      checkBox fuel rem (nextP + 2) curM curSig &&
      checkPow (checkBox fuel (rem - 1) (nextP + 2)) 16 (rem - 1) nextP (nextP + 2) curM curSig nextP (1 + nextP)

private lemma checkBox_sound :
    ∀ {fuel rem nextP curM curSig : ℕ} {xs : List (ℕ × ℕ)},
      checkBox fuel rem nextP curM curSig = true →
      2 ≤ nextP → Odd nextP →
      1 ≤ rem → xs.length = rem → TailValid nextP xs →
      MIN_M ≤ curM * listProd xs → curM * listProd xs ≤ MAX_M →
      3 * (curSig * listSig xs) = 4 * (curM * listProd xs) + 4 →
      (∀ pref suf, xs = pref ++ suf → suf ≠ [] →
        3 * (curSig * listSig pref) ≤ 4 * (curM * listProd pref)) →
      False := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ _ _ hchk _ _ _ _ _ _ _ _ _
    exact Bool.false_ne_true hchk
  | succ fuel ih =>
    intro rem nextP curM curSig xs hchk h2 hodd_np hrem1 hlen htv hmin hmax heq hpref
    have hxs_ne : xs ≠ [] := by
      intro hnil
      rw [hnil] at hlen
      simp at hlen
      omega
    have hcur_le : 3 * curSig ≤ 4 * curM := by
      have h0 := hpref [] xs rfl hxs_ne
      simpa [listSig, listProd] using h0
    have hcur_lt : 3 * curSig < 4 * curM := by
      by_contra hge
      have heq0 : 3 * curSig = 4 * curM := by omega
      have hsig_ge := listSig_ge_succ htv hxs_ne
      have hcm_ge : 1 ≤ curM := by
        by_contra h0
        have hcm0 : curM = 0 := by omega
        rw [hcm0] at hmin
        simp [MIN_M] at hmin
      have hmul : 3 * (curSig * listSig xs) = 4 * curM * listSig xs := by
        calc 3 * (curSig * listSig xs) = (3 * curSig) * listSig xs := by ring
          _ = 4 * curM * listSig xs := by rw [heq0]
      have hcm2 : curM = 1 := by nlinarith
      rw [hcm2] at heq0
      omega
    unfold checkBox at hchk
    split_ifs at hchk with h1 h2_big h3_ub h4_rem h5_sf
    · omega
    · have hmp : tailMinProd nextP rem ≤ listProd xs := by
        rw [← hlen]
        exact tailMinProd_le_listProd htv
      have hle : curM * tailMinProd nextP rem ≤ curM * listProd xs := Nat.mul_le_mul_left curM hmp
      omega
    · have hub := listSig_mul_tailUbDen_lt h2 htv hxs_ne
      rw [hlen] at hub
      have hden_pos : 0 < tailUbDen nextP rem := tailUbDen_pos nextP rem h2
      have hlp_pos : 0 < listProd xs := listProd_pos htv
      have hsig_pos : 0 < curSig := by
        by_contra h0
        have hcs0 : curSig = 0 := by omega
        rw [hcs0] at heq
        omega
      have hstep1 : 4 * (curM * listProd xs) * tailUbDen nextP rem <
          3 * (curSig * listSig xs) * tailUbDen nextP rem := by
        have : 4 * (curM * listProd xs) < 3 * (curSig * listSig xs) := by omega
        exact Nat.mul_lt_mul_of_pos_right this hden_pos
      have hstep2 : 3 * (curSig * listSig xs) * tailUbDen nextP rem <
          3 * curSig * (listProd xs * tailUbNum nextP rem) := by
        have hmul := Nat.mul_lt_mul_of_pos_left hub (by positivity : 0 < 3 * curSig)
        linarith
      have hstep3 : 4 * curM * tailUbDen nextP rem * listProd xs <
          3 * curSig * tailUbNum nextP rem * listProd xs := by
        linarith
      have hstep4 : 4 * curM * tailUbDen nextP rem < 3 * curSig * tailUbNum nextP rem :=
        Nat.lt_of_mul_lt_mul_right hstep3
      omega
    · simp only [beq_iff_eq] at h4_rem
      subst h4_rem
      cases xs with
      | nil => simp at hlen
      | cons x ys =>
        cases ys with
        | nil =>
          obtain ⟨p, e⟩ := x
          obtain ⟨hnp, _, _, he, _⟩ := htv
          simp only [listProd, listSig, mul_one] at hmin hmax heq
          exact checkBase_sound hchk hcur_lt hnp he hmin hmax heq
        | cons _ _ => simp at hlen
    · cases xs with
      | nil => exact (hxs_ne rfl).elim
      | cons x ys =>
        obtain ⟨p, e⟩ := x
        obtain ⟨hnp, hp, hpo, he, htail⟩ := htv
        have hne_p : nextP ≠ p := by
          rintro rfl
          exact not_prime_of_hasSmallFactor h5_sf hp
        have hnp2 : nextP + 2 ≤ p := by
          obtain ⟨a, ha⟩ := hodd_np
          obtain ⟨b, hb⟩ := hpo
          omega
        exact ih hchk (by omega) (by obtain ⟨a, ha⟩ := hodd_np; exact ⟨a + 1, by omega⟩)
          hrem1 hlen ⟨hnp2, hp, hpo, he, htail⟩ hmin hmax heq hpref
    · simp only [Bool.and_eq_true] at hchk
      simp only [beq_iff_eq] at h4_rem
      have hrem2 : 2 ≤ rem := by omega
      cases xs with
      | nil => exact (hxs_ne rfl).elim
      | cons x ys =>
        obtain ⟨p, e⟩ := x
        obtain ⟨hnp, hp, hpo, he, htail⟩ := htv
        have hodd_np2 : Odd (nextP + 2) := by
          obtain ⟨a, ha⟩ := hodd_np
          exact ⟨a + 1, by omega⟩
        rcases Nat.eq_or_lt_of_le hnp with rfl | hlt
        · have hylen : ys.length = rem - 1 := by simp at hlen; omega
          have hrem_sub : 1 ≤ rem - 1 := by omega
          have hchk_pow : checkPow (checkBox fuel (rem - 1) (nextP + 2)) 16 (rem - 1) nextP (nextP + 2)
              curM curSig (nextP ^ 1) (sigPow nextP 1) = true := by
            simpa [pow_one, sigPow_one] using hchk.2
          refine checkPow_sound (k := e) (by omega : 1 ≤ nextP) hylen htail ?_ 1 (le_refl 1) he hchk_pow ?_
          · intro hf_ok hmax'
            refine ih hf_ok (by omega) hodd_np2 hrem_sub hylen htail ?_ hmax' ?_ ?_
            · simpa [listProd, mul_assoc] using hmin
            · simpa [listProd, listSig, mul_assoc] using heq
            · intro pref suf hys hsuf
              have hfull := hpref ((nextP, e) :: pref) suf (by simp [hys]) hsuf
              simpa [listProd, listSig, mul_assoc] using hfull
          · simpa [listProd, mul_assoc] using hmax
        · have hnp2 : nextP + 2 ≤ p := by
            obtain ⟨a, ha⟩ := hodd_np
            obtain ⟨b, hb⟩ := hpo
            omega
          exact ih hchk.1 (by omega) hodd_np2 hrem1 hlen ⟨hnp2, hp, hpo, he, htail⟩ hmin hmax heq hpref

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem checkBox_ok : checkBox 70 7 5 1 1 = true := by
  decide +kernel

private lemma tailValid_of_sorted {xs : List (ℕ × ℕ)} {b : ℕ}
    (hlo : ∀ x ∈ xs, b ≤ x.1)
    (hlocal : ∀ x ∈ xs, x.1.Prime ∧ Odd x.1 ∧ 0 < x.2)
    (horder : xs.Pairwise (fun x y => x.1 < y.1)) : TailValid b xs := by
  induction xs generalizing b with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨p, e⟩ := x
    have hbp : b ≤ p := hlo (p, e) (by simp)
    obtain ⟨hp, hpo, he⟩ := hlocal (p, e) (by simp)
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp horder
    refine ⟨hbp, hp, hpo, he, ih ?_ (fun z hz => hlocal z (List.mem_cons_of_mem _ hz)) htail⟩
    intro z hz
    have hlt : p < z.1 := hhead z hz
    have hzo : Odd z.1 := (hlocal z (List.mem_cons_of_mem _ hz)).2.1
    obtain ⟨a, ha⟩ := hpo
    obtain ⟨c, hc⟩ := hzo
    omega

private lemma prod_ge_tailMinProd {b : ℕ} {L : List ℕ}
    (hlo : ∀ p ∈ L, b ≤ p) (hodd : ∀ p ∈ L, Odd p) (hsort : L.Pairwise (· < ·)) :
    tailMinProd b L.length ≤ L.prod := by
  induction L generalizing b with
  | nil => simp [tailMinProd]
  | cons p ps ih =>
    simp only [List.length_cons, List.prod_cons, tailMinProd]
    have hbp : b ≤ p := hlo p (by simp)
    have hpo : Odd p := hodd p (by simp)
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hsort
    have hrest : tailMinProd (b + 2) ps.length ≤ ps.prod := by
      apply ih
      · intro q hq
        have hlt : p < q := hhead q hq
        have hqo : Odd q := hodd q (List.mem_cons_of_mem _ hq)
        obtain ⟨a, ha⟩ := hpo
        obtain ⟨c, hc⟩ := hqo
        omega
      · exact fun q hq => hodd q (List.mem_cons_of_mem _ hq)
      · exact htail
    exact Nat.mul_le_mul hbp hrest

private lemma four_dvd_sigma_of_bounds {m : ℕ}
    (hm_pos : 0 < m) (hm_odd : Odd m) (hm_not3 : ¬ 3 ∣ m)
    (hm_card : m.primeFactors.card = 7) (hm_le : m ≤ MAX_M) :
    4 ∣ sigma m := by
  let E := m.primeFactors.filter (fun p => Even (m.factorization p))
  let O := m.primeFactors.filter (fun p => ¬ Even (m.factorization p))
  have hpart : E.card + O.card = m.primeFactors.card :=
    Finset.card_filter_add_card_filter_not (fun p => Even (m.factorization p))
  have hO_ge2 : 2 ≤ O.card := by
    by_contra hlt
    have hE_ge6 : 6 ≤ E.card := by omega
    let L := E.sort (· ≤ ·)
    have hL_len : 6 ≤ L.length := by simpa [L, Finset.length_sort] using hE_ge6
    have hL_sort : L.Pairwise (· < ·) := E.sortedLT_sort.pairwise
    have hL_mem : ∀ p ∈ L, p ∈ m.primeFactors ∧ Even (m.factorization p) := by
      intro p hp
      have hpE : p ∈ E := (Finset.mem_sort (· ≤ ·)).mp hp
      exact Finset.mem_filter.mp hpE
    have hL_odd : ∀ p ∈ L, Odd p := fun p hp =>
      hm_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors (hL_mem p hp).1)
    have hL_ge5 : ∀ p ∈ L, 5 ≤ p := by
      intro p hp
      have hpf := (hL_mem p hp).1
      have hpr := Nat.prime_of_mem_primeFactors hpf
      have hpo := hL_odd p hp
      have hne3 : p ≠ 3 := by
        rintro rfl
        exact hm_not3 (Nat.dvd_of_mem_primeFactors hpf)
      obtain ⟨k, hk⟩ := hpo
      have := hpr.two_le
      omega
    have hL_prod_ge : tailMinProd 5 L.length ≤ L.prod :=
      prod_ge_tailMinProd hL_ge5 hL_odd hL_sort
    have htmp_mono : tailMinProd 5 6 ≤ tailMinProd 5 L.length := by
      have haux : ∀ a k1 k2, 1 ≤ a → k1 ≤ k2 → tailMinProd a k1 ≤ tailMinProd a k2 := by
        intro a k1 k2 ha hk
        induction k1 generalizing a k2 with
        | zero =>
          simp only [tailMinProd]
          clear hk
          induction k2 generalizing a with
          | zero => simp [tailMinProd]
          | succ j ih =>
            simp only [tailMinProd]
            have h1 := ih (a + 2) (by omega)
            nlinarith
        | succ k1 ih =>
          cases k2 with
          | zero => omega
          | succ k2 =>
            simp only [tailMinProd]
            exact Nat.mul_le_mul_left a (ih (a + 2) k2 (by omega) (by omega))
      exact haux 5 6 L.length (by decide) hL_len
    have hL_ge_num : 675675 ≤ L.prod := by
      have hval : tailMinProd 5 6 = 675675 := by decide
      omega
    have hE_prod_eq : ∏ p ∈ E, p = L.prod := by
      simpa [L, Finset.sort_toFinset] using List.prod_toFinset id (E.sort_nodup (· ≤ ·))
    have hsq_dvd : (∏ p ∈ E, p) ^ 2 ∣ m := by
      have h1 : (∏ p ∈ E, p) ^ 2 = ∏ p ∈ E, p ^ 2 := by
        rw [Finset.prod_pow]
      rw [h1]
      have h2 : (∏ p ∈ E, p ^ 2) ∣ ∏ p ∈ E, p ^ m.factorization p := by
        apply Finset.prod_dvd_prod_of_dvd
        intro p hp
        have hmem := Finset.mem_filter.mp hp
        have hpos : 0 < m.factorization p :=
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization m ▸ hmem.1))
        obtain ⟨k, hk⟩ := hmem.2
        exact Nat.pow_dvd_pow p (by omega : 2 ≤ m.factorization p)
      have h3 : (∏ p ∈ E, p ^ m.factorization p) ∣ ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
        Finset.prod_dvd_prod_of_subset E m.primeFactors _ (Finset.filter_subset _ _)
      have h4 : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m :=
        (Nat.prod_primeFactors_pow_factorization hm_pos.ne').symm
      rw [h4] at h3
      exact h2.trans h3
    have hle_m : (L.prod) ^ 2 ≤ m := by
      rw [← hE_prod_eq]
      exact Nat.le_of_dvd hm_pos hsq_dvd
    have hsq_ge : 675675 ^ 2 ≤ (L.prod) ^ 2 := Nat.pow_le_pow_left hL_ge_num 2
    have hcontra : MAX_M < 675675 ^ 2 := by norm_num [MAX_M]
    omega
  obtain ⟨p, hpO, q, hqO, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < O.card)
  obtain ⟨hp_mem, hp_odd_exp⟩ := Finset.mem_filter.mp hpO
  obtain ⟨hq_mem, hq_odd_exp⟩ := Finset.mem_filter.mp hqO
  have hp_prime := Nat.prime_of_mem_primeFactors hp_mem
  have hq_prime := Nat.prime_of_mem_primeFactors hq_mem
  have hp_odd : Odd p := hm_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp_mem)
  have hq_odd : Odd q := hm_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq_mem)
  have hpe_odd : Odd (m.factorization p) := Nat.not_even_iff_odd.mp hp_odd_exp
  have hqe_odd : Odd (m.factorization q) := Nat.not_even_iff_odd.mp hq_odd_exp
  have h2p : 2 ∣ sigma (p ^ m.factorization p) := by
    rw [sigma_prime_pow_eq hp_prime]
    exact even_sigPow_of_odd hp_odd hpe_odd
  have h2q : 2 ∣ sigma (q ^ m.factorization q) := by
    rw [sigma_prime_pow_eq hq_prime]
    exact even_sigPow_of_odd hq_odd hqe_odd
  -- Express sigma m as product over prime factors
  let f : ℕ → ℕ := fun r => r ^ m.factorization r
  have hm_eq : m = f p * (f q * ∏ r ∈ (m.primeFactors.erase p).erase q, f r) := by
    have h1 := Nat.prod_primeFactors_pow_factorization hm_pos.ne'
    rw [← Finset.mul_prod_erase _ _ hp_mem] at h1
    have hq_mem' : q ∈ m.primeFactors.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hq_mem⟩
    rw [← Finset.mul_prod_erase _ _ hq_mem'] at h1
    exact h1
  have hcop_pq : Nat.Coprime (f p) (f q) :=
    ((Nat.coprime_primes hp_prime hq_prime).mpr hpq).pow _ _
  have hcop_p_rest : Nat.Coprime (f p) (∏ r ∈ (m.primeFactors.erase p).erase q, f r) := by
    apply Nat.Coprime.prod_right
    intro r hr
    have hr1 := Finset.mem_erase.mp hr
    have hr2 := Finset.mem_erase.mp hr1.2
    have hr_prime := Nat.prime_of_mem_primeFactors hr2.2
    exact ((Nat.coprime_primes hp_prime hr_prime).mpr hr2.1.symm).pow _ _
  have hcop_q_rest : Nat.Coprime (f q) (∏ r ∈ (m.primeFactors.erase p).erase q, f r) := by
    apply Nat.Coprime.prod_right
    intro r hr
    have hr1 := Finset.mem_erase.mp hr
    have hr2 := Finset.mem_erase.mp hr1.2
    have hr_prime := Nat.prime_of_mem_primeFactors hr2.2
    exact ((Nat.coprime_primes hq_prime hr_prime).mpr hr1.1.symm).pow _ _
  have hsig_eq : sigma m = sigma (f p) * (sigma (f q) * sigma (∏ r ∈ (m.primeFactors.erase p).erase q, f r)) := by
    conv_lhs => rw [hm_eq]
    rw [sigma_mul_of_coprime (hcop_pq.mul_right hcop_p_rest), sigma_mul_of_coprime hcop_q_rest]
  rw [hsig_eq]
  have h4 : 2 * 2 ∣ sigma (f p) * sigma (f q) := Nat.mul_dvd_mul h2p h2q
  have h4' : 4 ∣ sigma (f p) * sigma (f q) * sigma (∏ r ∈ (m.primeFactors.erase p).erase q, f r) :=
    dvd_mul_of_dvd_left h4 _
  simpa [mul_assoc] using h4'

theorem main_proof :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2.H1 := by
  intro n hn_lt hodd habund hdef h3dvd hcard h22
  exfalso
  have hn_pos : 0 < n := hodd.pos
  have hn_ne : n ≠ 0 := hn_pos.ne'
  set a := n.factorization 3 with ha_def
  set m := n / 3 ^ a with hm_def
  have h3a_dvd : 3 ^ a ∣ n := Nat.ordProj_dvd n 3
  have hnm : n = 3 ^ a * m := (Nat.mul_div_cancel' h3a_dvd).symm
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
    rw [hm0, mul_zero] at hnm
    exact hn_ne hnm
  have hm_ne : m ≠ 0 := hm_pos.ne'
  have hm_not3 : ¬ 3 ∣ m := Nat.not_dvd_ordCompl (by decide : Nat.Prime 3) hn_ne
  have hcop3m : Nat.Coprime (3 ^ a) m :=
    ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr hm_not3).pow_left a
  have hm_odd : Odd m := hodd.of_dvd_nat ⟨3 ^ a, by rw [mul_comm]; exact hnm⟩
  -- Step 1: Abundance of n gives 4 * m < 3 * sigma m
  have hsig_n : sigma n = sigma (3 ^ a) * sigma m := by
    rw [hnm, sigma_mul_of_coprime hcop3m]
  have hab_ineq : 2 * n < sigma n := sigma_abundant_iff.mp habund
  have hsig3a := two_mul_sigma_three_pow a
  have h4m_lt : 4 * m < 3 * sigma m := by
    have h1 : 4 * (3 ^ a * m) < (2 * sigma (3 ^ a)) * sigma m := by
      rw [← hnm]
      linarith [hsig_n]
    have h2 : 2 * sigma (3 ^ a) < 3 ^ (a + 1) := by omega
    have h3 : (2 * sigma (3 ^ a)) * sigma m ≤ 3 ^ (a + 1) * sigma m :=
      Nat.mul_le_mul_right (sigma m) (le_of_lt h2)
    have h4 : 3 ^ a * (4 * m) < 3 ^ a * (3 * sigma m) := by
      have : 3 ^ (a + 1) = 3 ^ a * 3 := by rw [pow_succ]
      nlinarith
    exact Nat.lt_of_mul_lt_mul_left h4
  set Δ := 3 * sigma m - 4 * m with hΔ_def
  have hΔ_pos : 1 ≤ Δ := by omega
  have h3sig_eq : 3 * sigma m = 4 * m + Δ := by omega
  -- Step 2: Deficiency of n / 3 = 3^(a-1) * m gives 3^(a-1) * Δ < sigma m
  have hd_eq : 3 ^ (a - 1) * m * 3 = n := by
    rw [hnm]
    have : 3 ^ (a - 1) * 3 = 3 ^ a := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ a)]
    calc 3 ^ (a - 1) * m * 3 = (3 ^ (a - 1) * 3) * m := by ring
      _ = 3 ^ a * m := by rw [this]
  have hd_mem : 3 ^ (a - 1) * m ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors]
    exact ⟨⟨3, hd_eq.symm⟩, by nlinarith [pow_pos (by decide : 0 < 3) (a - 1)]⟩
  have hd_def : sigma (3 ^ (a - 1) * m) < 2 * (3 ^ (a - 1) * m) :=
    sigma_deficient_iff.mp (hdef _ hd_mem)
  have hcop3am : Nat.Coprime (3 ^ (a - 1)) m :=
    ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr hm_not3).pow_left (a - 1)
  rw [sigma_mul_of_coprime hcop3am] at hd_def
  have hsig3am := two_mul_sigma_three_pow (a - 1)
  have ha_sub : a - 1 + 1 = a := Nat.sub_add_cancel (by omega : 1 ≤ a)
  rw [ha_sub] at hsig3am
  have hgap : 3 ^ (a - 1) * Δ < sigma m := by
    have h1 : (2 * sigma (3 ^ (a - 1))) * sigma m < 4 * 3 ^ (a - 1) * m := by nlinarith
    have h2 : (2 * sigma (3 ^ (a - 1)) + 1) * sigma m = 3 ^ a * sigma m := by rw [hsig3am]
    have h3 : 3 ^ a * sigma m = 3 ^ (a - 1) * (3 * sigma m) := by
      have : 3 ^ a = 3 ^ (a - 1) * 3 := by rw [← pow_succ, ha_sub]
      rw [this, mul_assoc]
    rw [h3sig_eq, mul_add] at h3
    have h4 : 3 ^ (a - 1) * (4 * m) = 4 * 3 ^ (a - 1) * m := by ring
    nlinarith
  have h4m_ge : (3 ^ a - 1) * Δ + 3 ≤ 4 * m := by
    have h1 : 3 ^ (a - 1) * Δ + 1 ≤ sigma m := hgap
    have h2 : 3 ^ a = 3 * 3 ^ (a - 1) := by
      rw [mul_comm, ← pow_succ, ha_sub]
    have h3a_ge : 1 ≤ 3 ^ a := Nat.one_le_pow a 3 (by decide)
    have hsub : (3 ^ a - 1) * Δ + Δ = 3 ^ a * Δ := by
      rw [← add_one_mul, Nat.sub_add_cancel h3a_ge]
    nlinarith
  have h4n_gt : 3 ^ a * (3 ^ a - 1) * Δ < 4 * n := by
    rw [hnm]
    have h3a_pos : 0 < 3 ^ a := pow_pos (by decide : 0 < 3) a
    have h1 : (3 ^ a - 1) * Δ < 4 * m := by omega
    have h2 := Nat.mul_lt_mul_of_pos_left h1 h3a_pos
    calc 3 ^ a * (3 ^ a - 1) * Δ = 3 ^ a * ((3 ^ a - 1) * Δ) := by ring
      _ < 3 ^ a * (4 * m) := h2
      _ = 4 * (3 ^ a * m) := by ring
  -- Step 3: Force a = 22 and Δ ≤ 4
  have ha_eq : a = 22 := by
    by_contra hne
    have hge23 : 23 ≤ a := by omega
    have hpow23 : 3 ^ 23 ≤ 3 ^ a := Nat.pow_le_pow_right (by decide) hge23
    have hbound : 4 * 10 ^ 21 ≤ 3 ^ 23 * (3 ^ 23 - 1) := by norm_num
    have hprod : 3 ^ 23 * (3 ^ 23 - 1) ≤ 3 ^ a * (3 ^ a - 1) :=
      Nat.mul_le_mul hpow23 (Nat.sub_le_sub_right hpow23 1)
    have hprodΔ : 3 ^ a * (3 ^ a - 1) ≤ 3 ^ a * (3 ^ a - 1) * Δ :=
      Nat.le_mul_of_pos_right _ hΔ_pos
    omega
  rw [ha_eq] at hnm h4n_gt h4m_ge hcop3m
  have hm_le : m ≤ MAX_M := by
    by_contra hgt
    have hval : 10 ^ 21 ≤ 3 ^ 22 * (MAX_M + 1) := by norm_num [MAX_M]
    have hmul : 3 ^ 22 * (MAX_M + 1) ≤ 3 ^ 22 * m := Nat.mul_le_mul_left _ (by omega)
    omega
  have hΔ_le4 : Δ ≤ 4 := by
    by_contra hgt4
    have hge5 : 5 ≤ Δ := by omega
    have hval : 4 * 10 ^ 21 ≤ 3 ^ 22 * (3 ^ 22 - 1) * 5 := by norm_num
    have hmul : 3 ^ 22 * (3 ^ 22 - 1) * 5 ≤ 3 ^ 22 * (3 ^ 22 - 1) * Δ :=
      Nat.mul_le_mul_left _ hge5
    omega
  -- Step 4: m has 7 distinct prime factors, so 4 ∣ sigma m, hence Δ = 4 and MIN_M ≤ m
  have hm_pf : m.primeFactors = n.primeFactors.erase 3 := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_erase]
    constructor
    · rintro ⟨hp, hpm, _⟩
      refine ⟨?_, hp, hpm.trans ⟨3 ^ 22, by rw [mul_comm]; exact hnm⟩, hn_ne⟩
      rintro rfl
      exact hm_not3 hpm
    · rintro ⟨hp3, hp, hpn, _⟩
      refine ⟨hp, ?_, hm_ne⟩
      rw [hnm] at hpn
      have hcop3p : Nat.Coprime p (3 ^ 22) :=
        ((Nat.coprime_primes hp (by decide : Nat.Prime 3)).mpr hp3).pow_right 22
      exact (hcop3p.dvd_mul_left).mp hpn
  have h3_mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3dvd, hn_ne⟩
  have hm_card : m.primeFactors.card = 7 := by
    rw [hm_pf, Finset.card_erase_of_mem h3_mem, hcard]
  have h4_dvd_sig : 4 ∣ sigma m := four_dvd_sigma_of_bounds hm_pos hm_odd hm_not3 hm_card hm_le
  have h4_dvd_Δ : 4 ∣ Δ := by
    obtain ⟨k, hk⟩ := h4_dvd_sig
    refine ⟨3 * k - m, ?_⟩
    omega
  have hΔ_eq4 : Δ = 4 := by
    obtain ⟨k, hk⟩ := h4_dvd_Δ
    omega
  rw [hΔ_eq4] at h3sig_eq h4m_ge
  have hm_ge : MIN_M ≤ m := by
    have hval : 4 * MIN_M = 4 * 3 ^ 22 := by norm_num [MIN_M]
    omega
  -- Step 5: Every proper divisor d of m satisfies 3 * sigma d ≤ 4 * d
  have hprop_le : ∀ d, d ∣ m → d < m → 0 < d → 3 * sigma d ≤ 4 * d := by
    intro d hdm hdlt hdpos
    by_contra hgt
    have hd_ge : 4 * d + 1 ≤ 3 * sigma d := by omega
    have h3d_mem : 3 ^ 22 * d ∈ n.properDivisors := by
      rw [Nat.mem_properDivisors, hnm]
      exact ⟨Nat.mul_dvd_mul_left (3 ^ 22) hdm, Nat.mul_lt_mul_of_pos_left hdlt (by positivity)⟩
    have h3d_def : sigma (3 ^ 22 * d) < 2 * (3 ^ 22 * d) :=
      sigma_deficient_iff.mp (hdef _ h3d_mem)
    have hcop3d : Nat.Coprime (3 ^ 22) d := Nat.Coprime.coprime_dvd_right hdm hcop3m
    rw [sigma_mul_of_coprime hcop3d] at h3d_def
    have hsig322 := two_mul_sigma_three_pow 22
    have hsig_d_gt : 3 ^ 22 < sigma d := by
      have h1 : (2 * sigma (3 ^ 22)) * sigma d < 4 * 3 ^ 22 * d := by
        calc (2 * sigma (3 ^ 22)) * sigma d
            = 2 * (sigma (3 ^ 22) * sigma d) := by ring
          _ < 2 * (2 * (3 ^ 22 * d)) := Nat.mul_lt_mul_of_pos_left h3d_def (by decide)
          _ = 4 * 3 ^ 22 * d := by ring
      have h2 : (2 * sigma (3 ^ 22) + 1) * sigma d = 3 ^ 23 * sigma d := by rw [hsig322]
      have h3 : 3 ^ 22 * (4 * d + 1) ≤ 3 ^ 22 * (3 * sigma d) := Nat.mul_le_mul_left _ hd_ge
      have h4 : 3 ^ 22 * (3 * sigma d) = 3 ^ 23 * sigma d := by ring
      have h5 : (2 * sigma (3 ^ 22)) * sigma d + sigma d = (2 * sigma (3 ^ 22) + 1) * sigma d := by ring
      have h6 : 3 ^ 22 * (4 * d + 1) = 4 * 3 ^ 22 * d + 3 ^ 22 := by ring
      omega
    have hd_mem_n : d ∈ n.properDivisors := by
      rw [Nat.mem_properDivisors, hnm]
      refine ⟨dvd_mul_of_dvd_right hdm (3 ^ 22), ?_⟩
      calc d < m := hdlt
        _ = 1 * m := (one_mul m).symm
        _ ≤ 3 ^ 22 * m := Nat.mul_le_mul_right m (by norm_num)
    have hd_def_n : sigma d < 2 * d := sigma_deficient_iff.mp (hdef _ hd_mem_n)
    -- d is a proper divisor of m, and every prime factor of m is ≥ 5, so 5 * d ≤ m
    have h5d_le : 5 * d ≤ m := by
      obtain ⟨q, hq⟩ := hdm
      have hq_gt1 : 1 < q := by
        by_contra hle
        have hq1 : q ≤ 1 := by omega
        have : d * q ≤ d * 1 := Nat.mul_le_mul_left d hq1
        omega
      have hq_pf : q.minFac ∈ m.primeFactors := by
        rw [Nat.mem_primeFactors]
        exact ⟨Nat.minFac_prime hq_gt1.ne', (Nat.minFac_dvd q).trans ⟨d, by rw [mul_comm]; exact hq⟩, hm_ne⟩
      have hq_odd : Odd q.minFac := hm_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq_pf)
      have hq_not3 : q.minFac ≠ 3 := by
        intro h3
        exact hm_not3 (h3 ▸ Nat.dvd_of_mem_primeFactors hq_pf)
      have hq_ge5 : 5 ≤ q.minFac := by
        have := (Nat.minFac_prime hq_gt1.ne').two_le
        obtain ⟨t, ht⟩ := hq_odd
        omega
      have hq_le : q.minFac ≤ q := Nat.minFac_le (by omega)
      have h5q : 5 * d ≤ q * d := Nat.mul_le_mul_right d (hq_ge5.trans hq_le)
      rw [mul_comm] at hq
      omega
    have hcontra : 2 * (MAX_M / 5) < 3 ^ 22 := by norm_num [MAX_M]
    omega
  -- Step 6: Build sorted prime-power list of m and apply checkBox_sound
  let xs : List (ℕ × ℕ) := (m.primeFactors.sort (· ≤ ·)).map (fun p => (p, m.factorization p))
  have hxs_len : xs.length = 7 := by
    simp [xs, Finset.length_sort, hm_card]
  have hxs_tv : TailValid 5 xs := by
    apply tailValid_of_sorted
    · intro x hx
      simp only [xs, List.mem_map, Finset.mem_sort] at hx
      obtain ⟨p, hp, rfl⟩ := hx
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hpo := hm_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
      have hne3 : p ≠ 3 := by rintro rfl; exact hm_not3 (Nat.dvd_of_mem_primeFactors hp)
      obtain ⟨t, ht⟩ := hpo
      have := hpr.two_le
      omega
    · intro x hx
      simp only [xs, List.mem_map, Finset.mem_sort] at hx
      obtain ⟨p, hp, rfl⟩ := hx
      exact ⟨Nat.prime_of_mem_primeFactors hp,
        hm_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp),
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization m ▸ hp))⟩
    · simpa [xs, List.pairwise_map] using m.primeFactors.sortedLT_sort.pairwise
  have hxs_prod : listProd xs = m := by
    have haux : ∀ L : List ℕ, listProd (L.map (fun p => (p, m.factorization p))) =
        (L.map (fun p => p ^ m.factorization p)).prod := by
      intro L
      induction L with
      | nil => simp [listProd]
      | cons p ps ih => simp [listProd, ih]
    rw [haux, ← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
    exact (Nat.prod_primeFactors_pow_factorization hm_ne).symm
  have hxs_sig : listSig xs = sigma m := by
    rw [← sigma_listProd_eq_listSig hxs_tv, hxs_prod]
  refine checkBox_sound checkBox_ok (by decide) ⟨2, rfl⟩ (by decide) hxs_len hxs_tv
    (by simpa [hxs_prod] using hm_ge) (by simpa [hxs_prod] using hm_le)
    (by simpa [hxs_prod, hxs_sig] using h3sig_eq) ?_
  intro pref suf hsplit hsuf
  obtain ⟨hpref_tv, c, hsuf_tv⟩ := tailValid_append (hsplit ▸ hxs_tv)
  have hprod_split : listProd pref * listProd suf = m := by
    rw [← listProd_append, ← hsplit, hxs_prod]
  have hsuf_gt1 : 1 < listProd suf := listProd_gt_one hsuf_tv hsuf
  have hpref_pos : 0 < listProd pref := listProd_pos hpref_tv
  have hpref_lt : listProd pref < m := by
    rw [← hprod_split]
    exact lt_mul_of_one_lt_right hpref_pos hsuf_gt1
  have hpref_dvd : listProd pref ∣ m := ⟨listProd suf, hprod_split.symm⟩
  have hpref_sig : listSig pref = sigma (listProd pref) := (sigma_listProd_eq_listSig hpref_tv).symm
  simpa [hpref_sig] using hprop_le (listProd pref) hpref_dvd hpref_lt hpref_pos

end OMA.E470H3R2H1

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2.H1 :=
  OMA.E470H3R2H1.main_proof
