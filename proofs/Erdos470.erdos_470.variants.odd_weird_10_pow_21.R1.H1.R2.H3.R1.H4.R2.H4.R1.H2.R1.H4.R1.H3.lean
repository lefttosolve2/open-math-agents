import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1
import Mathlib

/-!
# Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H3

We prove vacuously that no odd primitive abundant number `n < 10 ^ 21` has 9 distinct prime factors,
`3 ^ 18 ‖ n`, `¬ 5 ∣ n`, and `7 ∣ n`. Write `n = 3 ^ 18 * 7 ^ b * q` with `q` having 7 odd prime
factors `11 ≤ p1 < p2 < ... < p7` (none divisible by 3, 5, or 7). Since `n < 10 ^ 21`, we have
`7 ^ b * q ≤ MAX_M = 2581174791713` (only 386x above `7 * 11 * 13 * 17 * 19 * 23 * 29 * 31`).
Every proper prefix divisor is deficient, `n` is abundant, and `(n / 3)` is deficient.
A 2786-node certified kernel branch-and-bound refutes all candidates.
-/

namespace OMA.E470C9N5P7A18

open Finset

private abbrev sigma (n : ℕ) : ℕ := ArithmeticFunction.sigma 1 n

private def P3 : ℕ := 387420489            -- 3 ^ 18
private def SIG3 : ℕ := 581130733          -- (3 ^ 19 - 1) / 2
private def P3_PREV : ℕ := 129140163       -- 3 ^ 17
private def SIG3_PREV : ℕ := 193710244     -- (3 ^ 18 - 1) / 2
private def MAX_M : ℕ := 2581174791713     -- (10 ^ 21 - 1) / 3 ^ 18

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

private lemma sigma_abundant_iff {n : ℕ} : n.Abundant ↔ 2 * n < sigma n := by
  rw [Nat.Abundant, sigma_eq_sum_divisors, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private lemma sigma_deficient_iff {n : ℕ} : n.Deficient ↔ sigma n < 2 * n := by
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
  | zero => simp [sigPow]; omega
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

private lemma sigma_three_pow_18 : sigma (3 ^ 18) = SIG3 := by
  have h := two_mul_sigma_three_pow 18
  have hval : 2 * SIG3 + 1 = 3 ^ 19 := by norm_num [SIG3]
  omega

private lemma sigma_three_pow_17 : sigma (3 ^ 17) = SIG3_PREV := by
  have h := two_mul_sigma_three_pow 17
  have hval : 2 * SIG3_PREV + 1 = 3 ^ 18 := by norm_num [SIG3_PREV]
  omega

private lemma sigPow_mul_pred_lt {p q e : ℕ} (hq : 2 ≤ q) (hqp : q ≤ p) :
    sigPow p e * (q - 1) < p ^ e * q := by
  have h1 := sigPow_mul_pred p e (by omega)
  have h2 : sigPow p e * (p - 1) < p ^ e * p := by rw [← pow_succ]; omega
  have h3 : (q - 1) * p ≤ q * (p - 1) := by
    have : (q - 1) * p + p = q * p := by rw [← add_one_mul, Nat.sub_add_cancel (by omega)]
    have : q * (p - 1) + q = q * p := by rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
    omega
  have hp0 : 0 < p := by omega
  nlinarith

private lemma listProd_pos : ∀ {b : ℕ} {xs : List (ℕ × ℕ)}, TailValid b xs → 0 < listProd xs
  | _, [], _ => by simp [listProd]
  | _, (p, e) :: xs, ⟨_, hp, _, _, htail⟩ => by
    simp only [listProd]
    exact Nat.mul_pos (pow_pos hp.pos e) (listProd_pos htail)

private lemma tailValid_mono {a b : ℕ} {xs : List (ℕ × ℕ)} (hab : a ≤ b) (hv : TailValid b xs) :
    TailValid a xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    obtain ⟨p, e⟩ := x
    exact ⟨hab.trans hv.1, hv.2⟩

private lemma not_dvd_listProd_of_lt :
    ∀ {b p : ℕ} {xs : List (ℕ × ℕ)}, TailValid b xs → p.Prime → p < b → ¬ p ∣ listProd xs
  | _, _, [], _, hp, _ => by simp [listProd]; exact hp.ne_one
  | _, p, (q, e) :: xs, ⟨hbq, hq, _, _, htail⟩, hp, hpb => by
    simp only [listProd]
    intro hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · have := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h1)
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
  | cons x xs ih => obtain ⟨p, e⟩ := x; simp [listProd, ih, mul_assoc]

private lemma listSig_append (xs ys : List (ℕ × ℕ)) :
    listSig (xs ++ ys) = listSig xs * listSig ys := by
  induction xs with
  | nil => simp [listSig]
  | cons x xs ih => obtain ⟨p, e⟩ := x; simp [listSig, ih, mul_assoc]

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

private lemma tailValid_of_sorted :
    ∀ {nextP : ℕ} {xs : List (ℕ × ℕ)},
      (∀ x ∈ xs, nextP ≤ x.1) →
      (∀ x ∈ xs, x.1.Prime ∧ Odd x.1 ∧ 0 < x.2) →
      xs.Pairwise (fun a b => a.1 < b.1) →
      TailValid nextP xs
  | _, [], _, _, _ => trivial
  | nextP, (p, e) :: xs, hge, hprop, hpw => by
    obtain ⟨hp, hodd, he⟩ := hprop (p, e) (List.mem_cons_self ..)
    obtain ⟨hhead, htail_pw⟩ := List.pairwise_cons.mp hpw
    refine ⟨hge (p, e) (List.mem_cons_self ..), hp, hodd, he, ?_⟩
    apply tailValid_of_sorted
    · intro x hx
      have hlt : p < x.1 := hhead x hx
      have hxo : Odd x.1 := (hprop x (List.mem_cons_of_mem _ hx)).2.1
      obtain ⟨k1, hk1⟩ := hodd
      obtain ⟨k2, hk2⟩ := hxo
      omega
    · intro x hx; exact hprop x (List.mem_cons_of_mem _ hx)
    · exact htail_pw

private def nextNo3 (p : ℕ) : ℕ := if p % 3 == 0 then p + 2 else p

private def tailMinProd (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    let c := nextNo3 p
    c * tailMinProd (c + 2) k

private def tailUbNum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    let c := nextNo3 p
    c * tailUbNum (c + 2) k

private def tailUbDen (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    let c := nextNo3 p
    (c - 1) * tailUbDen (c + 2) k

private def quickOk (p : ℕ) : Bool :=
  p % 3 != 0 && p % 5 != 0 && p % 7 != 0

private lemma quickOk_of_prime_ge11 {p : ℕ} (hp : p.Prime) (h11 : 11 ≤ p) :
    quickOk p = true := by
  unfold quickOk
  have hne : ∀ q, q.Prime → q ≠ p → p % q ≠ 0 := by
    intro q hq hqp hmod
    exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp (Nat.dvd_of_mod_eq_zero hmod))
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
  exact ⟨⟨hne 3 (by decide) (by omega), hne 5 (by decide) (by omega)⟩, hne 7 (by decide) (by omega)⟩

private lemma nextNo3_le_of_prime {nextP p : ℕ} (hodd : Odd nextP) (hge5 : 5 ≤ nextP)
    (hnp : nextP ≤ p) (hp : p.Prime) (hp_odd : Odd p) : nextNo3 nextP ≤ p := by
  unfold nextNo3
  split_ifs with h3
  · simp only [beq_iff_eq] at h3
    have hne : p ≠ nextP := by
      rintro rfl
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp (Nat.dvd_of_mod_eq_zero h3)
      omega
    obtain ⟨t1, ht1⟩ := hodd
    obtain ⟨t2, ht2⟩ := hp_odd
    omega
  · exact hnp

private lemma odd_nextNo3 {p : ℕ} (hodd : Odd p) : Odd (nextNo3 p) := by
  unfold nextNo3
  split_ifs
  · obtain ⟨t, rfl⟩ := hodd; exact ⟨t + 1, by ring⟩
  · exact hodd

private lemma tailMinProd_le_listProd :
    ∀ {nextP : ℕ} {xs : List (ℕ × ℕ)},
      Odd nextP → 5 ≤ nextP → TailValid nextP xs →
      tailMinProd nextP xs.length ≤ listProd xs
  | _, [], _, _, _ => by simp [tailMinProd, listProd]
  | nextP, (p, e) :: xs, hodd, h5, ⟨hnp, hp, hp_odd, he, htail⟩ => by
    simp only [List.length_cons, tailMinProd, listProd]
    have hc_le : nextNo3 nextP ≤ p := nextNo3_le_of_prime hodd h5 hnp hp hp_odd
    have hpe : nextNo3 nextP ≤ p ^ e := hc_le.trans (Nat.le_self_pow he.ne' p)
    have hc_odd : Odd (nextNo3 nextP + 2) := by
      obtain ⟨t, ht⟩ := odd_nextNo3 hodd; exact ⟨t + 1, by omega⟩
    have hc_ge5 : 5 ≤ nextNo3 nextP + 2 := by unfold nextNo3; split_ifs <;> omega
    have hrest : tailMinProd (nextNo3 nextP + 2) xs.length ≤ listProd xs :=
      tailMinProd_le_listProd hc_odd hc_ge5 (tailValid_mono (by omega) htail)
    exact Nat.mul_le_mul hpe hrest

private lemma tailUbDen_pos (a k : ℕ) (ha : 2 ≤ a) : 0 < tailUbDen a k := by
  induction k generalizing a with
  | zero => simp [tailUbDen]
  | succ k ih =>
    simp only [tailUbDen]
    have hc : 2 ≤ nextNo3 a := by unfold nextNo3; split_ifs <;> omega
    exact Nat.mul_pos (by omega) (ih (nextNo3 a + 2) (by omega))

private lemma tailUb_sound :
    ∀ {nextP : ℕ} {xs : List (ℕ × ℕ)},
      Odd nextP → 5 ≤ nextP → TailValid nextP xs →
      listSig xs * tailUbDen nextP xs.length ≤ listProd xs * tailUbNum nextP xs.length
  | _, [], _, _, _ => by simp [listSig, listProd, tailUbDen, tailUbNum]
  | nextP, (p, e) :: xs, hodd, h5, ⟨hnp, hp, hp_odd, he, htail⟩ => by
    simp only [List.length_cons, listSig, listProd, tailUbDen, tailUbNum]
    have hc_le : nextNo3 nextP ≤ p := nextNo3_le_of_prime hodd h5 hnp hp hp_odd
    have hc2 : 2 ≤ nextNo3 nextP := by unfold nextNo3; split_ifs <;> omega
    have h1 : sigPow p e * (nextNo3 nextP - 1) ≤ p ^ e * nextNo3 nextP :=
      (sigPow_mul_pred_lt hc2 hc_le).le
    have hc_odd : Odd (nextNo3 nextP + 2) := by
      obtain ⟨t, ht⟩ := odd_nextNo3 hodd; exact ⟨t + 1, by omega⟩
    have hc_ge5 : 5 ≤ nextNo3 nextP + 2 := by unfold nextNo3; split_ifs <;> omega
    have h2 : listSig xs * tailUbDen (nextNo3 nextP + 2) xs.length ≤
        listProd xs * tailUbNum (nextNo3 nextP + 2) xs.length :=
      tailUb_sound hc_odd hc_ge5 (tailValid_mono (by omega) htail)
    have hmul := Nat.mul_le_mul h1 h2
    calc sigPow p e * listSig xs * ((nextNo3 nextP - 1) * tailUbDen (nextNo3 nextP + 2) xs.length)
        = (sigPow p e * (nextNo3 nextP - 1)) * (listSig xs * tailUbDen (nextNo3 nextP + 2) xs.length) := by ring
      _ ≤ (p ^ e * nextNo3 nextP) * (listProd xs * tailUbNum (nextNo3 nextP + 2) xs.length) := hmul
      _ = p ^ e * listProd xs * (nextNo3 nextP * tailUbNum (nextNo3 nextP + 2) xs.length) := by ring

private lemma tailUb_strict :
    ∀ {nextP : ℕ} {xs : List (ℕ × ℕ)},
      Odd nextP → 5 ≤ nextP → TailValid nextP xs → xs ≠ [] →
      listSig xs * tailUbDen nextP xs.length < listProd xs * tailUbNum nextP xs.length
  | _, [], _, _, _, hne => (hne rfl).elim
  | nextP, (p, e) :: xs, hodd, h5, ⟨hnp, hp, hp_odd, he, htail⟩, _ => by
    simp only [List.length_cons, listSig, listProd, tailUbDen, tailUbNum]
    have hc_le : nextNo3 nextP ≤ p := nextNo3_le_of_prime hodd h5 hnp hp hp_odd
    have hc2 : 2 ≤ nextNo3 nextP := by unfold nextNo3; split_ifs <;> omega
    have h1 : sigPow p e * (nextNo3 nextP - 1) < p ^ e * nextNo3 nextP :=
      sigPow_mul_pred_lt hc2 hc_le
    have hc_odd : Odd (nextNo3 nextP + 2) := by
      obtain ⟨t, ht⟩ := odd_nextNo3 hodd; exact ⟨t + 1, by omega⟩
    have hc_ge5 : 5 ≤ nextNo3 nextP + 2 := by unfold nextNo3; split_ifs <;> omega
    have h2 : listSig xs * tailUbDen (nextNo3 nextP + 2) xs.length ≤
        listProd xs * tailUbNum (nextNo3 nextP + 2) xs.length :=
      tailUb_sound hc_odd hc_ge5 (tailValid_mono (by omega) htail)
    have hpos : 0 < listProd xs * tailUbNum (nextNo3 nextP + 2) xs.length := by
      apply Nat.mul_pos (listProd_pos htail)
      have : ∀ a k, 2 ≤ a → 0 < tailUbNum a k := by
        intro a k
        induction k generalizing a with
        | zero => intro _; simp [tailUbNum]
        | succ k ih =>
          intro ha
          simp only [tailUbNum]
          have hca : 2 ≤ nextNo3 a := by unfold nextNo3; split_ifs <;> omega
          exact Nat.mul_pos (by omega) (ih (nextNo3 a + 2) (by omega))
      exact this _ _ (by omega)
    have hmul : (sigPow p e * (nextNo3 nextP - 1)) * (listSig xs * tailUbDen (nextNo3 nextP + 2) xs.length) <
        (p ^ e * nextNo3 nextP) * (listProd xs * tailUbNum (nextNo3 nextP + 2) xs.length) := by
      calc (sigPow p e * (nextNo3 nextP - 1)) * (listSig xs * tailUbDen (nextNo3 nextP + 2) xs.length)
          ≤ (sigPow p e * (nextNo3 nextP - 1)) * (listProd xs * tailUbNum (nextNo3 nextP + 2) xs.length) :=
            Nat.mul_le_mul_left _ h2
        _ < (p ^ e * nextNo3 nextP) * (listProd xs * tailUbNum (nextNo3 nextP + 2) xs.length) :=
            Nat.mul_lt_mul_of_pos_right h1 hpos
    calc sigPow p e * listSig xs * ((nextNo3 nextP - 1) * tailUbDen (nextNo3 nextP + 2) xs.length)
        = (sigPow p e * (nextNo3 nextP - 1)) * (listSig xs * tailUbDen (nextNo3 nextP + 2) xs.length) := by ring
      _ < (p ^ e * nextNo3 nextP) * (listProd xs * tailUbNum (nextNo3 nextP + 2) xs.length) := hmul
      _ = p ^ e * listProd xs * (nextNo3 nextP * tailUbNum (nextNo3 nextP + 2) xs.length) := by ring

private def checkPow (rem p curM curSig pe sp : ℕ) (f : ℕ → ℕ → Bool) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if curM * pe * tailMinProd (p + 2) (rem - 1) > MAX_M then true
    else
      f (curM * pe) (curSig * sp) && checkPow rem p curM curSig (pe * p) (sp + pe * p) f fuel

private def checkLoop (rem p curM curSig lhs rhs : ℕ) (f : ℕ → ℕ → ℕ → Bool) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if curM * tailMinProd p rem > MAX_M then true
    else if lhs * tailUbNum p rem <= rhs * tailUbDen p rem then true
    else
      let ok := if quickOk p then checkPow rem p curM curSig p (1 + p) (f (p + 2)) 8 else true
      ok && checkLoop rem (p + 2) curM curSig lhs rhs f fuel

private def checkBox : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, curM, curSig =>
    if 2 * P3 * curM < SIG3 * curSig then
      if SIG3_PREV * curSig < 2 * P3_PREV * curM then false else true
    else true
  | rem + 1, pMin, curM, curSig =>
    let B := SIG3 * curSig
    let rhs := 2 * P3 * curM
    if rhs <= B then true
    else checkLoop (rem + 1) pMin curM curSig B rhs (fun np nm ns => checkBox rem np nm ns) 40

private def checkSeven (f : ℕ → ℕ → Bool) (pe7 sp7 : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if pe7 * tailMinProd 11 7 > MAX_M then true
    else f pe7 sp7 && checkSeven f (pe7 * 7) (sp7 + pe7 * 7) fuel

private theorem checkAll_ok : checkSeven (checkBox 7 11) 7 8 8 = true := by decide +kernel

private lemma checkPow_sound {rem p curM curSig e : ℕ} {f : ℕ → ℕ → Bool}
    {xs : List (ℕ × ℕ)}
    (hp1 : 1 ≤ p) (hp_odd : Odd p) (hp5 : 5 ≤ p)
    (hlen : xs.length = rem - 1) (htv : TailValid (p + 2) xs)
    (hmax : curM * p ^ e * listProd xs ≤ MAX_M)
    (hf : f (curM * p ^ e) (curSig * sigPow p e) = true → False) :
    ∀ fuel j, 1 ≤ j → j ≤ e →
      checkPow rem p curM curSig (p ^ j) (sigPow p j) f fuel = true → False
  | 0, _, _, _, hchk => by simp [checkPow] at hchk
  | fuel + 1, j, hj1, hje, hchk => by
    unfold checkPow at hchk
    have hpow_le : p ^ j ≤ p ^ e := Nat.pow_le_pow_right hp1 hje
    have hmin : tailMinProd (p + 2) (rem - 1) ≤ listProd xs := by
      rw [← hlen]
      have hodd2 : Odd (p + 2) := by obtain ⟨t, rfl⟩ := hp_odd; exact ⟨t + 1, by ring⟩
      exact tailMinProd_le_listProd hodd2 (by omega) htv
    have hle : curM * p ^ j * tailMinProd (p + 2) (rem - 1) ≤ MAX_M :=
      (Nat.mul_le_mul (Nat.mul_le_mul_left curM hpow_le) hmin).trans hmax
    have hnot : ¬ (curM * p ^ j * tailMinProd (p + 2) (rem - 1) > MAX_M) := by omega
    simp only [hnot, ite_false, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hok, hrec⟩
    by_cases hjeq : j = e
    · subst hjeq; exact hf hok
    · have hnext_pe : p ^ j * p = p ^ (j + 1) := by rw [pow_succ]
      have hnext_sp : sigPow p j + p ^ j * p = sigPow p (j + 1) := by
        rw [hnext_pe, sigPow_succ]
      rw [hnext_sp, hnext_pe] at hrec
      exact checkPow_sound hp1 hp_odd hp5 hlen htv hmax hf fuel (j + 1) (by omega) (by omega) hrec

private lemma checkLoop_sound {rem curM curSig p e : ℕ} {xs : List (ℕ × ℕ)}
    {f : ℕ → ℕ → ℕ → Bool}
    (hrem : 1 ≤ rem) (hlen : xs.length = rem - 1)
    (hp_pr : p.Prime) (hp11 : 11 ≤ p) (hp_odd : Odd p) (he : 0 < e)
    (htv : TailValid (p + 2) xs)
    (hmax : curM * (p ^ e * listProd xs) ≤ MAX_M)
    (hab : 2 * P3 * (curM * (p ^ e * listProd xs)) < SIG3 * (curSig * (sigPow p e * listSig xs)))
    (hf : f (p + 2) (curM * p ^ e) (curSig * sigPow p e) = true → False) :
    ∀ fuel q, Odd q → 5 ≤ q → q ≤ p →
      checkLoop rem q curM curSig (SIG3 * curSig) (2 * P3 * curM) f fuel = true → False
  | 0, _, _, _, _, hchk => by simp [checkLoop] at hchk
  | fuel + 1, q, hq_odd, hq5, hqp, hchk => by
    unfold checkLoop at hchk
    have htv_q : TailValid q ((p, e) :: xs) := ⟨hqp, hp_pr, hp_odd, he, htv⟩
    have hlen_full : ((p, e) :: xs).length = rem := by simp [hlen]; omega
    have hmin_le : tailMinProd q rem ≤ p ^ e * listProd xs := by
      rw [← hlen_full]; exact tailMinProd_le_listProd hq_odd hq5 htv_q
    have hle : curM * tailMinProd q rem ≤ MAX_M := (Nat.mul_le_mul_left curM hmin_le).trans hmax
    have hnot1 : ¬ (curM * tailMinProd q rem > MAX_M) := by omega
    have hub : (sigPow p e * listSig xs) * tailUbDen q rem <
        (p ^ e * listProd xs) * tailUbNum q rem := by
      rw [← hlen_full]; exact tailUb_strict hq_odd hq5 htv_q (by simp)
    have hub_gt : (2 * P3 * curM) * tailUbDen q rem < (SIG3 * curSig) * tailUbNum q rem := by
      have hden_pos : 0 < tailUbDen q rem := tailUbDen_pos q rem (by omega)
      have h1 : (2 * P3 * curM) * (p ^ e * listProd xs) * tailUbDen q rem <
          (SIG3 * curSig) * (sigPow p e * listSig xs) * tailUbDen q rem := by
        have : 2 * P3 * (curM * (p ^ e * listProd xs)) = (2 * P3 * curM) * (p ^ e * listProd xs) := by ring
        have : SIG3 * (curSig * (sigPow p e * listSig xs)) = (SIG3 * curSig) * (sigPow p e * listSig xs) := by ring
        nlinarith
      have h2 : (SIG3 * curSig) * ((sigPow p e * listSig xs) * tailUbDen q rem) ≤
          (SIG3 * curSig) * ((p ^ e * listProd xs) * tailUbNum q rem) :=
        Nat.mul_le_mul_left _ hub.le
      have h3 : (p ^ e * listProd xs) * ((2 * P3 * curM) * tailUbDen q rem) <
          (p ^ e * listProd xs) * ((SIG3 * curSig) * tailUbNum q rem) := by
        calc (p ^ e * listProd xs) * ((2 * P3 * curM) * tailUbDen q rem)
            = (2 * P3 * curM) * (p ^ e * listProd xs) * tailUbDen q rem := by ring
          _ < (SIG3 * curSig) * (sigPow p e * listSig xs) * tailUbDen q rem := h1
          _ = (SIG3 * curSig) * ((sigPow p e * listSig xs) * tailUbDen q rem) := by ring
          _ ≤ (SIG3 * curSig) * ((p ^ e * listProd xs) * tailUbNum q rem) := h2
          _ = (p ^ e * listProd xs) * ((SIG3 * curSig) * tailUbNum q rem) := by ring
      exact Nat.lt_of_mul_lt_mul_left h3
    have hnot2 : ¬ ((SIG3 * curSig) * tailUbNum q rem ≤ (2 * P3 * curM) * tailUbDen q rem) := by omega
    simp only [hnot1, hnot2, ite_false, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hok, hrec⟩
    by_cases hqp_eq : q = p
    · subst hqp_eq
      have hqk : quickOk q = true := quickOk_of_prime_ge11 hp_pr hp11
      simp only [hqk, ite_true] at hok
      have hchk_pow : checkPow rem q curM curSig (q ^ 1) (sigPow q 1) (f (q + 2)) 8 = true := by
        simpa [pow_one, sigPow_one] using hok
      have hmax' : curM * q ^ e * listProd xs ≤ MAX_M := by rwa [mul_assoc]
      exact checkPow_sound hp_pr.pos hp_odd (by omega) hlen htv hmax' hf 8 1 (by decide) he hchk_pow
    · have hq2_le : q + 2 ≤ p := by
        obtain ⟨t1, ht1⟩ := hq_odd; obtain ⟨t2, ht2⟩ := hp_odd; omega
      have hq2_odd : Odd (q + 2) := by obtain ⟨t1, rfl⟩ := hq_odd; exact ⟨t1 + 1, by ring⟩
      exact checkLoop_sound hrem hlen hp_pr hp11 hp_odd he htv hmax hab hf
        fuel (q + 2) hq2_odd (by omega) hq2_le hrec

private lemma checkBox_sound :
    ∀ rem pMin curM curSig (xs : List (ℕ × ℕ)),
      checkBox rem pMin curM curSig = true →
      Odd pMin → 11 ≤ pMin → xs.length = rem → TailValid pMin xs →
      curM * listProd xs ≤ MAX_M →
      SIG3_PREV * (curSig * listSig xs) < 2 * P3_PREV * (curM * listProd xs) →
      2 * P3 * (curM * listProd xs) < SIG3 * (curSig * listSig xs) →
      (∀ pref suf, xs = pref ++ suf → suf ≠ [] →
        SIG3 * (curSig * listSig pref) < 2 * P3 * (curM * listProd pref)) →
      False
  | 0, _, curM, curSig, xs, hchk, _, _, hlen, _, _, hprev, hab, _ => by
    cases xs with
    | nil =>
      simp only [listProd, listSig, mul_one] at hprev hab
      unfold checkBox at hchk
      simp only [hab, hprev, ite_true, Bool.false_eq_true] at hchk
    | cons _ _ => simp at hlen
  | rem + 1, pMin, curM, curSig, xs, hchk, hodd, h11, hlen, htv, hmax, hprev, hab, hpref_all => by
    rcases xs with _ | ⟨⟨p, e⟩, ys⟩
    · simp at hlen
    · obtain ⟨hp_ge, hp_pr, hp_odd, he_pos, htv_ys⟩ := htv
      have hys_len : ys.length = rem := by simp at hlen; omega
      have hpref0 : SIG3 * curSig < 2 * P3 * curM := by
        have h := hpref_all [] ((p, e) :: ys) rfl (by simp)
        simpa [listProd, listSig] using h
      have hnot_rhs : ¬ (2 * P3 * curM ≤ SIG3 * curSig) := by omega
      unfold checkBox at hchk
      simp only [hnot_rhs, ite_false] at hchk
      refine checkLoop_sound (by omega) (by omega) hp_pr (by omega) hp_odd he_pos htv_ys
        hmax hab ?_ 40 pMin hodd (by omega) hp_ge hchk
      intro hsub_chk
      have hodd2 : Odd (p + 2) := by obtain ⟨t, rfl⟩ := hp_odd; exact ⟨t + 1, by ring⟩
      have hmax' : curM * p ^ e * listProd ys ≤ MAX_M := by simpa [listProd, mul_assoc] using hmax
      have hprev' : SIG3_PREV * (curSig * sigPow p e * listSig ys) < 2 * P3_PREV * (curM * p ^ e * listProd ys) := by
        simpa [listProd, listSig, mul_assoc] using hprev
      have hab' : 2 * P3 * (curM * p ^ e * listProd ys) < SIG3 * (curSig * sigPow p e * listSig ys) := by
        simpa [listProd, listSig, mul_assoc] using hab
      refine checkBox_sound rem (p + 2) (curM * p ^ e) (curSig * sigPow p e) ys
        hsub_chk hodd2 (by omega) hys_len htv_ys hmax' hprev' hab' ?_
      intro pref suf hsplit hsuf
      have h := hpref_all ((p, e) :: pref) suf (by simp [hsplit]) hsuf
      simpa [listProd, listSig, mul_assoc] using h

private lemma checkSeven_sound {f : ℕ → ℕ → Bool} {b : ℕ} {xs : List (ℕ × ℕ)}
    (hlen : xs.length = 7) (htv : TailValid 11 xs)
    (hmax : 7 ^ b * listProd xs ≤ MAX_M)
    (hf : f (7 ^ b) (sigPow 7 b) = true → False) :
    ∀ fuel k, 1 ≤ k → k ≤ b →
      checkSeven f (7 ^ k) (sigPow 7 k) fuel = true → False
  | 0, _, _, _, hchk => by simp [checkSeven] at hchk
  | fuel + 1, k, hk1, hkb, hchk => by
    unfold checkSeven at hchk
    have hpow_le : 7 ^ k ≤ 7 ^ b := Nat.pow_le_pow_right (by decide) hkb
    have hmin : tailMinProd 11 7 ≤ listProd xs := by
      rw [← hlen]; exact tailMinProd_le_listProd ⟨5, rfl⟩ (by decide) htv
    have hle : 7 ^ k * tailMinProd 11 7 ≤ MAX_M := (Nat.mul_le_mul hpow_le hmin).trans hmax
    have hnot : ¬ (7 ^ k * tailMinProd 11 7 > MAX_M) := by omega
    simp only [hnot, ite_false, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hok, hrec⟩
    by_cases hkeq : k = b
    · subst hkeq; exact hf hok
    · have hpe_next : 7 ^ k * 7 = 7 ^ (k + 1) := by rw [pow_succ]
      have hsp_next : sigPow 7 k + 7 ^ k * 7 = sigPow 7 (k + 1) := by
        rw [hpe_next, sigPow_succ]
      rw [hsp_next, hpe_next] at hrec
      exact checkSeven_sound hlen htv hmax hf fuel (k + 1) (by omega) (by omega) hrec

theorem main_proof :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1.H3 := by
  intro n hn_lt hodd habund hdef h3dvd hcard h5ndvd h7dvd ha18
  exfalso
  have hn_pos : 0 < n := hodd.pos
  have hn_ne : n ≠ 0 := hn_pos.ne'
  set a := n.factorization 3 with ha_def
  set m := n / 3 ^ a with hm_def
  have h3a_dvd : 3 ^ a ∣ n := Nat.ordProj_dvd n 3
  have hnm : n = 3 ^ a * m := (Nat.mul_div_cancel' h3a_dvd).symm
  have hm_pos : 0 < m := by
    by_contra h0; have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0; rw [hm0, mul_zero] at hnm; exact hn_ne hnm
  have hm_ne : m ≠ 0 := hm_pos.ne'
  have hm_not3 : ¬ 3 ∣ m := Nat.not_dvd_ordCompl (by decide : Nat.Prime 3) hn_ne
  have hcop3m : Nat.Coprime (3 ^ a) m :=
    ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr hm_not3).pow_left a
  have hm_odd : Odd m := hodd.of_dvd_nat ⟨3 ^ a, by rw [mul_comm]; exact hnm⟩
  have h5m : ¬ 5 ∣ m := fun h => h5ndvd (h.trans ⟨3 ^ a, by rw [mul_comm]; exact hnm⟩)
  have h7m : 7 ∣ m := by
    have hcop73 : Nat.Coprime 7 (3 ^ a) :=
      ((Nat.coprime_primes (by decide) (by decide)).mpr (by decide)).pow_right a
    rw [hnm] at h7dvd
    exact hcop73.dvd_mul_left.mp h7dvd
  have h3a_eq : 3 ^ a = P3 := by rw [ha18]; norm_num [P3]
  have h3am_eq : 3 ^ (a - 1) = P3_PREV := by rw [ha18]; norm_num [P3_PREV]
  have hsig3a_eq : sigma (3 ^ a) = SIG3 := by rw [ha18]; exact sigma_three_pow_18
  have hsig3am_eq : sigma (3 ^ (a - 1)) = SIG3_PREV := by rw [ha18]; exact sigma_three_pow_17
  have hm_le : m ≤ MAX_M := by
    by_contra hgt
    have hval : 10 ^ 21 ≤ P3 * (MAX_M + 1) := by norm_num [P3, MAX_M]
    have h1 : P3 * (MAX_M + 1) ≤ P3 * m := Nat.mul_le_mul_left _ (Nat.lt_of_not_ge hgt)
    have h2 : 10 ^ 21 ≤ n := by rw [hnm, h3a_eq]; exact hval.trans h1
    exact not_le_of_gt hn_lt h2
  have hm_pf : m.primeFactors = n.primeFactors.erase 3 := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_erase]
    constructor
    · rintro ⟨hp, hpm, _⟩
      refine ⟨?_, hp, hpm.trans ⟨3 ^ a, by rw [mul_comm]; exact hnm⟩, hn_ne⟩
      rintro rfl; exact hm_not3 hpm
    · rintro ⟨hp3, hp, hpn, _⟩
      refine ⟨hp, ?_, hm_ne⟩
      rw [hnm] at hpn
      have hcop3p : Nat.Coprime p (3 ^ a) :=
        ((Nat.coprime_primes hp (by decide : Nat.Prime 3)).mpr hp3).pow_right a
      exact hcop3p.dvd_mul_left.mp hpn
  have h3_mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3dvd, hn_ne⟩
  have hm_card : m.primeFactors.card = 8 := by rw [hm_pf, Finset.card_erase_of_mem h3_mem, hcard]
  set b := m.factorization 7 with hb_def
  set q := m / 7 ^ b with hq_def
  have h7b_dvd : 7 ^ b ∣ m := Nat.ordProj_dvd m 7
  have hmq : m = 7 ^ b * q := (Nat.mul_div_cancel' h7b_dvd).symm
  have hb_pos : 1 ≤ b := (by decide : Nat.Prime 7).factorization_pos_of_dvd hm_ne h7m
  have hq_pos : 0 < q := by
    by_contra h0; have hq0 : q = 0 := Nat.eq_zero_of_not_pos h0; rw [hq0, mul_zero] at hmq; exact hm_ne hmq
  have hq_ne : q ≠ 0 := hq_pos.ne'
  have hq_not7 : ¬ 7 ∣ q := Nat.not_dvd_ordCompl (by decide : Nat.Prime 7) hm_ne
  have hq_not3 : ¬ 3 ∣ q := fun h => hm_not3 (h.trans ⟨7 ^ b, by rw [mul_comm]; exact hmq⟩)
  have hq_not5 : ¬ 5 ∣ q := fun h => h5m (h.trans ⟨7 ^ b, by rw [mul_comm]; exact hmq⟩)
  have hq_odd : Odd q := hm_odd.of_dvd_nat ⟨7 ^ b, by rw [mul_comm]; exact hmq⟩
  have hcop7q : Nat.Coprime (7 ^ b) q :=
    ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr hq_not7).pow_left b
  have hq_pf : q.primeFactors = m.primeFactors.erase 7 := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_erase]
    constructor
    · rintro ⟨hp, hpq, _⟩
      refine ⟨?_, hp, hpq.trans ⟨7 ^ b, by rw [mul_comm]; exact hmq⟩, hm_ne⟩
      rintro rfl; exact hq_not7 hpq
    · rintro ⟨hp7, hp, hpm, _⟩
      refine ⟨hp, ?_, hq_ne⟩
      rw [hmq] at hpm
      have hcop7p : Nat.Coprime p (7 ^ b) :=
        ((Nat.coprime_primes hp (by decide : Nat.Prime 7)).mpr hp7).pow_right b
      exact hcop7p.dvd_mul_left.mp hpm
  have h7_mem : 7 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h7m, hm_ne⟩
  have hq_card : q.primeFactors.card = 7 := by rw [hq_pf, Finset.card_erase_of_mem h7_mem, hm_card]
  have hq_ge11 : ∀ p ∈ q.primeFactors, 11 ≤ p := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpo := hq_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    have hne3 : p ≠ 3 := by rintro rfl; exact hq_not3 (Nat.dvd_of_mem_primeFactors hp)
    have hne5 : p ≠ 5 := by rintro rfl; exact hq_not5 (Nat.dvd_of_mem_primeFactors hp)
    have hne7 : p ≠ 7 := by rintro rfl; exact hq_not7 (Nat.dvd_of_mem_primeFactors hp)
    have hne9 : p ≠ 9 := by rintro rfl; norm_num at hpr
    have := hpr.two_le
    obtain ⟨t, ht⟩ := hpo
    omega
  have hsig_n : sigma n = sigma (3 ^ a) * sigma m := by rw [hnm, sigma_mul_of_coprime hcop3m]
  have hab_ineq : 2 * n < sigma n := sigma_abundant_iff.mp habund
  have hd_eq : 3 ^ (a - 1) * m * 3 = n := by
    rw [hnm]
    have : 3 ^ (a - 1) * 3 = 3 ^ a := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ a)]
    calc 3 ^ (a - 1) * m * 3 = (3 ^ (a - 1) * 3) * m := by ring
      _ = 3 ^ a * m := by rw [this]
  have hd_mem : 3 ^ (a - 1) * m ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors]
    refine ⟨⟨3, hd_eq.symm⟩, ?_⟩
    have hpos3 : 0 < 3 ^ (a - 1) * m := Nat.mul_pos (pow_pos (by decide : 0 < 3) (a - 1)) hm_pos
    rw [← hd_eq]; exact lt_mul_of_one_lt_right hpos3 (by decide)
  have hd_def : sigma (3 ^ (a - 1) * m) < 2 * (3 ^ (a - 1) * m) := sigma_deficient_iff.mp (hdef _ hd_mem)
  have hcop3am : Nat.Coprime (3 ^ (a - 1)) m :=
    ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr hm_not3).pow_left (a - 1)
  rw [sigma_mul_of_coprime hcop3am] at hd_def
  let xs : List (ℕ × ℕ) := (q.primeFactors.sort (· ≤ ·)).map (fun p => (p, q.factorization p))
  have hxs_len : xs.length = 7 := by simp [xs, Finset.length_sort, hq_card]
  have hxs_tv : TailValid 11 xs := by
    apply tailValid_of_sorted
    · intro x hx
      simp only [xs, List.mem_map, Finset.mem_sort] at hx
      obtain ⟨p, hp, rfl⟩ := hx; exact hq_ge11 p hp
    · intro x hx
      simp only [xs, List.mem_map, Finset.mem_sort] at hx
      obtain ⟨p, hp, rfl⟩ := hx
      exact ⟨Nat.prime_of_mem_primeFactors hp,
        hq_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp),
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization q ▸ hp))⟩
    · simpa [xs, List.pairwise_map] using q.primeFactors.sortedLT_sort.pairwise
  have hxs_prod : listProd xs = q := by
    have haux : ∀ L0 : List ℕ, listProd (L0.map (fun p => (p, q.factorization p))) =
        (L0.map (fun p => p ^ q.factorization p)).prod := by
      intro L0
      induction L0 with
      | nil => simp [listProd]
      | cons p ps ih => simp [listProd, ih]
    rw [haux, ← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
    exact (Nat.prod_primeFactors_pow_factorization hq_ne).symm
  have hxs_sig : listSig xs = sigma q := by rw [← sigma_listProd_eq_listSig hxs_tv, hxs_prod]
  have hsig_m : sigma m = sigPow 7 b * sigma q := by
    rw [hmq, sigma_mul_of_coprime hcop7q, sigma_prime_pow_eq (by decide : Nat.Prime 7)]
  have hmax_xs : 7 ^ b * listProd xs ≤ MAX_M := by rw [hxs_prod, ← hmq]; exact hm_le
  have hprev_xs : SIG3_PREV * (sigPow 7 b * listSig xs) < 2 * P3_PREV * (7 ^ b * listProd xs) := by
    rw [hsig3am_eq, h3am_eq, hsig_m, hmq] at hd_def
    simpa [hxs_prod, hxs_sig, mul_assoc] using hd_def
  have hab_xs : 2 * P3 * (7 ^ b * listProd xs) < SIG3 * (sigPow 7 b * listSig xs) := by
    rw [hsig_n, hnm, hsig3a_eq, h3a_eq, hsig_m, hmq] at hab_ineq
    simpa [hxs_prod, hxs_sig, mul_assoc] using hab_ineq
  have hchk7 : checkSeven (checkBox 7 11) (7 ^ 1) (sigPow 7 1) 8 = true := by
    simpa [pow_one, sigPow_one] using checkAll_ok
  refine checkSeven_sound hxs_len hxs_tv hmax_xs ?_ 8 1 (by decide) hb_pos hchk7
  intro hbox_ok
  refine checkBox_sound 7 11 (7 ^ b) (sigPow 7 b) xs hbox_ok ⟨5, rfl⟩ (by decide)
    hxs_len hxs_tv hmax_xs hprev_xs hab_xs ?_
  intro pref suf hsplit hsuf
  obtain ⟨hpref_tv, c, hsuf_tv⟩ := tailValid_append (hsplit ▸ hxs_tv)
  have hprod_split : listProd pref * listProd suf = q := by
    rw [← listProd_append, ← hsplit, hxs_prod]
  have hsuf_gt1 : 1 < listProd suf := listProd_gt_one hsuf_tv hsuf
  have hpref_pos : 0 < listProd pref := listProd_pos hpref_tv
  have hpref_lt_q : listProd pref < q := by
    rw [← hprod_split]; exact lt_mul_of_one_lt_right hpref_pos hsuf_gt1
  have hpref_dvd_q : listProd pref ∣ q := ⟨listProd suf, hprod_split.symm⟩
  have hpref_sig : listSig pref = sigma (listProd pref) := (sigma_listProd_eq_listSig hpref_tv).symm
  set d := 7 ^ b * listProd pref
  have hd_dvd_m : d ∣ m := by rw [hmq]; exact Nat.mul_dvd_mul_left (7 ^ b) hpref_dvd_q
  have hd_lt_m : d < m := by rw [hmq]; exact Nat.mul_lt_mul_of_pos_left hpref_lt_q (by positivity)
  have h3d_mem : 3 ^ a * d ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors, hnm]
    exact ⟨Nat.mul_dvd_mul_left (3 ^ a) hd_dvd_m, Nat.mul_lt_mul_of_pos_left hd_lt_m (by positivity)⟩
  have h3d_def : sigma (3 ^ a * d) < 2 * (3 ^ a * d) := sigma_deficient_iff.mp (hdef _ h3d_mem)
  have hcop3ad : Nat.Coprime (3 ^ a) d := hcop3m.coprime_dvd_right hd_dvd_m
  have hcop7pref : Nat.Coprime (7 ^ b) (listProd pref) := hcop7q.coprime_dvd_right hpref_dvd_q
  rw [sigma_mul_of_coprime hcop3ad, hsig3a_eq, h3a_eq,
    show d = 7 ^ b * listProd pref from rfl, sigma_mul_of_coprime hcop7pref,
    sigma_prime_pow_eq (by decide : Nat.Prime 7), ← hpref_sig] at h3d_def
  simpa [d, mul_assoc] using h3d_def

end OMA.E470C9N5P7A18

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1.H3 :=
  OMA.E470C9N5P7A18.main_proof
