import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-!
Proof of hypothesis H2 for `3^3 * 13 * 19 * 23 * 29 * 31`, `p7 >= 43`, 3 remaining primes,
`n < 10^21`.

For any abundant `n` of this form, abundancy yields `p7 <= 71`, `p8 <= 112`, and
`100 * sigma(n) < 206 * n`.
- If `E = sigma(n) - 2 * n >= 39`, we show `n` is pseudoperfect by proving
  `Covers (27 * 13 * 19 * 23) 39 103761` from the 16-divisor subset-sum bitmask of
  `27 * 13 * 19`, lifting `3, 13, 19, 23` via `mul_lift_iter` with `ResCovers` (`R = 100`),
  and lifting `29, 31, p7, p8, p9` via `lift_prime_pow`.
- If `E < 39`, then `n < 10^21` forces at least two odd exponents so `4 | sigma(n)` and
  `E % 4 = 2`. Every `E < 39` with `E % 4 = 2` outside `{2, 6, 18}` is a 2-divisor sum from
  `{1, 3, 9, 13, 19, 23, 27, 29, 31}`. Finally, `E in {2, 6, 18}` implies `27` and `13` do not
  divide `sigma(n)` and `2 * n < sigma(n) <= 2 * n + 18` with deficient `n / p9^e9`, which is
  ruled out by a small bounded branch-and-bound certificate checked by `decide +kernel`.
-/

namespace Erdos470Tail3Cube13To31From43

open ArithmeticFunction Finset

private abbrev BND : ℕ := 1000000000000000000000

/- ### Part 1: Basic powSum, sigma, deficiency, and pseudoperfectness -/

private def powSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powSum p e * p + 1

private lemma powSum_eq_sum_range (p e : ℕ) :
    powSum p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powSum]
  | succ k ih =>
    rw [powSum, ih, Finset.sum_mul, Finset.sum_range_succ' (n := k + 1)]
    simp only [pow_zero]
    congr 1

private lemma sigma_one_apply_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) = powSum p e := by
  rw [sigma_one_apply, Nat.divisors_prime_pow hp, Finset.sum_map, powSum_eq_sum_range]
  simp

private lemma powSum_pos (p e : ℕ) : 0 < powSum p e := by
  cases e <;> simp [powSum]

private lemma powSum_add_pow (p k : ℕ) :
    powSum p (k + 1) = powSum p k + p ^ (k + 1) := by
  rw [powSum_eq_sum_range, powSum_eq_sum_range, Finset.sum_range_succ]

private lemma pow_le_powSum (p e : ℕ) : p ^ e ≤ powSum p e := by
  rw [powSum_eq_sum_range]
  exact Finset.single_le_sum (f := fun i => p ^ i) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.lt_succ_self e))

private lemma powSum_ge_one_add (p e : ℕ) (he : 1 ≤ e) : p + 1 ≤ powSum p e := by
  cases e with
  | zero => omega
  | succ k =>
    rw [powSum_eq_sum_range]
    have h0 : 0 ∈ Finset.range (k + 1 + 1) := Finset.mem_range.mpr (by omega)
    have h1 : 1 ∈ Finset.range (k + 1 + 1) := Finset.mem_range.mpr (by omega)
    have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (k + 1 + 1) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hle := Finset.sum_le_sum_of_subset hsub (f := fun i => p ^ i)
    simp at hle
    omega

private lemma powSum_mul_pred_lt (p e : ℕ) (hp : 2 ≤ p) :
    powSum p e * (p - 1) < p * p ^ e := by
  induction e with
  | zero => simp [powSum]; omega
  | succ k ih =>
    rw [powSum]
    have h1 : (powSum p k * p + 1) * (p - 1) = powSum p k * (p - 1) * p + (p - 1) := by ring
    have h2 : powSum p k * (p - 1) + 1 ≤ p * p ^ k := ih
    have h3 : (powSum p k * (p - 1) + 1) * p ≤ p * p ^ k * p := Nat.mul_le_mul_right p h2
    have h4 : p * p ^ (k + 1) = p * p ^ k * p := by ring
    have h5 : (powSum p k * (p - 1) + 1) * p = powSum p k * (p - 1) * p + p := by ring
    omega

private lemma powSum_ratio_le {p e q : ℕ} (hp : p.Prime) (hq2 : 2 ≤ q) (hqp : q ≤ p) :
    powSum p e * (q - 1) ≤ p ^ e * q := by
  have hlt := powSum_mul_pred_lt p e hp.two_le
  have hcross : (q - 1) * p ≤ (p - 1) * q := by
    have h1 : (q - 1) * p + p = q * p := by cases q with | zero => omega | succ q' => simp; ring
    have h2 : (p - 1) * q + q = p * q := by cases p with | zero => have := hp.two_le; omega | succ p' => simp; ring
    nlinarith
  have h1 : powSum p e * (q - 1) * p ≤ p ^ e * q * p := by
    calc powSum p e * (q - 1) * p = powSum p e * ((q - 1) * p) := by ring
      _ ≤ powSum p e * ((p - 1) * q) := Nat.mul_le_mul_left _ hcross
      _ = (powSum p e * (p - 1)) * q := by ring
      _ ≤ (p * p ^ e) * q := Nat.mul_le_mul_right q (le_of_lt hlt)
      _ = p ^ e * q * p := by ring
  exact Nat.le_of_mul_le_mul_right h1 hp.pos

private lemma two_dvd_powSum_of_odd {p e : ℕ} (hp : Odd p) (he : Odd e) :
    2 ∣ powSum p e := by
  rcases hp with ⟨m, rfl⟩
  rcases he with ⟨k, rfl⟩
  induction k with
  | zero => simp [powSum]
  | succ k ih =>
    have hstep : powSum (2 * m + 1) (2 * (k + 1) + 1) =
        (powSum (2 * m + 1) (2 * k + 1) * (2 * m + 1) + 1) * (2 * m + 1) + 1 := rfl
    rw [hstep]
    rcases ih with ⟨q, hq⟩
    rw [hq]
    exact ⟨q * (2 * m + 1) ^ 2 + m + 1, by ring⟩

private lemma sigma_eq_properDivisors_add_self {n : ℕ} (hn0 : n ≠ 0) :
    sigma 1 n = n.properDivisors.sum id + n := by
  have hnm : n ∉ n.properDivisors := by simp [Nat.mem_properDivisors]
  rw [sigma_one_apply, ← Nat.insert_self_properDivisors hn0, Finset.sum_insert hnm]
  simp [add_comm]

private lemma abundant_sigma {n : ℕ} (ha : n.Abundant) : 2 * n < sigma 1 n := by
  rw [Nat.Abundant] at ha
  have hn0 : n ≠ 0 := by rintro rfl; simp at ha
  rw [sigma_eq_properDivisors_add_self hn0]
  simp only [id_eq]; omega

private lemma deficient_sigma {d : ℕ} (hd0 : d ≠ 0) (hd : d.Deficient) :
    sigma 1 d < 2 * d := by
  rw [Nat.Deficient] at hd
  rw [sigma_eq_properDivisors_add_self hd0]
  simp only [id_eq]; omega

private lemma pseudoperfect_of_divisor_sum {n : ℕ} (ha : n.Abundant)
    (hElt : sigma 1 n - 2 * n < n)
    (T : Finset ℕ) (hTsub : T ⊆ n.divisors) (hTsum : T.sum id = sigma 1 n - 2 * n) :
    n.Pseudoperfect := by
  have hn0 : n ≠ 0 := by rw [Nat.Abundant] at ha; rintro rfl; simp at ha
  have hab : 2 * n < sigma 1 n := abundant_sigma ha
  have hsum_pd : n.properDivisors.sum id = sigma 1 n - n := by
    have h := sigma_eq_properDivisors_add_self hn0; omega
  have hTpd : T ⊆ n.properDivisors := by
    intro d hd
    have hd_mem := Nat.mem_divisors.mp (hTsub hd)
    rw [Nat.mem_properDivisors]
    refine ⟨hd_mem.1, ?_⟩
    have hle : d ≤ T.sum id := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hd
    omega
  refine ⟨Nat.pos_of_ne_zero hn0, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hadd : (n.properDivisors \ T).sum id + T.sum id = n.properDivisors.sum id :=
    Finset.sum_sdiff hTpd
  simp only [id_eq] at hadd hsum_pd hTsum ⊢
  omega

/- ### Part 2: Subset-sum bitmask on 27 * 13 * 19 and base cover of 27 * 13 * 19 * 23 -/

private def ssBits : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
    let b := ssBits ds
    b ||| (b <<< d)

private lemma ssBits_sound : ∀ (ds : List ℕ), ds.Nodup →
    ∀ t, (ssBits ds).testBit t = true →
      ∃ T ⊆ ds.toFinset, T.sum id = t
  | [], _, t, ht => by
    have ht0 : t = 0 := by
      cases t with
      | zero => rfl
      | succ k =>
        have hlt : 1 < 2 ^ (k + 1) := by
          have : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        simp only [ssBits, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt] at ht
        simp at ht
    subst ht0
    exact ⟨∅, Finset.empty_subset _, rfl⟩
  | d :: ds, hnd, t, ht => by
    rw [List.nodup_cons] at hnd
    simp only [ssBits, Nat.testBit_or, Bool.or_eq_true] at ht
    rcases ht with h1 | h2
    · rcases ssBits_sound ds hnd.2 t h1 with ⟨T, hTsub, hTsum⟩
      exact ⟨T, hTsub.trans (by intro x hx; simp [hx]), hTsum⟩
    · rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      rcases ssBits_sound ds hnd.2 (t - d) h2.2 with ⟨T, hTsub, hTsum⟩
      have hd_not : d ∉ T := fun hdT => hnd.1 (List.mem_toFinset.mp (hTsub hdT))
      refine ⟨insert d T, ?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_insert, List.mem_toFinset, List.mem_cons] at hx ⊢
        rcases hx with rfl | hx'
        · exact Or.inl rfl
        · exact Or.inr (List.mem_toFinset.mp (hTsub hx'))
      · rw [Finset.sum_insert hd_not, id_eq, hTsum]
        omega

private def divs6669 : List ℕ :=
  [1, 3, 9, 13, 19, 27, 39, 57, 117, 171, 247, 351, 513, 741, 2223, 6669]

private lemma divs6669_nodup : divs6669.Nodup := by decide
private lemma divs6669_dvd : ∀ d ∈ divs6669, d ∣ 6669 := by decide

private def check6669Bits : Bool :=
  let b := ssBits divs6669
  (List.range 4417).all (fun x =>
    if (115 ≤ x && x ≤ 2193) || (2338 ≤ x && x ≤ 4416) then b.testBit x else true)

private lemma check6669Bits_ok : check6669Bits = true := by decide +kernel

private def checkSmall2760 : Bool :=
  let b := ssBits divs6669
  (List.range 2760).all (fun t =>
    if t < 39 then true else
    (List.range 15).any (fun k =>
      let x := t / 23 - k
      decide (23 * x ≤ t) && b.testBit x && b.testBit (t - 23 * x)))

private lemma checkSmall2760_ok : checkSmall2760 = true := by decide +kernel

private lemma bits6669_subset_sum {x : ℕ} (hx : (ssBits divs6669).testBit x = true) :
    ∃ T ⊆ (6669 : ℕ).divisors, T.sum id = x := by
  rcases ssBits_sound divs6669 divs6669_nodup x hx with ⟨T, hTsub, hTsum⟩
  refine ⟨T, ?_, hTsum⟩
  intro d hd
  exact Nat.mem_divisors.mpr ⟨divs6669_dvd d (List.mem_toFinset.mp (hTsub hd)), by decide⟩

private lemma good6669_subset_sum {x : ℕ}
    (hx : (115 ≤ x ∧ x ≤ 2193) ∨ (2338 ≤ x ∧ x ≤ 4416)) :
    ∃ T ⊆ (6669 : ℕ).divisors, T.sum id = x := by
  have hxlt : x < 4417 := by omega
  have h1 := List.all_eq_true.mp check6669Bits_ok x (List.mem_range.mpr hxlt)
  have hcond : ((decide (115 ≤ x) && decide (x ≤ 2193)) ||
      (decide (2338 ≤ x) && decide (x ≤ 4416))) = true := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact hx
  rw [hcond] at h1
  simp only [↓reduceIte] at h1
  exact bits6669_subset_sum h1

private def Covers (a L U : ℕ) : Prop :=
  ∀ t, L ≤ t → t ≤ U → ∃ T ⊆ a.divisors, T.sum id = t

private lemma combine_6669_23 {w x : ℕ}
    (hw : ∃ T ⊆ (6669 : ℕ).divisors, T.sum id = w)
    (hx : ∃ T ⊆ (6669 : ℕ).divisors, T.sum id = x) :
    ∃ T ⊆ (27 * 13 * 19 * 23 : ℕ).divisors, T.sum id = w + 23 * x := by
  rcases hw with ⟨Tw, hTw, hTw_s⟩
  rcases hx with ⟨Tx, hTx, hTx_s⟩
  have hne : (27 * 13 * 19 * 23 : ℕ) ≠ 0 := by decide
  have h6669_eq : (27 * 13 * 19 : ℕ) = 6669 := by decide
  have hnot23 : ¬ 23 ∣ 6669 := by decide
  set S2 := Tx.image (23 * ·)
  have hsub1 : Tw ⊆ (27 * 13 * 19 * 23 : ℕ).divisors :=
    hTw.trans (Nat.divisors_subset_of_dvd hne ⟨23, by decide⟩)
  have hsub2 : S2 ⊆ (27 * 13 * 19 * 23 : ℕ).divisors := by
    intro a ha; rcases Finset.mem_image.mp ha with ⟨d, hd, rfl⟩
    rcases (Nat.mem_divisors.mp (hTx hd)).1 with ⟨q, hq⟩
    exact Nat.mem_divisors.mpr ⟨⟨q, by rw [h6669_eq, hq]; ring⟩, hne⟩
  have hdisj : Disjoint Tw S2 := Finset.disjoint_left.mpr fun a h1 h2 => by
    rcases Finset.mem_image.mp h2 with ⟨d, _, rfl⟩
    exact hnot23 (dvd_trans (dvd_mul_right 23 d) (Nat.mem_divisors.mp (hTw h1)).1)
  refine ⟨Tw ∪ S2, Finset.union_subset hsub1 hsub2, ?_⟩
  rw [Finset.sum_union hdisj, hTw_s]
  have hs2 : S2.sum id = 23 * x := by
    rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left (by decide : 0 < 23) h)]
    simp only [id_eq] at hTx_s ⊢; rw [← Finset.mul_sum, hTx_s]
  rw [hs2]

private lemma base_covers_27_13_19_23 :
    Covers (27 * 13 * 19 * 23) 39 103761 := by
  intro t hlo hhi
  by_cases h1 : t < 2760
  · have hall := List.all_eq_true.mp checkSmall2760_ok t (List.mem_range.mpr h1)
    have hnot : ¬ t < 39 := by omega
    simp only [hnot, ↓reduceIte] at hall
    rcases List.any_eq_true.mp hall with ⟨k, _, hk⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
    rcases combine_6669_23 (bits6669_subset_sum hk.2) (bits6669_subset_sum hk.1.2) with ⟨T, hT, hTs⟩
    exact ⟨T, hT, by omega⟩
  · by_cases h2 : t ≤ 52632
    · set x := min 2193 ((t - 115) / 23)
      have hx_le : x ≤ 2193 := min_le_left _ _
      have hx_ge : 115 ≤ x := by apply le_min (by decide); omega
      have hwx_le : 23 * x ≤ t - 115 := by
        have : x ≤ (t - 115) / 23 := min_le_right _ _
        omega
      have hwx_ge : t - 2193 ≤ 23 * x := by
        by_cases hc : 2193 ≤ (t - 115) / 23
        · have : x = 2193 := min_eq_left hc; omega
        · have : x = (t - 115) / 23 := min_eq_right (by omega); omega
      rcases combine_6669_23
        (good6669_subset_sum (x := t - 23 * x) (Or.inl ⟨by omega, by omega⟩))
        (good6669_subset_sum (x := x) (Or.inl ⟨hx_ge, hx_le⟩)) with ⟨T, hT, hTs⟩
      exact ⟨T, hT, by omega⟩
    · by_cases h3 : t ≤ 54556
      · rcases combine_6669_23
          (good6669_subset_sum (x := t - 23 * 2180) (Or.inr ⟨by omega, by omega⟩))
          (good6669_subset_sum (x := 2180) (Or.inl ⟨by decide, by decide⟩)) with ⟨T, hT, hTs⟩
        exact ⟨T, hT, by omega⟩
      · set x := min 4416 ((t - 115) / 23)
        have hx_le : x ≤ 4416 := min_le_left _ _
        have hx_ge : 2338 ≤ x := by apply le_min (by decide); omega
        have hwx_le : 23 * x ≤ t - 115 := by
          have : x ≤ (t - 115) / 23 := min_le_right _ _
          omega
        have hwx_ge : t - 2193 ≤ 23 * x := by
          by_cases hc : 4416 ≤ (t - 115) / 23
          · have : x = 4416 := min_eq_left hc; omega
          · have : x = (t - 115) / 23 := min_eq_right (by omega); omega
        rcases combine_6669_23
          (good6669_subset_sum (x := t - 23 * x) (Or.inl ⟨by omega, by omega⟩))
          (good6669_subset_sum (x := x) (Or.inr ⟨hx_ge, hx_le⟩)) with ⟨T, hT, hTs⟩
        exact ⟨T, hT, by omega⟩

/- ### Part 3: ResCovers, mul_lift_iter, and lift_prime_pow -/

private def ResCovers (u p R : ℕ) : Prop :=
  ∀ r < p, ∃ c ≤ R, c % p = r ∧ ∃ T ⊆ u.divisors, T.sum id = c

private lemma resCovers_mono_dvd {u v p R : ℕ} (hv0 : v ≠ 0) (hdvd : u ∣ v)
    (hrc : ResCovers u p R) : ResCovers v p R := by
  intro r hr
  rcases hrc r hr with ⟨c, hcR, hcmod, T, hTsub, hTsum⟩
  exact ⟨c, hcR, hcmod, T, hTsub.trans (Nat.divisors_subset_of_dvd hv0 hdvd), hTsum⟩

private def checkRes (ds : List ℕ) (p R : ℕ) : Bool :=
  let b := ssBits ds
  (List.range p).all (fun r =>
    (List.range (R / p + 1)).any (fun k =>
      let c := r + k * p
      decide (c ≤ R) && b.testBit c))

private lemma resCovers_of_check {u p R : ℕ} {ds : List ℕ} (hu0 : u ≠ 0)
    (hnd : ds.Nodup) (hdvd : ∀ d ∈ ds, d ∣ u)
    (hok : checkRes ds p R = true) : ResCovers u p R := by
  intro r hr
  have hall := List.all_eq_true.mp hok r (List.mem_range.mpr hr)
  rcases List.any_eq_true.mp hall with ⟨k, _, hk⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
  rcases ssBits_sound ds hnd (r + k * p) hk.2 with ⟨T, hTsub, hTsum⟩
  refine ⟨r + k * p, hk.1, ?_, T, ?_, hTsum⟩
  · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨hdvd d (List.mem_toFinset.mp (hTsub hd)), hu0⟩

private lemma resCovers_3 : ResCovers (13 * 19 * 23) 3 100 :=
  resCovers_of_check (ds := [1, 13, 19]) (by decide) (by decide) (by decide) (by decide +kernel)

private lemma resCovers_13 : ResCovers (27 * 19 * 23) 13 100 :=
  resCovers_of_check (ds := [1, 3, 9, 19, 23, 27]) (by decide) (by decide) (by decide) (by decide +kernel)

private lemma resCovers_19 : ResCovers (27 * 13 * 23) 19 100 :=
  resCovers_of_check (ds := [1, 3, 9, 13, 23, 27]) (by decide) (by decide) (by decide) (by decide +kernel)

private lemma resCovers_23 : ResCovers (27 * 13 * 19) 23 100 :=
  resCovers_of_check (ds := [1, 3, 9, 13, 19, 27, 39]) (by decide) (by decide) (by decide) (by decide +kernel)

private lemma mul_lift_step {u p k L U R : ℕ} (hu0 : u ≠ 0) (hp : p.Prime)
    (hcop : u.Coprime p) (hrc : ResCovers u p R)
    (hLU : p * L + R ≤ U)
    (hcov : Covers (u * p ^ k) L U) :
    Covers (u * p ^ (k + 1)) L (p * U) := by
  have hp_pos : 0 < p := hp.pos
  have hup_ne : u * p ^ (k + 1) ≠ 0 := Nat.mul_ne_zero hu0 (pow_ne_zero _ hp.ne_zero)
  intro t hL hU
  by_cases hle : t ≤ U
  · rcases hcov t hL hle with ⟨T, hTsub, hTsum⟩
    exact ⟨T, hTsub.trans (Nat.divisors_subset_of_dvd hup_ne ⟨p, by ring⟩), hTsum⟩
  · push Not at hle
    rcases hrc (t % p) (Nat.mod_lt t hp_pos) with ⟨c, hcR, hcmod, T1, hT1sub, hT1sum⟩
    have hc_le : c ≤ t := by omega
    have hdvd_tc : p ∣ (t - c) := by
      have h1 : t = p * (t / p) + t % p := (Nat.div_add_mod t p).symm
      have h2 : c = p * (c / p) + c % p := (Nat.div_add_mod c p).symm
      refine ⟨t / p - c / p, ?_⟩
      rw [Nat.mul_sub_left_distrib]; omega
    set x := (t - c) / p
    have htx : c + p * x = t := by
      have hmul : p * x = t - c := Nat.mul_div_cancel' hdvd_tc; omega
    have hxL : L ≤ x := Nat.le_of_mul_le_mul_left (by omega : p * L ≤ p * x) hp_pos
    have hxU : x ≤ U := Nat.le_of_mul_le_mul_left (by omega : p * x ≤ p * U) hp_pos
    rcases hcov x hxL hxU with ⟨T2, hT2sub, hT2sum⟩
    set T2' := T2.image (p * ·)
    have hT1_sub' : T1 ⊆ (u * p ^ (k + 1)).divisors :=
      hT1sub.trans (Nat.divisors_subset_of_dvd hup_ne (dvd_mul_right u _))
    have hT2'_sub : T2' ⊆ (u * p ^ (k + 1)).divisors := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨d, hd, rfl⟩
      have hd_dvd : d ∣ u * p ^ k := (Nat.mem_divisors.mp (hT2sub hd)).1
      refine Nat.mem_divisors.mpr ⟨?_, hup_ne⟩
      rcases hd_dvd with ⟨r, hr⟩
      exact ⟨r, by calc u * p ^ (k + 1) = p * (u * p ^ k) := by ring
        _ = p * (d * r) := by rw [hr]
        _ = (p * d) * r := by ring⟩
    have hdisj : Disjoint T1 T2' := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      rcases Finset.mem_image.mp hy2 with ⟨d, _, rfl⟩
      have hy_dvd : p * d ∣ u := (Nat.mem_divisors.mp (hT1sub hy1)).1
      have hp_dvd_u : p ∣ u := dvd_trans (dvd_mul_right p d) hy_dvd
      have h1 : p ∣ Nat.gcd u p := Nat.dvd_gcd hp_dvd_u (dvd_refl p)
      rw [hcop.gcd_eq_one] at h1
      exact hp.not_dvd_one h1
    refine ⟨T1 ∪ T2', Finset.union_subset hT1_sub' hT2'_sub, ?_⟩
    rw [Finset.sum_union hdisj, hT1sum]
    have hsum2 : T2'.sum id = p * x := by
      rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp_pos h)]
      simp only [id_eq] at hT2sum ⊢; rw [← Finset.mul_sum, hT2sum]
    rw [hsum2, htx]

private lemma mul_lift_iter {u p k L U R : ℕ} (hu0 : u ≠ 0) (hp : p.Prime)
    (hcop : u.Coprime p) (hrc : ResCovers u p R)
    (hLU : p * L + R ≤ U)
    (hcov : Covers (u * p ^ k) L U) :
    ∀ j, Covers (u * p ^ (k + j)) L (p ^ j * U) := by
  intro j
  induction j with
  | zero => simpa using hcov
  | succ j ih =>
    have hp1 : 1 ≤ p ^ j := Nat.one_le_pow j p hp.pos
    have hLU' : p * L + R ≤ p ^ j * U := le_trans hLU (Nat.le_mul_of_pos_left U hp1)
    have hstep := mul_lift_step hu0 hp hcop hrc hLU' ih
    have heq1 : u * p ^ (k + (j + 1)) = u * p ^ (k + j + 1) := by ring
    have heq2 : p ^ (j + 1) * U = p * (p ^ j * U) := by ring
    rwa [heq1, heq2]

private lemma lift_prime_pow {a p L SA : ℕ} (ha0 : a ≠ 0) (hp : p.Prime)
    (hcop : a.Coprime p) (hL1 : 1 ≤ L) (hLSA : L ≤ SA)
    (hcond : L * (p + 1) ≤ SA + 1)
    (hcov : Covers a L SA) :
    ∀ e, Covers (a * p ^ e) L (SA * powSum p e) := by
  intro e
  induction e with
  | zero => simpa [powSum] using hcov
  | succ k ih =>
    set M := SA * powSum p k
    set q := p ^ (k + 1)
    have hq_pos : 0 < q := pow_pos hp.pos _
    have hne : a * p ^ (k + 1) ≠ 0 := Nat.mul_ne_zero ha0 (pow_ne_zero _ hp.ne_zero)
    have hgoal_eq : SA * powSum p (k + 1) = M + SA * q := by rw [powSum_add_pow, mul_add]
    rw [hgoal_eq]
    have hLp : L * p ≤ SA := by
      have : L * p + L = L * (p + 1) := by ring
      omega
    have hLqL : q * L + L ≤ M + 1 := by
      cases k with
      | zero =>
        change p ^ 1 * L + L ≤ SA * powSum p 0 + 1
        simp only [pow_one, powSum, mul_one]; linarith
      | succ k' =>
        have hmul : L * p ^ (k' + 2) ≤ SA * p ^ (k' + 1) := by
          calc L * p ^ (k' + 2) = (L * p) * p ^ (k' + 1) := by ring
            _ ≤ SA * p ^ (k' + 1) := Nat.mul_le_mul_right _ hLp
        have hps_ge : p ^ (k' + 1) + 1 ≤ powSum p (k' + 1) := by
          rw [powSum_add_pow]; have := powSum_pos p k'; omega
        have hM_ge : SA * p ^ (k' + 1) + SA ≤ M := by
          calc SA * p ^ (k' + 1) + SA = SA * (p ^ (k' + 1) + 1) := by ring
            _ ≤ SA * powSum p (k' + 1) := Nat.mul_le_mul_left SA hps_ge
        have hqL : q * L = L * p ^ (k' + 2) := by dsimp [q]; ring
        omega
    have hLq : L + q ≤ M + 1 := by
      have : q ≤ q * L := Nat.le_mul_of_pos_right q hL1; omega
    intro t hL hU
    by_cases hle : t ≤ M
    · rcases ih t hL hle with ⟨T, hTsub, hTsum⟩
      exact ⟨T, hTsub.trans (Nat.divisors_subset_of_dvd hne ⟨p, by ring⟩), hTsum⟩
    · push Not at hle
      set x := min SA ((t - L) / q)
      have hx_le_SA : x ≤ SA := min_le_left _ _
      have hx_ge_L : L ≤ x := by
        apply le_min hLSA
        rw [Nat.le_div_iff_mul_le hq_pos]
        have : L * q = q * L := mul_comm L q; omega
      have hqx_le : q * x ≤ t - L := by
        have h1 : x ≤ (t - L) / q := min_le_right _ _
        calc q * x ≤ q * ((t - L) / q) := Nat.mul_le_mul_left q h1
          _ ≤ t - L := Nat.mul_div_le (t - L) q
      have hqx_ge : t - M ≤ q * x := by
        by_cases hcase : SA ≤ (t - L) / q
        · have hx_eq : x = SA := min_eq_left hcase
          rw [hx_eq]; have : q * SA = SA * q := mul_comm q SA; omega
        · push Not at hcase
          have hx_eq : x = (t - L) / q := min_eq_right (le_of_lt hcase)
          rw [hx_eq]
          have hmod := Nat.mod_lt (t - L) hq_pos
          have hdiv := Nat.div_add_mod (t - L) q
          omega
      rcases ih (t - q * x) (by omega) (by omega) with ⟨T1, hT1sub, hT1sum⟩
      rcases hcov x hx_ge_L hx_le_SA with ⟨T2, hT2sub, hT2sum⟩
      set T2' := T2.image (q * ·)
      have hT1_sub' : T1 ⊆ (a * p ^ (k + 1)).divisors :=
        hT1sub.trans (Nat.divisors_subset_of_dvd hne ⟨p, by ring⟩)
      have hT2'_sub : T2' ⊆ (a * p ^ (k + 1)).divisors := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨d, hd, rfl⟩
        have hd_dvd : d ∣ a := (Nat.mem_divisors.mp (hT2sub hd)).1
        refine Nat.mem_divisors.mpr ⟨?_, hne⟩
        rcases hd_dvd with ⟨r, hr⟩
        exact ⟨r, by calc a * p ^ (k + 1) = (d * r) * q := by rw [hr]
          _ = (q * d) * r := by ring⟩
      have hdisj : Disjoint T1 T2' := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        rcases Finset.mem_image.mp hy2 with ⟨d, _, rfl⟩
        have hy_dvd : q * d ∣ a * p ^ k := (Nat.mem_divisors.mp (hT1sub hy1)).1
        have hq_dvd : p ^ (k + 1) ∣ a * p ^ k := dvd_trans (dvd_mul_right q d) hy_dvd
        have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
        have hp_dvd_a : p ∣ a := by
          rcases hq_dvd with ⟨r, hr⟩
          have hr' : p ^ k * a = p ^ k * (p * r) := by
            calc p ^ k * a = a * p ^ k := mul_comm _ _
              _ = p ^ (k + 1) * r := hr
              _ = p ^ k * (p * r) := by ring
          exact ⟨r, Nat.eq_of_mul_eq_mul_left hpk_pos hr'⟩
        have h1 : p ∣ Nat.gcd a p := Nat.dvd_gcd hp_dvd_a (dvd_refl p)
        rw [hcop.gcd_eq_one] at h1
        exact hp.not_dvd_one h1
      refine ⟨T1 ∪ T2', Finset.union_subset hT1_sub' hT2'_sub, ?_⟩
      rw [Finset.sum_union hdisj, hT1sum]
      have hsum2 : T2'.sum id = q * x := by
        rw [Finset.sum_image (fun u _ v _ h => Nat.eq_of_mul_eq_mul_left hq_pos h)]
        simp only [id_eq] at hT2sum ⊢; rw [← Finset.mul_sum, hT2sum]
      rw [hsum2]; omega

/- ### Part 4: Abundancy bounds and bounded certificate ruling out E <= 18 -/

private lemma aux_bounds {e1 e2 e3 e4 e5 e6 p7 e7 p8 e8 p9 e9 : ℕ}
    (hp7 : p7.Prime) (hp8 : p8.Prime) (hp9 : p9.Prime)
    (hp7_ge : 43 ≤ p7) (h78 : p7 + 2 ≤ p8) (h89 : p8 + 2 ≤ p9)
    (hab : 2 * (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 *
                p7 ^ e7 * p8 ^ e8 * p9 ^ e9) <
           powSum 3 e1 * powSum 13 e2 * powSum 19 e3 * powSum 23 e4 * powSum 29 e5 * powSum 31 e6 *
           powSum p7 e7 * powSum p8 e8 * powSum p9 e9) :
    p7 ≤ 71 ∧ p8 ≤ 112 ∧
      100 * (powSum 3 e1 * powSum 13 e2 * powSum 19 e3 * powSum 23 e4 * powSum 29 e5 * powSum 31 e6 *
             powSum p7 e7 * powSum p8 e8 * powSum p9 e9) <
      206 * (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 *
             p7 ^ e7 * p8 ^ e8 * p9 ^ e9) := by
  have r1 := powSum_ratio_le (e := e1) (by decide : Nat.Prime 3) (by decide) (le_refl 3)
  have r2 := powSum_ratio_le (e := e2) (by decide : Nat.Prime 13) (by decide) (le_refl 13)
  have r3 := powSum_ratio_le (e := e3) (by decide : Nat.Prime 19) (by decide) (le_refl 19)
  have r4 := powSum_ratio_le (e := e4) (by decide : Nat.Prime 23) (by decide) (le_refl 23)
  have r5 := powSum_ratio_le (e := e5) (by decide : Nat.Prime 29) (by decide) (le_refl 29)
  have r6 := powSum_ratio_le (e := e6) (by decide : Nat.Prime 31) (by decide) (le_refl 31)
  have r16 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul r1 r2) (Nat.mul_le_mul r3 r4))
    (Nat.mul_le_mul r5 r6)
  set P := 3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9
  set S := powSum 3 e1 * powSum 13 e2 * powSum 19 e3 * powSum 23 e4 * powSum 29 e5 * powSum 31 e6 *
           powSum p7 e7 * powSum p8 e8 * powSum p9 e9
  have hmul_gen : ∀ q7 q8 q9, 2 ≤ q7 → q7 ≤ p7 → 2 ≤ q8 → q8 ≤ p8 → 2 ≤ q9 → q9 ≤ p9 →
      S * (2 * 12 * 18 * 22 * 28 * 30 * (q7 - 1) * (q8 - 1) * (q9 - 1)) ≤
      P * (3 * 13 * 19 * 23 * 29 * 31 * q7 * q8 * q9) := by
    intro q7 q8 q9 hq7_2 hq7 hq8_2 hq8 hq9_2 hq9
    have r7 := powSum_ratio_le (e := e7) hp7 hq7_2 hq7
    have r8 := powSum_ratio_le (e := e8) hp8 hq8_2 hq8
    have r9 := powSum_ratio_le (e := e9) hp9 hq9_2 hq9
    have hc := Nat.mul_le_mul r16 (Nat.mul_le_mul (Nat.mul_le_mul r7 r8) r9)
    calc S * (2 * 12 * 18 * 22 * 28 * 30 * (q7 - 1) * (q8 - 1) * (q9 - 1))
        = ((((powSum 3 e1 * (3 - 1)) * (powSum 13 e2 * (13 - 1))) *
            ((powSum 19 e3 * (19 - 1)) * (powSum 23 e4 * (23 - 1)))) *
           ((powSum 29 e5 * (29 - 1)) * (powSum 31 e6 * (31 - 1)))) *
          (((powSum p7 e7 * (q7 - 1)) * (powSum p8 e8 * (q8 - 1))) *
           (powSum p9 e9 * (q9 - 1))) := by dsimp [S]; ring
      _ ≤ ((((3 ^ e1 * 3) * (13 ^ e2 * 13)) * ((19 ^ e3 * 19) * (23 ^ e4 * 23))) *
           ((29 ^ e5 * 29) * (31 ^ e6 * 31))) *
          (((p7 ^ e7 * q7) * (p8 ^ e8 * q8)) * (p9 ^ e9 * q9)) := hc
      _ = P * (3 * 13 * 19 * 23 * 29 * 31 * q7 * q8 * q9) := by dsimp [P]; ring
  have hp7_le : p7 ≤ 71 := by
    by_contra! hgt
    have hle := hmul_gen 72 74 76 (by decide) (by omega) (by decide) (by omega) (by decide) (by omega)
    have hnum : 3 * 13 * 19 * 23 * 29 * 31 * 72 * 74 * 76 ≤
        2 * (2 * 12 * 18 * 22 * 28 * 30 * (72 - 1) * (74 - 1) * (76 - 1)) := by decide
    have hcontra : S * (2 * 12 * 18 * 22 * 28 * 30 * (72 - 1) * (74 - 1) * (76 - 1)) ≤
        (2 * P) * (2 * 12 * 18 * 22 * 28 * 30 * (72 - 1) * (74 - 1) * (76 - 1)) := by
      calc _ ≤ P * (3 * 13 * 19 * 23 * 29 * 31 * 72 * 74 * 76) := hle
        _ ≤ P * (2 * (2 * 12 * 18 * 22 * 28 * 30 * (72 - 1) * (74 - 1) * (76 - 1))) := Nat.mul_le_mul_left P hnum
        _ = (2 * P) * (2 * 12 * 18 * 22 * 28 * 30 * (72 - 1) * (74 - 1) * (76 - 1)) := by ring
    have := Nat.le_of_mul_le_mul_right hcontra (by decide)
    omega
  have hp8_le : p8 ≤ 112 := by
    by_contra! hgt
    have hle := hmul_gen 43 113 115 (by decide) (by omega) (by decide) (by omega) (by decide) (by omega)
    have hnum : 3 * 13 * 19 * 23 * 29 * 31 * 43 * 113 * 115 ≤
        2 * (2 * 12 * 18 * 22 * 28 * 30 * (43 - 1) * (113 - 1) * (115 - 1)) := by decide
    have hcontra : S * (2 * 12 * 18 * 22 * 28 * 30 * (43 - 1) * (113 - 1) * (115 - 1)) ≤
        (2 * P) * (2 * 12 * 18 * 22 * 28 * 30 * (43 - 1) * (113 - 1) * (115 - 1)) := by
      calc _ ≤ P * (3 * 13 * 19 * 23 * 29 * 31 * 43 * 113 * 115) := hle
        _ ≤ P * (2 * (2 * 12 * 18 * 22 * 28 * 30 * (43 - 1) * (113 - 1) * (115 - 1))) := Nat.mul_le_mul_left P hnum
        _ = (2 * P) * (2 * 12 * 18 * 22 * 28 * 30 * (43 - 1) * (113 - 1) * (115 - 1)) := by ring
    have := Nat.le_of_mul_le_mul_right hcontra (by decide)
    omega
  have h100 : 100 * S < 206 * P := by
    have hle := hmul_gen 43 45 47 (by decide) (by omega) (by decide) (by omega) (by decide) (by omega)
    have hnum : 100 * (3 * 13 * 19 * 23 * 29 * 31 * 43 * 45 * 47) <
        206 * (2 * 12 * 18 * 22 * 28 * 30 * (43 - 1) * (45 - 1) * (47 - 1)) := by decide
    have hPpos : 0 < P := by
      dsimp [P]
      have h1 : 0 < 3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 := by positivity
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h1 (pow_pos hp7.pos e7))
        (pow_pos hp8.pos e8)) (pow_pos hp9.pos e9)
    have hlt : 100 * S * (2 * 12 * 18 * 22 * 28 * 30 * (43 - 1) * (45 - 1) * (47 - 1)) <
        206 * P * (2 * 12 * 18 * 22 * 28 * 30 * (43 - 1) * (45 - 1) * (47 - 1)) := by
      calc 100 * S * (2 * 12 * 18 * 22 * 28 * 30 * (43 - 1) * (45 - 1) * (47 - 1))
          = 100 * (S * (2 * 12 * 18 * 22 * 28 * 30 * (43 - 1) * (45 - 1) * (47 - 1))) := by ring
        _ ≤ 100 * (P * (3 * 13 * 19 * 23 * 29 * 31 * 43 * 45 * 47)) := Nat.mul_le_mul_left 100 hle
        _ = P * (100 * (3 * 13 * 19 * 23 * 29 * 31 * 43 * 45 * 47)) := by ring
        _ < P * (206 * (2 * 12 * 18 * 22 * 28 * 30 * (43 - 1) * (45 - 1) * (47 - 1))) :=
            Nat.mul_lt_mul_of_pos_left hnum hPpos
        _ = 206 * P * (2 * 12 * 18 * 22 * 28 * 30 * (43 - 1) * (45 - 1) * (47 - 1)) := by ring
    exact Nat.lt_of_mul_lt_mul_right hlt
  exact ⟨hp7_le, hp8_le, h100⟩

private def primesP7 : List ℕ := [43, 47, 53, 59, 61, 67, 71]
private def primesP8 : List ℕ := [47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109]

private lemma mem_primesP7 {p : ℕ} (hp : p.Prime) (hlo : 43 ≤ p) (hhi : p ≤ 71) :
    p ∈ primesP7 := by
  have hmem : p ∈ (List.range 72).filter (fun q => decide (43 ≤ q ∧ q.minFac = q)) := by
    rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨by omega, hlo, hp.minFac_eq⟩
  have heq : (List.range 72).filter (fun q => decide (43 ≤ q ∧ q.minFac = q)) = primesP7 := by decide +kernel
  rwa [heq] at hmem

private lemma mem_primesP8 {p : ℕ} (hp : p.Prime) (hlo : 47 ≤ p) (hhi : p ≤ 112) :
    p ∈ primesP8 := by
  have hmem : p ∈ (List.range 113).filter (fun q => decide (47 ≤ q ∧ q.minFac = q)) := by
    rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨by omega, hlo, hp.minFac_eq⟩
  have heq : (List.range 113).filter (fun q => decide (47 ≤ q ∧ q.minFac = q)) = primesP8 := by decide +kernel
  rwa [heq] at hmem

private def loopE (p emin kmax v s remMin : ℕ) (cont : ℕ → ℕ → Bool) : Bool :=
  (List.range kmax).any (fun k =>
    let e := emin + k
    let vv := v * p ^ e
    if decide (BND ≤ vv * remMin) then false else
    let ss := s * powSum p e
    if decide (ss % 27 = 0 ∨ ss % 13 = 0) then false else
    cont vv ss)

private def stage9 (v8 s8 p8 : ℕ) : Bool :=
  if decide (2 * v8 ≤ s8) then false else
  let D := 2 * v8 - s8
  if decide (D ≤ 18) then true else
  let p9_1 := (s8 - 1) / D
  if decide (p8 < p9_1 ∧ s8 - D * p9_1 ≤ 18) then true else
  if decide (v8 * 185 * 185 < BND ∧ 2 * v8 * 184 < s8 * 185) then true else
  if decide (BND ≤ v8 * (p8 + 2) * (p8 + 2)) then false else
  (List.range 70).any (fun j =>
    let p9 := p8 + 2 + 2 * j
    if decide (185 ≤ p9) then false else
    if decide (BND ≤ v8 * p9 * p9) then false else
    if decide (s8 * p9 ≤ 2 * v8 * (p9 - 1)) then false else
    (List.range 5).any (fun k =>
      let e9 := 2 + k
      let v9 := v8 * p9 ^ e9
      if decide (BND ≤ v9) then false else
      let s9 := s8 * powSum p9 e9
      decide (2 * v9 < s9 ∧ s9 ≤ 2 * v9 + 18)))

private def stage8 (v7 s7 p7 : ℕ) : Bool :=
  primesP8.any (fun p8 =>
    if decide (p8 ≤ p7) then false else
    if decide (s7 * p8 * (p8 + 2) ≤ 2 * v7 * (p8 - 1) * (p8 + 1)) then false else
    loopE p8 1 6 v7 s7 (p8 + 2) (fun v8 s8 => stage9 v8 s8 p8))

private def stage7 (v6 s6 : ℕ) : Bool :=
  if decide (s6 * 43 * 47 * 49 ≤ 2 * v6 * 42 * 46 * 48) then false else
  primesP7.any (fun p7 =>
    if decide (s6 * p7 * (p7 + 2) * (p7 + 4) ≤ 2 * v6 * (p7 - 1) * (p7 + 1) * (p7 + 3)) then false else
    loopE p7 1 6 v6 s6 ((p7 + 2) * (p7 + 4)) (fun v7 s7 => stage8 v7 s7 p7))

private def scanAll : Bool :=
  loopE 3 3 18 1 1 (13 * 19 * 23 * 29 * 31 * 43 * 47 * 49) (fun v1 s1 =>
  loopE 13 1 9 v1 s1 (19 * 23 * 29 * 31 * 43 * 47 * 49) (fun v2 s2 =>
  loopE 19 1 8 v2 s2 (23 * 29 * 31 * 43 * 47 * 49) (fun v3 s3 =>
  loopE 23 1 7 v3 s3 (29 * 31 * 43 * 47 * 49) (fun v4 s4 =>
  loopE 29 1 7 v4 s4 (31 * 43 * 47 * 49) (fun v5 s5 =>
  loopE 31 1 7 v5 s5 (43 * 47 * 49) stage7)))))

private lemma scanAll_false : scanAll = false := by decide +kernel

private lemma loopE_sound {p emin kmax v s remMin : ℕ} {cont : ℕ → ℕ → Bool}
    {e : ℕ} (he_lo : emin ≤ e) (he_hi : e < emin + kmax)
    (hlt : v * p ^ e * remMin < BND)
    (h27 : ¬ 27 ∣ s * powSum p e) (h13 : ¬ 13 ∣ s * powSum p e)
    (hcont : cont (v * p ^ e) (s * powSum p e) = true) :
    loopE p emin kmax v s remMin cont = true := by
  unfold loopE
  rw [List.any_eq_true]
  refine ⟨e - emin, List.mem_range.mpr (by omega), ?_⟩
  have heq : emin + (e - emin) = e := by omega
  simp only [heq]
  have h1 : ¬ BND ≤ v * p ^ e * remMin := by omega
  have h2 : ¬ ((s * powSum p e) % 27 = 0 ∨ (s * powSum p e) % 13 = 0) := by
    rintro (h | h)
    · exact h27 (Nat.dvd_of_mod_eq_zero h)
    · exact h13 (Nat.dvd_of_mod_eq_zero h)
  simp only [decide_eq_false h1, decide_eq_false h2, Bool.false_eq_true, ↓reduceIte, hcont]

private lemma stage9_sound {v8 s8 p8 p9 e9 : ℕ}
    (hp8_ge : 47 ≤ p8) (hp8_odd : Odd p8)
    (hp9 : p9.Prime) (hp9_odd : Odd p9) (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (he9_hi : e9 < 7)
    (hdef8 : s8 < 2 * v8)
    (hlt : v8 * p9 ^ e9 < BND)
    (hab : 2 * (v8 * p9 ^ e9) < s8 * powSum p9 e9)
    (hE18 : s8 * powSum p9 e9 ≤ 2 * (v8 * p9 ^ e9) + 18) :
    stage9 v8 s8 p8 = true := by
  unfold stage9
  have hnot_ge : ¬ 2 * v8 ≤ s8 := by omega
  simp only [decide_eq_false hnot_ge, Bool.false_eq_true, ↓reduceIte]
  set D := 2 * v8 - s8
  have hD_pos : 0 < D := by dsimp [D]; omega
  by_cases hD18 : D ≤ 18
  · simp [hD18]
  · simp only [decide_eq_false hD18, Bool.false_eq_true, ↓reduceIte]
    by_cases he9_1 : e9 = 1
    · subst he9_1
      simp only [pow_one, powSum] at hab hE18
      have hsub1 : D * p9 < s8 := by
        have h1 : (2 * v8 - s8) * p9 + s8 * p9 = 2 * v8 * p9 := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        dsimp [D]; nlinarith
      have hsub2 : s8 ≤ D * p9 + 18 := by
        have h1 : (2 * v8 - s8) * p9 + s8 * p9 = 2 * v8 * p9 := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        dsimp [D]; nlinarith
      have hdiv_eq : (s8 - 1) / D = p9 := by
        have hlo : D * p9 ≤ s8 - 1 := by omega
        have hhi : s8 - 1 < D * (p9 + 1) := by
          have : D * (p9 + 1) = D * p9 + D := by ring
          omega
        exact le_antisymm
          (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hD_pos).mpr (by rw [mul_comm]; exact hhi)))
          ((Nat.le_div_iff_mul_le hD_pos).mpr (by rw [mul_comm]; exact hlo))
      have hcond : p8 < (s8 - 1) / D ∧ s8 - D * ((s8 - 1) / D) ≤ 18 := by
        rw [hdiv_eq]; omega
      simp [hcond]
    · by_cases h1 : p8 < (s8 - 1) / D ∧ s8 - D * ((s8 - 1) / D) ≤ 18
      · simp [h1]
      · simp only [decide_eq_false h1, Bool.false_eq_true, ↓reduceIte]
        have he9_ge2 : 2 ≤ e9 := by omega
        have hp9_sq_le : p9 ^ 2 ≤ p9 ^ e9 := Nat.pow_le_pow_right hp9.pos he9_ge2
        have hv9_sq : v8 * p9 * p9 < BND := by
          have : v8 * p9 * p9 = v8 * p9 ^ 2 := by ring
          have hle : v8 * p9 ^ 2 ≤ v8 * p9 ^ e9 := Nat.mul_le_mul_left v8 hp9_sq_le
          omega
        by_cases hp9_big : 185 ≤ p9
        · have hv185 : v8 * 185 * 185 < BND := by
            have hle : v8 * 185 * 185 ≤ v8 * p9 * p9 :=
              Nat.mul_le_mul (Nat.mul_le_mul_left v8 hp9_big) hp9_big
            omega
          have hr185 : 2 * v8 * 184 < s8 * 185 := by
            have r9 := powSum_ratio_le (e := e9) hp9 (by decide) hp9_big
            have h1 : 2 * v8 * 184 * p9 ^ e9 < s8 * 185 * p9 ^ e9 := by
              calc 2 * v8 * 184 * p9 ^ e9 = 2 * (v8 * p9 ^ e9) * (185 - 1) := by ring
                _ < (s8 * powSum p9 e9) * (185 - 1) := Nat.mul_lt_mul_of_pos_right hab (by decide)
                _ = s8 * (powSum p9 e9 * (185 - 1)) := by ring
                _ ≤ s8 * (p9 ^ e9 * 185) := Nat.mul_le_mul_left s8 r9
                _ = s8 * 185 * p9 ^ e9 := by ring
            exact Nat.lt_of_mul_lt_mul_right h1
          simp [hv185, hr185]
        · by_cases hbig_guard : v8 * 185 * 185 < BND ∧ 2 * v8 * 184 < s8 * 185
          · simp [hbig_guard]
          · simp only [decide_eq_false hbig_guard, Bool.false_eq_true, ↓reduceIte]
            have hnot_bnd : ¬ BND ≤ v8 * (p8 + 2) * (p8 + 2) := by
              have hle : v8 * (p8 + 2) * (p8 + 2) ≤ v8 * p9 * p9 :=
                Nat.mul_le_mul (Nat.mul_le_mul_left v8 h89) h89
              omega
            simp only [decide_eq_false hnot_bnd, Bool.false_eq_true, ↓reduceIte]
            rw [List.any_eq_true]
            rcases hp8_odd with ⟨a8, ha8⟩
            rcases hp9_odd with ⟨a9, ha9⟩
            refine ⟨(p9 - (p8 + 2)) / 2, List.mem_range.mpr (by omega), ?_⟩
            have hp9_eq : p8 + 2 + 2 * ((p9 - (p8 + 2)) / 2) = p9 := by omega
            simp only [hp9_eq]
            have hnot_185 : ¬ 185 ≤ p9 := hp9_big
            have hnot_sq : ¬ BND ≤ v8 * p9 * p9 := by omega
            have hnot_rat : ¬ s8 * p9 ≤ 2 * v8 * (p9 - 1) := by
              have r9 := powSum_ratio_le (e := e9) hp9 hp9.two_le (le_refl p9)
              have h1 : 2 * v8 * (p9 - 1) * p9 ^ e9 < s8 * p9 * p9 ^ e9 := by
                calc 2 * v8 * (p9 - 1) * p9 ^ e9 = 2 * (v8 * p9 ^ e9) * (p9 - 1) := by ring
                  _ < (s8 * powSum p9 e9) * (p9 - 1) := Nat.mul_lt_mul_of_pos_right hab (by have := hp9.two_le; omega)
                  _ = s8 * (powSum p9 e9 * (p9 - 1)) := by ring
                  _ ≤ s8 * (p9 ^ e9 * p9) := Nat.mul_le_mul_left s8 r9
                  _ = s8 * p9 * p9 ^ e9 := by ring
              have := Nat.lt_of_mul_lt_mul_right h1
              omega
            simp only [decide_eq_false hnot_185, decide_eq_false hnot_sq, decide_eq_false hnot_rat,
              Bool.false_eq_true, ↓reduceIte]
            rw [List.any_eq_true]
            refine ⟨e9 - 2, List.mem_range.mpr (by omega), ?_⟩
            have he9_eq : 2 + (e9 - 2) = e9 := by omega
            simp only [he9_eq]
            have hnot_v9 : ¬ BND ≤ v8 * p9 ^ e9 := by omega
            simp only [decide_eq_false hnot_v9, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
            exact ⟨hab, hE18⟩

private lemma no_small_E_case {e1 e2 e3 e4 e5 e6 p7 e7 p8 e8 p9 e9 : ℕ}
    (he1 : 3 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hp7 : p7.Prime) (hp7_ge : 43 ≤ p7) (hp7_le : p7 ≤ 71) (he7 : 1 ≤ e7)
    (hp8 : p8.Prime) (hp8_odd : Odd p8) (h78 : p7 + 2 ≤ p8) (hp8_ge : 47 ≤ p8) (hp8_le : p8 ≤ 112) (he8 : 1 ≤ e8)
    (hp9 : p9.Prime) (hp9_odd : Odd p9) (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hlt : 3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 *
           p7 ^ e7 * p8 ^ e8 * p9 ^ e9 < BND)
    (hab : 2 * (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 *
                p7 ^ e7 * p8 ^ e8 * p9 ^ e9) <
           powSum 3 e1 * powSum 13 e2 * powSum 19 e3 * powSum 23 e4 * powSum 29 e5 * powSum 31 e6 *
           powSum p7 e7 * powSum p8 e8 * powSum p9 e9)
    (hE18 : powSum 3 e1 * powSum 13 e2 * powSum 19 e3 * powSum 23 e4 * powSum 29 e5 * powSum 31 e6 *
            powSum p7 e7 * powSum p8 e8 * powSum p9 e9 ≤
            2 * (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 *
                 p7 ^ e7 * p8 ^ e8 * p9 ^ e9) + 18)
    (hdef8 : powSum 3 e1 * powSum 13 e2 * powSum 19 e3 * powSum 23 e4 * powSum 29 e5 * powSum 31 e6 *
             powSum p7 e7 * powSum p8 e8 <
             2 * (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 * p7 ^ e7 * p8 ^ e8))
    (h27 : ¬ 27 ∣ powSum 3 e1 * powSum 13 e2 * powSum 19 e3 * powSum 23 e4 * powSum 29 e5 * powSum 31 e6 *
                  powSum p7 e7 * powSum p8 e8 * powSum p9 e9)
    (h13 : ¬ 13 ∣ powSum 3 e1 * powSum 13 e2 * powSum 19 e3 * powSum 23 e4 * powSum 29 e5 * powSum 31 e6 *
                  powSum p7 e7 * powSum p8 e8 * powSum p9 e9) : False := by
  have hp9_ge : 49 ≤ p9 := by omega
  have h1 : 27 ≤ 3 ^ e1 := Nat.pow_le_pow_right (by decide : 0 < 3) he1
  have h2 : 13 ≤ 13 ^ e2 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 13) he2
  have h3 : 19 ≤ 19 ^ e3 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 19) he3
  have h4 : 23 ≤ 23 ^ e4 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 23) he4
  have h5 : 29 ≤ 29 ^ e5 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 29) he5
  have h6 : 31 ≤ 31 ^ e6 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 31) he6
  have h7 : 43 ≤ p7 ^ e7 := le_trans hp7_ge (by simpa using Nat.pow_le_pow_right hp7.pos he7)
  have h8 : 47 ≤ p8 ^ e8 := le_trans hp8_ge (by simpa using Nat.pow_le_pow_right hp8.pos he8)
  have h9 : 49 ≤ p9 ^ e9 := le_trans hp9_ge (by simpa using Nat.pow_le_pow_right hp9.pos he9)
  have h8_p7 : p7 + 2 ≤ p8 ^ e8 := le_trans h78 (by simpa using Nat.pow_le_pow_right hp8.pos he8)
  have h9_p8 : p8 + 2 ≤ p9 ^ e9 := le_trans h89 (by simpa using Nat.pow_le_pow_right hp9.pos he9)
  have h9_p7 : p7 + 4 ≤ p9 ^ e9 := le_trans (by omega : p7 + 4 ≤ p9) (by simpa using Nat.pow_le_pow_right hp9.pos he9)
  set v1 := 1 * 3 ^ e1
  set s1 := 1 * powSum 3 e1
  set v2 := v1 * 13 ^ e2
  set s2 := s1 * powSum 13 e2
  set v3 := v2 * 19 ^ e3
  set s3 := s2 * powSum 19 e3
  set v4 := v3 * 23 ^ e4
  set s4 := s3 * powSum 23 e4
  set v5 := v4 * 29 ^ e5
  set s5 := s4 * powSum 29 e5
  set v6 := v5 * 31 ^ e6
  set s6 := s5 * powSum 31 e6
  set v7 := v6 * p7 ^ e7
  set s7 := s6 * powSum p7 e7
  set v8 := v7 * p8 ^ e8
  set s8 := s7 * powSum p8 e8
  have hv8_eq : v8 = 3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 * p7 ^ e7 * p8 ^ e8 := by
    dsimp [v8, v7, v6, v5, v4, v3, v2, v1]; ring
  have hs8_eq : s8 = powSum 3 e1 * powSum 13 e2 * powSum 19 e3 * powSum 23 e4 * powSum 29 e5 * powSum 31 e6 *
      powSum p7 e7 * powSum p8 e8 := by
    dsimp [s8, s7, s6, s5, s4, s3, s2, s1]; ring
  have hv9_lt : v8 * p9 ^ e9 < BND := by rwa [hv8_eq]
  have hab9 : 2 * (v8 * p9 ^ e9) < s8 * powSum p9 e9 := by rwa [hv8_eq, hs8_eq]
  have hE18_9 : s8 * powSum p9 e9 ≤ 2 * (v8 * p9 ^ e9) + 18 := by rwa [hv8_eq, hs8_eq]
  have hdef8' : s8 < 2 * v8 := by rwa [hv8_eq, hs8_eq]
  -- Non-divisibility of every prefix s1..s8 by 27 and 13
  have hdvd_s8 : s8 ∣ s8 * powSum p9 e9 := dvd_mul_right _ _
  have h27_9 : ¬ 27 ∣ s8 * powSum p9 e9 := by rwa [hs8_eq]
  have h13_9 : ¬ 13 ∣ s8 * powSum p9 e9 := by rwa [hs8_eq]
  have h27_8 : ¬ 27 ∣ s8 := fun h => h27_9 (dvd_trans h hdvd_s8)
  have h13_8 : ¬ 13 ∣ s8 := fun h => h13_9 (dvd_trans h hdvd_s8)
  have h27_7 : ¬ 27 ∣ s7 := fun h => h27_8 (dvd_trans h (dvd_mul_right _ _))
  have h13_7 : ¬ 13 ∣ s7 := fun h => h13_8 (dvd_trans h (dvd_mul_right _ _))
  have h27_6 : ¬ 27 ∣ s6 := fun h => h27_7 (dvd_trans h (dvd_mul_right _ _))
  have h13_6 : ¬ 13 ∣ s6 := fun h => h13_7 (dvd_trans h (dvd_mul_right _ _))
  have h27_5 : ¬ 27 ∣ s5 := fun h => h27_6 (dvd_trans h (dvd_mul_right _ _))
  have h13_5 : ¬ 13 ∣ s5 := fun h => h13_6 (dvd_trans h (dvd_mul_right _ _))
  have h27_4 : ¬ 27 ∣ s4 := fun h => h27_5 (dvd_trans h (dvd_mul_right _ _))
  have h13_4 : ¬ 13 ∣ s4 := fun h => h13_5 (dvd_trans h (dvd_mul_right _ _))
  have h27_3 : ¬ 27 ∣ s3 := fun h => h27_4 (dvd_trans h (dvd_mul_right _ _))
  have h13_3 : ¬ 13 ∣ s3 := fun h => h13_4 (dvd_trans h (dvd_mul_right _ _))
  have h27_2 : ¬ 27 ∣ s2 := fun h => h27_3 (dvd_trans h (dvd_mul_right _ _))
  have h13_2 : ¬ 13 ∣ s2 := fun h => h13_3 (dvd_trans h (dvd_mul_right _ _))
  have h27_1 : ¬ 27 ∣ s1 := fun h => h27_2 (dvd_trans h (dvd_mul_right _ _))
  have h13_1 : ¬ 13 ∣ s1 := fun h => h13_2 (dvd_trans h (dvd_mul_right _ _))
  -- Prefix product bounds < BND
  have hb8 : v8 * (p8 + 2) < BND := lt_of_le_of_lt (Nat.mul_le_mul_left v8 h9_p8) hv9_lt
  have hb7 : v7 * ((p7 + 2) * (p7 + 4)) < BND := by
    have : v7 * ((p7 + 2) * (p7 + 4)) ≤ v8 * p9 ^ e9 := by
      calc v7 * ((p7 + 2) * (p7 + 4)) = (v7 * (p7 + 2)) * (p7 + 4) := by ring
        _ ≤ (v7 * p8 ^ e8) * p9 ^ e9 := Nat.mul_le_mul (Nat.mul_le_mul_left v7 h8_p7) h9_p7
    exact lt_of_le_of_lt this hv9_lt
  have h789_le : 43 * 47 * 49 ≤ p7 ^ e7 * p8 ^ e8 * p9 ^ e9 :=
    Nat.mul_le_mul (Nat.mul_le_mul h7 h8) h9
  have hb6 : v6 * (43 * 47 * 49) < BND := by
    have : v6 * (43 * 47 * 49) ≤ v8 * p9 ^ e9 := by
      calc v6 * (43 * 47 * 49) ≤ v6 * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9) := Nat.mul_le_mul_left v6 h789_le
        _ = v8 * p9 ^ e9 := by dsimp [v8, v7]; ring
    exact lt_of_le_of_lt this hv9_lt
  have hb5 : v5 * (31 * 43 * 47 * 49) < BND := by
    have : v5 * (31 * 43 * 47 * 49) ≤ v6 * (43 * 47 * 49) := by
      calc v5 * (31 * 43 * 47 * 49) = (v5 * 31) * (43 * 47 * 49) := by ring
        _ ≤ (v5 * 31 ^ e6) * (43 * 47 * 49) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left v5 h6)
    exact lt_of_le_of_lt this hb6
  have hb4 : v4 * (29 * 31 * 43 * 47 * 49) < BND := by
    have : v4 * (29 * 31 * 43 * 47 * 49) ≤ v5 * (31 * 43 * 47 * 49) := by
      calc v4 * (29 * 31 * 43 * 47 * 49) = (v4 * 29) * (31 * 43 * 47 * 49) := by ring
        _ ≤ (v4 * 29 ^ e5) * (31 * 43 * 47 * 49) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left v4 h5)
    exact lt_of_le_of_lt this hb5
  have hb3 : v3 * (23 * 29 * 31 * 43 * 47 * 49) < BND := by
    have : v3 * (23 * 29 * 31 * 43 * 47 * 49) ≤ v4 * (29 * 31 * 43 * 47 * 49) := by
      calc v3 * (23 * 29 * 31 * 43 * 47 * 49) = (v3 * 23) * (29 * 31 * 43 * 47 * 49) := by ring
        _ ≤ (v3 * 23 ^ e4) * (29 * 31 * 43 * 47 * 49) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left v3 h4)
    exact lt_of_le_of_lt this hb4
  have hb2 : v2 * (19 * 23 * 29 * 31 * 43 * 47 * 49) < BND := by
    have : v2 * (19 * 23 * 29 * 31 * 43 * 47 * 49) ≤ v3 * (23 * 29 * 31 * 43 * 47 * 49) := by
      calc v2 * (19 * 23 * 29 * 31 * 43 * 47 * 49) = (v2 * 19) * (23 * 29 * 31 * 43 * 47 * 49) := by ring
        _ ≤ (v2 * 19 ^ e3) * (23 * 29 * 31 * 43 * 47 * 49) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left v2 h3)
    exact lt_of_le_of_lt this hb3
  have hb1 : v1 * (13 * 19 * 23 * 29 * 31 * 43 * 47 * 49) < BND := by
    have : v1 * (13 * 19 * 23 * 29 * 31 * 43 * 47 * 49) ≤ v2 * (19 * 23 * 29 * 31 * 43 * 47 * 49) := by
      calc v1 * (13 * 19 * 23 * 29 * 31 * 43 * 47 * 49) = (v1 * 13) * (19 * 23 * 29 * 31 * 43 * 47 * 49) := by ring
        _ ≤ (v1 * 13 ^ e2) * (19 * 23 * 29 * 31 * 43 * 47 * 49) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left v1 h2)
    exact lt_of_le_of_lt this hb2
  -- Exponent upper bounds from BND
  have he1_hi : e1 < 21 := by
    by_contra! hge
    have hp : 3 ^ 21 ≤ 3 ^ e1 := Nat.pow_le_pow_right (by decide) hge
    have hmul : 3 ^ 21 * (13 * 19 * 23 * 29 * 31 * 43 * 47 * 49) ≤
        v1 * (13 * 19 * 23 * 29 * 31 * 43 * 47 * 49) := by
      dsimp [v1]; rw [one_mul]
      exact Nat.mul_le_mul_right (13 * 19 * 23 * 29 * 31 * 43 * 47 * 49) hp
    have hbig : BND ≤ 3 ^ 21 * (13 * 19 * 23 * 29 * 31 * 43 * 47 * 49) := by decide
    omega
  have he2_hi : e2 < 10 := by
    by_contra! hge
    have hp : 13 ^ 10 ≤ 13 ^ e2 := Nat.pow_le_pow_right (by decide) hge
    have hmul : 27 * 13 ^ 10 * (19 * 23 * 29 * 31 * 43 * 47 * 49) ≤
        v2 * (19 * 23 * 29 * 31 * 43 * 47 * 49) := by
      dsimp [v2, v1]; rw [one_mul]
      exact Nat.mul_le_mul_right (19 * 23 * 29 * 31 * 43 * 47 * 49) (Nat.mul_le_mul h1 hp)
    have hbig : BND ≤ 27 * 13 ^ 10 * (19 * 23 * 29 * 31 * 43 * 47 * 49) := by decide
    omega
  have he3_hi : e3 < 9 := by
    by_contra! hge
    have hp : 19 ^ 9 ≤ 19 ^ e3 := Nat.pow_le_pow_right (by decide) hge
    have hmul : 27 * 13 * 19 ^ 9 * (23 * 29 * 31 * 43 * 47 * 49) ≤
        v3 * (23 * 29 * 31 * 43 * 47 * 49) := by
      dsimp [v3, v2, v1]; rw [one_mul]
      exact Nat.mul_le_mul_right (23 * 29 * 31 * 43 * 47 * 49) (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) hp)
    have hbig : BND ≤ 27 * 13 * 19 ^ 9 * (23 * 29 * 31 * 43 * 47 * 49) := by decide
    omega
  have he4_hi : e4 < 8 := by
    by_contra! hge
    have hp : 23 ^ 8 ≤ 23 ^ e4 := Nat.pow_le_pow_right (by decide) hge
    have hmul : 27 * 13 * 19 * 23 ^ 8 * (29 * 31 * 43 * 47 * 49) ≤
        v4 * (29 * 31 * 43 * 47 * 49) := by
      dsimp [v4, v3, v2, v1]; rw [one_mul]
      exact Nat.mul_le_mul_right (29 * 31 * 43 * 47 * 49) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) hp)
    have hbig : BND ≤ 27 * 13 * 19 * 23 ^ 8 * (29 * 31 * 43 * 47 * 49) := by decide
    omega
  have he5_hi : e5 < 8 := by
    by_contra! hge
    have hp : 29 ^ 8 ≤ 29 ^ e5 := Nat.pow_le_pow_right (by decide) hge
    have hmul : 27 * 13 * 19 * 23 * 29 ^ 8 * (31 * 43 * 47 * 49) ≤
        v5 * (31 * 43 * 47 * 49) := by
      dsimp [v5, v4, v3, v2, v1]; rw [one_mul]
      exact Nat.mul_le_mul_right (31 * 43 * 47 * 49) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) hp)
    have hbig : BND ≤ 27 * 13 * 19 * 23 * 29 ^ 8 * (31 * 43 * 47 * 49) := by decide
    omega
  have he6_hi : e6 < 8 := by
    by_contra! hge
    have hp : 31 ^ 8 ≤ 31 ^ e6 := Nat.pow_le_pow_right (by decide) hge
    have hmul : 27 * 13 * 19 * 23 * 29 * 31 ^ 8 * (43 * 47 * 49) ≤
        v6 * (43 * 47 * 49) := by
      dsimp [v6, v5, v4, v3, v2, v1]; rw [one_mul]
      exact Nat.mul_le_mul_right (43 * 47 * 49) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5) hp)
    have hbig : BND ≤ 27 * 13 * 19 * 23 * 29 * 31 ^ 8 * (43 * 47 * 49) := by decide
    omega
  have hv6_ge : 27 * 13 * 19 * 23 * 29 * 31 ≤ v6 := by
    dsimp [v6, v5, v4, v3, v2, v1]; rw [one_mul]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5) h6
  have he7_hi : e7 < 7 := by
    by_contra! hge
    have hp : 43 ^ 7 ≤ p7 ^ e7 := le_trans (Nat.pow_le_pow_left hp7_ge 7) (Nat.pow_le_pow_right hp7.pos hge)
    have hmul : 27 * 13 * 19 * 23 * 29 * 31 * 43 ^ 7 * 47 * 49 ≤ v8 * p9 ^ e9 := by
      dsimp [v8, v7]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hv6_ge hp) h8) h9
    have hbig : BND ≤ 27 * 13 * 19 * 23 * 29 * 31 * 43 ^ 7 * 47 * 49 := by decide
    omega
  have he8_hi : e8 < 7 := by
    by_contra! hge
    have hp : 47 ^ 7 ≤ p8 ^ e8 := le_trans (Nat.pow_le_pow_left hp8_ge 7) (Nat.pow_le_pow_right hp8.pos hge)
    have hmul : 27 * 13 * 19 * 23 * 29 * 31 * 43 * 47 ^ 7 * 49 ≤ v8 * p9 ^ e9 := by
      dsimp [v8, v7]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hv6_ge h7) hp) h9
    have hbig : BND ≤ 27 * 13 * 19 * 23 * 29 * 31 * 43 * 47 ^ 7 * 49 := by decide
    omega
  have he9_hi : e9 < 7 := by
    by_contra! hge
    have hp : 49 ^ 7 ≤ p9 ^ e9 := le_trans (Nat.pow_le_pow_left hp9_ge 7) (Nat.pow_le_pow_right hp9.pos hge)
    have hmul : 27 * 13 * 19 * 23 * 29 * 31 * 43 * 47 * 49 ^ 7 ≤ v8 * p9 ^ e9 := by
      dsimp [v8, v7]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hv6_ge h7) h8) hp
    have hbig : BND ≤ 27 * 13 * 19 * 23 * 29 * 31 * 43 * 47 * 49 ^ 7 := by decide
    omega
  -- Stage 9 -> 8 -> 7 -> scanAll = true, contradicting scanAll_false!
  have hs9_ok : stage9 v8 s8 p8 = true :=
    stage9_sound hp8_ge hp8_odd hp9 hp9_odd h89 he9 he9_hi hdef8' hv9_lt hab9 hE18_9
  have hs8_ok : stage8 v7 s7 p7 = true := by
    unfold stage8
    rw [List.any_eq_true]
    refine ⟨p8, mem_primesP8 hp8 hp8_ge hp8_le, ?_⟩
    have hnot_le : ¬ p8 ≤ p7 := by omega
    have hnot_rat : ¬ s7 * p8 * (p8 + 2) ≤ 2 * v7 * (p8 - 1) * (p8 + 1) := by
      have r8 := powSum_ratio_le (e := e8) hp8 hp8.two_le (le_refl p8)
      have r9 := powSum_ratio_le (e := e9) hp9 (by omega) h89
      have hpos : 0 < (p8 - 1) * (p8 + 1) := Nat.mul_pos (by omega) (by omega)
      have hlt_m : 2 * v7 * (p8 - 1) * (p8 + 1) * (p8 ^ e8 * p9 ^ e9) <
          s7 * p8 * (p8 + 2) * (p8 ^ e8 * p9 ^ e9) := by
        calc 2 * v7 * (p8 - 1) * (p8 + 1) * (p8 ^ e8 * p9 ^ e9)
            = 2 * (v8 * p9 ^ e9) * ((p8 - 1) * (p8 + 1)) := by dsimp [v8]; ring
          _ < (s8 * powSum p9 e9) * ((p8 - 1) * (p8 + 1)) := Nat.mul_lt_mul_of_pos_right hab9 hpos
          _ = s7 * ((powSum p8 e8 * (p8 - 1)) * (powSum p9 e9 * (p8 + 2 - 1))) := by dsimp [s8]; ring
          _ ≤ s7 * ((p8 ^ e8 * p8) * (p9 ^ e9 * (p8 + 2))) := Nat.mul_le_mul_left s7 (Nat.mul_le_mul r8 r9)
          _ = s7 * p8 * (p8 + 2) * (p8 ^ e8 * p9 ^ e9) := by ring
      have := Nat.lt_of_mul_lt_mul_right hlt_m
      omega
    simp only [decide_eq_false hnot_le, decide_eq_false hnot_rat, Bool.false_eq_true, ↓reduceIte]
    exact loopE_sound he8 (by omega) hb8 h27_8 h13_8 hs9_ok
  have hs7_ok : stage7 v6 s6 = true := by
    unfold stage7
    have hnot_rat6 : ¬ s6 * 43 * 47 * 49 ≤ 2 * v6 * 42 * 46 * 48 := by
      have r7 := powSum_ratio_le (e := e7) hp7 (by decide) hp7_ge
      have r8 := powSum_ratio_le (e := e8) hp8 (by decide) hp8_ge
      have r9 := powSum_ratio_le (e := e9) hp9 (by decide) hp9_ge
      have hlt_m : 2 * v6 * 42 * 46 * 48 * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9) <
          s6 * 43 * 47 * 49 * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9) := by
        calc 2 * v6 * 42 * 46 * 48 * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9)
            = 2 * (v8 * p9 ^ e9) * (42 * 46 * 48) := by dsimp [v8, v7]; ring
          _ < (s8 * powSum p9 e9) * (42 * 46 * 48) := Nat.mul_lt_mul_of_pos_right hab9 (by decide)
          _ = s6 * ((powSum p7 e7 * (43 - 1)) * (powSum p8 e8 * (47 - 1)) * (powSum p9 e9 * (49 - 1))) := by
              dsimp [s8, s7]; ring
          _ ≤ s6 * ((p7 ^ e7 * 43) * (p8 ^ e8 * 47) * (p9 ^ e9 * 49)) :=
              Nat.mul_le_mul_left s6 (Nat.mul_le_mul (Nat.mul_le_mul r7 r8) r9)
          _ = s6 * 43 * 47 * 49 * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9) := by ring
      have := Nat.lt_of_mul_lt_mul_right hlt_m
      omega
    simp only [decide_eq_false hnot_rat6, Bool.false_eq_true, ↓reduceIte]
    rw [List.any_eq_true]
    refine ⟨p7, mem_primesP7 hp7 hp7_ge hp7_le, ?_⟩
    have hnot_rat7 : ¬ s6 * p7 * (p7 + 2) * (p7 + 4) ≤ 2 * v6 * (p7 - 1) * (p7 + 1) * (p7 + 3) := by
      have r7 := powSum_ratio_le (e := e7) hp7 hp7.two_le (le_refl p7)
      have r8 := powSum_ratio_le (e := e8) hp8 (by omega) h78
      have r9 := powSum_ratio_le (e := e9) hp9 (by omega) (by omega : p7 + 4 ≤ p9)
      have hpos : 0 < (p7 - 1) * (p7 + 1) * (p7 + 3) := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
      have hlt_m : 2 * v6 * (p7 - 1) * (p7 + 1) * (p7 + 3) * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9) <
          s6 * p7 * (p7 + 2) * (p7 + 4) * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9) := by
        calc 2 * v6 * (p7 - 1) * (p7 + 1) * (p7 + 3) * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9)
            = 2 * (v8 * p9 ^ e9) * ((p7 - 1) * (p7 + 1) * (p7 + 3)) := by dsimp [v8, v7]; ring
          _ < (s8 * powSum p9 e9) * ((p7 - 1) * (p7 + 1) * (p7 + 3)) := Nat.mul_lt_mul_of_pos_right hab9 hpos
          _ = s6 * ((powSum p7 e7 * (p7 - 1)) * (powSum p8 e8 * (p7 + 2 - 1)) * (powSum p9 e9 * (p7 + 4 - 1))) := by
              dsimp [s8, s7]; ring
          _ ≤ s6 * ((p7 ^ e7 * p7) * (p8 ^ e8 * (p7 + 2)) * (p9 ^ e9 * (p7 + 4))) :=
              Nat.mul_le_mul_left s6 (Nat.mul_le_mul (Nat.mul_le_mul r7 r8) r9)
          _ = s6 * p7 * (p7 + 2) * (p7 + 4) * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9) := by ring
      have := Nat.lt_of_mul_lt_mul_right hlt_m
      omega
    simp only [decide_eq_false hnot_rat7, Bool.false_eq_true, ↓reduceIte]
    exact loopE_sound he7 (by omega) hb7 h27_7 h13_7 hs8_ok
  have hscan_true : scanAll = true :=
    loopE_sound he1 he1_hi hb1 h27_1 h13_1
      (loopE_sound he2 he2_hi hb2 h27_2 h13_2
        (loopE_sound he3 he3_hi hb3 h27_3 h13_3
          (loopE_sound he4 he4_hi hb4 h27_4 h13_4
            (loopE_sound he5 he5_hi hb5 h27_5 h13_5
              (loopE_sound he6 he6_hi hb6 h27_6 h13_6 hs7_ok)))))
  rw [scanAll_false] at hscan_true
  cases hscan_true

/- ### Part 5: Main case solver and theorem -/

private lemma two_dvd_sum_pair {n a b : ℕ} (hn0 : n ≠ 0) (hab : a ≠ b) (ha : a ∣ n) (hb : b ∣ n) :
    ∃ T ⊆ n.divisors, T.sum id = a + b := by
  refine ⟨{a, b}, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨ha, hn0⟩
    · exact Nat.mem_divisors.mpr ⟨hb, hn0⟩
  · rw [Finset.sum_pair hab, id_eq, id_eq]

private lemma e_small_cases {E : ℕ} (hlt : E < 39) (hm : E % 4 = 2)
    (h2 : E ≠ 2) (h6 : E ≠ 6) (h18 : E ≠ 18) :
    E = 10 ∨ E = 14 ∨ E = 22 ∨ E = 26 ∨ E = 30 ∨ E = 34 ∨ E = 38 := by omega

private lemma not_dvd_of_e_2_6_18 {n s p : ℕ} (hp : p = 27 ∨ p = 13)
    (hd : p ∣ n) (h2n : 2 * n < s) (hE : s - 2 * n = 2 ∨ s - 2 * n = 6 ∨ s - 2 * n = 18) :
    ¬ p ∣ s := by
  rintro ⟨b, hb⟩
  rcases hd with ⟨a, ha⟩
  rcases hp with rfl | rfl <;> rcases hE with h | h | h <;> omega

private theorem solve_case {e1 e2 e3 e4 e5 e6 p7 e7 p8 e8 p9 e9 : ℕ}
    (he1 : 3 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hp7 : p7.Prime) (hp7_odd : Odd p7) (he7 : 1 ≤ e7) (hp7_ge : 43 ≤ p7)
    (hp8 : p8.Prime) (hp8_odd : Odd p8) (he8 : 1 ≤ e8) (h78 : p7 + 2 ≤ p8)
    (hp9 : p9.Prime) (hp9_odd : Odd p9) (he9 : 1 ≤ e9) (h89 : p8 + 2 ≤ p9)
    (hlt : 3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 *
           p7 ^ e7 * p8 ^ e8 * p9 ^ e9 < BND)
    (hweird : (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 *
               p7 ^ e7 * p8 ^ e8 * p9 ^ e9).Weird)
    (hdef : ∀ d ∈ (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 *
                   p7 ^ e7 * p8 ^ e8 * p9 ^ e9).properDivisors, d.Deficient) : False := by
  have hp8_ge : 47 ≤ p8 := by
    by_contra! hlt8
    rcases hp8_odd with ⟨k, hk⟩
    have h45 : p8 = 45 := by omega
    rw [h45] at hp8
    rcases hp8.eq_one_or_self_of_dvd 3 ⟨15, rfl⟩ with h | h <;> omega
  set n := 3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9
  rcases hweird with ⟨hab_n, hnot_pp⟩
  have hp3 : Nat.Prime 3 := by decide
  have hp13 : Nat.Prime 13 := by decide
  have hp19 : Nat.Prime 19 := by decide
  have hp23 : Nat.Prime 23 := by decide
  have hp29 : Nat.Prime 29 := by decide
  have hp31 : Nat.Prime 31 := by decide
  have cop_p : ∀ q r : ℕ, q.Prime → r.Prime → q ≠ r → q.Coprime r :=
    fun q r hq hr hne => hq.coprime_iff_not_dvd.mpr fun hd => hne ((Nat.prime_dvd_prime_iff_eq hq hr).mp hd)
  have hcop2 : (3 ^ e1).Coprime (13 ^ e2) := ((by decide : Nat.Coprime 3 13).pow_left e1).pow_right e2
  have hcop3 : (3 ^ e1 * 13 ^ e2).Coprime (19 ^ e3) :=
    (((by decide : Nat.Coprime 3 19).pow_left e1).mul_left ((by decide : Nat.Coprime 13 19).pow_left e2)).pow_right e3
  have hcop4 : (3 ^ e1 * 13 ^ e2 * 19 ^ e3).Coprime (23 ^ e4) :=
    ((((by decide : Nat.Coprime 3 23).pow_left e1).mul_left ((by decide : Nat.Coprime 13 23).pow_left e2)).mul_left
      ((by decide : Nat.Coprime 19 23).pow_left e3)).pow_right e4
  have hcop5 : (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4).Coprime (29 ^ e5) :=
    (((((by decide : Nat.Coprime 3 29).pow_left e1).mul_left ((by decide : Nat.Coprime 13 29).pow_left e2)).mul_left
      ((by decide : Nat.Coprime 19 29).pow_left e3)).mul_left ((by decide : Nat.Coprime 23 29).pow_left e4)).pow_right e5
  have hcop6 : (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5).Coprime (31 ^ e6) :=
    ((((((by decide : Nat.Coprime 3 31).pow_left e1).mul_left ((by decide : Nat.Coprime 13 31).pow_left e2)).mul_left
      ((by decide : Nat.Coprime 19 31).pow_left e3)).mul_left ((by decide : Nat.Coprime 23 31).pow_left e4)).mul_left
      ((by decide : Nat.Coprime 29 31).pow_left e5)).pow_right e6
  have hcop_fixed : ∀ q, q.Prime → 32 ≤ q →
      (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6).Coprime q := fun q hq hq32 =>
    (((((cop_p 3 q hp3 hq (by omega)).pow_left e1).mul_left ((cop_p 13 q hp13 hq (by omega)).pow_left e2)).mul_left
      ((cop_p 19 q hp19 hq (by omega)).pow_left e3)).mul_left ((cop_p 23 q hp23 hq (by omega)).pow_left e4)).mul_left
      ((cop_p 29 q hp29 hq (by omega)).pow_left e5) |>.mul_left ((cop_p 31 q hp31 hq (by omega)).pow_left e6)
  have hcop7_1 := hcop_fixed p7 hp7 (by omega)
  have hcop7 : (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6).Coprime (p7 ^ e7) := hcop7_1.pow_right e7
  have hcop8_1 : (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 * p7 ^ e7).Coprime p8 :=
    (hcop_fixed p8 hp8 (by omega)).mul_left ((cop_p p7 p8 hp7 hp8 (by omega)).pow_left e7)
  have hcop8 := hcop8_1.pow_right e8
  have hcop9_1 : (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 * p7 ^ e7 * p8 ^ e8).Coprime p9 :=
    ((hcop_fixed p9 hp9 (by omega)).mul_left ((cop_p p7 p9 hp7 hp9 (by omega)).pow_left e7)).mul_left
      ((cop_p p8 p9 hp8 hp9 (by omega)).pow_left e8)
  have hcop9 := hcop9_1.pow_right e9
  have hsig_n : sigma 1 n =
      powSum 3 e1 * powSum 13 e2 * powSum 19 e3 * powSum 23 e4 * powSum 29 e5 * powSum 31 e6 *
      powSum p7 e7 * powSum p8 e8 * powSum p9 e9 := by
    dsimp [n]
    rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop9,
      (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop8,
      (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop7,
      (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop6,
      (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop5,
      (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop4,
      (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop3,
      (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop2,
      sigma_one_apply_prime_pow hp3, sigma_one_apply_prime_pow hp13,
      sigma_one_apply_prime_pow hp19, sigma_one_apply_prime_pow hp23,
      sigma_one_apply_prime_pow hp29, sigma_one_apply_prime_pow hp31,
      sigma_one_apply_prime_pow hp7, sigma_one_apply_prime_pow hp8,
      sigma_one_apply_prime_pow hp9]
  have hab_s : 2 * n < sigma 1 n := abundant_sigma hab_n
  have hab_exp : 2 * (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 *
                      p7 ^ e7 * p8 ^ e8 * p9 ^ e9) <
      powSum 3 e1 * powSum 13 e2 * powSum 19 e3 * powSum 23 e4 * powSum 29 e5 * powSum 31 e6 *
      powSum p7 e7 * powSum p8 e8 * powSum p9 e9 := by rwa [hsig_n] at hab_s
  have ⟨hp7_le, hp8_le, h100⟩ := aux_bounds hp7 hp8 hp9 hp7_ge h78 h89 hab_exp
  set E := sigma 1 n - 2 * n
  have hE_lt_n : E < n := by
    have : 100 * sigma 1 n < 206 * n := by rw [hsig_n]; exact h100
    dsimp [E]; omega
  have hE_half : 2 * E < n := by
    have : 100 * sigma 1 n < 206 * n := by rw [hsig_n]; exact h100
    dsimp [E]; omega
  by_cases hE_big : 39 ≤ E
  · -- E >= 39: cover [39, SA9] with n <= 2 * SA9, hence pseudoperfect!
    have hcov0 : Covers ((13 * 19 * 23) * 3 ^ 3) 39 103761 := by
      have heq : (13 * 19 * 23) * 3 ^ 3 = 27 * 13 * 19 * 23 := by decide
      rw [heq]; exact base_covers_27_13_19_23
    have hcov1 : Covers ((3 ^ e1 * 19 * 23) * 13 ^ 1) 39 (3 ^ (e1 - 3) * 103761) := by
      have h := mul_lift_iter (by decide : 13 * 19 * 23 ≠ 0) hp3 (by decide)
        resCovers_3 (by decide) hcov0 (e1 - 3)
      have h1e : 3 + (e1 - 3) = e1 := by omega
      rw [h1e] at h
      have heq : (13 * 19 * 23) * 3 ^ e1 = (3 ^ e1 * 19 * 23) * 13 ^ 1 := by ring
      rwa [heq] at h
    set SA1 := 3 ^ (e1 - 3) * 103761
    have hSA1_ge : 103761 ≤ SA1 := Nat.le_mul_of_pos_left 103761 (pow_pos (by decide) _)
    have hne1 : 3 ^ e1 * 19 * 23 ≠ 0 := by positivity
    have hrc13 : ResCovers (3 ^ e1 * 19 * 23) 13 100 := by
      have hdvd : 27 * 19 * 23 ∣ 3 ^ e1 * 19 * 23 := by
        refine ⟨3 ^ (e1 - 3), ?_⟩
        have h3p : 3 ^ e1 = 27 * 3 ^ (e1 - 3) := by
          calc 3 ^ e1 = 3 ^ (3 + (e1 - 3)) := by congr 1; omega
            _ = 27 * 3 ^ (e1 - 3) := by ring
        rw [h3p]; ring
      exact resCovers_mono_dvd hne1 hdvd resCovers_13
    have hcop_u1_13 : (3 ^ e1 * 19 * 23).Coprime 13 :=
      (((by decide : Nat.Coprime 3 13).pow_left e1).mul_left (by decide)).mul_left (by decide)
    have hcov2 : Covers ((3 ^ e1 * 13 ^ e2 * 23) * 19 ^ 1) 39 (13 ^ (e2 - 1) * SA1) := by
      have h := mul_lift_iter hne1 hp13 hcop_u1_13 hrc13 (by omega) hcov1 (e2 - 1)
      have h1e : 1 + (e2 - 1) = e2 := by omega
      rw [h1e] at h
      have heq : (3 ^ e1 * 19 * 23) * 13 ^ e2 = (3 ^ e1 * 13 ^ e2 * 23) * 19 ^ 1 := by ring
      rwa [heq] at h
    set SA2 := 13 ^ (e2 - 1) * SA1
    have hSA2_ge : 103761 ≤ SA2 := le_trans hSA1_ge (Nat.le_mul_of_pos_left SA1 (pow_pos (by decide) _))
    have hne2 : 3 ^ e1 * 13 ^ e2 * 23 ≠ 0 := by positivity
    have hrc19 : ResCovers (3 ^ e1 * 13 ^ e2 * 23) 19 100 := by
      have hdvd : 27 * 13 * 23 ∣ 3 ^ e1 * 13 ^ e2 * 23 := by
        refine ⟨3 ^ (e1 - 3) * 13 ^ (e2 - 1), ?_⟩
        have h3p : 3 ^ e1 = 27 * 3 ^ (e1 - 3) := by
          calc 3 ^ e1 = 3 ^ (3 + (e1 - 3)) := by congr 1; omega
            _ = 27 * 3 ^ (e1 - 3) := by ring
        have h13p : 13 ^ e2 = 13 * 13 ^ (e2 - 1) := by
          calc 13 ^ e2 = 13 ^ (1 + (e2 - 1)) := by congr 1; omega
            _ = 13 * 13 ^ (e2 - 1) := by ring
        rw [h3p, h13p]; ring
      exact resCovers_mono_dvd hne2 hdvd resCovers_19
    have hcop_u2_19 : (3 ^ e1 * 13 ^ e2 * 23).Coprime 19 :=
      (((by decide : Nat.Coprime 3 19).pow_left e1).mul_left ((by decide : Nat.Coprime 13 19).pow_left e2)).mul_left (by decide)
    have hcov3 : Covers ((3 ^ e1 * 13 ^ e2 * 19 ^ e3) * 23 ^ 1) 39 (19 ^ (e3 - 1) * SA2) := by
      have h := mul_lift_iter hne2 hp19 hcop_u2_19 hrc19 (by omega) hcov2 (e3 - 1)
      have h1e : 1 + (e3 - 1) = e3 := by omega
      rw [h1e] at h
      have heq : (3 ^ e1 * 13 ^ e2 * 23) * 19 ^ e3 = (3 ^ e1 * 13 ^ e2 * 19 ^ e3) * 23 ^ 1 := by ring
      rwa [heq] at h
    set SA3 := 19 ^ (e3 - 1) * SA2
    have hSA3_ge : 103761 ≤ SA3 := le_trans hSA2_ge (Nat.le_mul_of_pos_left SA2 (pow_pos (by decide) _))
    have hne3 : 3 ^ e1 * 13 ^ e2 * 19 ^ e3 ≠ 0 := by positivity
    have hrc23 : ResCovers (3 ^ e1 * 13 ^ e2 * 19 ^ e3) 23 100 := by
      have hdvd : 27 * 13 * 19 ∣ 3 ^ e1 * 13 ^ e2 * 19 ^ e3 := by
        refine ⟨3 ^ (e1 - 3) * 13 ^ (e2 - 1) * 19 ^ (e3 - 1), ?_⟩
        have h3p : 3 ^ e1 = 27 * 3 ^ (e1 - 3) := by
          calc 3 ^ e1 = 3 ^ (3 + (e1 - 3)) := by congr 1; omega
            _ = 27 * 3 ^ (e1 - 3) := by ring
        have h13p : 13 ^ e2 = 13 * 13 ^ (e2 - 1) := by
          calc 13 ^ e2 = 13 ^ (1 + (e2 - 1)) := by congr 1; omega
            _ = 13 * 13 ^ (e2 - 1) := by ring
        have h19p : 19 ^ e3 = 19 * 19 ^ (e3 - 1) := by
          calc 19 ^ e3 = 19 ^ (1 + (e3 - 1)) := by congr 1; omega
            _ = 19 * 19 ^ (e3 - 1) := by ring
        rw [h3p, h13p, h19p]; ring
      exact resCovers_mono_dvd hne3 hdvd resCovers_23
    have hcop_u3_23 : (3 ^ e1 * 13 ^ e2 * 19 ^ e3).Coprime 23 :=
      (((by decide : Nat.Coprime 3 23).pow_left e1).mul_left ((by decide : Nat.Coprime 13 23).pow_left e2)).mul_left
        ((by decide : Nat.Coprime 19 23).pow_left e3)
    have hcov4 : Covers (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4) 39 (23 ^ (e4 - 1) * SA3) := by
      have h := mul_lift_iter hne3 hp23 hcop_u3_23 hrc23 (by omega) hcov3 (e4 - 1)
      have h1e : 1 + (e4 - 1) = e4 := by omega
      rwa [h1e] at h
    set SA4 := 23 ^ (e4 - 1) * SA3
    have hSA4_ge : 103761 ≤ SA4 := le_trans hSA3_ge (Nat.le_mul_of_pos_left SA3 (pow_pos (by decide) _))
    have hne4 : 3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 ≠ 0 := by positivity
    have hcop5_1 : (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4).Coprime 29 :=
      ((((by decide : Nat.Coprime 3 29).pow_left e1).mul_left ((by decide : Nat.Coprime 13 29).pow_left e2)).mul_left
        ((by decide : Nat.Coprime 19 29).pow_left e3)).mul_left ((by decide : Nat.Coprime 23 29).pow_left e4)
    have hcov5 := lift_prime_pow hne4 hp29 hcop5_1 (by decide) (by omega) (by omega) hcov4 e5
    set SA5 := SA4 * powSum 29 e5
    have hSA5_ge : 103761 * 30 ≤ SA5 := Nat.mul_le_mul hSA4_ge (powSum_ge_one_add 29 e5 he5)
    have hne5 : 3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 ≠ 0 := by positivity
    have hcop6_1 : (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5).Coprime 31 :=
      (((((by decide : Nat.Coprime 3 31).pow_left e1).mul_left ((by decide : Nat.Coprime 13 31).pow_left e2)).mul_left
        ((by decide : Nat.Coprime 19 31).pow_left e3)).mul_left ((by decide : Nat.Coprime 23 31).pow_left e4)).mul_left
        ((by decide : Nat.Coprime 29 31).pow_left e5)
    have hcov6 := lift_prime_pow hne5 hp31 hcop6_1 (by decide) (by omega) (by omega) hcov5 e6
    set SA6 := SA5 * powSum 31 e6
    have hSA6_ge : 103761 * 30 * 32 ≤ SA6 := Nat.mul_le_mul hSA5_ge (powSum_ge_one_add 31 e6 he6)
    have hne6 : 3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 ≠ 0 := by positivity
    have hcov7 := lift_prime_pow hne6 hp7 hcop7_1 (by decide) (by omega) (by omega) hcov6 e7
    set SA7 := SA6 * powSum p7 e7
    have hSA7_ge : 103761 * 30 * 32 * 44 ≤ SA7 :=
      Nat.mul_le_mul hSA6_ge (le_trans (by omega : 44 ≤ p7 + 1) (powSum_ge_one_add p7 e7 he7))
    have hne7 : 3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 * p7 ^ e7 ≠ 0 :=
      Nat.mul_ne_zero hne6 (pow_ne_zero e7 hp7.ne_zero)
    have hcov8 := lift_prime_pow hne7 hp8 hcop8_1 (by decide) (by omega) (by omega) hcov7 e8
    set SA8 := SA7 * powSum p8 e8
    have hSA8_ge : 210377502720 ≤ SA8 :=
      le_trans (by decide : 210377502720 ≤ 103761 * 30 * 32 * 44 * 48)
        (Nat.mul_le_mul hSA7_ge (le_trans (by omega : 48 ≤ p8 + 1) (powSum_ge_one_add p8 e8 he8)))
    have hne8 : 3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 * p7 ^ e7 * p8 ^ e8 ≠ 0 :=
      Nat.mul_ne_zero hne7 (pow_ne_zero e8 hp8.ne_zero)
    have hp9_le_bnd : p9 ≤ 3588272752 := by
      have h1 : 3 ^ 3 ≤ 3 ^ e1 := Nat.pow_le_pow_right (by decide) he1
      have h2 : 13 ≤ 13 ^ e2 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 13) he2
      have h3 : 19 ≤ 19 ^ e3 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 19) he3
      have h4 : 23 ≤ 23 ^ e4 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 23) he4
      have h5 : 29 ≤ 29 ^ e5 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 29) he5
      have h6 : 31 ≤ 31 ^ e6 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 31) he6
      have h7 : 43 ≤ p7 ^ e7 := le_trans hp7_ge (by simpa using Nat.pow_le_pow_right hp7.pos he7)
      have h8 : 47 ≤ p8 ^ e8 := le_trans hp8_ge (by simpa using Nat.pow_le_pow_right hp8.pos he8)
      have h9 : p9 ≤ p9 ^ e9 := by simpa using Nat.pow_le_pow_right hp9.pos he9
      have hprod : 278685619173 * p9 ≤ n := by
        calc 278685619173 * p9 = 3 ^ 3 * 13 * 19 * 23 * 29 * 31 * 43 * 47 * p9 := by ring
          _ ≤ n := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5) h6) h7) h8) h9
      have hlt_n : n < 1000000000000000000000 := hlt
      omega
    have hcov9 := lift_prime_pow hne8 hp9 hcop9_1 (by decide) (by omega) (by omega) hcov8 e9
    have hn_le : n ≤ 2 * (SA8 * powSum p9 e9) := by
      have h3p : 3 ^ e1 = 27 * 3 ^ (e1 - 3) := by
        calc 3 ^ e1 = 3 ^ (3 + (e1 - 3)) := by congr 1; omega
          _ = 27 * 3 ^ (e1 - 3) := by ring
      have h13p : 13 ^ e2 = 13 * 13 ^ (e2 - 1) := by
        calc 13 ^ e2 = 13 ^ (1 + (e2 - 1)) := by congr 1; omega
          _ = 13 * 13 ^ (e2 - 1) := by ring
      have h19p : 19 ^ e3 = 19 * 19 ^ (e3 - 1) := by
        calc 19 ^ e3 = 19 ^ (1 + (e3 - 1)) := by congr 1; omega
          _ = 19 * 19 ^ (e3 - 1) := by ring
      have h23p : 23 ^ e4 = 23 * 23 ^ (e4 - 1) := by
        calc 23 ^ e4 = 23 ^ (1 + (e4 - 1)) := by congr 1; omega
          _ = 23 * 23 ^ (e4 - 1) := by ring
      have hbase_le : 27 * 13 * 19 * 23 ≤ 2 * 103761 := by decide
      have hr : 29 ^ e5 * 31 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 ≤
          powSum 29 e5 * powSum 31 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (pow_le_powSum 29 e5) (pow_le_powSum 31 e6)) (pow_le_powSum p7 e7))
          (pow_le_powSum p8 e8)) (pow_le_powSum p9 e9)
      calc n = (27 * 13 * 19 * 23) * (3 ^ (e1 - 3) * 13 ^ (e2 - 1) * 19 ^ (e3 - 1) * 23 ^ (e4 - 1)) *
               (29 ^ e5 * 31 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) := by
            dsimp [n]; rw [h3p, h13p, h19p, h23p]; ring
        _ ≤ (2 * 103761) * (3 ^ (e1 - 3) * 13 ^ (e2 - 1) * 19 ^ (e3 - 1) * 23 ^ (e4 - 1)) *
            (powSum 29 e5 * powSum 31 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ hbase_le) hr
        _ = 2 * (SA8 * powSum p9 e9) := by dsimp [SA8, SA7, SA6, SA5, SA4, SA3, SA2, SA1]; ring
    have hE_le : E ≤ SA8 * powSum p9 e9 := by omega
    rcases hcov9 E hE_big hE_le with ⟨T, hTsub, hTsum⟩
    exact hnot_pp (pseudoperfect_of_divisor_sum hab_n hE_lt_n T hTsub hTsum)
  · -- E < 39: first show 4 | sigma 1 n (since at least two of e2..e8 are odd under n < BND)
    have hE_lt39 : E < 39 := Nat.lt_of_not_ge hE_big
    have hE_pos : 0 < E := by dsimp [E]; omega
    have h4_sig : 4 ∣ sigma 1 n := by
      have h2m : ∀ (p e : ℕ), Odd p → 2 ^ (e % 2) ∣ powSum p e := fun p e hp => by
        rcases Nat.mod_two_eq_zero_or_one e with hm | hm
        · rw [hm]; simp
        · rw [hm, pow_one]; exact two_dvd_powSum_of_odd hp (Nat.odd_iff.mpr hm)
      set c := e2 % 2 + e3 % 2 + e4 % 2 + e5 % 2 + e6 % 2 + e7 % 2 + e8 % 2
      have h2c : 2 ^ c ∣ sigma 1 n := by
        have hd := Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
          (Nat.mul_dvd_mul (Nat.mul_dvd_mul (h2m 13 e2 (by decide)) (h2m 19 e3 (by decide)))
          (h2m 23 e4 (by decide))) (h2m 29 e5 (by decide))) (h2m 31 e6 (by decide)))
          (h2m p7 e7 hp7_odd)) (h2m p8 e8 hp8_odd)
        have hpow_eq : 2 ^ (e2 % 2) * 2 ^ (e3 % 2) * 2 ^ (e4 % 2) * 2 ^ (e5 % 2) *
            2 ^ (e6 % 2) * 2 ^ (e7 % 2) * 2 ^ (e8 % 2) = 2 ^ c := by
          dsimp [c]; simp only [← pow_add]
        rw [hpow_eq] at hd
        refine dvd_trans hd ?_
        rw [hsig_n]
        exact ⟨powSum 3 e1 * powSum p9 e9, by ring⟩
      have hc2 : 2 ≤ c := by
        by_contra! hlt_c
        have hlt_n : n < 1000000000000000000000 := hlt
        have g1 : 27 ≤ 3 ^ e1 := Nat.pow_le_pow_right (by decide : 0 < 3) he1
        have g9 : 49 ≤ p9 ^ e9 := le_trans (by omega : 49 ≤ p9) (by simpa using Nat.pow_le_pow_right hp9.pos he9)
        have hge2 : ∀ {e : ℕ}, 1 ≤ e → e % 2 = 0 → 2 ≤ e := by omega
        have bound_of : ∀ (a2 a3 a4 a5 a6 a7 a8 : ℕ),
            a2 ≤ 13 ^ e2 → a3 ≤ 19 ^ e3 → a4 ≤ 23 ^ e4 → a5 ≤ 29 ^ e5 →
            a6 ≤ 31 ^ e6 → a7 ≤ p7 ^ e7 → a8 ≤ p8 ^ e8 →
            1000000000000000000000 ≤ 27 * a2 * a3 * a4 * a5 * a6 * a7 * a8 * 49 → False := by
          intro a2 a3 a4 a5 a6 a7 a8 b2 b3 b4 b5 b6 b7 b8 hbig
          have hprod : 27 * a2 * a3 * a4 * a5 * a6 * a7 * a8 * 49 ≤ n :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul g1 b2) b3) b4) b5) b6) b7) b8) g9
          omega
        have p2_1 : 13 ≤ 13 ^ e2 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 13) he2
        have p3_1 : 19 ≤ 19 ^ e3 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 19) he3
        have p4_1 : 23 ≤ 23 ^ e4 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 23) he4
        have p5_1 : 29 ≤ 29 ^ e5 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 29) he5
        have p6_1 : 31 ≤ 31 ^ e6 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 31) he6
        have p7_1 : 43 ≤ p7 ^ e7 := le_trans hp7_ge (by simpa using Nat.pow_le_pow_right hp7.pos he7)
        have p8_1 : 47 ≤ p8 ^ e8 := le_trans hp8_ge (by simpa using Nat.pow_le_pow_right hp8.pos he8)
        have p2_2 : e2 % 2 = 0 → 13 ^ 2 ≤ 13 ^ e2 := fun h => Nat.pow_le_pow_right (by decide) (hge2 he2 h)
        have p3_2 : e3 % 2 = 0 → 19 ^ 2 ≤ 19 ^ e3 := fun h => Nat.pow_le_pow_right (by decide) (hge2 he3 h)
        have p4_2 : e4 % 2 = 0 → 23 ^ 2 ≤ 23 ^ e4 := fun h => Nat.pow_le_pow_right (by decide) (hge2 he4 h)
        have p5_2 : e5 % 2 = 0 → 29 ^ 2 ≤ 29 ^ e5 := fun h => Nat.pow_le_pow_right (by decide) (hge2 he5 h)
        have p6_2 : e6 % 2 = 0 → 31 ^ 2 ≤ 31 ^ e6 := fun h => Nat.pow_le_pow_right (by decide) (hge2 he6 h)
        have p7_2 : e7 % 2 = 0 → 43 ^ 2 ≤ p7 ^ e7 := fun h =>
          le_trans (Nat.pow_le_pow_left hp7_ge 2) (Nat.pow_le_pow_right hp7.pos (hge2 he7 h))
        have p8_2 : e8 % 2 = 0 → 47 ^ 2 ≤ p8 ^ e8 := fun h =>
          le_trans (Nat.pow_le_pow_left hp8_ge 2) (Nat.pow_le_pow_right hp8.pos (hge2 he8 h))
        have hcases_c : (e3 % 2 = 0 ∧ e4 % 2 = 0 ∧ e5 % 2 = 0 ∧ e6 % 2 = 0 ∧ e7 % 2 = 0 ∧ e8 % 2 = 0) ∨
            (e2 % 2 = 0 ∧ e4 % 2 = 0 ∧ e5 % 2 = 0 ∧ e6 % 2 = 0 ∧ e7 % 2 = 0 ∧ e8 % 2 = 0) ∨
            (e2 % 2 = 0 ∧ e3 % 2 = 0 ∧ e5 % 2 = 0 ∧ e6 % 2 = 0 ∧ e7 % 2 = 0 ∧ e8 % 2 = 0) ∨
            (e2 % 2 = 0 ∧ e3 % 2 = 0 ∧ e4 % 2 = 0 ∧ e6 % 2 = 0 ∧ e7 % 2 = 0 ∧ e8 % 2 = 0) ∨
            (e2 % 2 = 0 ∧ e3 % 2 = 0 ∧ e4 % 2 = 0 ∧ e5 % 2 = 0 ∧ e7 % 2 = 0 ∧ e8 % 2 = 0) ∨
            (e2 % 2 = 0 ∧ e3 % 2 = 0 ∧ e4 % 2 = 0 ∧ e5 % 2 = 0 ∧ e6 % 2 = 0 ∧ e8 % 2 = 0) ∨
            (e2 % 2 = 0 ∧ e3 % 2 = 0 ∧ e4 % 2 = 0 ∧ e5 % 2 = 0 ∧ e6 % 2 = 0 ∧ e7 % 2 = 0) := by
          dsimp [c] at hlt_c; omega
        rcases hcases_c with ⟨h3, h4, h5, h6, h7, h8⟩ | ⟨h2, h4, h5, h6, h7, h8⟩ |
            ⟨h2, h3, h5, h6, h7, h8⟩ | ⟨h2, h3, h4, h6, h7, h8⟩ |
            ⟨h2, h3, h4, h5, h7, h8⟩ | ⟨h2, h3, h4, h5, h6, h8⟩ | ⟨h2, h3, h4, h5, h6, h7⟩
        · exact bound_of 13 (19^2) (23^2) (29^2) (31^2) (43^2) (47^2) p2_1 (p3_2 h3) (p4_2 h4) (p5_2 h5) (p6_2 h6) (p7_2 h7) (p8_2 h8) (by decide)
        · exact bound_of (13^2) 19 (23^2) (29^2) (31^2) (43^2) (47^2) (p2_2 h2) p3_1 (p4_2 h4) (p5_2 h5) (p6_2 h6) (p7_2 h7) (p8_2 h8) (by decide)
        · exact bound_of (13^2) (19^2) 23 (29^2) (31^2) (43^2) (47^2) (p2_2 h2) (p3_2 h3) p4_1 (p5_2 h5) (p6_2 h6) (p7_2 h7) (p8_2 h8) (by decide)
        · exact bound_of (13^2) (19^2) (23^2) 29 (31^2) (43^2) (47^2) (p2_2 h2) (p3_2 h3) (p4_2 h4) p5_1 (p6_2 h6) (p7_2 h7) (p8_2 h8) (by decide)
        · exact bound_of (13^2) (19^2) (23^2) (29^2) 31 (43^2) (47^2) (p2_2 h2) (p3_2 h3) (p4_2 h4) (p5_2 h5) p6_1 (p7_2 h7) (p8_2 h8) (by decide)
        · exact bound_of (13^2) (19^2) (23^2) (29^2) (31^2) 43 (47^2) (p2_2 h2) (p3_2 h3) (p4_2 h4) (p5_2 h5) (p6_2 h6) p7_1 (p8_2 h8) (by decide)
        · exact bound_of (13^2) (19^2) (23^2) (29^2) (31^2) (43^2) 47 (p2_2 h2) (p3_2 h3) (p4_2 h4) (p5_2 h5) (p6_2 h6) (p7_2 h7) p8_1 (by decide)
      exact dvd_trans (Nat.pow_dvd_pow 2 hc2) h2c
    have hn_odd : Odd n := by
      have h1 : Odd (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6) :=
        ((((((by decide : Odd 3).pow).mul (by decide : Odd 13).pow).mul
          (by decide : Odd 19).pow).mul (by decide : Odd 23).pow).mul
          (by decide : Odd 29).pow).mul (by decide : Odd 31).pow
      exact ((h1.mul hp7_odd.pow).mul hp8_odd.pow).mul hp9_odd.pow
    have hE_mod4 : E % 4 = 2 := by
      rcases hn_odd with ⟨k, hk⟩
      rcases h4_sig with ⟨q, hq⟩
      dsimp [E]; omega
    have hn0 : n ≠ 0 := by
      dsimp [n]
      have h1 : 3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 ≠ 0 := by positivity
      exact Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.mul_ne_zero h1
        (pow_ne_zero e7 hp7.ne_zero)) (pow_ne_zero e8 hp8.ne_zero)) (pow_ne_zero e9 hp9.ne_zero)
    have h1_dvd : 1 ∣ n := one_dvd n
    have h3_dvd : 3 ∣ n := by
      have h : 3 ∣ 3 ^ e1 := dvd_pow_self 3 (by omega)
      dsimp [n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _) _) _) _) _) _) _
    have h9_dvd : 9 ∣ n := by
      have h : 9 ∣ 3 ^ e1 := ⟨3 ^ (e1 - 2), by calc 3 ^ e1 = 3 ^ (2 + (e1 - 2)) := by congr 1; omega
        _ = 9 * 3 ^ (e1 - 2) := by ring⟩
      dsimp [n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _) _) _) _) _) _) _
    have h27_dvd : 27 ∣ n := by
      have h : 27 ∣ 3 ^ e1 := ⟨3 ^ (e1 - 3), by calc 3 ^ e1 = 3 ^ (3 + (e1 - 3)) := by congr 1; omega
        _ = 27 * 3 ^ (e1 - 3) := by ring⟩
      dsimp [n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _) _) _) _) _) _) _
    have h13_dvd : 13 ∣ n := by
      have h : 13 ∣ 13 ^ e2 := dvd_pow_self 13 (by omega)
      dsimp [n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _) _) _) _) _
    have h19_dvd : 19 ∣ n := by
      have h : 19 ∣ 19 ^ e3 := dvd_pow_self 19 (by omega)
      dsimp [n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _) _) _) _
    have h23_dvd : 23 ∣ n := by
      have h : 23 ∣ 23 ^ e4 := dvd_pow_self 23 (by omega)
      dsimp [n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _) _) _
    have h29_dvd : 29 ∣ n := by
      have h : 29 ∣ 29 ^ e5 := dvd_pow_self 29 (by omega)
      dsimp [n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _) _
    have h31_dvd : 31 ∣ n := by
      have h : 31 ∣ 31 ^ e6 := dvd_pow_self 31 (by omega)
      dsimp [n]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _
    have hE_2_6_18 : E = 2 ∨ E = 6 ∨ E = 18 := by
      by_contra! hnot
      have hE_other := e_small_cases hE_lt39 hE_mod4 hnot.1 hnot.2.1 hnot.2.2
      rcases hE_other with hE | hE | hE | hE | hE | hE | hE
      · rcases two_dvd_sum_pair hn0 (by decide) h1_dvd h9_dvd with ⟨T, hT, hTs⟩
        exact hnot_pp (pseudoperfect_of_divisor_sum hab_n hE_lt_n T hT (by rw [hTs]; exact hE.symm))
      · rcases two_dvd_sum_pair hn0 (by decide) h1_dvd h13_dvd with ⟨T, hT, hTs⟩
        exact hnot_pp (pseudoperfect_of_divisor_sum hab_n hE_lt_n T hT (by rw [hTs]; exact hE.symm))
      · rcases two_dvd_sum_pair hn0 (by decide) h3_dvd h19_dvd with ⟨T, hT, hTs⟩
        exact hnot_pp (pseudoperfect_of_divisor_sum hab_n hE_lt_n T hT (by rw [hTs]; exact hE.symm))
      · rcases two_dvd_sum_pair hn0 (by decide) h3_dvd h23_dvd with ⟨T, hT, hTs⟩
        exact hnot_pp (pseudoperfect_of_divisor_sum hab_n hE_lt_n T hT (by rw [hTs]; exact hE.symm))
      · rcases two_dvd_sum_pair hn0 (by decide) h1_dvd h29_dvd with ⟨T, hT, hTs⟩
        exact hnot_pp (pseudoperfect_of_divisor_sum hab_n hE_lt_n T hT (by rw [hTs]; exact hE.symm))
      · rcases two_dvd_sum_pair hn0 (by decide) h3_dvd h31_dvd with ⟨T, hT, hTs⟩
        exact hnot_pp (pseudoperfect_of_divisor_sum hab_n hE_lt_n T hT (by rw [hTs]; exact hE.symm))
      · rcases two_dvd_sum_pair hn0 (by decide) h9_dvd h29_dvd with ⟨T, hT, hTs⟩
        exact hnot_pp (pseudoperfect_of_divisor_sum hab_n hE_lt_n T hT (by rw [hTs]; exact hE.symm))
    have hE18 : sigma 1 n ≤ 2 * n + 18 := by
      have h1 : E ≤ 18 := by rcases hE_2_6_18 with h | h | h <;> rw [h] <;> decide
      calc sigma 1 n = E + 2 * n := (Nat.sub_add_cancel (le_of_lt hab_s)).symm
        _ ≤ 18 + 2 * n := Nat.add_le_add_right h1 (2 * n)
        _ = 2 * n + 18 := Nat.add_comm 18 (2 * n)
    have h27_not : ¬ 27 ∣ sigma 1 n := not_dvd_of_e_2_6_18 (Or.inl rfl) h27_dvd hab_s hE_2_6_18
    have h13_not : ¬ 13 ∣ sigma 1 n := not_dvd_of_e_2_6_18 (Or.inr rfl) h13_dvd hab_s hE_2_6_18
    set v8 := 3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 * p7 ^ e7 * p8 ^ e8
    have hv8_pos : 0 < v8 := Nat.mul_pos (Nat.mul_pos (by positivity) (pow_pos hp7.pos e7)) (pow_pos hp8.pos e8)
    have hv8_pd : v8 ∈ n.properDivisors := by
      rw [Nat.mem_properDivisors]
      have hp9_gt1 : 1 < p9 ^ e9 := lt_of_lt_of_le hp9.one_lt (by simpa using Nat.pow_le_pow_right hp9.pos he9)
      exact ⟨⟨p9 ^ e9, rfl⟩, by dsimp [n]; exact lt_mul_of_one_lt_right hv8_pos hp9_gt1⟩
    have hv8_sig : sigma 1 v8 = powSum 3 e1 * powSum 13 e2 * powSum 19 e3 * powSum 23 e4 *
        powSum 29 e5 * powSum 31 e6 * powSum p7 e7 * powSum p8 e8 := by
      dsimp [v8]
      rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop8,
        (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop7,
        (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop6,
        (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop5,
        (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop4,
        (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop3,
        (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop2,
        sigma_one_apply_prime_pow hp3, sigma_one_apply_prime_pow hp13,
        sigma_one_apply_prime_pow hp19, sigma_one_apply_prime_pow hp23,
        sigma_one_apply_prime_pow hp29, sigma_one_apply_prime_pow hp31,
        sigma_one_apply_prime_pow hp7, sigma_one_apply_prime_pow hp8]
    have hdef8 := deficient_sigma (Nat.ne_of_gt hv8_pos) (hdef v8 hv8_pd)
    rw [hv8_sig] at hdef8
    rw [hsig_n] at hE18 h27_not h13_not
    exact no_small_E_case he1 he2 he3 he4 he5 he6 hp7 hp7_ge hp7_le he7 hp8 hp8_odd h78 hp8_ge hp8_le he8
      hp9 hp9_odd h89 he9 hlt hab_exp hE18 hdef8 h27_not h13_not

private theorem main_solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2]
  intro xs ys ⟨hxs, hys_fold, hys_len⟩ _hpw hlt hweird hdef
  rcases ys with _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | _⟩⟩⟩ <;> simp at hys_len
  simp only [List.foldr_cons, List.foldr_nil] at hys_fold
  rcases hys_fold with ⟨hp7_ge, _, hp7, hp7_odd, he7_pos, h78, _, hp8, hp8_odd, he8_pos,
    h89, _, hp9, hp9_odd, he9_pos, _⟩
  rcases xs with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at hxs
  rcases hxs with ⟨h1, h2, h3, h4, h5, h6⟩
  rcases h1 with ⟨_, hx1_p, he1⟩
  rcases h2 with ⟨_, hx2_p, he2⟩
  rcases h3 with ⟨_, hx3_p, he3⟩
  rcases h4 with ⟨_, hx4_p, he4⟩
  rcases h5 with ⟨_, hx5_p, he5⟩
  rcases h6 with ⟨_, hx6_p, he6⟩
  have hn_eq : (List.map (fun x => x.1 ^ x.2) ([x1, x2, x3, x4, x5, x6] ++ [y1, y2, y3])).prod =
      3 ^ x1.2 * 13 ^ x2.2 * 19 ^ x3.2 * 23 ^ x4.2 * 29 ^ x5.2 * 31 ^ x6.2 *
      y1.1 ^ y1.2 * y2.1 ^ y2.2 * y3.1 ^ y3.2 := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, ← hx1_p, ← hx2_p, ← hx3_p, ← hx4_p, ← hx5_p, ← hx6_p]
    ring
  rw [hn_eq] at hlt hweird hdef
  have hlt' : 3 ^ x1.2 * 13 ^ x2.2 * 19 ^ x3.2 * 23 ^ x4.2 * 29 ^ x5.2 * 31 ^ x6.2 *
      y1.1 ^ y1.2 * y2.1 ^ y2.2 * y3.1 ^ y3.2 < BND := by
    have hpow : (10 : ℕ) ^ 21 = BND := by decide
    rwa [hpow] at hlt
  exact solve_case he1 he2 he3 he4 he5 he6
    hp7 hp7_odd he7_pos hp7_ge hp8 hp8_odd he8_pos h78 hp9 hp9_odd he9_pos h89
    hlt' hweird hdef

end Erdos470Tail3Cube13To31From43

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 :=
  Erdos470Tail3Cube13To31From43.main_solution
