import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-!
Proof of
`(closes [(3,3,false),(13,1,false),(19,1,false),(23,1,false),(29,1,false),(31,1,false)] 43 3 (10^21)) ->`
`closes [(3,3,false),(13,1,false),(19,1,false),(23,1,false),(29,1,false),(31,1,false)] 33 3 (10^21)`.

For `33 <= p7 < 43`, odd primality forces `p7 in {37, 41}`, and abundancy forces `p8 <= 139` and
`10 * sigma(n) < 21 * n`.
1. Proper divisors of `3^3 * 13 * 19 * 23 = 153387` cover `[39, 115374]` contiguously (verified by
   a single O(1) bitmask equality in `decide +kernel`).
2. `mul_lift_iter` lifts `3^(e1-3)`, `13^(e2-1)`, `19^(e3-1)`, `23^(e4-1)` and `lift_prime_pow`
   lifts `29^e5`, `31^e6`, `p7^e7`, `p8^e8`, `p9^e9`, covering all excess `E = sigma(n) - 2*n >= 39`.
3. For `E < 39`, the only values not represented by divisors `{1,3,9,13,19,23,27,29,31}` are
   `{2,5,6,7,8,11,15,18,21}`, none of which is divisible by `27, 13, 19, 23, 29, 31, p7, p8`.
   A tiny certified search (`checkSmallE_ok`) using `M` deficient and `n < 10^21` rules out all
   such small `E`.
-/

namespace Erdos470Slice33To43

open ArithmeticFunction Finset

private abbrev LIMIT : ℕ := 10 ^ 21

/- ### Part 1: Basic powSum, sigma, deficient/abundant/pseudoperfect helpers -/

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

private lemma deficient_sigma {d : ℕ} (hd0 : d ≠ 0) (hd : d.Deficient) : sigma 1 d < 2 * d := by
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

/- ### Part 2: Bitmask subset sums, base cover on 3^3*13*19*23, and ResCovers -/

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

private def Covers (a L U : ℕ) : Prop :=
  ∀ t, L ≤ t → t ≤ U → ∃ T ⊆ a.divisors, T.sum id = t

private def divs153387 : List ℕ :=
  [1, 3, 9, 13, 19, 23, 27, 39, 57, 69, 117, 171, 207, 247, 299, 351,
   437, 513, 621, 741, 897, 1311, 2223, 2691, 3933, 5681, 6669, 8073,
   11799, 17043, 51129]

private lemma divs153387_nodup : divs153387.Nodup := by decide
private lemma divs153387_dvd : ∀ d ∈ divs153387, d ∣ 153387 := by decide

private def checkBase153387 : Bool :=
  let b := ssBits divs153387
  let W := 115374 - 39 + 1
  let mask := (1 <<< W) - 1
  ((b >>> 39) &&& mask) == mask

private lemma checkBase153387_ok : checkBase153387 = true := by decide +kernel

private lemma base_covers_153387 : Covers 153387 39 115374 := by
  set W := 115374 - 39 + 1
  have hmask : ((ssBits divs153387 >>> 39) &&& ((1 <<< W) - 1)) = (1 <<< W) - 1 := by
    have h := checkBase153387_ok
    unfold checkBase153387 at h
    exact beq_iff_eq.mp h
  intro t hlo hhi
  have hlt : t - 39 < W := by dsimp [W]; omega
  have h1 : ((1 <<< W) - 1).testBit (t - 39) = true := by
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hlt
  have h2 : (((ssBits divs153387 >>> 39) &&& ((1 <<< W) - 1)).testBit (t - 39)) = true := by
    rw [hmask]; exact h1
  rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight] at h2
  have ht : (ssBits divs153387).testBit t = true := by
    have heq : 39 + (t - 39) = t := by omega
    rw [heq] at h2
    exact h2.1
  rcases ssBits_sound divs153387 divs153387_nodup t ht with ⟨T, hTsub, hTsum⟩
  refine ⟨T, ?_, hTsum⟩
  intro d hd
  exact Nat.mem_divisors.mpr ⟨divs153387_dvd d (List.mem_toFinset.mp (hTsub hd)), by decide⟩

private def ResCovers (u p R : ℕ) : Prop :=
  ∀ r < p, ∃ c ≤ R, c % p = r ∧ ∃ T ⊆ u.divisors, T.sum id = c

private lemma resCovers_mono_dvd {u v p R : ℕ} (hv0 : v ≠ 0) (hdvd : u ∣ v)
    (hrc : ResCovers u p R) : ResCovers v p R := by
  intro r hr
  rcases hrc r hr with ⟨c, hcR, hcmod, T, hTsub, hTsum⟩
  exact ⟨c, hcR, hcmod, T, hTsub.trans (Nat.divisors_subset_of_dvd hv0 hdvd), hTsum⟩

private def checkResBits (ds : List ℕ) (p R : ℕ) : Bool :=
  let b := ssBits ds
  (List.range p).all fun r =>
    (List.range (R / p + 1)).any fun k =>
      decide (r + k * p ≤ R) && b.testBit (r + k * p)

private lemma resCovers_of_checkResBits {u p R : ℕ} {ds : List ℕ}
    (hu0 : u ≠ 0) (hnd : ds.Nodup) (hdvd : ∀ d ∈ ds, d ∣ u)
    (hok : checkResBits ds p R = true) : ResCovers u p R := by
  intro r hr
  have h1 := List.all_eq_true.mp hok r (List.mem_range.mpr hr)
  rcases List.any_eq_true.mp h1 with ⟨k, _, hk⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
  rcases ssBits_sound ds hnd (r + k * p) hk.2 with ⟨T, hTsub, hTsum⟩
  refine ⟨r + k * p, hk.1, ?_, T, ?_, hTsum⟩
  · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨hdvd d (List.mem_toFinset.mp (hTsub hd)), hu0⟩

private def divsRes3 : List ℕ := [1, 13]
private def divsRes13 : List ℕ := [1, 3, 9, 19, 23, 27]
private def divsRes19 : List ℕ := [1, 3, 9, 13, 23, 27, 39]
private def divsRes23 : List ℕ := [1, 3, 9, 13, 19, 27, 39, 57]

private lemma resCovers_3 : ResCovers (13 * 19 * 23) 3 14 :=
  resCovers_of_checkResBits (ds := divsRes3) (by decide) (by decide) (by decide) (by decide +kernel)

private lemma resCovers_13 : ResCovers (27 * 19 * 23) 13 47 :=
  resCovers_of_checkResBits (ds := divsRes13) (by decide) (by decide) (by decide) (by decide +kernel)

private lemma resCovers_19 : ResCovers (27 * 13 * 23) 19 53 :=
  resCovers_of_checkResBits (ds := divsRes19) (by decide) (by decide) (by decide) (by decide +kernel)

private lemma resCovers_23 : ResCovers (27 * 13 * 19) 23 61 :=
  resCovers_of_checkResBits (ds := divsRes23) (by decide) (by decide) (by decide) (by decide +kernel)

/- ### Part 3: Generic mul_lift_iter and lift_prime_pow -/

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
      rcases hd_dvd with ⟨q, hq⟩
      exact ⟨q, by calc u * p ^ (k + 1) = p * (u * p ^ k) := by ring
        _ = p * (d * q) := by rw [hq]
        _ = (p * d) * q := by ring⟩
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

/- ### Part 4: Certified small-E (< 39) elimination -/

private def smallDivs : List ℕ := [1, 3, 9, 13, 19, 23, 27, 29, 31]

private def checkSmallDivs : Bool :=
  let b := ssBits smallDivs
  (List.range 39).all fun x =>
    if x == 2 || x == 5 || x == 6 || x == 7 || x == 8 || x == 11 || x == 15 || x == 18 || x == 21
    then true
    else b.testBit x

private lemma checkSmallDivs_ok : checkSmallDivs = true := by decide +kernel
private lemma smallDivs_nodup : smallDivs.Nodup := by decide
private lemma smallDivs_dvd : ∀ d ∈ smallDivs, d ∣ 137894913 := by decide

private lemma small_E_not_rep_is_missing {n E : ℕ} (hn0 : n ≠ 0) (hB : 137894913 ∣ n)
    (hElt : E < 39) (hno : ¬ ∃ T ⊆ n.divisors, T.sum id = E) :
    E = 2 ∨ E = 5 ∨ E = 6 ∨ E = 7 ∨ E = 8 ∨ E = 11 ∨ E = 15 ∨ E = 18 ∨ E = 21 := by
  by_contra hnot
  have h1 := List.all_eq_true.mp checkSmallDivs_ok E (List.mem_range.mpr hElt)
  have hcond : (E == 2 || E == 5 || E == 6 || E == 7 || E == 8 ||
      E == 11 || E == 15 || E == 18 || E == 21) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    push Not at hnot
    rcases hnot with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
  rw [hcond] at h1
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
  rcases ssBits_sound smallDivs smallDivs_nodup E h1 with ⟨T, hTsub, hTsum⟩
  apply hno
  refine ⟨T, ?_, hTsum⟩
  intro d hd
  exact Nat.mem_divisors.mpr ⟨dvd_trans (smallDivs_dvd d (List.mem_toFinset.mp (hTsub hd))) hB, hn0⟩

private def allPow (p limit : ℕ) (f : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe, ps =>
    if limit < pe then true
    else f pe ps && allPow p limit f fuel (pe * p) (ps * p + 1)

private lemma allPow_sound {p limit : ℕ} {f : ℕ → ℕ → Bool} (hp : 1 ≤ p) :
    ∀ fuel e0 e, e0 ≤ e → p ^ e ≤ limit →
      allPow p limit f fuel (p ^ e0) (powSum p e0) = true →
      f (p ^ e) (powSum p e) = true
  | 0, _, _, _, _, h => by simp [allPow] at h
  | fuel + 1, e0, e, hle, hlim, h => by
    have hpe0_le : p ^ e0 ≤ limit := le_trans (Nat.pow_le_pow_right hp hle) hlim
    have hnot : ¬ (limit < p ^ e0) := Nat.not_lt.mpr hpe0_le
    simp only [allPow, hnot, ↓reduceIte, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact h.1
    · have hstep : p ^ e0 * p = p ^ (e0 + 1) := by ring
      have hps : powSum p e0 * p + 1 = powSum p (e0 + 1) := rfl
      rw [hstep, hps] at h
      exact allPow_sound hp fuel (e0 + 1) e hlt hlim h.2

private def allOddP9 (M S D : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, p9 =>
    if LIMIT ≤ M * (p9 * p9) || 2 * M ≤ D * p9 then true
    else
      allPow p9 (LIMIT / M) (fun pe ps =>
        !(2 * M * pe < S * ps && S * ps - 2 * M * pe < 39)) 40 (p9 * p9) (p9 * p9 + p9 + 1)
      && allOddP9 M S D fuel (p9 + 2)

private lemma allOddP9_sound {M S D : ℕ} :
    ∀ fuel start k,
      M * ((start + 2 * k) * (start + 2 * k)) < LIMIT →
      D * (start + 2 * k) < 2 * M →
      allOddP9 M S D fuel start = true →
      allPow (start + 2 * k) (LIMIT / M) (fun pe ps =>
        !(2 * M * pe < S * ps && S * ps - 2 * M * pe < 39)) 40
        ((start + 2 * k) * (start + 2 * k))
        ((start + 2 * k) * (start + 2 * k) + (start + 2 * k) + 1) = true
  | 0, _, _, _, _, h => by simp [allOddP9] at h
  | fuel + 1, start, k, hsq, hdm, h => by
    have hle : start ≤ start + 2 * k := by omega
    have hsq0 : M * (start * start) < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_left M (Nat.mul_le_mul hle hle)) hsq
    have hdm0 : D * start < 2 * M :=
      lt_of_le_of_lt (Nat.mul_le_mul_left D hle) hdm
    have hcond : (decide (LIMIT ≤ M * (start * start)) || decide (2 * M ≤ D * start)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    simp only [allOddP9, hcond, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    cases k with
    | zero => simpa using h.1
    | succ k' =>
      have heq : start + 2 * (k' + 1) = (start + 2) + 2 * k' := by omega
      rw [heq] at hsq hdm ⊢
      exact allOddP9_sound fuel (start + 2) k' hsq hdm h.2

private def checkMS (M S p7 p8 : ℕ) : Bool :=
  if 2 * M ≤ S then true
  else
    let D := 2 * M - S
    if 2 * M ≤ D * (p8 + 2) then true
    else if S % 27 == 0 || S % 13 == 0 || S % 19 == 0 || S % 23 == 0 ||
            S % 29 == 0 || S % 31 == 0 || S % p7 == 0 || S % p8 == 0 then true
    else
      let r := S % D
      (if r == 0 then 39 ≤ D else 39 ≤ r) &&
      allOddP9 M S D 500 (p8 + 2)

private lemma checkMS_sound {M S p7 p8 p9 e9 : ℕ}
    (hMpos : 0 < M) (hdef : S < 2 * M)
    (hp8_odd : Odd p8) (hp9_prime : p9.Prime) (hp9_odd : Odd p9)
    (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hbound : M * p9 ^ e9 < LIMIT)
    (hab : 2 * (M * p9 ^ e9) < S * powSum p9 e9)
    (hnd27 : S % 27 ≠ 0) (hnd13 : S % 13 ≠ 0) (hnd19 : S % 19 ≠ 0) (hnd23 : S % 23 ≠ 0)
    (hnd29 : S % 29 ≠ 0) (hnd31 : S % 31 ≠ 0) (hnd7 : S % p7 ≠ 0) (hnd8 : S % p8 ≠ 0)
    (hok : checkMS M S p7 p8 = true) :
    39 ≤ S * powSum p9 e9 - 2 * (M * p9 ^ e9) := by
  set D := 2 * M - S
  have hDpos : 0 < D := by dsimp [D]; omega
  have hDp9 : D * p9 < 2 * M := by
    have hlt := powSum_mul_pred_lt p9 e9 hp9_prime.two_le
    have hp9e_pos : 0 < p9 ^ e9 := pow_pos hp9_prime.pos e9
    have h1 : 2 * M * (p9 - 1) * p9 ^ e9 < S * p9 * p9 ^ e9 := by
      calc 2 * M * (p9 - 1) * p9 ^ e9 = 2 * (M * p9 ^ e9) * (p9 - 1) := by ring
        _ < (S * powSum p9 e9) * (p9 - 1) := Nat.mul_lt_mul_of_pos_right hab (by have := hp9_prime.two_le; omega)
        _ = S * (powSum p9 e9 * (p9 - 1)) := by ring
        _ ≤ S * (p9 * p9 ^ e9) := Nat.mul_le_mul_left S (le_of_lt hlt)
        _ = S * p9 * p9 ^ e9 := by ring
    have h2 : 2 * M * (p9 - 1) < S * p9 := Nat.lt_of_mul_lt_mul_right h1
    have h3 : 2 * M * (p9 - 1) + 2 * M = 2 * M * p9 := by
      cases hp9_eq : p9 with | zero => have := hp9_prime.pos; omega | succ q => simp; ring
    have h4 : D * p9 + S * p9 = 2 * M * p9 := by
      have : D + S = 2 * M := by dsimp [D]; omega
      calc D * p9 + S * p9 = (D + S) * p9 := by ring
        _ = 2 * M * p9 := by rw [this]
    omega
  have hDp8 : D * (p8 + 2) < 2 * M := lt_of_le_of_lt (Nat.mul_le_mul_left D h89) hDp9
  have hcond1 : ¬ (2 * M ≤ S) := by omega
  have hcond2 : ¬ (2 * M ≤ D * (p8 + 2)) := by omega
  have hcond3 : (S % 27 == 0 || S % 13 == 0 || S % 19 == 0 || S % 23 == 0 ||
      S % 29 == 0 || S % 31 == 0 || S % p7 == 0 || S % p8 == 0) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨⟨⟨⟨⟨⟨⟨hnd27, hnd13⟩, hnd19⟩, hnd23⟩, hnd29⟩, hnd31⟩, hnd7⟩, hnd8⟩
  dsimp only [checkMS] at hok
  simp only [hcond1, ↓reduceIte] at hok
  change (if 2 * M ≤ D * (p8 + 2) then true
    else if (S % 27 == 0 || S % 13 == 0 || S % 19 == 0 || S % 23 == 0 ||
        S % 29 == 0 || S % 31 == 0 || S % p7 == 0 || S % p8 == 0) = true then true
    else (if (S % D == 0) = true then decide (39 ≤ D) else decide (39 ≤ S % D)) &&
      allOddP9 M S D 500 (p8 + 2)) = true at hok
  rw [if_neg hcond2, hcond3] at hok
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok
  rcases hok with ⟨h_e1, h_e2⟩
  rcases eq_or_lt_of_le he9 with rfl | he9_ge2
  · have hps1 : powSum p9 1 = p9 + 1 := by simp [powSum]
    rw [hps1, pow_one] at hab ⊢
    set E := S * (p9 + 1) - 2 * (M * p9)
    have hE_eq : E + D * p9 = S := by
      have hDS : D * p9 + S * p9 = 2 * (M * p9) := by
        have : D + S = 2 * M := by dsimp [D]; omega
        calc D * p9 + S * p9 = (D + S) * p9 := by ring
          _ = 2 * M * p9 := by rw [this]
          _ = 2 * (M * p9) := by ring
      have hSp : S * (p9 + 1) = S * p9 + S := by ring
      dsimp [E]; omega
    have hEpos : 0 < E := by dsimp [E]; omega
    have hEmod : E % D = S % D := by
      rw [← hE_eq, Nat.add_mul_mod_self_left]
    by_cases hr0 : S % D = 0
    · simp only [hr0, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at h_e1
      have hDdvd : D ∣ E := Nat.dvd_of_mod_eq_zero (by omega)
      have hDle : D ≤ E := Nat.le_of_dvd hEpos hDdvd
      omega
    · have hr_f : (S % D == 0) = false := beq_eq_false_iff_ne.mpr hr0
      rw [hr_f] at h_e1
      simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h_e1
      have hle : E % D ≤ E := Nat.mod_le E D
      omega
  · have hk_ex : ∃ k, p9 = (p8 + 2) + 2 * k := by
      rcases hp8_odd with ⟨a, ha⟩
      rcases hp9_odd with ⟨b, hb⟩
      exact ⟨b - a - 1, by omega⟩
    rcases hk_ex with ⟨k, hk⟩
    have hsq_le : p9 * p9 ≤ p9 ^ e9 := by
      calc p9 * p9 = p9 ^ 2 := by ring
        _ ≤ p9 ^ e9 := Nat.pow_le_pow_right hp9_prime.pos he9_ge2
    have hsq_lt : M * (p9 * p9) < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_left M hsq_le) hbound
    rw [hk] at hsq_lt hDp9
    have hall := allOddP9_sound 500 (p8 + 2) k hsq_lt hDp9 h_e2
    rw [← hk] at hall
    have hpe2 : p9 * p9 = p9 ^ 2 := by ring
    have hps2 : p9 ^ 2 + p9 + 1 = powSum p9 2 := by simp [powSum]; ring
    rw [hpe2, hps2] at hall
    have hlim : p9 ^ e9 ≤ LIMIT / M := (Nat.le_div_iff_mul_le hMpos).mpr (by
      have : p9 ^ e9 * M = M * p9 ^ e9 := mul_comm _ _; omega)
    have hres := allPow_sound hp9_prime.pos 40 2 e9 he9_ge2 hlim hall
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at hres
    have h1 : 2 * M * p9 ^ e9 < S * powSum p9 e9 := by
      have : 2 * M * p9 ^ e9 = 2 * (M * p9 ^ e9) := by ring
      omega
    rcases hres with h | h
    · exact absurd h1 h
    · have : 2 * M * p9 ^ e9 = 2 * (M * p9 ^ e9) := by ring
      omega

private def primesP8 : List ℕ :=
  [41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139]

private lemma prime_mem_primesP8 {q : ℕ} (hq : q.Prime) (hlo : 37 < q) (hhi : q ≤ 148) :
    q ∈ primesP8 := by
  have hnd : ∀ d, 2 ≤ d → d ≤ 11 → q % d ≠ 0 := by
    intro d hd2 hd11 h0
    rcases hq.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  have hall : (List.range 149).all (fun x =>
      if 37 < x && x % 2 != 0 && x % 3 != 0 && x % 5 != 0 && x % 7 != 0 && x % 11 != 0
      then x ∈ primesP8 else true) = true := by decide +kernel
  have h1 := List.all_eq_true.mp hall q (List.mem_range.mpr (by omega))
  have hc : (decide (37 < q) && (q % 2 != 0) && (q % 3 != 0) &&
      (q % 5 != 0) && (q % 7 != 0) && (q % 11 != 0)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
    exact ⟨⟨⟨⟨⟨hlo, hnd 2 (by decide) (by decide)⟩, hnd 3 (by decide) (by decide)⟩,
      hnd 5 (by decide) (by decide)⟩, hnd 7 (by decide) (by decide)⟩, hnd 11 (by decide) (by decide)⟩
  rw [hc] at h1
  simpa using h1

private def checkN6 (n6 s6 : ℕ) : Bool :=
  if s6 % 27 == 0 || s6 % 13 == 0 || s6 % 19 == 0 || s6 % 23 == 0 ||
     s6 % 29 == 0 || s6 % 31 == 0 then true
  else if s6 * 37 * 41 * 43 ≤ 2 * n6 * 36 * 40 * 42 then true
  else
    ([37, 41] : List ℕ).all fun p7 =>
      if s6 % p7 == 0 then true
      else if s6 * p7 * (p7 + 2) * (p7 + 4) ≤ 2 * n6 * (p7 - 1) * (p7 + 1) * (p7 + 3) then true
      else
        allPow p7 (LIMIT / (n6 * (p7 + 2) * (p7 + 4))) (fun pe7 ps7 =>
          let n7 := n6 * pe7
          let s7 := s6 * ps7
          if s7 % 27 == 0 || s7 % 13 == 0 || s7 % 19 == 0 || s7 % 23 == 0 ||
             s7 % 29 == 0 || s7 % 31 == 0 || s7 % p7 == 0 then true
          else
            primesP8.all fun p8 =>
              if p8 ≤ p7 then true
              else if s7 % p8 == 0 then true
              else if s7 * p8 * (p8 + 2) ≤ 2 * n7 * (p8 - 1) * (p8 + 1) then true
              else
                allPow p8 (LIMIT / (n7 * (p8 + 2))) (fun pe8 ps8 =>
                  checkMS (n7 * pe8) (s7 * ps8) p7 p8) 15 p8 (p8 + 1)) 15 p7 (p7 + 1)

private def checkSmallE : Bool :=
  let maxN6 := LIMIT / (37 * 41 * 43)
  allPow 3 (maxN6 / (13 * 19 * 23 * 29 * 31)) (fun pe1 ps1 =>
    allPow 13 (maxN6 / (pe1 * 19 * 23 * 29 * 31)) (fun pe2 ps2 =>
      allPow 19 (maxN6 / (pe1 * pe2 * 23 * 29 * 31)) (fun pe3 ps3 =>
        allPow 23 (maxN6 / (pe1 * pe2 * pe3 * 29 * 31)) (fun pe4 ps4 =>
          allPow 29 (maxN6 / (pe1 * pe2 * pe3 * pe4 * 31)) (fun pe5 ps5 =>
            allPow 31 (maxN6 / (pe1 * pe2 * pe3 * pe4 * pe5)) (fun pe6 ps6 =>
              checkN6 (pe1 * pe2 * pe3 * pe4 * pe5 * pe6)
                (ps1 * ps2 * ps3 * ps4 * ps5 * ps6))
              15 31 32)
            15 29 30)
          15 23 24)
        15 19 20)
      20 13 14)
    45 27 40

private lemma checkSmallE_ok : checkSmallE = true := by decide +kernel

private lemma ratio_mul_3 {s n p7 e7 p8 e8 p9 e9 q7 q8 q9 : ℕ}
    (hp7 : p7.Prime) (hp8 : p8.Prime) (hp9 : p9.Prime)
    (hq7_2 : 2 ≤ q7) (hq7 : q7 ≤ p7)
    (hq8_2 : 2 ≤ q8) (hq8 : q8 ≤ p8)
    (hq9_2 : 2 ≤ q9) (hq9 : q9 ≤ p9)
    (hab : 2 * (n * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) < s * powSum p7 e7 * powSum p8 e8 * powSum p9 e9) :
    2 * n * (q7 - 1) * (q8 - 1) * (q9 - 1) < s * q7 * q8 * q9 := by
  have r7 := powSum_ratio_le (e := e7) hp7 hq7_2 hq7
  have r8 := powSum_ratio_le (e := e8) hp8 hq8_2 hq8
  have r9 := powSum_ratio_le (e := e9) hp9 hq9_2 hq9
  have hpos : 0 < (q7 - 1) * (q8 - 1) * (q9 - 1) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hlt : 2 * n * (q7 - 1) * (q8 - 1) * (q9 - 1) * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9) <
      s * q7 * q8 * q9 * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9) := by
    calc 2 * n * (q7 - 1) * (q8 - 1) * (q9 - 1) * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9)
        = 2 * (n * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) * ((q7 - 1) * (q8 - 1) * (q9 - 1)) := by ring
      _ < (s * powSum p7 e7 * powSum p8 e8 * powSum p9 e9) * ((q7 - 1) * (q8 - 1) * (q9 - 1)) :=
          Nat.mul_lt_mul_of_pos_right hab hpos
      _ = s * ((powSum p7 e7 * (q7 - 1)) * (powSum p8 e8 * (q8 - 1)) * (powSum p9 e9 * (q9 - 1))) := by ring
      _ ≤ s * ((p7 ^ e7 * q7) * (p8 ^ e8 * q8) * (p9 ^ e9 * q9)) :=
          Nat.mul_le_mul_left s (Nat.mul_le_mul (Nat.mul_le_mul r7 r8) r9)
      _ = s * q7 * q8 * q9 * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9) := by ring
  exact Nat.lt_of_mul_lt_mul_right hlt

private lemma ratio_mul_2 {s n p8 e8 p9 e9 q8 q9 : ℕ}
    (hp8 : p8.Prime) (hp9 : p9.Prime)
    (hq8_2 : 2 ≤ q8) (hq8 : q8 ≤ p8)
    (hq9_2 : 2 ≤ q9) (hq9 : q9 ≤ p9)
    (hab : 2 * (n * p8 ^ e8 * p9 ^ e9) < s * powSum p8 e8 * powSum p9 e9) :
    2 * n * (q8 - 1) * (q9 - 1) < s * q8 * q9 := by
  have r8 := powSum_ratio_le (e := e8) hp8 hq8_2 hq8
  have r9 := powSum_ratio_le (e := e9) hp9 hq9_2 hq9
  have hpos : 0 < (q8 - 1) * (q9 - 1) := Nat.mul_pos (by omega) (by omega)
  have hlt : 2 * n * (q8 - 1) * (q9 - 1) * (p8 ^ e8 * p9 ^ e9) <
      s * q8 * q9 * (p8 ^ e8 * p9 ^ e9) := by
    calc 2 * n * (q8 - 1) * (q9 - 1) * (p8 ^ e8 * p9 ^ e9)
        = 2 * (n * p8 ^ e8 * p9 ^ e9) * ((q8 - 1) * (q9 - 1)) := by ring
      _ < (s * powSum p8 e8 * powSum p9 e9) * ((q8 - 1) * (q9 - 1)) :=
          Nat.mul_lt_mul_of_pos_right hab hpos
      _ = s * ((powSum p8 e8 * (q8 - 1)) * (powSum p9 e9 * (q9 - 1))) := by ring
      _ ≤ s * ((p8 ^ e8 * q8) * (p9 ^ e9 * q9)) :=
          Nat.mul_le_mul_left s (Nat.mul_le_mul r8 r9)
      _ = s * q8 * q9 * (p8 ^ e8 * p9 ^ e9) := by ring
  exact Nat.lt_of_mul_lt_mul_right hlt

private lemma small_E_impossible {e1 e2 e3 e4 e5 e6 p7 e7 p8 e8 p9 e9 : ℕ}
    (he1 : 3 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hp7 : p7.Prime) (hp7_mem : p7 = 37 ∨ p7 = 41) (he7 : 1 ≤ e7)
    (hp8 : p8.Prime) (hp8_odd : Odd p8) (h78 : p7 + 2 ≤ p8) (hp8_le : p8 ≤ 148) (he8 : 1 ≤ e8)
    (hp9 : p9.Prime) (hp9_odd : Odd p9) (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hbound : 3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 < LIMIT)
    (hdefM : powSum 3 e1 * powSum 13 e2 * powSum 19 e3 * powSum 23 e4 * powSum 29 e5 * powSum 31 e6 *
        powSum p7 e7 * powSum p8 e8 <
      2 * (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 * p7 ^ e7 * p8 ^ e8))
    (hab : 2 * (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) <
      powSum 3 e1 * powSum 13 e2 * powSum 19 e3 * powSum 23 e4 * powSum 29 e5 * powSum 31 e6 *
        powSum p7 e7 * powSum p8 e8 * powSum p9 e9)
    (hnd : ∀ q ∈ [27, 13, 19, 23, 29, 31, p7, p8],
      ¬ q ∣ (powSum 3 e1 * powSum 13 e2 * powSum 19 e3 * powSum 23 e4 * powSum 29 e5 * powSum 31 e6 *
        powSum p7 e7 * powSum p8 e8)) :
    39 ≤ powSum 3 e1 * powSum 13 e2 * powSum 19 e3 * powSum 23 e4 * powSum 29 e5 * powSum 31 e6 *
        powSum p7 e7 * powSum p8 e8 * powSum p9 e9 -
      2 * (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) := by
  set n6 := 3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6
  set s6 := powSum 3 e1 * powSum 13 e2 * powSum 19 e3 * powSum 23 e4 * powSum 29 e5 * powSum 31 e6
  set n7 := n6 * p7 ^ e7
  set s7 := s6 * powSum p7 e7
  set M := n7 * p8 ^ e8
  set S := s7 * powSum p8 e8
  have hp8_ge41 : 41 ≤ p8 := by
    rcases hp7_mem with rfl | rfl
    · by_contra hlt
      have h39 : p8 = 39 := by rcases hp8_odd with ⟨k, hk⟩; omega
      rw [h39] at hp8
      rcases hp8.eq_one_or_self_of_dvd 3 ⟨13, rfl⟩ with h | h <;> omega
    · omega
  have hp7_ge37 : 37 ≤ p7 := by rcases hp7_mem with rfl | rfl <;> omega
  have hp9_ge43 : 43 ≤ p9 := by omega
  have hpe7_ge : p7 ≤ p7 ^ e7 := le_trans (by simp) (Nat.pow_le_pow_right hp7.pos he7)
  have hpe8_ge : p8 ≤ p8 ^ e8 := le_trans (by simp) (Nat.pow_le_pow_right hp8.pos he8)
  have hpe9_ge : p9 ≤ p9 ^ e9 := le_trans (by simp) (Nat.pow_le_pow_right hp9.pos he9)
  have hn6_le : n6 ≤ LIMIT / (37 * 41 * 43) := by
    rw [Nat.le_div_iff_mul_le (by decide)]
    have hmul : n6 * (37 * 41 * 43) ≤ n6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 := by
      have h1 : 37 * 41 * 43 ≤ p7 ^ e7 * p8 ^ e8 * p9 ^ e9 :=
        Nat.mul_le_mul (Nat.mul_le_mul (le_trans hp7_ge37 hpe7_ge) (le_trans hp8_ge41 hpe8_ge))
          (le_trans hp9_ge43 hpe9_ge)
      calc n6 * (37 * 41 * 43) ≤ n6 * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9) := Nat.mul_le_mul_left n6 h1
        _ = n6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 := by ring
    exact le_of_lt (lt_of_le_of_lt hmul hbound)
  set maxN6 := LIMIT / (37 * 41 * 43)
  have h13_le : 13 ≤ 13 ^ e2 := le_trans (by simp) (Nat.pow_le_pow_right (by decide) he2)
  have h19_le : 19 ≤ 19 ^ e3 := le_trans (by simp) (Nat.pow_le_pow_right (by decide) he3)
  have h23_le : 23 ≤ 23 ^ e4 := le_trans (by simp) (Nat.pow_le_pow_right (by decide) he4)
  have h29_le : 29 ≤ 29 ^ e5 := le_trans (by simp) (Nat.pow_le_pow_right (by decide) he5)
  have h31_le : 31 ≤ 31 ^ e6 := le_trans (by simp) (Nat.pow_le_pow_right (by decide) he6)
  have h1 := checkSmallE_ok
  dsimp only [checkSmallE] at h1
  have hb1 : 3 ^ e1 ≤ maxN6 / (13 * 19 * 23 * 29 * 31) := by
    rw [Nat.le_div_iff_mul_le (by decide)]
    have : 3 ^ e1 * (13 * 19 * 23 * 29 * 31) ≤ n6 := by
      dsimp [n6]
      calc 3 ^ e1 * (13 * 19 * 23 * 29 * 31)
          = 3 ^ e1 * 13 * 19 * 23 * 29 * 31 := by ring
        _ ≤ 3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul_left _ h13_le) h19_le) h23_le) h29_le) h31_le
    exact le_trans this hn6_le
  have h2 := allPow_sound (by decide : 1 ≤ 3) 45 3 e1 he1 hb1 h1
  have hb2 : 13 ^ e2 ≤ maxN6 / (3 ^ e1 * 19 * 23 * 29 * 31) := by
    rw [Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (pow_pos (by decide) e1) (by decide)) (by decide)) (by decide)) (by decide))]
    have : 13 ^ e2 * (3 ^ e1 * 19 * 23 * 29 * 31) ≤ n6 := by
      dsimp [n6]
      calc 13 ^ e2 * (3 ^ e1 * 19 * 23 * 29 * 31)
          = 3 ^ e1 * 13 ^ e2 * 19 * 23 * 29 * 31 := by ring
        _ ≤ 3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul_left _ h19_le) h23_le) h29_le) h31_le
    exact le_trans this hn6_le
  have h3 := allPow_sound (by decide : 1 ≤ 13) 20 1 e2 he2 hb2 h2
  have hb3 : 19 ^ e3 ≤ maxN6 / (3 ^ e1 * 13 ^ e2 * 23 * 29 * 31) := by
    rw [Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (pow_pos (by decide) e1) (pow_pos (by decide) e2)) (by decide)) (by decide)) (by decide))]
    have : 19 ^ e3 * (3 ^ e1 * 13 ^ e2 * 23 * 29 * 31) ≤ n6 := by
      dsimp [n6]
      calc 19 ^ e3 * (3 ^ e1 * 13 ^ e2 * 23 * 29 * 31)
          = 3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 * 29 * 31 := by ring
        _ ≤ 3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h23_le) h29_le) h31_le
    exact le_trans this hn6_le
  have h4 := allPow_sound (by decide : 1 ≤ 19) 15 1 e3 he3 hb3 h3
  have hb4 : 23 ^ e4 ≤ maxN6 / (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 29 * 31) := by
    rw [Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (pow_pos (by decide) e1) (pow_pos (by decide) e2)) (pow_pos (by decide) e3)) (by decide)) (by decide))]
    have : 23 ^ e4 * (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 29 * 31) ≤ n6 := by
      dsimp [n6]
      calc 23 ^ e4 * (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 29 * 31)
          = 3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 * 31 := by ring
        _ ≤ 3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ h29_le) h31_le
    exact le_trans this hn6_le
  have h5 := allPow_sound (by decide : 1 ≤ 23) 15 1 e4 he4 hb4 h4
  have hb5 : 29 ^ e5 ≤ maxN6 / (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 31) := by
    rw [Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (pow_pos (by decide) e1) (pow_pos (by decide) e2)) (pow_pos (by decide) e3))
      (pow_pos (by decide) e4)) (by decide))]
    have : 29 ^ e5 * (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 31) ≤ n6 := by
      dsimp [n6]
      calc 29 ^ e5 * (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 31)
          = 3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 := by ring
        _ ≤ 3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 :=
            Nat.mul_le_mul_left _ h31_le
    exact le_trans this hn6_le
  have h6 := allPow_sound (by decide : 1 ≤ 29) 15 1 e5 he5 hb5 h5
  have hb6 : 31 ^ e6 ≤ maxN6 / (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5) := by
    rw [Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (pow_pos (by decide) e1) (pow_pos (by decide) e2)) (pow_pos (by decide) e3))
      (pow_pos (by decide) e4)) (pow_pos (by decide) e5))]
    have : 31 ^ e6 * (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5) = n6 := by dsimp [n6]; ring
    rw [this]; exact hn6_le
  have h7 : checkN6 n6 s6 = true := allPow_sound (by decide : 1 ≤ 31) 15 1 e6 he6 hb6 h6
  have hnd_S : ∀ q ∈ [27, 13, 19, 23, 29, 31, p7, p8], S % q ≠ 0 :=
    fun q hq h0 => hnd q hq (Nat.dvd_of_mod_eq_zero h0)
  have hnd_s7 : ∀ q ∈ [27, 13, 19, 23, 29, 31, p7, p8], s7 % q ≠ 0 :=
    fun q hq h0 => hnd q hq (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h0) _)
  have hnd_s6 : ∀ q ∈ [27, 13, 19, 23, 29, 31, p7, p8], s6 % q ≠ 0 :=
    fun q hq h0 => hnd q hq (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h0) _) _)
  have hc_s6_nd : (s6 % 27 == 0 || s6 % 13 == 0 || s6 % 19 == 0 || s6 % 23 == 0 ||
      s6 % 29 == 0 || s6 % 31 == 0) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨⟨⟨⟨⟨hnd_s6 27 (by simp), hnd_s6 13 (by simp)⟩, hnd_s6 19 (by simp)⟩,
      hnd_s6 23 (by simp)⟩, hnd_s6 29 (by simp)⟩, hnd_s6 31 (by simp)⟩
  have hrat6 : 2 * n6 * 36 * 40 * 42 < s6 * 37 * 41 * 43 :=
    ratio_mul_3 hp7 hp8 hp9 (by decide) hp7_ge37 (by decide) hp8_ge41 (by decide) hp9_ge43 hab
  dsimp only [checkN6] at h7
  rw [hc_s6_nd] at h7
  simp only [Bool.false_eq_true, ↓reduceIte] at h7
  have hnot_r6 : ¬ (s6 * 37 * 41 * 43 ≤ 2 * n6 * 36 * 40 * 42) := by omega
  rw [if_neg hnot_r6] at h7
  have hp7_in : p7 ∈ ([37, 41] : List ℕ) := by rcases hp7_mem with rfl | rfl <;> simp
  have h8 := List.all_eq_true.mp h7 p7 hp7_in
  have hc_p7_nd : (s6 % p7 == 0) = false := beq_eq_false_iff_ne.mpr (hnd_s6 p7 (by simp))
  have hrat7 : 2 * n6 * (p7 - 1) * (p7 + 1) * (p7 + 3) < s6 * p7 * (p7 + 2) * (p7 + 4) := by
    have h := ratio_mul_3 (q7 := p7) (q8 := p7 + 2) (q9 := p7 + 4)
      hp7 hp8 hp9 hp7.two_le (le_refl p7) (by omega) h78 (by omega) (by omega) hab
    have heq1 : p7 + 2 - 1 = p7 + 1 := by omega
    have heq2 : p7 + 4 - 1 = p7 + 3 := by omega
    rwa [heq1, heq2] at h
  have hnot_r7 : ¬ (s6 * p7 * (p7 + 2) * (p7 + 4) ≤ 2 * n6 * (p7 - 1) * (p7 + 1) * (p7 + 3)) := by omega
  simp only [hc_p7_nd, Bool.false_eq_true, ↓reduceIte, hnot_r7] at h8
  have hn6_pos : 0 < n6 := by
    dsimp [n6]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (pow_pos (by decide) e1) (pow_pos (by decide) e2)) (pow_pos (by decide) e3))
      (pow_pos (by decide) e4)) (pow_pos (by decide) e5)) (pow_pos (by decide) e6)
  have hb7 : p7 ^ e7 ≤ LIMIT / (n6 * (p7 + 2) * (p7 + 4)) := by
    rw [Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.mul_pos hn6_pos (by omega)) (by omega))]
    have hmul : p7 ^ e7 * (n6 * (p7 + 2) * (p7 + 4)) ≤ n6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 := by
      have h1 : (p7 + 2) * (p7 + 4) ≤ p8 ^ e8 * p9 ^ e9 :=
        Nat.mul_le_mul (le_trans h78 hpe8_ge) (le_trans (by omega) hpe9_ge)
      calc p7 ^ e7 * (n6 * (p7 + 2) * (p7 + 4))
          = (n6 * p7 ^ e7) * ((p7 + 2) * (p7 + 4)) := by ring
        _ ≤ (n6 * p7 ^ e7) * (p8 ^ e8 * p9 ^ e9) := Nat.mul_le_mul_left _ h1
        _ = n6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 := by ring
    exact le_of_lt (lt_of_le_of_lt hmul hbound)
  have h9 := allPow_sound hp7.pos 15 1 e7 he7 hb7 (by simpa [pow_one, powSum] using h8)
  have h9' : (primesP8.all fun p8 =>
      if p8 ≤ p7 then true
      else if s7 % p8 == 0 then true
      else if s7 * p8 * (p8 + 2) ≤ 2 * n7 * (p8 - 1) * (p8 + 1) then true
      else allPow p8 (LIMIT / (n7 * (p8 + 2))) (fun pe8 ps8 =>
        checkMS (n7 * pe8) (s7 * ps8) p7 p8) 15 p8 (p8 + 1)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h9
    rcases h9 with ((((((h | h) | h) | h) | h) | h) | h) | h
    · exact absurd h (hnd_s7 27 (by simp))
    · exact absurd h (hnd_s7 13 (by simp))
    · exact absurd h (hnd_s7 19 (by simp))
    · exact absurd h (hnd_s7 23 (by simp))
    · exact absurd h (hnd_s7 29 (by simp))
    · exact absurd h (hnd_s7 31 (by simp))
    · exact absurd h (hnd_s7 p7 (by simp))
    · simpa only [Bool.if_true_left, beq_iff_eq] using h
  have hp8_in : p8 ∈ primesP8 := prime_mem_primesP8 hp8 (by omega) hp8_le
  have h10 := List.all_eq_true.mp h9' p8 hp8_in
  have hnot_le78 : ¬ (p8 ≤ p7) := by omega
  have hc_p8_nd : (s7 % p8 == 0) = false := beq_eq_false_iff_ne.mpr (hnd_s7 p8 (by simp))
  have hrat8 : 2 * n7 * (p8 - 1) * (p8 + 1) < s7 * p8 * (p8 + 2) := by
    have h := ratio_mul_2 (q8 := p8) (q9 := p8 + 2) hp8 hp9 hp8.two_le (le_refl p8) (by omega) h89 hab
    have heq : p8 + 2 - 1 = p8 + 1 := by omega
    rwa [heq] at h
  have hnot_r8 : ¬ (s7 * p8 * (p8 + 2) ≤ 2 * n7 * (p8 - 1) * (p8 + 1)) := by omega
  simp only [hnot_le78, hc_p8_nd, Bool.false_eq_true, ↓reduceIte, hnot_r8] at h10
  have hn7_pos : 0 < n7 := Nat.mul_pos hn6_pos (pow_pos hp7.pos e7)
  have hb8 : p8 ^ e8 ≤ LIMIT / (n7 * (p8 + 2)) := by
    rw [Nat.le_div_iff_mul_le (Nat.mul_pos hn7_pos (by omega))]
    have hmul : p8 ^ e8 * (n7 * (p8 + 2)) ≤ n7 * p8 ^ e8 * p9 ^ e9 := by
      calc p8 ^ e8 * (n7 * (p8 + 2)) = (n7 * p8 ^ e8) * (p8 + 2) := by ring
        _ ≤ (n7 * p8 ^ e8) * p9 ^ e9 := Nat.mul_le_mul_left _ (le_trans h89 hpe9_ge)
    exact le_of_lt (lt_of_le_of_lt hmul hbound)
  have h11 : checkMS M S p7 p8 = true :=
    allPow_sound hp8.pos 15 1 e8 he8 hb8 (by simpa [pow_one, powSum] using h10)
  have hMpos : 0 < M := Nat.mul_pos hn7_pos (pow_pos hp8.pos e8)
  exact checkMS_sound hMpos hdefM hp8_odd hp9 hp9_odd h89 he9 hbound hab
    (hnd_S 27 (by simp)) (hnd_S 13 (by simp)) (hnd_S 19 (by simp)) (hnd_S 23 (by simp))
    (hnd_S 29 (by simp)) (hnd_S 31 (by simp)) (hnd_S p7 (by simp)) (hnd_S p8 (by simp)) h11

/- ### Part 5: Abundancy upper bounds and main theorem -/

private lemma aux_bounds {e1 e2 e3 e4 e5 e6 p7 e7 p8 e8 p9 e9 : ℕ}
    (hp7 : p7.Prime) (hp8 : p8.Prime) (hp9 : p9.Prime)
    (hp7_ge : 37 ≤ p7) (hp8_ge : 41 ≤ p8) (h89 : p8 + 2 ≤ p9)
    (hab : 2 * (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) <
           powSum 3 e1 * powSum 13 e2 * powSum 19 e3 * powSum 23 e4 * powSum 29 e5 * powSum 31 e6 *
             powSum p7 e7 * powSum p8 e8 * powSum p9 e9) :
    p8 ≤ 148 ∧
      10 * (powSum 3 e1 * powSum 13 e2 * powSum 19 e3 * powSum 23 e4 * powSum 29 e5 * powSum 31 e6 *
             powSum p7 e7 * powSum p8 e8 * powSum p9 e9) <
      21 * (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) := by
  have r1 := powSum_ratio_le (e := e1) (by decide : Nat.Prime 3) (by decide) (le_refl 3)
  have r2 := powSum_ratio_le (e := e2) (by decide : Nat.Prime 13) (by decide) (le_refl 13)
  have r3 := powSum_ratio_le (e := e3) (by decide : Nat.Prime 19) (by decide) (le_refl 19)
  have r4 := powSum_ratio_le (e := e4) (by decide : Nat.Prime 23) (by decide) (le_refl 23)
  have r5 := powSum_ratio_le (e := e5) (by decide : Nat.Prime 29) (by decide) (le_refl 29)
  have r6 := powSum_ratio_le (e := e6) (by decide : Nat.Prime 31) (by decide) (le_refl 31)
  have r7 := powSum_ratio_le (e := e7) hp7 (by decide) hp7_ge
  set P := 3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9
  set S := powSum 3 e1 * powSum 13 e2 * powSum 19 e3 * powSum 23 e4 * powSum 29 e5 * powSum 31 e6 *
      powSum p7 e7 * powSum p8 e8 * powSum p9 e9
  have hmul_gen : ∀ q8 q9, 2 ≤ q8 → q8 ≤ p8 → 2 ≤ q9 → q9 ≤ p9 →
      S * (2 * 12 * 18 * 22 * 28 * 30 * 36 * (q8 - 1) * (q9 - 1)) ≤
      P * (3 * 13 * 19 * 23 * 29 * 31 * 37 * q8 * q9) := by
    intro q8 q9 hq8_2 hq8 hq9_2 hq9
    have r8 := powSum_ratio_le (e := e8) hp8 hq8_2 hq8
    have r9 := powSum_ratio_le (e := e9) hp9 hq9_2 hq9
    have h14 := Nat.mul_le_mul (Nat.mul_le_mul r1 r2) (Nat.mul_le_mul r3 r4)
    have h57 := Nat.mul_le_mul (Nat.mul_le_mul r5 r6) r7
    have h89' := Nat.mul_le_mul r8 r9
    have hc := Nat.mul_le_mul (Nat.mul_le_mul h14 h57) h89'
    calc S * (2 * 12 * 18 * 22 * 28 * 30 * 36 * (q8 - 1) * (q9 - 1))
        = ((((powSum 3 e1 * (3 - 1)) * (powSum 13 e2 * (13 - 1))) *
            ((powSum 19 e3 * (19 - 1)) * (powSum 23 e4 * (23 - 1)))) *
           (((powSum 29 e5 * (29 - 1)) * (powSum 31 e6 * (31 - 1))) *
            (powSum p7 e7 * (37 - 1)))) *
          ((powSum p8 e8 * (q8 - 1)) * (powSum p9 e9 * (q9 - 1))) := by dsimp [S]; ring
      _ ≤ ((((3 ^ e1 * 3) * (13 ^ e2 * 13)) * ((19 ^ e3 * 19) * (23 ^ e4 * 23))) *
           (((29 ^ e5 * 29) * (31 ^ e6 * 31)) * (p7 ^ e7 * 37))) *
          ((p8 ^ e8 * q8) * (p9 ^ e9 * q9)) := hc
      _ = P * (3 * 13 * 19 * 23 * 29 * 31 * 37 * q8 * q9) := by dsimp [P]; ring
  have hp8_le : p8 ≤ 148 := by
    by_contra! hgt
    have hle := hmul_gen 149 151 (by decide) (by omega) (by decide) (by omega)
    have hnum : 3 * 13 * 19 * 23 * 29 * 31 * 37 * 149 * 151 ≤
        2 * (2 * 12 * 18 * 22 * 28 * 30 * 36 * (149 - 1) * (151 - 1)) := by decide
    have hcontra : S * (2 * 12 * 18 * 22 * 28 * 30 * 36 * (149 - 1) * (151 - 1)) ≤
        (2 * P) * (2 * 12 * 18 * 22 * 28 * 30 * 36 * (149 - 1) * (151 - 1)) := by
      calc _ ≤ P * (3 * 13 * 19 * 23 * 29 * 31 * 37 * 149 * 151) := hle
        _ ≤ P * (2 * (2 * 12 * 18 * 22 * 28 * 30 * 36 * (149 - 1) * (151 - 1))) := Nat.mul_le_mul_left P hnum
        _ = (2 * P) * (2 * 12 * 18 * 22 * 28 * 30 * 36 * (149 - 1) * (151 - 1)) := by ring
    have := Nat.le_of_mul_le_mul_right hcontra (by decide)
    omega
  have h10 : 10 * S < 21 * P := by
    have hle := hmul_gen 41 43 (by decide) hp8_ge (by decide) (by omega)
    have hnum : 10 * (3 * 13 * 19 * 23 * 29 * 31 * 37 * 41 * 43) <
        21 * (2 * 12 * 18 * 22 * 28 * 30 * 36 * (41 - 1) * (43 - 1)) := by decide
    have hPpos : 0 < P := by
      dsimp [P]
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
        (Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) e1) (pow_pos (by decide) e2))
        (pow_pos (by decide) e3)) (pow_pos (by decide) e4)) (pow_pos (by decide) e5))
        (pow_pos (by decide) e6)) (pow_pos hp7.pos e7)) (pow_pos hp8.pos e8)) (pow_pos hp9.pos e9)
    have hlt : 10 * S * (2 * 12 * 18 * 22 * 28 * 30 * 36 * (41 - 1) * (43 - 1)) <
        21 * P * (2 * 12 * 18 * 22 * 28 * 30 * 36 * (41 - 1) * (43 - 1)) := by
      calc 10 * S * (2 * 12 * 18 * 22 * 28 * 30 * 36 * (41 - 1) * (43 - 1))
          = 10 * (S * (2 * 12 * 18 * 22 * 28 * 30 * 36 * (41 - 1) * (43 - 1))) := by ring
        _ ≤ 10 * (P * (3 * 13 * 19 * 23 * 29 * 31 * 37 * 41 * 43)) := Nat.mul_le_mul_left 10 hle
        _ = P * (10 * (3 * 13 * 19 * 23 * 29 * 31 * 37 * 41 * 43)) := by ring
        _ < P * (21 * (2 * 12 * 18 * 22 * 28 * 30 * 36 * (41 - 1) * (43 - 1))) := Nat.mul_lt_mul_of_pos_left hnum hPpos
        _ = 21 * P * (2 * 12 * 18 * 22 * 28 * 30 * 36 * (41 - 1) * (43 - 1)) := by ring
    exact Nat.lt_of_mul_lt_mul_right hlt
  exact ⟨hp8_le, h10⟩

private lemma covers_M_from_39 {e1 e2 e3 e4 e5 e6 p7 e7 p8 e8 : ℕ}
    (he1 : 3 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (_he5 : 1 ≤ e5) (_he6 : 1 ≤ e6)
    (hp7 : p7.Prime) (hp7_mem : p7 = 37 ∨ p7 = 41) (_he7 : 1 ≤ e7)
    (hp8 : p8.Prime) (h78 : p7 + 2 ≤ p8) (hp8_le : p8 ≤ 148) (_he8 : 1 ≤ e8) :
    ∃ SA8, 115374 ≤ SA8 ∧
      3 * (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 * p7 ^ e7 * p8 ^ e8) ≤ 4 * SA8 ∧
      Covers (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 * p7 ^ e7 * p8 ^ e8) 39 SA8 := by
  have cop_p : ∀ q r : ℕ, q.Prime → r.Prime → q ≠ r → q.Coprime r :=
    fun q r hq hr hne => hq.coprime_iff_not_dvd.mpr fun hd => hne ((Nat.prime_dvd_prime_iff_eq hq hr).mp hd)
  have hp3 : Nat.Prime 3 := by decide
  have hp13 : Nat.Prime 13 := by decide
  have hp19 : Nat.Prime 19 := by decide
  have hp23 : Nat.Prime 23 := by decide
  have hp29 : Nat.Prime 29 := by decide
  have hp31 : Nat.Prime 31 := by decide
  have hp7_ge37 : 37 ≤ p7 := by rcases hp7_mem with rfl | rfl <;> omega
  have hcop_base : ∀ q, q.Prime → 31 < q → (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6).Coprime q := by
    intro q hq hq31
    exact ((((((cop_p 3 q hp3 hq (by omega)).pow_left e1).mul_left ((cop_p 13 q hp13 hq (by omega)).pow_left e2)).mul_left
      ((cop_p 19 q hp19 hq (by omega)).pow_left e3)).mul_left ((cop_p 23 q hp23 hq (by omega)).pow_left e4)).mul_left
      ((cop_p 29 q hp29 hq (by omega)).pow_left e5)).mul_left ((cop_p 31 q hp31 hq (by omega)).pow_left e6)
  have hcov0 : Covers ((13 * 19 * 23) * 3 ^ 3) 39 115374 := by
    have : (13 * 19 * 23) * 3 ^ 3 = 153387 := by decide
    rw [this]; exact base_covers_153387
  have hcov1 : Covers (3 ^ e1 * 13 ^ 1 * 19 * 23) 39 (3 ^ (e1 - 3) * 115374) := by
    have h := mul_lift_iter (by decide : 13 * 19 * 23 ≠ 0) hp3 (by decide) resCovers_3 (by decide) hcov0 (e1 - 3)
    have h3e : 3 + (e1 - 3) = e1 := by omega
    rw [h3e] at h
    have heq : (13 * 19 * 23) * 3 ^ e1 = 3 ^ e1 * 13 ^ 1 * 19 * 23 := by ring
    rwa [heq] at h
  have hne1 : 3 ^ e1 * 19 * 23 ≠ 0 := by positivity
  have hcop1_13 : (3 ^ e1 * 19 * 23).Coprime 13 :=
    (((cop_p 3 13 hp3 hp13 (by decide)).pow_left e1).mul_left (cop_p 19 13 hp19 hp13 (by decide))).mul_left
      (cop_p 23 13 hp23 hp13 (by decide))
  have hrc13 : ResCovers (3 ^ e1 * 19 * 23) 13 47 := by
    have hdvd : 27 * 19 * 23 ∣ 3 ^ e1 * 19 * 23 := by
      refine ⟨3 ^ (e1 - 3), ?_⟩
      have : 3 ^ e1 = 27 * 3 ^ (e1 - 3) := by
        calc 3 ^ e1 = 3 ^ (3 + (e1 - 3)) := by congr 1; omega
          _ = 27 * 3 ^ (e1 - 3) := by ring
      rw [this]; ring
    exact resCovers_mono_dvd hne1 hdvd resCovers_13
  have hU1_ge : 115374 ≤ 3 ^ (e1 - 3) * 115374 := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
  have hcov2 : Covers (3 ^ e1 * 13 ^ e2 * 19 ^ 1 * 23) 39 (13 ^ (e2 - 1) * (3 ^ (e1 - 3) * 115374)) := by
    have hcov1' : Covers ((3 ^ e1 * 19 * 23) * 13 ^ 1) 39 (3 ^ (e1 - 3) * 115374) := by
      have : (3 ^ e1 * 19 * 23) * 13 ^ 1 = 3 ^ e1 * 13 ^ 1 * 19 * 23 := by ring
      rwa [this]
    have h := mul_lift_iter hne1 hp13 hcop1_13 hrc13 (by omega) hcov1' (e2 - 1)
    have he : 1 + (e2 - 1) = e2 := by omega
    rw [he] at h
    have heq : (3 ^ e1 * 19 * 23) * 13 ^ e2 = 3 ^ e1 * 13 ^ e2 * 19 ^ 1 * 23 := by ring
    rwa [heq] at h
  have hne2 : 3 ^ e1 * 13 ^ e2 * 23 ≠ 0 := by positivity
  have hcop2_19 : (3 ^ e1 * 13 ^ e2 * 23).Coprime 19 :=
    (((cop_p 3 19 hp3 hp19 (by decide)).pow_left e1).mul_left ((cop_p 13 19 hp13 hp19 (by decide)).pow_left e2)).mul_left
      (cop_p 23 19 hp23 hp19 (by decide))
  have hrc19 : ResCovers (3 ^ e1 * 13 ^ e2 * 23) 19 53 := by
    have hdvd : 27 * 13 * 23 ∣ 3 ^ e1 * 13 ^ e2 * 23 := by
      refine ⟨3 ^ (e1 - 3) * 13 ^ (e2 - 1), ?_⟩
      have h1 : 3 ^ e1 = 27 * 3 ^ (e1 - 3) := by
        calc 3 ^ e1 = 3 ^ (3 + (e1 - 3)) := by congr 1; omega
          _ = 27 * 3 ^ (e1 - 3) := by ring
      have h2 : 13 ^ e2 = 13 * 13 ^ (e2 - 1) := by
        calc 13 ^ e2 = 13 ^ (1 + (e2 - 1)) := by congr 1; omega
          _ = 13 * 13 ^ (e2 - 1) := by ring
      rw [h1, h2]; ring
    exact resCovers_mono_dvd hne2 hdvd resCovers_19
  have hU2_ge : 115374 ≤ 13 ^ (e2 - 1) * (3 ^ (e1 - 3) * 115374) :=
    le_trans hU1_ge (Nat.le_mul_of_pos_left _ (pow_pos (by decide) _))
  have hcov3 : Covers (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ 1) 39
      (19 ^ (e3 - 1) * (13 ^ (e2 - 1) * (3 ^ (e1 - 3) * 115374))) := by
    have hcov2' : Covers ((3 ^ e1 * 13 ^ e2 * 23) * 19 ^ 1) 39 (13 ^ (e2 - 1) * (3 ^ (e1 - 3) * 115374)) := by
      have : (3 ^ e1 * 13 ^ e2 * 23) * 19 ^ 1 = 3 ^ e1 * 13 ^ e2 * 19 ^ 1 * 23 := by ring
      rwa [this]
    have h := mul_lift_iter hne2 hp19 hcop2_19 hrc19 (by omega) hcov2' (e3 - 1)
    have he : 1 + (e3 - 1) = e3 := by omega
    rw [he] at h
    have heq : (3 ^ e1 * 13 ^ e2 * 23) * 19 ^ e3 = 3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ 1 := by ring
    rwa [heq] at h
  have hne3 : 3 ^ e1 * 13 ^ e2 * 19 ^ e3 ≠ 0 := by positivity
  have hcop3_23 : (3 ^ e1 * 13 ^ e2 * 19 ^ e3).Coprime 23 :=
    (((cop_p 3 23 hp3 hp23 (by decide)).pow_left e1).mul_left ((cop_p 13 23 hp13 hp23 (by decide)).pow_left e2)).mul_left
      ((cop_p 19 23 hp19 hp23 (by decide)).pow_left e3)
  have hrc23 : ResCovers (3 ^ e1 * 13 ^ e2 * 19 ^ e3) 23 61 := by
    have hdvd : 27 * 13 * 19 ∣ 3 ^ e1 * 13 ^ e2 * 19 ^ e3 := by
      refine ⟨3 ^ (e1 - 3) * 13 ^ (e2 - 1) * 19 ^ (e3 - 1), ?_⟩
      have h1 : 3 ^ e1 = 27 * 3 ^ (e1 - 3) := by
        calc 3 ^ e1 = 3 ^ (3 + (e1 - 3)) := by congr 1; omega
          _ = 27 * 3 ^ (e1 - 3) := by ring
      have h2 : 13 ^ e2 = 13 * 13 ^ (e2 - 1) := by
        calc 13 ^ e2 = 13 ^ (1 + (e2 - 1)) := by congr 1; omega
          _ = 13 * 13 ^ (e2 - 1) := by ring
      have h3 : 19 ^ e3 = 19 * 19 ^ (e3 - 1) := by
        calc 19 ^ e3 = 19 ^ (1 + (e3 - 1)) := by congr 1; omega
          _ = 19 * 19 ^ (e3 - 1) := by ring
      rw [h1, h2, h3]; ring
    exact resCovers_mono_dvd hne3 hdvd resCovers_23
  have hU3_ge : 115374 ≤ 19 ^ (e3 - 1) * (13 ^ (e2 - 1) * (3 ^ (e1 - 3) * 115374)) :=
    le_trans hU2_ge (Nat.le_mul_of_pos_left _ (pow_pos (by decide) _))
  set SA4 := 23 ^ (e4 - 1) * (19 ^ (e3 - 1) * (13 ^ (e2 - 1) * (3 ^ (e1 - 3) * 115374)))
  have hcov4 : Covers (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4) 39 SA4 := by
    have h := mul_lift_iter hne3 hp23 hcop3_23 hrc23 (by omega) hcov3 (e4 - 1)
    have he : 1 + (e4 - 1) = e4 := by omega
    rwa [he] at h
  have hSA4_ge : 115374 ≤ SA4 := le_trans hU3_ge (Nat.le_mul_of_pos_left _ (pow_pos (by decide) _))
  have hne4 : 3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 ≠ 0 := by positivity
  have hcop4_29 : (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4).Coprime 29 :=
    ((((cop_p 3 29 hp3 hp29 (by decide)).pow_left e1).mul_left ((cop_p 13 29 hp13 hp29 (by decide)).pow_left e2)).mul_left
      ((cop_p 19 29 hp19 hp29 (by decide)).pow_left e3)).mul_left ((cop_p 23 29 hp23 hp29 (by decide)).pow_left e4)
  have hcov5 := lift_prime_pow hne4 hp29 hcop4_29 (by decide) (by omega) (by omega) hcov4 e5
  set SA5 := SA4 * powSum 29 e5
  have hSA5_ge : 115374 ≤ SA5 := le_trans hSA4_ge (Nat.le_mul_of_pos_right _ (powSum_pos 29 e5))
  have hne5 : 3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 ≠ 0 := by positivity
  have hcop5_31 : (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5).Coprime 31 :=
    (((((cop_p 3 31 hp3 hp31 (by decide)).pow_left e1).mul_left ((cop_p 13 31 hp13 hp31 (by decide)).pow_left e2)).mul_left
      ((cop_p 19 31 hp19 hp31 (by decide)).pow_left e3)).mul_left ((cop_p 23 31 hp23 hp31 (by decide)).pow_left e4)).mul_left
      ((cop_p 29 31 hp29 hp31 (by decide)).pow_left e5)
  have hcov6 := lift_prime_pow hne5 hp31 hcop5_31 (by decide) (by omega) (by omega) hcov5 e6
  set SA6 := SA5 * powSum 31 e6
  have hSA6_ge : 115374 ≤ SA6 := le_trans hSA5_ge (Nat.le_mul_of_pos_right _ (powSum_pos 31 e6))
  have hne6 : 3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 ≠ 0 := by positivity
  have hcov7 := lift_prime_pow hne6 hp7 (hcop_base p7 hp7 (by omega)) (by decide)
    (by omega) (by rcases hp7_mem with rfl | rfl <;> omega) hcov6 e7
  set SA7 := SA6 * powSum p7 e7
  have hSA7_ge : 115374 ≤ SA7 := le_trans hSA6_ge (Nat.le_mul_of_pos_right _ (powSum_pos p7 e7))
  have hne7 : 3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 * p7 ^ e7 ≠ 0 :=
    Nat.mul_ne_zero hne6 (pow_ne_zero e7 hp7.ne_zero)
  have hcop7_8 : (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 * p7 ^ e7).Coprime p8 :=
    (hcop_base p8 hp8 (by omega)).mul_left ((cop_p p7 p8 hp7 hp8 (by omega)).pow_left e7)
  have hcov8 := lift_prime_pow hne7 hp8 hcop7_8 (by decide) (by omega) (by omega) hcov7 e8
  set SA8 := SA7 * powSum p8 e8
  have hSA8_ratio : 3 * (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 * p7 ^ e7 * p8 ^ e8) ≤ 4 * SA8 := by
    have h1 : 3 ^ e1 = 27 * 3 ^ (e1 - 3) := by
      calc 3 ^ e1 = 3 ^ (3 + (e1 - 3)) := by congr 1; omega
        _ = 27 * 3 ^ (e1 - 3) := by ring
    have h2 : 13 ^ e2 = 13 * 13 ^ (e2 - 1) := by
      calc 13 ^ e2 = 13 ^ (1 + (e2 - 1)) := by congr 1; omega
        _ = 13 * 13 ^ (e2 - 1) := by ring
    have h3 : 19 ^ e3 = 19 * 19 ^ (e3 - 1) := by
      calc 19 ^ e3 = 19 ^ (1 + (e3 - 1)) := by congr 1; omega
        _ = 19 * 19 ^ (e3 - 1) := by ring
    have h4 : 23 ^ e4 = 23 * 23 ^ (e4 - 1) := by
      calc 23 ^ e4 = 23 ^ (1 + (e4 - 1)) := by congr 1; omega
        _ = 23 * 23 ^ (e4 - 1) := by ring
    have hcoeff : 3 * (27 * 13 * 19 * 23) ≤ 4 * 115374 := by decide
    have hps := Nat.mul_le_mul (Nat.mul_le_mul (pow_le_powSum 29 e5) (pow_le_powSum 31 e6))
      (Nat.mul_le_mul (pow_le_powSum p7 e7) (pow_le_powSum p8 e8))
    calc 3 * (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 * p7 ^ e7 * p8 ^ e8)
        = (3 * (27 * 13 * 19 * 23)) * (3 ^ (e1 - 3) * 13 ^ (e2 - 1) * 19 ^ (e3 - 1) * 23 ^ (e4 - 1)) *
          ((29 ^ e5 * 31 ^ e6) * (p7 ^ e7 * p8 ^ e8)) := by rw [h1, h2, h3, h4]; ring
      _ ≤ (4 * 115374) * (3 ^ (e1 - 3) * 13 ^ (e2 - 1) * 19 ^ (e3 - 1) * 23 ^ (e4 - 1)) *
          ((powSum 29 e5 * powSum 31 e6) * (powSum p7 e7 * powSum p8 e8)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ hcoeff) hps
      _ = 4 * SA8 := by dsimp [SA8, SA7, SA6, SA5, SA4]; ring
  exact ⟨SA8, le_trans hSA7_ge (Nat.le_mul_of_pos_right _ (powSum_pos p8 e8)), hSA8_ratio, hcov8⟩

private lemma small_M_p9_le70 {e1 e2 e3 e4 e5 e6 p7 e7 p8 e8 p9 e9 : ℕ}
    (he1 : 3 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hp7 : p7.Prime) (hp7_mem : p7 = 37 ∨ p7 = 41) (he7 : 1 ≤ e7)
    (hp8 : p8.Prime) (hp8_odd : Odd p8) (hp8_ge41 : 41 ≤ p8) (he8 : 1 ≤ e8)
    (hp9 : p9.Prime)
    (hMsmall : 3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 * p7 ^ e7 * p8 ^ e8 < 230000000000)
    (hab : 2 * (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) <
      powSum 3 e1 * powSum 13 e2 * powSum 19 e3 * powSum 23 e4 * powSum 29 e5 * powSum 31 e6 *
        powSum p7 e7 * powSum p8 e8 * powSum p9 e9) :
    p9 ≤ 70 := by
  set M := 3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 * p7 ^ e7 * p8 ^ e8
  set S := powSum 3 e1 * powSum 13 e2 * powSum 19 e3 * powSum 23 e4 * powSum 29 e5 * powSum 31 e6 *
      powSum p7 e7 * powSum p8 e8
  have hp7_ge37 : 37 ≤ p7 := by rcases hp7_mem with rfl | rfl <;> omega
  have h1 : 27 ≤ 3 ^ e1 := Nat.pow_le_pow_right (by decide : 0 < 3) he1
  have h2 : 13 ≤ 13 ^ e2 := le_trans (by simp) (Nat.pow_le_pow_right (by decide) he2)
  have h3 : 19 ≤ 19 ^ e3 := le_trans (by simp) (Nat.pow_le_pow_right (by decide) he3)
  have h4 : 23 ≤ 23 ^ e4 := le_trans (by simp) (Nat.pow_le_pow_right (by decide) he4)
  have h5 : 29 ≤ 29 ^ e5 := le_trans (by simp) (Nat.pow_le_pow_right (by decide) he5)
  have h6 : 31 ≤ 31 ^ e6 := le_trans (by simp) (Nat.pow_le_pow_right (by decide) he6)
  have h7p : p7 ≤ p7 ^ e7 := le_trans (by simp) (Nat.pow_le_pow_right hp7.pos he7)
  have h8p : p8 ≤ p8 ^ e8 := le_trans (by simp) (Nat.pow_le_pow_right hp8.pos he8)
  have h7 : 37 ≤ p7 ^ e7 := le_trans hp7_ge37 h7p
  have h8 : 41 ≤ p8 ^ e8 := le_trans hp8_ge41 h8p
  have hB : 137894913 * p7 * p8 ≤ M := by
    dsimp [M]
    calc 137894913 * p7 * p8 = 27 * 13 * 19 * 23 * 29 * 31 * p7 * p8 := by ring
      _ ≤ 3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 * p7 ^ e7 * p8 ^ e8 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5) h6) h7p) h8p
  have he1_eq : e1 = 3 := by
    by_contra hne
    have h1' : 81 ≤ 3 ^ e1 := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 4 ≤ e1)
    have hMge : 81 * 13 * 19 * 23 * 29 * 31 * 37 * 41 ≤ M :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul h1' h2) h3) h4) h5) h6) h7) h8
    omega
  have he2_eq : e2 = 1 := by
    by_contra hne
    have h2' : 169 ≤ 13 ^ e2 := Nat.pow_le_pow_right (by decide : 0 < 13) (by omega : 2 ≤ e2)
    have hMge : 27 * 169 * 19 * 23 * 29 * 31 * 37 * 41 ≤ M :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul h1 h2') h3) h4) h5) h6) h7) h8
    omega
  have he3_eq : e3 = 1 := by
    by_contra hne
    have h3' : 361 ≤ 19 ^ e3 := Nat.pow_le_pow_right (by decide : 0 < 19) (by omega : 2 ≤ e3)
    have hMge : 27 * 13 * 361 * 23 * 29 * 31 * 37 * 41 ≤ M :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3') h4) h5) h6) h7) h8
    omega
  have he4_eq : e4 = 1 := by
    by_contra hne
    have h4' : 529 ≤ 23 ^ e4 := Nat.pow_le_pow_right (by decide : 0 < 23) (by omega : 2 ≤ e4)
    have hMge : 27 * 13 * 19 * 529 * 29 * 31 * 37 * 41 ≤ M :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4') h5) h6) h7) h8
    omega
  have he5_eq : e5 = 1 := by
    by_contra hne
    have h5' : 841 ≤ 29 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 29) (by omega : 2 ≤ e5)
    have hMge : 27 * 13 * 19 * 23 * 841 * 31 * 37 * 41 ≤ M :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5') h6) h7) h8
    omega
  have he6_eq : e6 = 1 := by
    by_contra hne
    have h6' : 961 ≤ 31 ^ e6 := Nat.pow_le_pow_right (by decide : 0 < 31) (by omega : 2 ≤ e6)
    have hMge : 27 * 13 * 19 * 23 * 29 * 961 * 37 * 41 ≤ M :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5) h6') h7) h8
    omega
  have he7_eq : e7 = 1 := by
    by_contra hne
    have h7' : 37 ^ 2 ≤ p7 ^ e7 := le_trans (Nat.pow_le_pow_left hp7_ge37 2) (Nat.pow_le_pow_right hp7.pos (by omega))
    have hMge : 27 * 13 * 19 * 23 * 29 * 31 * 37 ^ 2 * 41 ≤ M :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5) h6) h7') h8
    omega
  have he8_eq : e8 = 1 := by
    by_contra hne
    have h8' : 41 ^ 2 ≤ p8 ^ e8 := le_trans (Nat.pow_le_pow_left hp8_ge41 2) (Nat.pow_le_pow_right hp8.pos (by omega))
    have hMge : 27 * 13 * 19 * 23 * 29 * 31 * 37 * 41 ^ 2 ≤ M :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5) h6) h7) h8'
    omega
  have hp7_eq : p7 = 37 := by
    rcases hp7_mem with rfl | rfl
    · rfl
    · nlinarith only [hB, hMsmall, hp8_ge41]
  have hp8_eq : p8 = 41 ∨ p8 = 43 := by
    have hp8_lt : p8 < 47 := by rw [hp7_eq] at hB; omega
    rcases hp8_odd with ⟨k, hk⟩
    have hc : p8 = 41 ∨ p8 = 43 ∨ p8 = 45 := by omega
    rcases hc with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · rw [h] at hp8; rcases hp8.eq_one_or_self_of_dvd 3 ⟨15, rfl⟩ with h1 | h1 <;> omega
  have hlt9 := powSum_mul_pred_lt p9 e9 hp9.two_le
  have hstep1 : 2 * M * (p9 - 1) * p9 ^ e9 < S * p9 * p9 ^ e9 := by
    calc 2 * M * (p9 - 1) * p9 ^ e9 = 2 * (M * p9 ^ e9) * (p9 - 1) := by ring
      _ < (S * powSum p9 e9) * (p9 - 1) := Nat.mul_lt_mul_of_pos_right hab (by have := hp9.two_le; omega)
      _ = S * (powSum p9 e9 * (p9 - 1)) := by ring
      _ ≤ S * (p9 * p9 ^ e9) := Nat.mul_le_mul_left S (le_of_lt hlt9)
      _ = S * p9 * p9 ^ e9 := by ring
  have hstep2 : 2 * M * (p9 - 1) < S * p9 := Nat.lt_of_mul_lt_mul_right hstep1
  have hS_eq : S = 258048000 * 38 * (p8 + 1) := by
    dsimp [S]; rw [he1_eq, he2_eq, he3_eq, he4_eq, he5_eq, he6_eq, he7_eq, he8_eq, hp7_eq]
    simp [powSum]
  have hM_eq : M = 137894913 * 37 * p8 := by
    dsimp [M]; rw [he1_eq, he2_eq, he3_eq, he4_eq, he5_eq, he6_eq, he7_eq, he8_eq, hp7_eq]; ring
  rw [hS_eq, hM_eq] at hstep2
  rcases hp8_eq with rfl | rfl <;> omega

private theorem solve_case {e1 e2 e3 e4 e5 e6 p7 e7 p8 e8 p9 e9 : ℕ}
    (he1 : 3 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hp7 : p7.Prime) (hp7_mem : p7 = 37 ∨ p7 = 41) (he7 : 1 ≤ e7)
    (hp8 : p8.Prime) (hp8_odd : Odd p8) (h78 : p7 + 2 ≤ p8) (he8 : 1 ≤ e8)
    (hp9 : p9.Prime) (hp9_odd : Odd p9) (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hbound : 3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 < LIMIT)
    (hweird : (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9).Weird)
    (hprim : ∀ d ∈ (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9).properDivisors,
      d.Deficient) : False := by
  set M := 3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 * p7 ^ e7 * p8 ^ e8
  set n := M * p9 ^ e9
  rcases hweird with ⟨hab_n, hnot_pp⟩
  have hp7_ge37 : 37 ≤ p7 := by rcases hp7_mem with rfl | rfl <;> omega
  have hp8_ge41 : 41 ≤ p8 := by
    rcases hp7_mem with rfl | rfl
    · by_contra hlt
      have h39 : p8 = 39 := by rcases hp8_odd with ⟨k, hk⟩; omega
      rw [h39] at hp8
      rcases hp8.eq_one_or_self_of_dvd 3 ⟨13, rfl⟩ with h | h <;> omega
    · omega
  have cop_p : ∀ q r : ℕ, q.Prime → r.Prime → q ≠ r → q.Coprime r :=
    fun q r hq hr hne => hq.coprime_iff_not_dvd.mpr fun hd => hne ((Nat.prime_dvd_prime_iff_eq hq hr).mp hd)
  have hp3 : Nat.Prime 3 := by decide
  have hp13 : Nat.Prime 13 := by decide
  have hp19 : Nat.Prime 19 := by decide
  have hp23 : Nat.Prime 23 := by decide
  have hp29 : Nat.Prime 29 := by decide
  have hp31 : Nat.Prime 31 := by decide
  have hcop2 : (3 ^ e1).Coprime (13 ^ e2) := ((cop_p 3 13 hp3 hp13 (by decide)).pow_left e1).pow_right e2
  have hcop3 : (3 ^ e1 * 13 ^ e2).Coprime (19 ^ e3) :=
    (((cop_p 3 19 hp3 hp19 (by decide)).pow_left e1).mul_left ((cop_p 13 19 hp13 hp19 (by decide)).pow_left e2)).pow_right e3
  have hcop4 : (3 ^ e1 * 13 ^ e2 * 19 ^ e3).Coprime (23 ^ e4) :=
    ((((cop_p 3 23 hp3 hp23 (by decide)).pow_left e1).mul_left ((cop_p 13 23 hp13 hp23 (by decide)).pow_left e2)).mul_left
      ((cop_p 19 23 hp19 hp23 (by decide)).pow_left e3)).pow_right e4
  have hcop5 : (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4).Coprime (29 ^ e5) :=
    (((((cop_p 3 29 hp3 hp29 (by decide)).pow_left e1).mul_left ((cop_p 13 29 hp13 hp29 (by decide)).pow_left e2)).mul_left
      ((cop_p 19 29 hp19 hp29 (by decide)).pow_left e3)).mul_left ((cop_p 23 29 hp23 hp29 (by decide)).pow_left e4)).pow_right e5
  have hcop6 : (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5).Coprime (31 ^ e6) :=
    ((((((cop_p 3 31 hp3 hp31 (by decide)).pow_left e1).mul_left ((cop_p 13 31 hp13 hp31 (by decide)).pow_left e2)).mul_left
      ((cop_p 19 31 hp19 hp31 (by decide)).pow_left e3)).mul_left ((cop_p 23 31 hp23 hp31 (by decide)).pow_left e4)).mul_left
      ((cop_p 29 31 hp29 hp31 (by decide)).pow_left e5)).pow_right e6
  have hcop_base : ∀ q, q.Prime → 31 < q → (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6).Coprime q := by
    intro q hq hq31
    exact ((((((cop_p 3 q hp3 hq (by omega)).pow_left e1).mul_left ((cop_p 13 q hp13 hq (by omega)).pow_left e2)).mul_left
      ((cop_p 19 q hp19 hq (by omega)).pow_left e3)).mul_left ((cop_p 23 q hp23 hq (by omega)).pow_left e4)).mul_left
      ((cop_p 29 q hp29 hq (by omega)).pow_left e5)).mul_left ((cop_p 31 q hp31 hq (by omega)).pow_left e6)
  have hcop7 : (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6).Coprime (p7 ^ e7) :=
    (hcop_base p7 hp7 (by omega)).pow_right e7
  have hcop8 : (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 * p7 ^ e7).Coprime (p8 ^ e8) :=
    ((hcop_base p8 hp8 (by omega)).mul_left ((cop_p p7 p8 hp7 hp8 (by omega)).pow_left e7)).pow_right e8
  have hcop9 : M.Coprime (p9 ^ e9) :=
    (((hcop_base p9 hp9 (by omega)).mul_left ((cop_p p7 p9 hp7 hp9 (by omega)).pow_left e7)).mul_left
      ((cop_p p8 p9 hp8 hp9 (by omega)).pow_left e8)).pow_right e9
  have hsig_M : sigma 1 M =
      powSum 3 e1 * powSum 13 e2 * powSum 19 e3 * powSum 23 e4 * powSum 29 e5 * powSum 31 e6 *
        powSum p7 e7 * powSum p8 e8 := by
    dsimp [M]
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
  have hsig_n : sigma 1 n = sigma 1 M * powSum p9 e9 := by
    dsimp [n]
    rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop9, sigma_one_apply_prime_pow hp9]
  have hab_s : 2 * n < sigma 1 n := abundant_sigma hab_n
  have hab_exp : 2 * (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) <
      powSum 3 e1 * powSum 13 e2 * powSum 19 e3 * powSum 23 e4 * powSum 29 e5 * powSum 31 e6 *
        powSum p7 e7 * powSum p8 e8 * powSum p9 e9 := by
    rwa [hsig_n, hsig_M] at hab_s
  have ⟨hp8_le, h10⟩ := aux_bounds hp7 hp8 hp9 hp7_ge37 hp8_ge41 h89 hab_exp
  have hMpos : 0 < M := by
    dsimp [M]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (Nat.mul_pos (pow_pos (by decide) e1) (pow_pos (by decide) e2))
      (pow_pos (by decide) e3)) (pow_pos (by decide) e4)) (pow_pos (by decide) e5))
      (pow_pos (by decide) e6)) (pow_pos hp7.pos e7)) (pow_pos hp8.pos e8)
  have hM_pd : M ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors]
    refine ⟨dvd_mul_right M _, ?_⟩
    have h1 : 1 < p9 ^ e9 :=
      calc 1 < p9 := hp9.one_lt
        _ = p9 ^ 1 := (pow_one p9).symm
        _ ≤ p9 ^ e9 := Nat.pow_le_pow_right hp9.pos he9
    exact lt_mul_of_one_lt_right hMpos h1
  have hdefM_sig : sigma 1 M < 2 * M := deficient_sigma (Nat.ne_of_gt hMpos) (hprim M hM_pd)
  have hdefM : powSum 3 e1 * powSum 13 e2 * powSum 19 e3 * powSum 23 e4 * powSum 29 e5 * powSum 31 e6 *
      powSum p7 e7 * powSum p8 e8 < 2 * M := by
    rwa [hsig_M] at hdefM_sig
  set E := sigma 1 n - 2 * n
  have hE_10 : 10 * E < n := by
    have : 10 * sigma 1 n < 21 * n := by rw [hsig_n, hsig_M]; exact h10
    dsimp [E]; omega
  have hE_lt_n : E < n := by omega
  by_cases hE39 : 39 ≤ E
  · rcases covers_M_from_39 he1 he2 he3 he4 he5 he6 hp7 hp7_mem he7 hp8 h78 hp8_le he8 with
      ⟨SA8, hSA8_ge, hSA8_ratio, hcov8⟩
    have hcond9 : 39 * (p9 + 1) ≤ SA8 + 1 := by
      by_cases hMbig : 230000000000 ≤ M
      · have hMp9 : M * p9 < LIMIT := by
          have h1 : p9 ≤ p9 ^ e9 := le_trans (by simp) (Nat.pow_le_pow_right hp9.pos he9)
          exact lt_of_le_of_lt (Nat.mul_le_mul_left M h1) hbound
        have hlin : 156 * LIMIT + 156 * M ≤ 3 * 230000000000 * M := by dsimp [LIMIT]; omega
        have hstep : 4 * (39 * (p9 + 1)) * M ≤ 4 * (SA8 + 1) * M := by
          calc 4 * (39 * (p9 + 1)) * M = 156 * (M * p9) + 156 * M := by ring
            _ ≤ 156 * LIMIT + 156 * M := by omega
            _ ≤ 3 * 230000000000 * M := hlin
            _ ≤ (3 * M) * M := Nat.mul_le_mul_right M (by omega)
            _ ≤ (4 * SA8) * M := Nat.mul_le_mul_right M hSA8_ratio
            _ ≤ 4 * (SA8 + 1) * M := by linarith
        have hstep2 : 4 * (39 * (p9 + 1)) ≤ 4 * (SA8 + 1) := Nat.le_of_mul_le_mul_right hstep hMpos
        omega
      · push Not at hMbig
        have hp9_le70 := small_M_p9_le70 he1 he2 he3 he4 he5 he6 hp7 hp7_mem he7 hp8 hp8_odd hp8_ge41 he8 hp9 hMbig hab_exp
        omega
    have hcopM_p9 : M.Coprime p9 :=
      ((hcop_base p9 hp9 (by omega)).mul_left ((cop_p p7 p9 hp7 hp9 (by omega)).pow_left e7)).mul_left
        ((cop_p p8 p9 hp8 hp9 (by omega)).pow_left e8)
    have hcov9 := lift_prime_pow (Nat.ne_of_gt hMpos) hp9 hcopM_p9 (by decide) (by omega) hcond9 hcov8 e9
    have hn_le : 3 * n ≤ 4 * (SA8 * powSum p9 e9) := by
      calc 3 * n = (3 * M) * p9 ^ e9 := by dsimp [n]; ring
        _ ≤ (4 * SA8) * powSum p9 e9 := Nat.mul_le_mul hSA8_ratio (pow_le_powSum p9 e9)
        _ = 4 * (SA8 * powSum p9 e9) := by ring
    have hE_le : E ≤ SA8 * powSum p9 e9 := by omega
    rcases hcov9 E hE39 hE_le with ⟨T, hTsub, hTsum⟩
    exact hnot_pp (pseudoperfect_of_divisor_sum hab_n hE_lt_n T hTsub hTsum)
  · have hE_lt : E < 39 := Nat.lt_of_not_ge hE39
    have hn0 : n ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hMpos (pow_pos hp9.pos e9))
    have hB_dvd : 137894913 ∣ n := by
      have h1 : 27 ∣ 3 ^ e1 := by
        refine ⟨3 ^ (e1 - 3), ?_⟩
        calc 3 ^ e1 = 3 ^ (3 + (e1 - 3)) := by congr 1; omega
          _ = 27 * 3 ^ (e1 - 3) := by ring
      have h2 : 13 ∣ 13 ^ e2 := dvd_pow_self 13 (by omega)
      have h3 : 19 ∣ 19 ^ e3 := dvd_pow_self 19 (by omega)
      have h4 : 23 ∣ 23 ^ e4 := dvd_pow_self 23 (by omega)
      have h5 : 29 ∣ 29 ^ e5 := dvd_pow_self 29 (by omega)
      have h6 : 31 ∣ 31 ^ e6 := dvd_pow_self 31 (by omega)
      have hB : 27 * 13 * 19 * 23 * 29 * 31 ∣ 3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 :=
        Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
          (Nat.mul_dvd_mul h1 h2) h3) h4) h5) h6
      exact dvd_trans hB (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
    have hno : ¬ ∃ T ⊆ n.divisors, T.sum id = E := fun ⟨T, hT, hTs⟩ =>
      hnot_pp (pseudoperfect_of_divisor_sum hab_n hE_lt_n T hT hTs)
    have hmiss := small_E_not_rep_is_missing hn0 hB_dvd hE_lt hno
    have hq_dvd_n : ∀ q ∈ [27, 13, 19, 23, 29, 31, p7, p8], q ∣ n := by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact dvd_trans (by decide : 27 ∣ 137894913) hB_dvd
      · exact dvd_trans (by decide : 13 ∣ 137894913) hB_dvd
      · exact dvd_trans (by decide : 19 ∣ 137894913) hB_dvd
      · exact dvd_trans (by decide : 23 ∣ 137894913) hB_dvd
      · exact dvd_trans (by decide : 29 ∣ 137894913) hB_dvd
      · exact dvd_trans (by decide : 31 ∣ 137894913) hB_dvd
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _) _
    have hnd : ∀ q ∈ [27, 13, 19, 23, 29, 31, p7, p8],
        ¬ q ∣ (powSum 3 e1 * powSum 13 e2 * powSum 19 e3 * powSum 23 e4 * powSum 29 e5 * powSum 31 e6 *
          powSum p7 e7 * powSum p8 e8) := by
      intro q hq hqdvd
      have hq_sig : q ∣ sigma 1 n := by
        rw [hsig_n, hsig_M]
        exact dvd_mul_of_dvd_left hqdvd _
      have hq_E : q ∣ E := Nat.dvd_sub hq_sig (dvd_mul_of_dvd_right (hq_dvd_n q hq) 2)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rcases hmiss with h | h | h | h | h | h | h | h | h <;> rw [h] at hq_E <;> omega
      · rcases hmiss with h | h | h | h | h | h | h | h | h <;> rw [h] at hq_E <;> omega
      · rcases hmiss with h | h | h | h | h | h | h | h | h <;> rw [h] at hq_E <;> omega
      · rcases hmiss with h | h | h | h | h | h | h | h | h <;> rw [h] at hq_E <;> omega
      · rcases hmiss with h | h | h | h | h | h | h | h | h <;> rw [h] at hq_E <;> omega
      · rcases hmiss with h | h | h | h | h | h | h | h | h <;> rw [h] at hq_E <;> omega
      · have hle := Nat.le_of_dvd (by rcases hmiss with h | h | h | h | h | h | h | h | h <;> omega) hq_E
        rcases hmiss with h | h | h | h | h | h | h | h | h <;> omega
      · have hle := Nat.le_of_dvd (by rcases hmiss with h | h | h | h | h | h | h | h | h <;> omega) hq_E
        rcases hmiss with h | h | h | h | h | h | h | h | h <;> omega
    have hge39 := small_E_impossible he1 he2 he3 he4 he5 he6 hp7 hp7_mem he7 hp8 hp8_odd h78 hp8_le he8
      hp9 hp9_odd h89 he9 hbound hdefM hab_exp hnd
    have hE_eq : E = powSum 3 e1 * powSum 13 e2 * powSum 19 e3 * powSum 23 e4 * powSum 29 e5 * powSum 31 e6 *
        powSum p7 e7 * powSum p8 e8 * powSum p9 e9 -
      2 * (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) := by
      dsimp [E]; rw [hsig_n, hsig_M]
    omega

private theorem main_solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h43 xs ys ⟨hxs, hys_fold, hys_len⟩ hpw n0 hlt hweird hdef
  rcases ys with _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | _⟩⟩⟩ <;> simp at hys_len
  simp only [List.foldr_cons, List.foldr_nil] at hys_fold
  rcases hys_fold with ⟨hp7_ge, hgt2, hp7, hp7_odd, he7_pos, hrest⟩
  by_cases hp7_43 : 43 ≤ y1.1
  · exact h43 xs [y1, y2, y3] ⟨hxs, ⟨hp7_43, hgt2, hp7, hp7_odd, he7_pos, hrest⟩, rfl⟩ hpw hlt hweird hdef
  · have hp7_mem : y1.1 = 37 ∨ y1.1 = 41 := by
      rcases hp7_odd with ⟨k, hk⟩
      by_contra hne
      have hc : y1.1 = 33 ∨ y1.1 = 35 ∨ y1.1 = 39 := by omega
      rcases hc with h | h | h
      · rw [h] at hp7; rcases hp7.eq_one_or_self_of_dvd 3 ⟨11, rfl⟩ with h1 | h1 <;> omega
      · rw [h] at hp7; rcases hp7.eq_one_or_self_of_dvd 5 ⟨7, rfl⟩ with h1 | h1 <;> omega
      · rw [h] at hp7; rcases hp7.eq_one_or_self_of_dvd 3 ⟨13, rfl⟩ with h1 | h1 <;> omega
    rcases xs with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at hxs
    rcases hxs with ⟨h1, h2, h3, h4, h5, h6⟩
    rcases h1 with ⟨_, hx1_p, he1⟩
    rcases h2 with ⟨_, hx2_p, he2⟩
    rcases h3 with ⟨_, hx3_p, he3⟩
    rcases h4 with ⟨_, hx4_p, he4⟩
    rcases h5 with ⟨_, hx5_p, he5⟩
    rcases h6 with ⟨_, hx6_p, he6⟩
    rcases hrest with ⟨h78, _, hp8, hp8_odd, he8_pos, h89, _, hp9, hp9_odd, he9_pos, _⟩
    have hn_eq : n0 = 3 ^ x1.2 * 13 ^ x2.2 * 19 ^ x3.2 * 23 ^ x4.2 * 29 ^ x5.2 * 31 ^ x6.2 *
        y1.1 ^ y1.2 * y2.1 ^ y2.2 * y3.1 ^ y3.2 := by
      dsimp only [n0]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, ← hx1_p, ← hx2_p, ← hx3_p, ← hx4_p, ← hx5_p, ← hx6_p]
      ring
    rw [hn_eq] at hlt hweird hdef
    exact solve_case he1 he2 he3 he4 he5 he6 hp7 hp7_mem he7_pos
      hp8 hp8_odd h78 he8_pos hp9 hp9_odd h89 he9_pos hlt hweird hdef

end Erdos470Slice33To43

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 :=
  Erdos470Slice33To43.main_solution
