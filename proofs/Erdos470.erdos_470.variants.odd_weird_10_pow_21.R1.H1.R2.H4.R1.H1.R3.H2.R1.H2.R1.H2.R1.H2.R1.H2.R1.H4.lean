import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-!
Proof of `closes [(3,1,true),(7,1,false),(13,2,true),(17,1,false),(23,1,false),(29,1,false),(31,1,false)] 45 3 (10^21)`.

1. Using a bitset check on the 24 divisors of `3 * 7 * 13^2 * 17 = 60333`, we show it covers
   `[37, 45038]`. Lifting via `mul_lift_iter` on `7, 17` and `lift_prime_pow` on
   `23, 29, 31, p8, p9, p10` covers `[37, SA10]` with `n <= 2 * SA10`.
2. Since `n / p10^e10` is deficient, the excess `E = sigma(n) - 2*n` satisfies `E < n / 29 <= SA10`.
   Also `E % 12 = 6` (as `4 | sigma(3)`, `3 | sigma(13^2) = 183`, `3 | n`, `Odd n`).
3. For `E < 37`: `E = 18 = 1 + 17` and `E = 30 = 1 + 29` are divisor sums; the sole remaining
   case `E = 6` (`sigma(n) = 2*n + 6`) is ruled out under `n < 10^21` and proper-divisor
   deficiency by a verified mod-30 wheel kernel check.
-/

namespace Erdos470Case3_7_13sq_45

open ArithmeticFunction Finset

private def LIM : ℕ := 10 ^ 21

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

private lemma powSum_mono_ratio (p : ℕ) {a b : ℕ} (hab : a ≤ b) :
    powSum p a * p ^ b ≤ powSum p b * p ^ a := by
  induction b with
  | zero =>
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha0; exact le_refl _
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact le_refl _
    · have hak : a ≤ k := Nat.lt_succ_iff.mp hlt
      have h1 := ih hak
      calc powSum p a * p ^ (k + 1) = (powSum p a * p ^ k) * p := by ring
        _ ≤ (powSum p k * p ^ a) * p := Nat.mul_le_mul_right p h1
        _ = (powSum p k * p) * p ^ a := by ring
        _ ≤ (powSum p k * p + 1) * p ^ a := Nat.mul_le_mul_right (p ^ a) (Nat.le_succ _)
        _ = powSum p (k + 1) * p ^ a := by rw [powSum]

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

/- ### Part 2: Bitset base cover for 3 * 7 * 13^2 * 17 = 60333 on [37, 45038] -/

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

private def divsBase : List ℕ :=
  [1, 3, 7, 13, 17, 21, 39, 51, 91, 119, 169, 221, 273, 357, 507, 663,
   1183, 1547, 2873, 3549, 4641, 8619, 20111, 60333]

private lemma divsBase_nodup : divsBase.Nodup := by decide
private lemma divsBase_dvd : ∀ d ∈ divsBase, d ∣ 60333 := by decide

private def checkBaseBits : Bool :=
  let b := ssBits divsBase
  let mask := (1 <<< 45002) - 1
  ((b >>> 37) &&& mask) == mask

private lemma checkBaseBits_ok : checkBaseBits = true := by decide +kernel

private def Covers (a L U : ℕ) : Prop :=
  ∀ t, L ≤ t → t ≤ U → ∃ T ⊆ a.divisors, T.sum id = t

private lemma base_covers_60333 : Covers 60333 37 45038 := by
  have hmask_eq : ((ssBits divsBase >>> 37) &&& ((1 <<< 45002) - 1)) = (1 <<< 45002) - 1 := by
    have h := checkBaseBits_ok
    unfold checkBaseBits at h
    exact beq_iff_eq.mp h
  let N := 45002
  have h1shl : (1 <<< N : ℕ) = 2 ^ N := by
    rw [Nat.shiftLeft_eq, one_mul]
  intro t hlo hhi
  set k := t - 37
  have hk_lt : k < N := by omega
  have htest_mask : (((1 <<< N : ℕ) - 1)).testBit k = true := by
    rw [h1shl, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hk_lt
  have htest_and := congrArg (fun x => x.testBit k) hmask_eq
  rw [Nat.testBit_and, Nat.testBit_shiftRight, htest_mask, Bool.and_true] at htest_and
  have htk : 37 + k = t := by omega
  rw [htk] at htest_and
  rcases ssBits_sound divsBase divsBase_nodup t htest_and with ⟨T, hTsub, hTsum⟩
  refine ⟨T, ?_, hTsum⟩
  intro d hd
  exact Nat.mem_divisors.mpr ⟨divsBase_dvd d (List.mem_toFinset.mp (hTsub hd)), by decide⟩

/- ### Part 3: ResCovers, mul_lift_iter (for 7 and 17), and lift_prime_pow -/

private def ResCovers (u p R : ℕ) : Prop :=
  ∀ r < p, ∃ c ≤ R, c % p = r ∧ ∃ T ⊆ u.divisors, T.sum id = c

private lemma resCovers_mono_dvd {u v p R : ℕ} (hv0 : v ≠ 0) (hdvd : u ∣ v)
    (hrc : ResCovers u p R) : ResCovers v p R := by
  intro r hr
  rcases hrc r hr with ⟨c, hcR, hcmod, T, hTsub, hTsum⟩
  exact ⟨c, hcR, hcmod, T, hTsub.trans (Nat.divisors_subset_of_dvd hv0 hdvd), hTsum⟩

private lemma resCovers_7 : ResCovers (3 * 13 ^ 2 * 17) 7 40 := by
  intro r hr
  have hfin : ∀ T : Finset ℕ, (∀ d ∈ T, d ∣ 3 * 13 ^ 2 * 17) → T ⊆ (3 * 13 ^ 2 * 17).divisors := by
    intro T hT d hd; exact Nat.mem_divisors.mpr ⟨hT d hd, by decide⟩
  interval_cases r
  · exact ⟨0, by decide, rfl, ∅, hfin _ (by decide), rfl⟩
  · exact ⟨1, by decide, rfl, {1}, hfin _ (by decide), rfl⟩
  · exact ⟨16, by decide, rfl, {3, 13}, hfin _ (by decide), rfl⟩
  · exact ⟨3, by decide, rfl, {3}, hfin _ (by decide), rfl⟩
  · exact ⟨4, by decide, rfl, {1, 3}, hfin _ (by decide), rfl⟩
  · exact ⟨40, by decide, rfl, {1, 39}, hfin _ (by decide), rfl⟩
  · exact ⟨13, by decide, rfl, {13}, hfin _ (by decide), rfl⟩

private lemma resCovers_17 : ResCovers (3 * 7 * 13 ^ 2) 17 53 := by
  intro r hr
  have hfin : ∀ T : Finset ℕ, (∀ d ∈ T, d ∣ 3 * 7 * 13 ^ 2) → T ⊆ (3 * 7 * 13 ^ 2).divisors := by
    intro T hT d hd; exact Nat.mem_divisors.mpr ⟨hT d hd, by decide⟩
  interval_cases r
  · exact ⟨0, by decide, rfl, ∅, hfin _ (by decide), rfl⟩
  · exact ⟨1, by decide, rfl, {1}, hfin _ (by decide), rfl⟩
  · exact ⟨53, by decide, rfl, {1, 13, 39}, hfin _ (by decide), rfl⟩
  · exact ⟨3, by decide, rfl, {3}, hfin _ (by decide), rfl⟩
  · exact ⟨4, by decide, rfl, {1, 3}, hfin _ (by decide), rfl⟩
  · exact ⟨22, by decide, rfl, {1, 21}, hfin _ (by decide), rfl⟩
  · exact ⟨23, by decide, rfl, {3, 7, 13}, hfin _ (by decide), rfl⟩
  · exact ⟨7, by decide, rfl, {7}, hfin _ (by decide), rfl⟩
  · exact ⟨8, by decide, rfl, {1, 7}, hfin _ (by decide), rfl⟩
  · exact ⟨43, by decide, rfl, {1, 3, 39}, hfin _ (by decide), rfl⟩
  · exact ⟨10, by decide, rfl, {3, 7}, hfin _ (by decide), rfl⟩
  · exact ⟨11, by decide, rfl, {1, 3, 7}, hfin _ (by decide), rfl⟩
  · exact ⟨29, by decide, rfl, {1, 7, 21}, hfin _ (by decide), rfl⟩
  · exact ⟨13, by decide, rfl, {13}, hfin _ (by decide), rfl⟩
  · exact ⟨14, by decide, rfl, {1, 13}, hfin _ (by decide), rfl⟩
  · exact ⟨32, by decide, rfl, {1, 3, 7, 21}, hfin _ (by decide), rfl⟩
  · exact ⟨16, by decide, rfl, {3, 13}, hfin _ (by decide), rfl⟩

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

/- ### Part 4: Verified mod-30 wheel exclusion of E = 6 (sigma(n) = 2*n + 6) -/

private def spBad (sp : ℕ) : Bool :=
  sp % 7 == 0 || sp % 13 == 0 || sp % 17 == 0 || sp % 23 == 0 || sp % 29 == 0 || sp % 31 == 0

private def checkE10Pow (A B p10 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe, sp =>
    if A * pe ≥ LIM then true
    else if B * sp == 2 * A * pe + 6 then false
    else checkE10Pow A B p10 fuel (pe * p10) (sp * p10 + 1)

private def checkP10One (A B lo cap p10 : ℕ) : Bool :=
  if p10 < lo || p10 > cap then true
  else if p10 % 7 == 0 || p10 % 11 == 0 || p10 % 13 == 0 then true
  else if (B - 6) % p10 != 0 then true
  else checkE10Pow A B p10 10 (p10 * p10) (p10 * p10 + p10 + 1)

private def checkP10Loop (A B lo cap : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, base =>
    if base > cap || A * base * base ≥ LIM then true
    else
      checkP10One A B lo cap (base + 1) && checkP10One A B lo cap (base + 7) &&
      checkP10One A B lo cap (base + 11) && checkP10One A B lo cap (base + 13) &&
      checkP10One A B lo cap (base + 17) && checkP10One A B lo cap (base + 19) &&
      checkP10One A B lo cap (base + 23) && checkP10One A B lo cap (base + 29) &&
      checkP10Loop A B lo cap fuel (base + 30)

private def checkA (A B p9 : ℕ) : Bool :=
  if B ≥ 2 * A then true
  else if B * (p9 + 2) ≤ 2 * A * (p9 + 1) then true
  else
    let k := 2 * A - B
    let ok1 :=
      if (B - 6) % k != 0 then true
      else
        let p10 := (B - 6) / k
        !(p9 < p10 && A * p10 < LIM)
    if !ok1 then false
    else if A * (p9 + 2) * (p9 + 2) ≥ LIM then true
    else
      let cap := 2 * A / k
      checkP10Loop A B (p9 + 2) cap 120 (((p9 + 2) / 30) * 30)

private def checkE9 (d8 s8 p8 p9 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe, sp =>
    let A := d8 * pe
    if A * (p9 + 2) ≥ LIM then true
    else
      let B := s8 * sp
      if B ≥ 2 * A then true
      else
        let ok :=
          if spBad sp || sp % p8 == 0 then true
          else checkA A B p9
        if ok then checkE9 d8 s8 p8 p9 fuel (pe * p9) (sp * p9 + 1) else false

private def checkP9One (d8 s8 p8 lo cap p9 : ℕ) : Bool :=
  if p9 < lo || p9 > cap then true
  else if p9 % 7 == 0 || p9 % 11 == 0 || p9 % 13 == 0 || p9 % 17 == 0 || p9 % 19 == 0 then true
  else checkE9 d8 s8 p8 p9 10 p9 (p9 + 1)

private def checkP9Loop (d8 s8 p8 lo cap : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, base =>
    if base > cap || d8 * base * base ≥ LIM then true
    else
      checkP9One d8 s8 p8 lo cap (base + 1) && checkP9One d8 s8 p8 lo cap (base + 7) &&
      checkP9One d8 s8 p8 lo cap (base + 11) && checkP9One d8 s8 p8 lo cap (base + 13) &&
      checkP9One d8 s8 p8 lo cap (base + 17) && checkP9One d8 s8 p8 lo cap (base + 19) &&
      checkP9One d8 s8 p8 lo cap (base + 23) && checkP9One d8 s8 p8 lo cap (base + 29) &&
      checkP9Loop d8 s8 p8 lo cap fuel (base + 30)

private def checkE8 (d s p8 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe, sp =>
    let d8 := d * pe
    if d8 * (p8 + 2) * (p8 + 4) ≥ LIM then true
    else
      let s8 := s * sp
      if s8 ≥ 2 * d8 then true
      else
        let ok :=
          if spBad sp then true
          else
            let cap := 2 * s8 / (2 * d8 - s8) + 2
            checkP9Loop d8 s8 p8 (p8 + 2) cap 500 (((p8 + 2) / 30) * 30)
        if ok then checkE8 d s p8 fuel (pe * p8) (sp * p8 + 1) else false

private def checkP8One (d s cap p8 : ℕ) : Bool :=
  if p8 < 47 || p8 > cap then true
  else if p8 % 7 == 0 || p8 % 11 == 0 || p8 % 13 == 0 || p8 % 17 == 0 || p8 % 19 == 0 || p8 % 23 == 0 || p8 % 29 == 0 then true
  else checkE8 d s p8 10 p8 (p8 + 1)

private def checkP8Loop (d s cap : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, base =>
    if base > cap || d * base * base * base ≥ LIM then true
    else
      checkP8One d s cap (base + 1) && checkP8One d s cap (base + 7) &&
      checkP8One d s cap (base + 11) && checkP8One d s cap (base + 13) &&
      checkP8One d s cap (base + 17) && checkP8One d s cap (base + 19) &&
      checkP8One d s cap (base + 23) && checkP8One d s cap (base + 29) &&
      checkP8Loop d s cap fuel (base + 30)

private def checkTuple (d s : ℕ) : Bool :=
  if d * 47 * 53 * 59 ≥ LIM then true
  else if s ≥ 2 * d then true
  else
    let cap := 3 * s / (2 * d - s) + 3
    checkP8Loop d s cap 40 30

private def checkAllE7 (d6 s6 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe, sp =>
    let d := d6 * pe
    if d * 47 * 53 * 59 ≥ LIM then true
    else
      let s := s6 * sp
      let ok := if spBad sp then true else checkTuple d s
      if !ok then false
      else checkAllE7 d6 s6 fuel (pe * 31) (sp * 31 + 1)

private def checkAllE6 (d5 s5 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe, sp =>
    let d6 := d5 * pe
    if d6 * 31 * 47 * 53 * 59 ≥ LIM then true
    else
      let s6 := s5 * sp
      let ok := if spBad sp then true else checkAllE7 d6 s6 8 31 32
      if !ok then false
      else checkAllE6 d5 s5 fuel (pe * 29) (sp * 29 + 1)

private def checkAllE5 (d4 s4 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe, sp =>
    let d5 := d4 * pe
    if d5 * 29 * 31 * 47 * 53 * 59 ≥ LIM then true
    else
      let s5 := s4 * sp
      let ok := if spBad sp then true else checkAllE6 d5 s5 8 29 30
      if !ok then false
      else checkAllE5 d4 s4 fuel (pe * 23) (sp * 23 + 1)

private def checkAllE4 (d2 s2 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe, sp =>
    let d4 := d2 * pe
    if d4 * 23 * 29 * 31 * 47 * 53 * 59 ≥ LIM then true
    else
      let s4 := s2 * sp
      let ok := if spBad sp then true else checkAllE5 d4 s4 8 23 24
      if !ok then false
      else checkAllE4 d2 s2 fuel (pe * 17) (sp * 17 + 1)

private def checkAllE2 : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe, sp =>
    let d2 := 3 * 169 * pe
    if d2 * 17 * 23 * 29 * 31 * 47 * 53 * 59 ≥ LIM then true
    else
      let s2 := 4 * 183 * sp
      let ok := if spBad sp then true else checkAllE4 d2 s2 9 17 18
      if !ok then false
      else checkAllE2 fuel (pe * 7) (sp * 7 + 1)

private lemma checkAllE2_ok : checkAllE2 12 7 8 = true := by decide +kernel

private lemma eq_true_of_if_then_else_false {c : Prop} [Decidable c] {r : Bool}
    (h : (if c then r else false) = true) : r = true := by
  by_cases hc : c <;> simp_all

private lemma eq_true_of_if_false_else {c : Prop} [Decidable c] {r : Bool}
    (h : (if c then false else r) = true) : r = true := by
  by_cases hc : c <;> simp_all

/- Soundness lemmas for the E = 6 checker -/

private lemma prime_ge47_mod30 {p : ℕ} (hp : p.Prime) (h47 : 47 ≤ p) :
    p % 30 = 1 ∨ p % 30 = 7 ∨ p % 30 = 11 ∨ p % 30 = 13 ∨
    p % 30 = 17 ∨ p % 30 = 19 ∨ p % 30 = 23 ∨ p % 30 = 29 := by
  have hnot : ∀ q, q.Prime → q < 47 → ¬ q ∣ p := fun q hq hlt hd => by
    have := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd; omega
  have h2 : p % 2 ≠ 0 := fun h => hnot 2 (by decide) (by decide) (Nat.dvd_of_mod_eq_zero h)
  have h3 : p % 3 ≠ 0 := fun h => hnot 3 (by decide) (by decide) (Nat.dvd_of_mod_eq_zero h)
  have h5 : p % 5 ≠ 0 := fun h => hnot 5 (by decide) (by decide) (Nat.dvd_of_mod_eq_zero h)
  have h30 : p % 30 < 30 := Nat.mod_lt p (by decide)
  have h2' : (p % 30) % 2 ≠ 0 := by rw [Nat.mod_mod_of_dvd p (by decide)]; exact h2
  have h3' : (p % 30) % 3 ≠ 0 := by rw [Nat.mod_mod_of_dvd p (by decide)]; exact h3
  have h5' : (p % 30) % 5 ≠ 0 := by rw [Nat.mod_mod_of_dvd p (by decide)]; exact h5
  set r := p % 30
  interval_cases r <;> simp_all

private lemma prime_ge47_not_dvd {p q : ℕ} (hp : p.Prime) (h47 : 47 ≤ p) (hq : q.Prime) (hq47 : q < 47) :
    p % q ≠ 0 := fun h => by
  have := (Nat.prime_dvd_prime_iff_eq hq hp).mp (Nat.dvd_of_mod_eq_zero h); omega

private structure DivBase (d : ℕ) : Prop where
  d7 : 7 ∣ d
  d13 : 13 ∣ d
  d17 : 17 ∣ d
  d23 : 23 ∣ d
  d29 : 29 ∣ d
  d31 : 31 ∣ d

private lemma divBase_mul_right {d m : ℕ} (h : DivBase d) : DivBase (d * m) :=
  ⟨dvd_mul_of_dvd_left h.d7 m, dvd_mul_of_dvd_left h.d13 m, dvd_mul_of_dvd_left h.d17 m,
   dvd_mul_of_dvd_left h.d23 m, dvd_mul_of_dvd_left h.d29 m, dvd_mul_of_dvd_left h.d31 m⟩

private lemma spBad_false_of_E6 {n S sp : ℕ} (hE6 : S = 2 * n + 6)
    (hsp_dvd : sp ∣ S) (hD : DivBase n) :
    spBad sp = false := by
  have hno : ∀ q, 7 ≤ q → q ∣ n → sp % q ≠ 0 := by
    intro q hq7 hqn hmod
    have hqS : q ∣ S := dvd_trans (Nat.dvd_of_mod_eq_zero hmod) hsp_dvd
    have hq6 : q ∣ 6 := by
      have hsub : q ∣ S - 2 * n := Nat.dvd_sub hqS (dvd_mul_of_dvd_right hqn 2)
      have : S - 2 * n = 6 := by rw [hE6]; exact Nat.add_sub_cancel_left (2 * n) 6
      rwa [this] at hsub
    have hle := Nat.le_of_dvd (by decide) hq6
    exact absurd (le_trans hq7 hle) (by decide)
  unfold spBad
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
  exact ⟨⟨⟨⟨⟨hno 7 (by decide) hD.d7, hno 13 (by decide) hD.d13⟩, hno 17 (by decide) hD.d17⟩,
    hno 23 (by decide) hD.d23⟩, hno 29 (by decide) hD.d29⟩, hno 31 (by decide) hD.d31⟩

private lemma checkE10Pow_sound {A B p10 : ℕ} (hp10_pos : 0 < p10) :
    ∀ fuel k, checkE10Pow A B p10 fuel (p10 ^ k) (powSum p10 k) = true →
      ∀ e10, k ≤ e10 → A * p10 ^ e10 < LIM → B * powSum p10 e10 = 2 * A * p10 ^ e10 + 6 → False
  | 0, _, h, _, _, _, _ => by simp [checkE10Pow] at h
  | fuel + 1, k, h, e10, hke, hlt, heq => by
    have hpow_le : p10 ^ k ≤ p10 ^ e10 := Nat.pow_le_pow_right hp10_pos hke
    have hlt_k : A * p10 ^ k < LIM := lt_of_le_of_lt (Nat.mul_le_mul_left A hpow_le) hlt
    rw [checkE10Pow] at h
    have hnotlim : ¬ A * p10 ^ k ≥ LIM := Nat.not_le.mpr hlt_k
    simp only [hnotlim, ↓reduceIte] at h
    rcases Nat.eq_or_lt_of_le hke with rfl | hlt_ke
    · simp only [heq, beq_self_eq_true, ↓reduceIte] at h
      exact Bool.false_ne_true h
    · split at h
      · exact Bool.false_ne_true h
      · have hpe : p10 ^ k * p10 = p10 ^ (k + 1) := by ring
        have hsp : powSum p10 k * p10 + 1 = powSum p10 (k + 1) := rfl
        rw [hpe, hsp] at h
        exact checkE10Pow_sound hp10_pos fuel (k + 1) h e10 hlt_ke hlt heq

private lemma checkP10One_sound {A B lo cap p10 e10 : ℕ}
    (hp10 : p10.Prime) (h47 : 47 ≤ p10) (hlo : lo ≤ p10) (hcap : p10 ≤ cap) (he2 : 2 ≤ e10)
    (hdefA : B < 2 * A) (hlt : A * p10 ^ e10 < LIM)
    (heq : B * powSum p10 e10 = 2 * A * p10 ^ e10 + 6)
    (h : checkP10One A B lo cap p10 = true) : False := by
  have h1 : (decide (p10 < lo) || decide (p10 > cap)) = false := by
    clear h; simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  have h2 : (p10 % 7 == 0 || p10 % 11 == 0 || p10 % 13 == 0) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    exact ⟨⟨prime_ge47_not_dvd hp10 h47 (by decide) (by decide),
      prime_ge47_not_dvd hp10 h47 (by decide) (by decide)⟩,
      prime_ge47_not_dvd hp10 h47 (by decide) (by decide)⟩
  have hdvd_B6 : p10 ∣ (B - 6) := by
    clear h
    have hps_mod : powSum p10 e10 % p10 = 1 := by
      cases e10 with
      | zero => omega
      | succ k =>
        rw [powSum, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    have hB_ge6 : 6 ≤ B := by
      by_contra hlt6
      push Not at hlt6
      have hps_le : powSum p10 e10 * (p10 - 1) < p10 * p10 ^ e10 := powSum_mul_pred_lt p10 e10 hp10.two_le
      have hA_ge1 : 1 ≤ A := by omega
      have h1 : 2 * A * p10 ^ e10 * (p10 - 1) < B * powSum p10 e10 * (p10 - 1) := by
        exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      have h2 : B * powSum p10 e10 * (p10 - 1) ≤ B * (p10 * p10 ^ e10) := by
        calc B * powSum p10 e10 * (p10 - 1) = B * (powSum p10 e10 * (p10 - 1)) := by ring
          _ ≤ B * (p10 * p10 ^ e10) := Nat.mul_le_mul_left B (le_of_lt hps_le)
      have h3 : 2 * A * (p10 - 1) < B * p10 := by
        have h4 : (2 * A * (p10 - 1)) * p10 ^ e10 < (B * p10) * p10 ^ e10 := by linarith
        exact Nat.lt_of_mul_lt_mul_right h4
      have hB_ge1 : 1 ≤ B := by
        by_contra hB0; have : B = 0 := by omega
        subst this; simp at heq
      have hp1 : (p10 - 1) + 1 = p10 := by omega
      nlinarith
    have hmod_eq : (B * powSum p10 e10) % p10 = (2 * A * p10 ^ e10 + 6) % p10 := congrArg (· % p10) heq
    rw [Nat.mul_mod, hps_mod, mul_one, Nat.mod_mod] at hmod_eq
    have hpow_dvd : p10 ∣ p10 ^ e10 := dvd_pow_self p10 (by omega)
    have h2A_dvd : p10 ∣ 2 * A * p10 ^ e10 := dvd_mul_of_dvd_right hpow_dvd (2 * A)
    rcases h2A_dvd with ⟨q, hq⟩
    rw [hq, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod] at hmod_eq
    have h6lt : 6 < p10 := by omega
    rw [Nat.mod_eq_of_lt h6lt] at hmod_eq
    have hBdiv := Nat.div_add_mod B p10
    exact ⟨B / p10, by omega⟩
  have h3 : ((B - 6) % p10 != 0) = false := by
    simp [Nat.mod_eq_zero_of_dvd hdvd_B6]
  rw [checkP10One] at h
  simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at h
  have hpe2 : p10 * p10 = p10 ^ 2 := by ring
  have hsp2 : p10 ^ 2 + p10 + 1 = powSum p10 2 := by simp [powSum]; ring
  rw [hpe2, hsp2] at h
  exact checkE10Pow_sound hp10.pos 10 2 h e10 he2 hlt heq

private lemma checkP10Loop_sound {A B lo cap p10 e10 : ℕ}
    (hp10 : p10.Prime) (h47 : 47 ≤ p10) (hlo : lo ≤ p10) (hcap : p10 ≤ cap) (he2 : 2 ≤ e10)
    (hdefA : B < 2 * A) (hlt : A * p10 ^ e10 < LIM)
    (heq : B * powSum p10 e10 = 2 * A * p10 ^ e10 + 6) :
    ∀ fuel base m, p10 = base + 30 * m + p10 % 30 →
      checkP10Loop A B lo cap fuel base = true → False
  | 0, _, _, _, h => by simp [checkP10Loop] at h
  | fuel + 1, base, m, hpm, h => by
    have hr := prime_ge47_mod30 hp10 h47
    have hbp : base < p10 := by clear h; rcases hr with hr | hr | hr | hr | hr | hr | hr | hr <;> omega
    have hnotstop : ¬ (base > cap ∨ A * base * base ≥ LIM) := by
      clear h
      push Not
      refine ⟨by omega, ?_⟩
      have h1 : base * base ≤ p10 ^ 2 := by nlinarith
      have h2 : p10 ^ 2 ≤ p10 ^ e10 := Nat.pow_le_pow_right hp10.pos he2
      have h3 : A * base * base = A * (base * base) := by ring
      have h4 : A * (base * base) ≤ A * p10 ^ e10 := Nat.mul_le_mul_left A (le_trans h1 h2)
      omega
    have hcond : (decide (base > cap) || decide (A * base * base ≥ LIM)) = false := by
      clear h; simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    rw [checkP10Loop] at h
    simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨h1, h7⟩, h11⟩, h13⟩, h17⟩, h19⟩, h23⟩, h29⟩, hrec⟩
    cases m with
    | zero =>
      rcases hr with hr | hr | hr | hr | hr | hr | hr | hr
      · rw [hr] at hpm; have hp_eq : p10 = base + 1 := by clear h1; omega
        rw [← hp_eq] at h1; exact checkP10One_sound hp10 h47 hlo hcap he2 hdefA hlt heq h1
      · rw [hr] at hpm; have hp_eq : p10 = base + 7 := by clear h7; omega
        rw [← hp_eq] at h7; exact checkP10One_sound hp10 h47 hlo hcap he2 hdefA hlt heq h7
      · rw [hr] at hpm; have hp_eq : p10 = base + 11 := by clear h11; omega
        rw [← hp_eq] at h11; exact checkP10One_sound hp10 h47 hlo hcap he2 hdefA hlt heq h11
      · rw [hr] at hpm; have hp_eq : p10 = base + 13 := by clear h13; omega
        rw [← hp_eq] at h13; exact checkP10One_sound hp10 h47 hlo hcap he2 hdefA hlt heq h13
      · rw [hr] at hpm; have hp_eq : p10 = base + 17 := by clear h17; omega
        rw [← hp_eq] at h17; exact checkP10One_sound hp10 h47 hlo hcap he2 hdefA hlt heq h17
      · rw [hr] at hpm; have hp_eq : p10 = base + 19 := by clear h19; omega
        rw [← hp_eq] at h19; exact checkP10One_sound hp10 h47 hlo hcap he2 hdefA hlt heq h19
      · rw [hr] at hpm; have hp_eq : p10 = base + 23 := by clear h23; omega
        rw [← hp_eq] at h23; exact checkP10One_sound hp10 h47 hlo hcap he2 hdefA hlt heq h23
      · rw [hr] at hpm; have hp_eq : p10 = base + 29 := by clear h29; omega
        rw [← hp_eq] at h29; exact checkP10One_sound hp10 h47 hlo hcap he2 hdefA hlt heq h29
    | succ m' =>
      exact checkP10Loop_sound hp10 h47 hlo hcap he2 hdefA hlt heq fuel (base + 30) m' (by clear hrec; omega) hrec

private lemma checkA_sound {A B p9 p10 e10 : ℕ}
    (hp10 : p10.Prime) (h47 : 47 ≤ p10) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hdefA : B < 2 * A) (hlt : A * p10 ^ e10 < LIM)
    (heq : B * powSum p10 e10 = 2 * A * p10 ^ e10 + 6)
    (h : checkA A B p9 = true) : False := by
  have hab : 2 * A * p10 ^ e10 < B * powSum p10 e10 := by clear h; omega
  have hr10 := powSum_ratio_le (e := e10) hp10 (by clear h; omega : 2 ≤ p9 + 2) h910
  have hBgt : 2 * A * (p9 + 1) < B * (p9 + 2) := by
    clear h
    have h1 : 2 * A * (p9 + 1) * p10 ^ e10 < B * (p9 + 2) * p10 ^ e10 := by
      calc 2 * A * (p9 + 1) * p10 ^ e10 = (2 * A * p10 ^ e10) * (p9 + 1) := by ring
        _ < (B * powSum p10 e10) * (p9 + 1) := Nat.mul_lt_mul_of_pos_right hab (by omega)
        _ = B * (powSum p10 e10 * (p9 + 2 - 1)) := by
          have hsub : p9 + 2 - 1 = p9 + 1 := by omega
          rw [hsub]; ring
        _ ≤ B * (p10 ^ e10 * (p9 + 2)) := Nat.mul_le_mul_left B hr10
        _ = B * (p9 + 2) * p10 ^ e10 := by ring
    exact Nat.lt_of_mul_lt_mul_right h1
  have h1 : ¬ B ≥ 2 * A := Nat.not_le.mpr hdefA
  have h2 : ¬ B * (p9 + 2) ≤ 2 * A * (p9 + 1) := Nat.not_le.mpr hBgt
  rw [checkA] at h
  simp only [h1, h2, ↓reduceIte] at h
  set k := 2 * A - B
  have hk_pos : 0 < k := Nat.sub_pos_of_lt hdefA
  rcases Nat.eq_or_lt_of_le he10 with rfl | he2
  · simp only [pow_one, powSum, one_mul] at hlt heq
    have hBge6 : 6 ≤ B := by
      clear h
      by_contra hlt6; push Not at hlt6
      nlinarith
    have hkp : k * p10 = B - 6 := by
      clear h; dsimp [k]; zify [le_of_lt hdefA, hBge6]; linarith
    have hmod : (B - 6) % k = 0 := by rw [← hkp, Nat.mul_mod_right]
    have hdiv : (B - 6) / k = p10 := by rw [← hkp, Nat.mul_div_cancel_left p10 hk_pos]
    simp only [hmod, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hdiv] at h
    have hcond : (decide (p9 < p10) && decide (A * p10 < LIM)) = true := by
      clear h; simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by omega, hlt⟩
    simp only [hcond, Bool.not_true, Bool.not_false, ↓reduceIte] at h
    exact Bool.false_ne_true h
  · have hok1_eq : (if (B - 6) % k != 0 then true else !(p9 < (B - 6) / k && A * ((B - 6) / k) < LIM)) = true := by
      by_contra hne
      have hf : (if (B - 6) % k != 0 then true else !(p9 < (B - 6) / k && A * ((B - 6) / k) < LIM)) = false := by
        cases hval : (if (B - 6) % k != 0 then true else !(p9 < (B - 6) / k && A * ((B - 6) / k) < LIM))
        · rfl
        · exact absurd hval hne
      simp only [hf, Bool.not_false, ↓reduceIte] at h
      exact Bool.false_ne_true h
    simp only [hok1_eq, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    have hlt2 : A * (p9 + 2) * (p9 + 2) < LIM := by
      clear h
      have h1 : (p9 + 2) * (p9 + 2) ≤ p10 ^ 2 := by nlinarith
      have h2 : p10 ^ 2 ≤ p10 ^ e10 := Nat.pow_le_pow_right hp10.pos he2
      have h3 : A * (p9 + 2) * (p9 + 2) = A * ((p9 + 2) * (p9 + 2)) := by ring
      have h4 : A * ((p9 + 2) * (p9 + 2)) ≤ A * p10 ^ e10 := Nat.mul_le_mul_left A (le_trans h1 h2)
      omega
    have hnotlim : ¬ A * (p9 + 2) * (p9 + 2) ≥ LIM := Nat.not_le.mpr hlt2
    simp only [hnotlim, ↓reduceIte] at h
    have hp10_cap : p10 ≤ 2 * A / k := by
      clear h
      have hlt_ps := powSum_mul_pred_lt p10 e10 hp10.two_le
      have hB_pos : 0 < B := by
        by_contra hB0; have : B = 0 := by omega
        subst this; simp at heq
      have hmul : 2 * A * (p10 - 1) * p10 ^ e10 < B * p10 * p10 ^ e10 := by
        calc 2 * A * (p10 - 1) * p10 ^ e10 = (2 * A * p10 ^ e10) * (p10 - 1) := by ring
          _ < (B * powSum p10 e10) * (p10 - 1) := Nat.mul_lt_mul_of_pos_right hab (by omega)
          _ = B * (powSum p10 e10 * (p10 - 1)) := by ring
          _ < B * (p10 * p10 ^ e10) := Nat.mul_lt_mul_of_pos_left hlt_ps hB_pos
          _ = B * p10 * p10 ^ e10 := by ring
      have hlt' : 2 * A * (p10 - 1) < B * p10 := Nat.lt_of_mul_lt_mul_right hmul
      have hkp : k * p10 < 2 * A := by
        have hp1 : 1 ≤ p10 := hp10.pos
        dsimp [k]; zify [le_of_lt hdefA, hp1] at hlt' ⊢; linarith
      exact (Nat.le_div_iff_mul_le hk_pos).mpr (by nlinarith)
    have hdiv_le : (p9 + 2) / 30 ≤ p10 / 30 := Nat.div_le_div_right h910
    have hpm : p10 = (p9 + 2) / 30 * 30 + 30 * (p10 / 30 - (p9 + 2) / 30) + p10 % 30 := by
      clear h; have := Nat.div_add_mod p10 30; omega
    exact checkP10Loop_sound hp10 h47 h910 hp10_cap he2 hdefA hlt heq 120 ((p9 + 2) / 30 * 30)
      (p10 / 30 - (p9 + 2) / 30) hpm h

private lemma checkE9_sound {d8 s8 p8 p9 p10 e10 : ℕ}
    (hp9 : p9.Prime) (hp10 : p10.Prime) (h47_10 : 47 ≤ p10) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hD : DivBase d8) (hp8_dvd : p8 ∣ d8) (hp8_ge7 : 7 ≤ p8) :
    ∀ fuel k, checkE9 d8 s8 p8 p9 fuel (p9 ^ k) (powSum p9 k) = true →
      ∀ e9, k ≤ e9 → s8 * powSum p9 e9 < 2 * (d8 * p9 ^ e9) →
        d8 * p9 ^ e9 * p10 ^ e10 < LIM →
        s8 * powSum p9 e9 * powSum p10 e10 = 2 * (d8 * p9 ^ e9 * p10 ^ e10) + 6 → False
  | 0, _, h, _, _, _, _, _ => by simp [checkE9] at h
  | fuel + 1, k, h, e9, hke, hdef, hlt, heq => by
    have hpow_le : p9 ^ k ≤ p9 ^ e9 := Nat.pow_le_pow_right hp9.pos hke
    have hlt_k : d8 * p9 ^ k * (p9 + 2) < LIM := by
      clear h
      have h1 : p9 + 2 ≤ p10 ^ e10 := le_trans h910 (Nat.le_self_pow (Nat.ne_of_gt he10) p10)
      have h2 : d8 * p9 ^ k * (p9 + 2) ≤ d8 * p9 ^ e9 * p10 ^ e10 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left d8 hpow_le) h1
      exact lt_of_le_of_lt h2 hlt
    have hdef_k : s8 * powSum p9 k < 2 * (d8 * p9 ^ k) := by
      have hm := powSum_mono_ratio p9 hke
      have h1 : s8 * powSum p9 k * p9 ^ e9 < 2 * (d8 * p9 ^ k) * p9 ^ e9 := by
        calc s8 * powSum p9 k * p9 ^ e9 = s8 * (powSum p9 k * p9 ^ e9) := by ring
          _ ≤ s8 * (powSum p9 e9 * p9 ^ k) := Nat.mul_le_mul_left s8 hm
          _ = (s8 * powSum p9 e9) * p9 ^ k := by ring
          _ < (2 * (d8 * p9 ^ e9)) * p9 ^ k := Nat.mul_lt_mul_of_pos_right hdef (pow_pos hp9.pos k)
          _ = 2 * (d8 * p9 ^ k) * p9 ^ e9 := by ring
      exact Nat.lt_of_mul_lt_mul_right h1
    have hnotlim : ¬ d8 * p9 ^ k * (p9 + 2) ≥ LIM := Nat.not_le.mpr hlt_k
    have hnotdef : ¬ s8 * powSum p9 k ≥ 2 * (d8 * p9 ^ k) := Nat.not_le.mpr hdef_k
    rw [checkE9] at h
    simp only [hnotlim, hnotdef, ↓reduceIte] at h
    rcases Nat.eq_or_lt_of_le hke with rfl | hlt_ke
    · have hsp_dvd : powSum p9 k ∣ s8 * powSum p9 k * powSum p10 e10 :=
        ⟨s8 * powSum p10 e10, by ring⟩
      have hbad := spBad_false_of_E6 heq hsp_dvd (divBase_mul_right (divBase_mul_right hD))
      have hp8_mod : powSum p9 k % p8 ≠ 0 := by
        clear h
        intro hmod
        have hqS : p8 ∣ s8 * powSum p9 k * powSum p10 e10 := dvd_trans (Nat.dvd_of_mod_eq_zero hmod) hsp_dvd
        have hq6 : p8 ∣ 6 := by
          have hq2n : p8 ∣ 2 * (d8 * p9 ^ k * p10 ^ e10) :=
            dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp8_dvd (p9 ^ k)) (p10 ^ e10)) 2
          have hsub := Nat.dvd_sub hqS hq2n
          have : s8 * powSum p9 k * powSum p10 e10 - 2 * (d8 * p9 ^ k * p10 ^ e10) = 6 := by
            rw [heq]; exact Nat.add_sub_cancel_left _ 6
          rwa [this] at hsub
        have hle := Nat.le_of_dvd (by decide) hq6
        exact absurd (le_trans hp8_ge7 hle) (by decide)
      have hskip : (spBad (powSum p9 k) || (powSum p9 k % p8 == 0)) = false := by
        simp [hbad, hp8_mod]
      simp only [hskip, Bool.false_eq_true, ↓reduceIte] at h
      have hA_true : checkA (d8 * p9 ^ k) (s8 * powSum p9 k) p9 = true := by
        cases hc : checkA (d8 * p9 ^ k) (s8 * powSum p9 k) p9
        · simp [hc] at h
        · rfl
      exact checkA_sound hp10 h47_10 h910 he10 hdef hlt (by clear h hA_true; linarith) hA_true
    · have hrec : checkE9 d8 s8 p8 p9 fuel (p9 ^ k * p9) (powSum p9 k * p9 + 1) = true :=
        eq_true_of_if_then_else_false h
      have hpe : p9 ^ k * p9 = p9 ^ (k + 1) := by ring
      have hsp : powSum p9 k * p9 + 1 = powSum p9 (k + 1) := rfl
      rw [hpe, hsp] at hrec
      exact checkE9_sound hp9 hp10 h47_10 h910 he10 hD hp8_dvd hp8_ge7
        fuel (k + 1) hrec e9 hlt_ke hdef hlt heq

private lemma checkP9One_sound {d8 s8 p8 lo cap p9 e9 p10 e10 : ℕ}
    (hp9 : p9.Prime) (h47_9 : 47 ≤ p9) (hlo : lo ≤ p9) (hcap : p9 ≤ cap) (he9 : 1 ≤ e9)
    (hp10 : p10.Prime) (h47_10 : 47 ≤ p10) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hD : DivBase d8) (hp8_dvd : p8 ∣ d8) (hp8_ge7 : 7 ≤ p8)
    (hdef : s8 * powSum p9 e9 < 2 * (d8 * p9 ^ e9)) (hlt : d8 * p9 ^ e9 * p10 ^ e10 < LIM)
    (heq : s8 * powSum p9 e9 * powSum p10 e10 = 2 * (d8 * p9 ^ e9 * p10 ^ e10) + 6)
    (h : checkP9One d8 s8 p8 lo cap p9 = true) : False := by
  have h1 : (decide (p9 < lo) || decide (p9 > cap)) = false := by
    clear h; simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨Nat.not_lt.mpr hlo, Nat.not_lt.mpr hcap⟩
  have h2 : (p9 % 7 == 0 || p9 % 11 == 0 || p9 % 13 == 0 || p9 % 17 == 0 || p9 % 19 == 0) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    exact ⟨⟨⟨⟨prime_ge47_not_dvd hp9 h47_9 (by decide) (by decide),
      prime_ge47_not_dvd hp9 h47_9 (by decide) (by decide)⟩,
      prime_ge47_not_dvd hp9 h47_9 (by decide) (by decide)⟩,
      prime_ge47_not_dvd hp9 h47_9 (by decide) (by decide)⟩,
      prime_ge47_not_dvd hp9 h47_9 (by decide) (by decide)⟩
  rw [checkP9One] at h
  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at h
  have h' : checkE9 d8 s8 p8 p9 10 (p9 ^ 1) (powSum p9 1) = true := by
    simpa [pow_one, powSum] using h
  exact checkE9_sound hp9 hp10 h47_10 h910 he10 hD hp8_dvd hp8_ge7
    10 1 h' e9 he9 hdef hlt heq

private lemma checkP9Loop_sound {d8 s8 p8 lo cap p9 e9 p10 e10 : ℕ}
    (hp9 : p9.Prime) (h47_9 : 47 ≤ p9) (hlo : lo ≤ p9) (hcap : p9 ≤ cap) (he9 : 1 ≤ e9)
    (hp10 : p10.Prime) (h47_10 : 47 ≤ p10) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hD : DivBase d8) (hp8_dvd : p8 ∣ d8) (hp8_ge7 : 7 ≤ p8)
    (hdef : s8 * powSum p9 e9 < 2 * (d8 * p9 ^ e9)) (hlt : d8 * p9 ^ e9 * p10 ^ e10 < LIM)
    (heq : s8 * powSum p9 e9 * powSum p10 e10 = 2 * (d8 * p9 ^ e9 * p10 ^ e10) + 6) :
    ∀ fuel base m, p9 = base + 30 * m + p9 % 30 →
      checkP9Loop d8 s8 p8 lo cap fuel base = true → False
  | 0, _, _, _, h => by simp [checkP9Loop] at h
  | fuel + 1, base, m, hpm, h => by
    have hr := prime_ge47_mod30 hp9 h47_9
    have hbp : base < p9 := by clear h; rcases hr with hr | hr | hr | hr | hr | hr | hr | hr <;> omega
    have hlt_b : d8 * base * base < LIM := by
      clear h
      have h1 : base * base ≤ p9 * p10 := by nlinarith
      have h2 : p9 * p10 ≤ p9 ^ e9 * p10 ^ e10 :=
        Nat.mul_le_mul (Nat.le_self_pow (Nat.ne_of_gt he9) p9) (Nat.le_self_pow (Nat.ne_of_gt he10) p10)
      have h3 : d8 * base * base = d8 * (base * base) := by ring
      have h4 : d8 * (base * base) ≤ d8 * (p9 ^ e9 * p10 ^ e10) := Nat.mul_le_mul_left d8 (le_trans h1 h2)
      have h5 : d8 * (p9 ^ e9 * p10 ^ e10) = d8 * p9 ^ e9 * p10 ^ e10 := by ring
      exact lt_of_le_of_lt (by omega) hlt
    have hcond : (decide (base > cap) || decide (d8 * base * base ≥ LIM)) = false := by
      clear h; simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨by omega, Nat.not_le.mpr hlt_b⟩
    rw [checkP9Loop] at h
    simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨h1, h7'⟩, h11⟩, h13'⟩, h17'⟩, h19⟩, h23'⟩, h29'⟩, hrec⟩
    cases m with
    | zero =>
      rcases hr with hr | hr | hr | hr | hr | hr | hr | hr
      · rw [hr] at hpm; have hp_eq : p9 = base + 1 := by clear h1; omega
        rw [← hp_eq] at h1; exact checkP9One_sound hp9 h47_9 hlo hcap he9 hp10 h47_10 h910 he10 hD hp8_dvd hp8_ge7 hdef hlt heq h1
      · rw [hr] at hpm; have hp_eq : p9 = base + 7 := by clear h7'; omega
        rw [← hp_eq] at h7'; exact checkP9One_sound hp9 h47_9 hlo hcap he9 hp10 h47_10 h910 he10 hD hp8_dvd hp8_ge7 hdef hlt heq h7'
      · rw [hr] at hpm; have hp_eq : p9 = base + 11 := by clear h11; omega
        rw [← hp_eq] at h11; exact checkP9One_sound hp9 h47_9 hlo hcap he9 hp10 h47_10 h910 he10 hD hp8_dvd hp8_ge7 hdef hlt heq h11
      · rw [hr] at hpm; have hp_eq : p9 = base + 13 := by clear h13'; omega
        rw [← hp_eq] at h13'; exact checkP9One_sound hp9 h47_9 hlo hcap he9 hp10 h47_10 h910 he10 hD hp8_dvd hp8_ge7 hdef hlt heq h13'
      · rw [hr] at hpm; have hp_eq : p9 = base + 17 := by clear h17'; omega
        rw [← hp_eq] at h17'; exact checkP9One_sound hp9 h47_9 hlo hcap he9 hp10 h47_10 h910 he10 hD hp8_dvd hp8_ge7 hdef hlt heq h17'
      · rw [hr] at hpm; have hp_eq : p9 = base + 19 := by clear h19; omega
        rw [← hp_eq] at h19; exact checkP9One_sound hp9 h47_9 hlo hcap he9 hp10 h47_10 h910 he10 hD hp8_dvd hp8_ge7 hdef hlt heq h19
      · rw [hr] at hpm; have hp_eq : p9 = base + 23 := by clear h23'; omega
        rw [← hp_eq] at h23'; exact checkP9One_sound hp9 h47_9 hlo hcap he9 hp10 h47_10 h910 he10 hD hp8_dvd hp8_ge7 hdef hlt heq h23'
      · rw [hr] at hpm; have hp_eq : p9 = base + 29 := by clear h29'; omega
        rw [← hp_eq] at h29'; exact checkP9One_sound hp9 h47_9 hlo hcap he9 hp10 h47_10 h910 he10 hD hp8_dvd hp8_ge7 hdef hlt heq h29'
    | succ m' =>
      exact checkP9Loop_sound hp9 h47_9 hlo hcap he9 hp10 h47_10 h910 he10 hD hp8_dvd hp8_ge7 hdef hlt heq
        fuel (base + 30) m' (by clear hrec; omega) hrec

private lemma p9_cap_bound {d8 s8 p9 e9 p10 e10 : ℕ}
    (hp9 : p9.Prime) (hp10 : p10.Prime) (h910 : p9 + 2 ≤ p10)
    (hdef8 : s8 < 2 * d8)
    (hab : 2 * (d8 * p9 ^ e9 * p10 ^ e10) < s8 * powSum p9 e9 * powSum p10 e10) :
    p9 ≤ 2 * s8 / (2 * d8 - s8) + 2 := by
  have hr9 := powSum_ratio_le (e := e9) hp9 hp9.two_le (le_refl p9)
  have hr10 := powSum_ratio_le (e := e10) hp10 hp9.two_le (by omega)
  have hmul : 2 * d8 * (p9 - 1) ^ 2 * (p9 ^ e9 * p10 ^ e10) < s8 * p9 ^ 2 * (p9 ^ e9 * p10 ^ e10) := by
    calc 2 * d8 * (p9 - 1) ^ 2 * (p9 ^ e9 * p10 ^ e10)
        = (2 * (d8 * p9 ^ e9 * p10 ^ e10)) * (p9 - 1) ^ 2 := by ring
      _ < (s8 * powSum p9 e9 * powSum p10 e10) * (p9 - 1) ^ 2 :=
          Nat.mul_lt_mul_of_pos_right hab (pow_pos (by have := hp9.two_le; omega) 2)
      _ = s8 * ((powSum p9 e9 * (p9 - 1)) * (powSum p10 e10 * (p9 - 1))) := by ring
      _ ≤ s8 * ((p9 ^ e9 * p9) * (p10 ^ e10 * p9)) := Nat.mul_le_mul_left s8 (Nat.mul_le_mul hr9 hr10)
      _ = s8 * p9 ^ 2 * (p9 ^ e9 * p10 ^ e10) := by ring
  have hlt : 2 * d8 * (p9 - 1) ^ 2 < s8 * p9 ^ 2 := Nat.lt_of_mul_lt_mul_right hmul
  set k := 2 * d8 - s8
  have hk_pos : 0 < k := by omega
  by_contra hgt
  push Not at hgt
  have hq_lt : 2 * s8 / k < p9 - 2 := by omega
  have hkm : 2 * s8 < k * (p9 - 2) := by
    rw [mul_comm k]; exact (Nat.div_lt_iff_lt_mul hk_pos).mp hq_lt
  set m := p9 - 1
  have hp9_ge3 : 3 ≤ p9 := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.le_add_left 2 _) hgt)
  have hp9_eq : p9 = m + 1 := by dsimp [m]; omega
  have hm_ge2 : 2 ≤ m := by dsimp [m]; omega
  have hkm' : 2 * s8 < k * (m - 1) := by
    have : p9 - 2 = m - 1 := by dsimp [m]; omega
    rwa [this] at hkm
  have hd_eq : 2 * d8 = s8 + k := by omega
  rw [hp9_eq, hd_eq] at hlt
  have hkm1 : k * (m - 1) + k = k * m := by
    have : (m - 1) + 1 = m := by omega
    calc k * (m - 1) + k = k * ((m - 1) + 1) := by ring
      _ = k * m := by rw [this]
  nlinarith

private lemma p8_cap_bound {d s p8 e8 p9 e9 p10 e10 : ℕ}
    (hp8 : p8.Prime) (hp9 : p9.Prime) (hp10 : p10.Prime) (h89 : p8 + 2 ≤ p9) (h910 : p9 + 2 ≤ p10)
    (hdef : s < 2 * d)
    (hab : 2 * (d * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) < s * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) :
    p8 ≤ 3 * s / (2 * d - s) + 3 := by
  have hr8 := powSum_ratio_le (e := e8) hp8 hp8.two_le (le_refl p8)
  have hr9 := powSum_ratio_le (e := e9) hp9 hp8.two_le (by omega)
  have hr10 := powSum_ratio_le (e := e10) hp10 hp8.two_le (by omega)
  have hmul : 2 * d * (p8 - 1) ^ 3 * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10) <
      s * p8 ^ 3 * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by
    calc 2 * d * (p8 - 1) ^ 3 * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10)
        = (2 * (d * p8 ^ e8 * p9 ^ e9 * p10 ^ e10)) * (p8 - 1) ^ 3 := by ring
      _ < (s * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) * (p8 - 1) ^ 3 :=
          Nat.mul_lt_mul_of_pos_right hab (pow_pos (by have := hp8.two_le; omega) 3)
      _ = s * ((powSum p8 e8 * (p8 - 1)) * ((powSum p9 e9 * (p8 - 1)) * (powSum p10 e10 * (p8 - 1)))) := by ring
      _ ≤ s * ((p8 ^ e8 * p8) * ((p9 ^ e9 * p8) * (p10 ^ e10 * p8))) :=
          Nat.mul_le_mul_left s (Nat.mul_le_mul hr8 (Nat.mul_le_mul hr9 hr10))
      _ = s * p8 ^ 3 * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by ring
  have hlt : 2 * d * (p8 - 1) ^ 3 < s * p8 ^ 3 := Nat.lt_of_mul_lt_mul_right hmul
  set k := 2 * d - s
  have hk_pos : 0 < k := by omega
  by_contra hgt
  push Not at hgt
  have hq_lt : 3 * s / k < p8 - 3 := by omega
  have hkm : 3 * s < k * (p8 - 3) := by
    rw [mul_comm k]; exact (Nat.div_lt_iff_lt_mul hk_pos).mp hq_lt
  set m := p8 - 1
  have hp8_ge4 : 4 ≤ p8 := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.le_add_left 3 _) hgt)
  have hp8_eq : p8 = m + 1 := by dsimp [m]; omega
  have hm_ge3 : 3 ≤ m := by dsimp [m]; omega
  have hkm' : 3 * s < k * (m - 2) := by
    have : p8 - 3 = m - 2 := by dsimp [m]; omega
    rwa [this] at hkm
  have hd_eq : 2 * d = s + k := by omega
  rw [hp8_eq, hd_eq] at hlt
  have hkm2 : k * (m - 2) + 2 * k = k * m := by
    have : (m - 2) + 2 = m := by omega
    calc k * (m - 2) + 2 * k = k * ((m - 2) + 2) := by ring
      _ = k * m := by rw [this]
  have hkm_ge : 3 * s < k * m := by omega
  have h1 : 3 * s * m ^ 2 + 6 * s * m ≤ k * m ^ 3 := by
    calc 3 * s * m ^ 2 + 6 * s * m = 3 * s * m ^ 2 + 2 * m * (3 * s) := by ring
      _ ≤ k * (m - 2) * m ^ 2 + 2 * m * (k * m) :=
          Nat.add_le_add (Nat.mul_le_mul_right (m ^ 2) (le_of_lt hkm'))
            (Nat.mul_le_mul_left (2 * m) (le_of_lt hkm_ge))
      _ = (k * (m - 2) + 2 * k) * m ^ 2 := by ring
      _ = k * m * m ^ 2 := by rw [hkm2]
      _ = k * m ^ 3 := by ring
  nlinarith

private lemma checkE8_sound_from1 {d s p8 e8 p9 e9 p10 e10 : ℕ}
    (hp8 : p8.Prime) (h47_8 : 47 ≤ p8) (he8 : 1 ≤ e8)
    (hp9 : p9.Prime) (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hp10 : p10.Prime) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hD : DivBase d)
    (hdef8 : s * powSum p8 e8 < 2 * (d * p8 ^ e8))
    (hdef9 : s * powSum p8 e8 * powSum p9 e9 < 2 * (d * p8 ^ e8 * p9 ^ e9))
    (hlt : d * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIM)
    (heq : s * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 = 2 * (d * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) + 6)
    (h : checkE8 d s p8 10 p8 (p8 + 1) = true) : False := by
  have go : ∀ fuel k, 1 ≤ k → checkE8 d s p8 fuel (p8 ^ k) (powSum p8 k) = true →
      k ≤ e8 → False := by
    intro fuel
    induction fuel with
    | zero => intro _ _ h0 _; simp [checkE8] at h0
    | succ fuel ih =>
      intro k hk1 hf hke
      have hpow_le : p8 ^ k ≤ p8 ^ e8 := Nat.pow_le_pow_right hp8.pos hke
      have hlt_k : d * p8 ^ k * (p8 + 2) * (p8 + 4) < LIM := by
        clear hf
        have h1 : p8 + 2 ≤ p9 ^ e9 := le_trans h89 (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
        have h2 : p8 + 4 ≤ p10 ^ e10 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he10) p10)
        have h3 : d * p8 ^ k * (p8 + 2) * (p8 + 4) ≤ d * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left d hpow_le) h1) h2
        exact lt_of_le_of_lt h3 hlt
      have hdef_k : s * powSum p8 k < 2 * (d * p8 ^ k) := by
        have hm := powSum_mono_ratio p8 hke
        have h1 : s * powSum p8 k * p8 ^ e8 < 2 * (d * p8 ^ k) * p8 ^ e8 := by
          calc s * powSum p8 k * p8 ^ e8 = s * (powSum p8 k * p8 ^ e8) := by ring
            _ ≤ s * (powSum p8 e8 * p8 ^ k) := Nat.mul_le_mul_left s hm
            _ = (s * powSum p8 e8) * p8 ^ k := by ring
            _ < (2 * (d * p8 ^ e8)) * p8 ^ k := Nat.mul_lt_mul_of_pos_right hdef8 (pow_pos hp8.pos k)
            _ = 2 * (d * p8 ^ k) * p8 ^ e8 := by ring
        exact Nat.lt_of_mul_lt_mul_right h1
      have hnotlim : ¬ d * p8 ^ k * (p8 + 2) * (p8 + 4) ≥ LIM := Nat.not_le.mpr hlt_k
      have hnotdef : ¬ s * powSum p8 k ≥ 2 * (d * p8 ^ k) := Nat.not_le.mpr hdef_k
      rw [checkE8] at hf
      simp only [hnotlim, hnotdef, ↓reduceIte] at hf
      rcases Nat.eq_or_lt_of_le hke with rfl | hlt_ke
      · have hsp_dvd : powSum p8 k ∣ s * powSum p8 k * powSum p9 e9 * powSum p10 e10 :=
          ⟨s * powSum p9 e9 * powSum p10 e10, by ring⟩
        have hbad := spBad_false_of_E6 heq hsp_dvd (divBase_mul_right (divBase_mul_right (divBase_mul_right hD)))
        simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hf
        have hloop_true : checkP9Loop (d * p8 ^ k) (s * powSum p8 k) p8 (p8 + 2)
            (2 * (s * powSum p8 k) / (2 * (d * p8 ^ k) - s * powSum p8 k) + 2) 500
            ((p8 + 2) / 30 * 30) = true := by
          cases hc : checkP9Loop (d * p8 ^ k) (s * powSum p8 k) p8 (p8 + 2)
              (2 * (s * powSum p8 k) / (2 * (d * p8 ^ k) - s * powSum p8 k) + 2) 500
              ((p8 + 2) / 30 * 30)
          · simp [hc] at hf
          · rfl
        have hab9 : 2 * (d * p8 ^ k * p9 ^ e9 * p10 ^ e10) < s * powSum p8 k * powSum p9 e9 * powSum p10 e10 := by
          clear hf hloop_true; omega
        have hcap9 := p9_cap_bound hp9 hp10 h910 hdef8 hab9
        have hdiv_le : (p8 + 2) / 30 ≤ p9 / 30 := Nat.div_le_div_right h89
        have hpm : p9 = (p8 + 2) / 30 * 30 + 30 * (p9 / 30 - (p8 + 2) / 30) + p9 % 30 := by
          clear hf hloop_true; have := Nat.div_add_mod p9 30; omega
        exact checkP9Loop_sound hp9 (by clear hf hloop_true; omega) h89 hcap9 he9 hp10 (by clear hf hloop_true; omega) h910 he10
          (divBase_mul_right hD)
          (dvd_mul_of_dvd_right (dvd_pow_self p8 (Nat.ne_of_gt hk1)) d) (by clear hf hloop_true; omega)
          hdef9 hlt heq 500 ((p8 + 2) / 30 * 30) (p9 / 30 - (p8 + 2) / 30) hpm hloop_true
      · have hrec : checkE8 d s p8 fuel (p8 ^ k * p8) (powSum p8 k * p8 + 1) = true := by
          cases hok : (if spBad (powSum p8 k) then true else
              checkP9Loop (d * p8 ^ k) (s * powSum p8 k) p8 (p8 + 2)
                (2 * (s * powSum p8 k) / (2 * (d * p8 ^ k) - s * powSum p8 k) + 2) 500
                ((p8 + 2) / 30 * 30))
          · simp [hok] at hf
          · simpa [hok] using hf
        have hpe : p8 ^ k * p8 = p8 ^ (k + 1) := by ring
        have hsp : powSum p8 k * p8 + 1 = powSum p8 (k + 1) := rfl
        rw [hpe, hsp] at hrec
        exact ih (k + 1) (Nat.le_succ_of_le hk1) hrec hlt_ke
  have h' : checkE8 d s p8 10 (p8 ^ 1) (powSum p8 1) = true := by
    simpa [pow_one, powSum] using h
  exact go 10 1 (le_refl 1) h' he8

private lemma checkP8One_sound {d s cap p8 e8 p9 e9 p10 e10 : ℕ}
    (hp8 : p8.Prime) (h47_8 : 47 ≤ p8) (hcap : p8 ≤ cap) (he8 : 1 ≤ e8)
    (hp9 : p9.Prime) (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hp10 : p10.Prime) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hD : DivBase d)
    (hdef8 : s * powSum p8 e8 < 2 * (d * p8 ^ e8))
    (hdef9 : s * powSum p8 e8 * powSum p9 e9 < 2 * (d * p8 ^ e8 * p9 ^ e9))
    (hlt : d * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIM)
    (heq : s * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 = 2 * (d * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) + 6)
    (h : checkP8One d s cap p8 = true) : False := by
  have h1 : (decide (p8 < 47) || decide (p8 > cap)) = false := by
    clear h; simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨Nat.not_lt.mpr h47_8, Nat.not_lt.mpr hcap⟩
  have h2 : (p8 % 7 == 0 || p8 % 11 == 0 || p8 % 13 == 0 || p8 % 17 == 0 || p8 % 19 == 0 || p8 % 23 == 0 || p8 % 29 == 0) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    exact ⟨⟨⟨⟨⟨⟨prime_ge47_not_dvd hp8 h47_8 (by decide) (by decide),
      prime_ge47_not_dvd hp8 h47_8 (by decide) (by decide)⟩,
      prime_ge47_not_dvd hp8 h47_8 (by decide) (by decide)⟩,
      prime_ge47_not_dvd hp8 h47_8 (by decide) (by decide)⟩,
      prime_ge47_not_dvd hp8 h47_8 (by decide) (by decide)⟩,
      prime_ge47_not_dvd hp8 h47_8 (by decide) (by decide)⟩,
      prime_ge47_not_dvd hp8 h47_8 (by decide) (by decide)⟩
  rw [checkP8One] at h
  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at h
  exact checkE8_sound_from1 hp8 h47_8 he8 hp9 h89 he9 hp10 h910 he10
    hD hdef8 hdef9 hlt heq h

private lemma checkP8Loop_sound {d s cap p8 e8 p9 e9 p10 e10 : ℕ}
    (hp8 : p8.Prime) (h47_8 : 47 ≤ p8) (hcap : p8 ≤ cap) (he8 : 1 ≤ e8)
    (hp9 : p9.Prime) (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hp10 : p10.Prime) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hD : DivBase d)
    (hdef8 : s * powSum p8 e8 < 2 * (d * p8 ^ e8))
    (hdef9 : s * powSum p8 e8 * powSum p9 e9 < 2 * (d * p8 ^ e8 * p9 ^ e9))
    (hlt : d * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIM)
    (heq : s * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 = 2 * (d * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) + 6) :
    ∀ fuel base m, p8 = base + 30 * m + p8 % 30 →
      checkP8Loop d s cap fuel base = true → False
  | 0, _, _, _, h => by simp [checkP8Loop] at h
  | fuel + 1, base, m, hpm, h => by
    have hr := prime_ge47_mod30 hp8 h47_8
    have hbp : base < p8 := by clear h; rcases hr with hr | hr | hr | hr | hr | hr | hr | hr <;> omega
    have hlt_b : d * base * base * base < LIM := by
      clear h
      have h1 : base * base * base ≤ p8 * p9 * p10 := by
        have ha : base * base ≤ p8 * p9 := by nlinarith
        exact Nat.mul_le_mul ha (by omega)
      have h2 : p8 * p9 * p10 ≤ p8 ^ e8 * p9 ^ e9 * p10 ^ e10 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_self_pow (Nat.ne_of_gt he8) p8) (Nat.le_self_pow (Nat.ne_of_gt he9) p9))
          (Nat.le_self_pow (Nat.ne_of_gt he10) p10)
      have h3 : d * base * base * base = d * (base * base * base) := by ring
      have h4 : d * (base * base * base) ≤ d * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := Nat.mul_le_mul_left d (le_trans h1 h2)
      have h5 : d * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10) = d * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by ring
      exact lt_of_le_of_lt (by omega) hlt
    have hcond : (decide (base > cap) || decide (d * base * base * base ≥ LIM)) = false := by
      clear h; simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨by omega, Nat.not_le.mpr hlt_b⟩
    rw [checkP8Loop] at h
    simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨h1, h7'⟩, h11⟩, h13'⟩, h17'⟩, h19⟩, h23'⟩, h29'⟩, hrec⟩
    cases m with
    | zero =>
      rcases hr with hr | hr | hr | hr | hr | hr | hr | hr
      · rw [hr] at hpm; have hp_eq : p8 = base + 1 := by clear h1; omega
        rw [← hp_eq] at h1; exact checkP8One_sound hp8 h47_8 hcap he8 hp9 h89 he9 hp10 h910 he10 hD hdef8 hdef9 hlt heq h1
      · rw [hr] at hpm; have hp_eq : p8 = base + 7 := by clear h7'; omega
        rw [← hp_eq] at h7'; exact checkP8One_sound hp8 h47_8 hcap he8 hp9 h89 he9 hp10 h910 he10 hD hdef8 hdef9 hlt heq h7'
      · rw [hr] at hpm; have hp_eq : p8 = base + 11 := by clear h11; omega
        rw [← hp_eq] at h11; exact checkP8One_sound hp8 h47_8 hcap he8 hp9 h89 he9 hp10 h910 he10 hD hdef8 hdef9 hlt heq h11
      · rw [hr] at hpm; have hp_eq : p8 = base + 13 := by clear h13'; omega
        rw [← hp_eq] at h13'; exact checkP8One_sound hp8 h47_8 hcap he8 hp9 h89 he9 hp10 h910 he10 hD hdef8 hdef9 hlt heq h13'
      · rw [hr] at hpm; have hp_eq : p8 = base + 17 := by clear h17'; omega
        rw [← hp_eq] at h17'; exact checkP8One_sound hp8 h47_8 hcap he8 hp9 h89 he9 hp10 h910 he10 hD hdef8 hdef9 hlt heq h17'
      · rw [hr] at hpm; have hp_eq : p8 = base + 19 := by clear h19; omega
        rw [← hp_eq] at h19; exact checkP8One_sound hp8 h47_8 hcap he8 hp9 h89 he9 hp10 h910 he10 hD hdef8 hdef9 hlt heq h19
      · rw [hr] at hpm; have hp_eq : p8 = base + 23 := by clear h23'; omega
        rw [← hp_eq] at h23'; exact checkP8One_sound hp8 h47_8 hcap he8 hp9 h89 he9 hp10 h910 he10 hD hdef8 hdef9 hlt heq h23'
      · rw [hr] at hpm; have hp_eq : p8 = base + 29 := by clear h29'; omega
        rw [← hp_eq] at h29'; exact checkP8One_sound hp8 h47_8 hcap he8 hp9 h89 he9 hp10 h910 he10 hD hdef8 hdef9 hlt heq h29'
    | succ m' =>
      exact checkP8Loop_sound hp8 h47_8 hcap he8 hp9 h89 he9 hp10 h910 he10 hD hdef8 hdef9 hlt heq
        fuel (base + 30) m' (by clear hrec; omega) hrec

private lemma checkTuple_sound {d s p8 e8 p9 e9 p10 e10 : ℕ}
    (hp8 : p8.Prime) (h47_8 : 47 ≤ p8) (he8 : 1 ≤ e8)
    (hp9 : p9.Prime) (h53_9 : 53 ≤ p9) (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hp10 : p10.Prime) (h59_10 : 59 ≤ p10) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hD : DivBase d)
    (hdef : s < 2 * d)
    (hdef8 : s * powSum p8 e8 < 2 * (d * p8 ^ e8))
    (hdef9 : s * powSum p8 e8 * powSum p9 e9 < 2 * (d * p8 ^ e8 * p9 ^ e9))
    (hlt : d * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIM)
    (heq : s * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 = 2 * (d * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) + 6)
    (h : checkTuple d s = true) : False := by
  have hlt_min : d * 47 * 53 * 59 < LIM := by
    clear h
    have h1 : 47 ≤ p8 ^ e8 := le_trans h47_8 (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
    have h2 : 53 ≤ p9 ^ e9 := le_trans h53_9 (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
    have h3 : 59 ≤ p10 ^ e10 := le_trans h59_10 (Nat.le_self_pow (Nat.ne_of_gt he10) p10)
    have h4 : d * 47 * 53 * 59 ≤ d * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left d h1) h2) h3
    exact lt_of_le_of_lt h4 hlt
  have h1 : ¬ d * 47 * 53 * 59 ≥ LIM := Nat.not_le.mpr hlt_min
  have h2 : ¬ s ≥ 2 * d := Nat.not_le.mpr hdef
  rw [checkTuple] at h
  simp only [h1, h2, ↓reduceIte] at h
  have hab8 : 2 * (d * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) < s * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 := by
    clear h; omega
  have hcap8 := p8_cap_bound hp8 hp9 hp10 h89 h910 hdef hab8
  have hpm : p8 = 30 + 30 * (p8 / 30 - 1) + p8 % 30 := by
    clear h; have := Nat.div_add_mod p8 30; omega
  exact checkP8Loop_sound hp8 h47_8 hcap8 he8 hp9 h89 he9 hp10 h910 he10
    hD hdef8 hdef9 hlt heq 40 30 (p8 / 30 - 1) hpm h

private lemma no_E6_case {e2 e4 e5 e6 e7 p8 e8 p9 e9 p10 e10 : ℕ}
    (he2 : 1 ≤ e2) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6) (he7 : 1 ≤ e7)
    (hp8 : p8.Prime) (h47_8 : 47 ≤ p8) (he8 : 1 ≤ e8)
    (hp9 : p9.Prime) (h53_9 : 53 ≤ p9) (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hp10 : p10.Prime) (h59_10 : 59 ≤ p10) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hdef : 4 * powSum 7 e2 * 183 * powSum 17 e4 * powSum 23 e5 * powSum 29 e6 * powSum 31 e7 <
      2 * (3 * 169 * 7 ^ e2 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * 31 ^ e7))
    (hdef8 : 4 * powSum 7 e2 * 183 * powSum 17 e4 * powSum 23 e5 * powSum 29 e6 * powSum 31 e7 * powSum p8 e8 <
      2 * (3 * 169 * 7 ^ e2 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * 31 ^ e7 * p8 ^ e8))
    (hdef9 : 4 * powSum 7 e2 * 183 * powSum 17 e4 * powSum 23 e5 * powSum 29 e6 * powSum 31 e7 * powSum p8 e8 * powSum p9 e9 <
      2 * (3 * 169 * 7 ^ e2 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * 31 ^ e7 * p8 ^ e8 * p9 ^ e9))
    (hlt : 3 * 169 * 7 ^ e2 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * 31 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIM)
    (heq : 4 * powSum 7 e2 * 183 * powSum 17 e4 * powSum 23 e5 * powSum 29 e6 * powSum 31 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 =
      2 * (3 * 169 * 7 ^ e2 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * 31 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) + 6) : False := by
  set d2 := 3 * 169 * 7 ^ e2
  set s2 := 4 * 183 * powSum 7 e2
  set d4 := d2 * 17 ^ e4
  set s4 := s2 * powSum 17 e4
  set d5 := d4 * 23 ^ e5
  set s5 := s4 * powSum 23 e5
  set d6 := d5 * 29 ^ e6
  set s6 := s5 * powSum 29 e6
  set d := d6 * 31 ^ e7
  set s := s6 * powSum 31 e7
  have hs_eq : s = 4 * powSum 7 e2 * 183 * powSum 17 e4 * powSum 23 e5 * powSum 29 e6 * powSum 31 e7 := by
    dsimp [s, s6, s5, s4, s2]; ring
  have hd_eq : d = 3 * 169 * 7 ^ e2 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * 31 ^ e7 := by
    dsimp [d, d6, d5, d4, d2]
  rw [← hs_eq] at hdef hdef8 hdef9 heq
  have hD : DivBase d :=
    ⟨by rw [hd_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 7 (Nat.ne_of_gt he2)) _) _) _) _) _,
     by rw [hd_eq]; exact ⟨3 * 13 * 7 ^ e2 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * 31 ^ e7, by ring⟩,
     by rw [hd_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 17 (Nat.ne_of_gt he4)) _) _) _) _,
     by rw [hd_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 23 (Nat.ne_of_gt he5)) _) _) _,
     by rw [hd_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 29 (Nat.ne_of_gt he6)) _) _,
     by rw [hd_eq]; exact dvd_mul_of_dvd_right (dvd_pow_self 31 (Nat.ne_of_gt he7)) _⟩
  have hsp_bad_false : ∀ sp, sp ∣ s → spBad sp = false := fun sp hsp =>
    spBad_false_of_E6 heq (dvd_trans hsp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl s) _) _) _))
      (divBase_mul_right (divBase_mul_right (divBase_mul_right hD)))
  have htail_ge : 47 * 53 * 59 ≤ p8 ^ e8 * p9 ^ e9 * p10 ^ e10 :=
    Nat.mul_le_mul (Nat.mul_le_mul (le_trans h47_8 (Nat.le_self_pow (by omega) p8))
      (le_trans h53_9 (Nat.le_self_pow (by omega) p9)))
      (le_trans h59_10 (Nat.le_self_pow (by omega) p10))
  have hstep7 : ∀ fuel k, checkAllE7 d6 s6 fuel (31 ^ k) (powSum 31 k) = true → k ≤ e7 → False := by
    intro fuel; induction fuel with
    | zero => intro _ h _; simp [checkAllE7] at h
    | succ fuel ih =>
      intro k h hke
      have hlt_k : d6 * 31 ^ k * 47 * 53 * 59 < LIM := by
        clear h
        have h1 : 31 ^ k ≤ 31 ^ e7 := Nat.pow_le_pow_right (by decide) hke
        have h2 : d6 * 31 ^ k * 47 * 53 * 59 = (d6 * 31 ^ k) * (47 * 53 * 59) := by ring
        have h3 : d * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 = (d6 * 31 ^ e7) * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by dsimp [d]; ring
        have h4 := Nat.mul_le_mul (Nat.mul_le_mul_left d6 h1) htail_ge
        rw [← h2, ← h3] at h4
        exact lt_of_le_of_lt h4 hlt
      have hnotlim : ¬ d6 * 31 ^ k * 47 * 53 * 59 ≥ LIM := Nat.not_le.mpr hlt_k
      rw [checkAllE7] at h
      simp only [hnotlim, ↓reduceIte] at h
      rcases Nat.eq_or_lt_of_le hke with rfl | hlt_ke
      · have hbad : spBad (powSum 31 k) = false := hsp_bad_false _ (dvd_mul_left _ _)
        simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
        have ht : checkTuple d s = true := by
          cases hc : checkTuple (d6 * 31 ^ k) (s6 * powSum 31 k)
          · simp [hc] at h
          · rfl
        exact checkTuple_sound hp8 h47_8 he8 hp9 h53_9 h89 he9 hp10 h59_10 h910 he10
          hD hdef hdef8 hdef9 hlt heq ht
      · have hrec : checkAllE7 d6 s6 fuel (31 ^ k * 31) (powSum 31 k * 31 + 1) = true :=
          eq_true_of_if_false_else h
        have hpe : 31 ^ k * 31 = 31 ^ (k + 1) := by ring
        have hsp : powSum 31 k * 31 + 1 = powSum 31 (k + 1) := rfl
        rw [hpe, hsp] at hrec; exact ih (k + 1) hrec hlt_ke
  have hstep6 : ∀ fuel k, checkAllE6 d5 s5 fuel (29 ^ k) (powSum 29 k) = true → k ≤ e6 → False := by
    intro fuel; induction fuel with
    | zero => intro _ h _; simp [checkAllE6] at h
    | succ fuel ih =>
      intro k h hke
      have hlt_k : d5 * 29 ^ k * 31 * 47 * 53 * 59 < LIM := by
        clear h
        have h1 : 29 ^ k * 31 ≤ 29 ^ e6 * 31 ^ e7 :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hke) (Nat.le_self_pow (Nat.ne_of_gt he7) 31)
        have h2 : d5 * 29 ^ k * 31 * 47 * 53 * 59 = d5 * (29 ^ k * 31) * (47 * 53 * 59) := by ring
        have h3 : d * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 = d5 * (29 ^ e6 * 31 ^ e7) * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by dsimp [d, d6]; ring
        have h4 := Nat.mul_le_mul (Nat.mul_le_mul_left d5 h1) htail_ge
        rw [← h2, ← h3] at h4
        exact lt_of_le_of_lt h4 hlt
      have hnotlim : ¬ d5 * 29 ^ k * 31 * 47 * 53 * 59 ≥ LIM := Nat.not_le.mpr hlt_k
      rw [checkAllE6] at h
      simp only [hnotlim, ↓reduceIte] at h
      rcases Nat.eq_or_lt_of_le hke with rfl | hlt_ke
      · have hbad : spBad (powSum 29 k) = false := hsp_bad_false _ (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
        simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
        have ht : checkAllE7 d6 s6 8 31 32 = true := by
          cases hc : checkAllE7 (d5 * 29 ^ k) (s5 * powSum 29 k) 8 31 32
          · simp [hc] at h
          · rfl
        exact hstep7 8 1 (by simpa [powSum] using ht) he7
      · have hrec : checkAllE6 d5 s5 fuel (29 ^ k * 29) (powSum 29 k * 29 + 1) = true :=
          eq_true_of_if_false_else h
        have hpe : 29 ^ k * 29 = 29 ^ (k + 1) := by ring
        have hsp : powSum 29 k * 29 + 1 = powSum 29 (k + 1) := rfl
        rw [hpe, hsp] at hrec; exact ih (k + 1) hrec hlt_ke
  have hstep5 : ∀ fuel k, checkAllE5 d4 s4 fuel (23 ^ k) (powSum 23 k) = true → k ≤ e5 → False := by
    intro fuel; induction fuel with
    | zero => intro _ h _; simp [checkAllE5] at h
    | succ fuel ih =>
      intro k h hke
      have hlt_k : d4 * 23 ^ k * 29 * 31 * 47 * 53 * 59 < LIM := by
        clear h
        have h1 : 23 ^ k * 29 * 31 ≤ 23 ^ e5 * 29 ^ e6 * 31 ^ e7 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hke) (Nat.le_self_pow (Nat.ne_of_gt he6) 29))
            (Nat.le_self_pow (Nat.ne_of_gt he7) 31)
        have h2 : d4 * 23 ^ k * 29 * 31 * 47 * 53 * 59 = d4 * (23 ^ k * 29 * 31) * (47 * 53 * 59) := by ring
        have h3 : d * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 = d4 * (23 ^ e5 * 29 ^ e6 * 31 ^ e7) * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by dsimp [d, d6, d5]; ring
        have h4 := Nat.mul_le_mul (Nat.mul_le_mul_left d4 h1) htail_ge
        rw [← h2, ← h3] at h4
        exact lt_of_le_of_lt h4 hlt
      have hnotlim : ¬ d4 * 23 ^ k * 29 * 31 * 47 * 53 * 59 ≥ LIM := Nat.not_le.mpr hlt_k
      rw [checkAllE5] at h
      simp only [hnotlim, ↓reduceIte] at h
      rcases Nat.eq_or_lt_of_le hke with rfl | hlt_ke
      · have hbad : spBad (powSum 23 k) = false := hsp_bad_false _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
        simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
        have ht : checkAllE6 d5 s5 8 29 30 = true := by
          cases hc : checkAllE6 (d4 * 23 ^ k) (s4 * powSum 23 k) 8 29 30
          · simp [hc] at h
          · rfl
        exact hstep6 8 1 (by simpa [powSum] using ht) he6
      · have hrec : checkAllE5 d4 s4 fuel (23 ^ k * 23) (powSum 23 k * 23 + 1) = true :=
          eq_true_of_if_false_else h
        have hpe : 23 ^ k * 23 = 23 ^ (k + 1) := by ring
        have hsp : powSum 23 k * 23 + 1 = powSum 23 (k + 1) := rfl
        rw [hpe, hsp] at hrec; exact ih (k + 1) hrec hlt_ke
  have hstep4 : ∀ fuel k, checkAllE4 d2 s2 fuel (17 ^ k) (powSum 17 k) = true → k ≤ e4 → False := by
    intro fuel; induction fuel with
    | zero => intro _ h _; simp [checkAllE4] at h
    | succ fuel ih =>
      intro k h hke
      have hlt_k : d2 * 17 ^ k * 23 * 29 * 31 * 47 * 53 * 59 < LIM := by
        clear h
        have h1 : 17 ^ k * 23 * 29 * 31 ≤ 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * 31 ^ e7 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hke)
            (Nat.le_self_pow (Nat.ne_of_gt he5) 23)) (Nat.le_self_pow (Nat.ne_of_gt he6) 29)) (Nat.le_self_pow (Nat.ne_of_gt he7) 31)
        have h2 : d2 * 17 ^ k * 23 * 29 * 31 * 47 * 53 * 59 = d2 * (17 ^ k * 23 * 29 * 31) * (47 * 53 * 59) := by ring
        have h3 : d * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 = d2 * (17 ^ e4 * 23 ^ e5 * 29 ^ e6 * 31 ^ e7) * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by dsimp [d, d6, d5, d4]; ring
        have h4 := Nat.mul_le_mul (Nat.mul_le_mul_left d2 h1) htail_ge
        rw [← h2, ← h3] at h4
        exact lt_of_le_of_lt h4 hlt
      have hnotlim : ¬ d2 * 17 ^ k * 23 * 29 * 31 * 47 * 53 * 59 ≥ LIM := Nat.not_le.mpr hlt_k
      rw [checkAllE4] at h
      simp only [hnotlim, ↓reduceIte] at h
      rcases Nat.eq_or_lt_of_le hke with rfl | hlt_ke
      · have hbad : spBad (powSum 17 k) = false := hsp_bad_false _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _)
        simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
        have ht : checkAllE5 d4 s4 8 23 24 = true := by
          cases hc : checkAllE5 (d2 * 17 ^ k) (s2 * powSum 17 k) 8 23 24
          · simp [hc] at h
          · rfl
        exact hstep5 8 1 (by simpa [powSum] using ht) he5
      · have hrec : checkAllE4 d2 s2 fuel (17 ^ k * 17) (powSum 17 k * 17 + 1) = true :=
          eq_true_of_if_false_else h
        have hpe : 17 ^ k * 17 = 17 ^ (k + 1) := by ring
        have hsp : powSum 17 k * 17 + 1 = powSum 17 (k + 1) := rfl
        rw [hpe, hsp] at hrec; exact ih (k + 1) hrec hlt_ke
  have hstep2 : ∀ fuel k, checkAllE2 fuel (7 ^ k) (powSum 7 k) = true → k ≤ e2 → False := by
    intro fuel; induction fuel with
    | zero => intro _ h _; simp [checkAllE2] at h
    | succ fuel ih =>
      intro k h hke
      have hlt_k : 3 * 169 * 7 ^ k * 17 * 23 * 29 * 31 * 47 * 53 * 59 < LIM := by
        clear h
        have h1 : 7 ^ k * 17 * 23 * 29 * 31 ≤ 7 ^ e2 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * 31 ^ e7 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hke)
            (Nat.le_self_pow (Nat.ne_of_gt he4) 17)) (Nat.le_self_pow (Nat.ne_of_gt he5) 23))
            (Nat.le_self_pow (Nat.ne_of_gt he6) 29)) (Nat.le_self_pow (Nat.ne_of_gt he7) 31)
        have h2 : 3 * 169 * 7 ^ k * 17 * 23 * 29 * 31 * 47 * 53 * 59 = (3 * 169) * (7 ^ k * 17 * 23 * 29 * 31) * (47 * 53 * 59) := by ring
        have h3 : d * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 = (3 * 169) * (7 ^ e2 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * 31 ^ e7) * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by rw [hd_eq]; ring
        have h4 := Nat.mul_le_mul (Nat.mul_le_mul_left (3 * 169) h1) htail_ge
        rw [← h2, ← h3] at h4
        exact lt_of_le_of_lt h4 hlt
      have hnotlim : ¬ 3 * 169 * 7 ^ k * 17 * 23 * 29 * 31 * 47 * 53 * 59 ≥ LIM := Nat.not_le.mpr hlt_k
      rw [checkAllE2] at h
      simp only [hnotlim, ↓reduceIte] at h
      rcases Nat.eq_or_lt_of_le hke with rfl | hlt_ke
      · have hbad : spBad (powSum 7 k) = false := hsp_bad_false _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _)
        simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
        have ht : checkAllE4 d2 s2 9 17 18 = true := by
          cases hc : checkAllE4 (3 * 169 * 7 ^ k) (4 * 183 * powSum 7 k) 9 17 18
          · simp [hc] at h
          · rfl
        exact hstep4 9 1 (by simpa [powSum] using ht) he4
      · have hrec : checkAllE2 fuel (7 ^ k * 7) (powSum 7 k * 7 + 1) = true :=
          eq_true_of_if_false_else h
        have hpe : 7 ^ k * 7 = 7 ^ (k + 1) := by ring
        have hsp : powSum 7 k * 7 + 1 = powSum 7 (k + 1) := rfl
        rw [hpe, hsp] at hrec; exact ih (k + 1) hrec hlt_ke
  exact hstep2 12 1 (by simpa [powSum] using checkAllE2_ok) he2

/- ### Part 5: Main assembly -/

private theorem solve_case {e2 e4 e5 e6 e7 p8 e8 p9 e9 p10 e10 : ℕ}
    (he2 : 1 ≤ e2) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6) (he7 : 1 ≤ e7)
    (hp8 : p8.Prime) (hp8_odd : Odd p8) (h45_8 : 45 ≤ p8) (he8 : 1 ≤ e8)
    (hp9 : p9.Prime) (hp9_odd : Odd p9) (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hp10 : p10.Prime) (hp10_odd : Odd p10) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hlt : 3 * 169 * 7 ^ e2 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * 31 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIM)
    (hweird : (3 * 169 * 7 ^ e2 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * 31 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10).Weird)
    (hdef_all : ∀ d ∈ (3 * 169 * 7 ^ e2 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * 31 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10).properDivisors, d.Deficient) : False := by
  have h47_8 : 47 ≤ p8 := by
    rcases hp8_odd with ⟨k, hk⟩
    by_contra hlt'
    have h45 : p8 = 45 := by omega
    rw [h45] at hp8
    rcases hp8.eq_one_or_self_of_dvd 3 ⟨15, rfl⟩ with h | h <;> omega
  have h53_9 : 53 ≤ p9 := by
    rcases hp9_odd with ⟨k, hk⟩
    by_contra hlt'
    have hc : p9 = 49 ∨ p9 = 51 := by omega
    rcases hc with h | h
    · rw [h] at hp9; rcases hp9.eq_one_or_self_of_dvd 7 ⟨7, rfl⟩ with h1 | h1 <;> omega
    · rw [h] at hp9; rcases hp9.eq_one_or_self_of_dvd 3 ⟨17, rfl⟩ with h1 | h1 <;> omega
  have h59_10 : 59 ≤ p10 := by
    rcases hp10_odd with ⟨k, hk⟩
    by_contra hlt'
    have hc : p10 = 55 ∨ p10 = 57 := by omega
    rcases hc with h | h
    · rw [h] at hp10; rcases hp10.eq_one_or_self_of_dvd 5 ⟨11, rfl⟩ with h1 | h1 <;> omega
    · rw [h] at hp10; rcases hp10.eq_one_or_self_of_dvd 3 ⟨19, rfl⟩ with h1 | h1 <;> omega
  set d := 3 * 169 * 7 ^ e2 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * 31 ^ e7
  set d8 := d * p8 ^ e8
  set A := d8 * p9 ^ e9
  set n := A * p10 ^ e10
  have cop_p : ∀ q r : ℕ, q.Prime → r.Prime → q ≠ r → q.Coprime r :=
    fun q r hq hr hne => hq.coprime_iff_not_dvd.mpr fun hd => hne ((Nat.prime_dvd_prime_iff_eq hq hr).mp hd)
  have hcop_base : ∀ p : ℕ, p.Prime → 32 < p → d.Coprime p := by
    intro p hp h32
    dsimp [d]
    have h507 : (507 : ℕ) = 3 * 13 ^ 2 := by decide
    rw [h507]
    exact ((((((cop_p 3 p (by decide) hp (by omega)).mul_left
      ((cop_p 13 p (by decide) hp (by omega)).pow_left 2)).mul_left
      ((cop_p 7 p (by decide) hp (by omega)).pow_left e2)).mul_left
      ((cop_p 17 p (by decide) hp (by omega)).pow_left e4)).mul_left
      ((cop_p 23 p (by decide) hp (by omega)).pow_left e5)).mul_left
      ((cop_p 29 p (by decide) hp (by omega)).pow_left e6)).mul_left
      ((cop_p 31 p (by decide) hp (by omega)).pow_left e7)
  have hsig_d : sigma 1 d = 4 * powSum 7 e2 * 183 * powSum 17 e4 * powSum 23 e5 * powSum 29 e6 * powSum 31 e7 := by
    dsimp [d]
    have h507 : (507 : ℕ) = 3 * 13 ^ 2 := by decide
    rw [h507]
    have c1 : (3 : ℕ).Coprime (13 ^ 2) := by decide
    have c2 : (3 * 13 ^ 2 : ℕ).Coprime (7 ^ e2) := ((by decide : (3 * 13 ^ 2 : ℕ).Coprime 7)).pow_right e2
    have c3 : (3 * 13 ^ 2 * 7 ^ e2).Coprime (17 ^ e4) :=
      (((by decide : (3 * 13 ^ 2 : ℕ).Coprime 17)).mul_left ((by decide : Nat.Coprime 7 17).pow_left e2)).pow_right e4
    have c4 : (3 * 13 ^ 2 * 7 ^ e2 * 17 ^ e4).Coprime (23 ^ e5) :=
      ((((by decide : (3 * 13 ^ 2 : ℕ).Coprime 23)).mul_left ((by decide : Nat.Coprime 7 23).pow_left e2)).mul_left
        ((by decide : Nat.Coprime 17 23).pow_left e4)).pow_right e5
    have c5 : (3 * 13 ^ 2 * 7 ^ e2 * 17 ^ e4 * 23 ^ e5).Coprime (29 ^ e6) :=
      (((((by decide : (3 * 13 ^ 2 : ℕ).Coprime 29)).mul_left ((by decide : Nat.Coprime 7 29).pow_left e2)).mul_left
        ((by decide : Nat.Coprime 17 29).pow_left e4)).mul_left ((by decide : Nat.Coprime 23 29).pow_left e5)).pow_right e6
    have c6 : (3 * 13 ^ 2 * 7 ^ e2 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6).Coprime (31 ^ e7) :=
      ((((((by decide : (3 * 13 ^ 2 : ℕ).Coprime 31)).mul_left ((by decide : Nat.Coprime 7 31).pow_left e2)).mul_left
        ((by decide : Nat.Coprime 17 31).pow_left e4)).mul_left ((by decide : Nat.Coprime 23 31).pow_left e5)).mul_left
        ((by decide : Nat.Coprime 29 31).pow_left e6)).pow_right e7
    rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime c6,
      (isMultiplicative_sigma (k := 1)).map_mul_of_coprime c5,
      (isMultiplicative_sigma (k := 1)).map_mul_of_coprime c4,
      (isMultiplicative_sigma (k := 1)).map_mul_of_coprime c3,
      (isMultiplicative_sigma (k := 1)).map_mul_of_coprime c2,
      (isMultiplicative_sigma (k := 1)).map_mul_of_coprime c1,
      (by decide : sigma 1 3 = 4), sigma_one_apply_prime_pow (by decide : Nat.Prime 13),
      (by decide : powSum 13 2 = 183),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 7),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 17),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 23),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 29),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 31)]
    ring
  have hcop8 : d.Coprime (p8 ^ e8) := (hcop_base p8 hp8 (by omega)).pow_right e8
  have hcop9 : d8.Coprime (p9 ^ e9) :=
    ((hcop_base p9 hp9 (by omega)).mul_left ((cop_p p8 p9 hp8 hp9 (by omega)).pow_left e8)).pow_right e9
  have hcop10 : A.Coprime (p10 ^ e10) :=
    (((hcop_base p10 hp10 (by omega)).mul_left ((cop_p p8 p10 hp8 hp10 (by omega)).pow_left e8)).mul_left
      ((cop_p p9 p10 hp9 hp10 (by omega)).pow_left e9)).pow_right e10
  have hsig_d8 : sigma 1 d8 = sigma 1 d * powSum p8 e8 := by
    dsimp [d8]; rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop8, sigma_one_apply_prime_pow hp8]
  have hsig_A : sigma 1 A = sigma 1 d8 * powSum p9 e9 := by
    dsimp [A]; rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop9, sigma_one_apply_prime_pow hp9]
  have hsig_n : sigma 1 n = sigma 1 A * powSum p10 e10 := by
    dsimp [n]; rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop10, sigma_one_apply_prime_pow hp10]
  have hd_pos : 0 < d := by dsimp [d]; positivity
  have hd8_pos : 0 < d8 := Nat.mul_pos hd_pos (pow_pos hp8.pos e8)
  have hA_pos : 0 < A := Nat.mul_pos hd8_pos (pow_pos hp9.pos e9)
  have hn_pos : 0 < n := Nat.mul_pos hA_pos (pow_pos hp10.pos e10)
  have hdef_d : sigma 1 d < 2 * d := by
    apply deficient_sigma (Nat.ne_of_gt hd_pos)
    apply hdef_all d
    rw [Nat.mem_properDivisors]
    refine ⟨⟨p8 ^ e8 * p9 ^ e9 * p10 ^ e10, by dsimp [n, A, d8]; ring⟩, ?_⟩
    have hgt1 : 1 < p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by
      have : 47 * 53 * 59 ≤ p8 ^ e8 * p9 ^ e9 * p10 ^ e10 :=
        Nat.mul_le_mul (Nat.mul_le_mul (le_trans h47_8 (Nat.le_self_pow (by omega) p8))
          (le_trans h53_9 (Nat.le_self_pow (by omega) p9)))
          (le_trans h59_10 (Nat.le_self_pow (by omega) p10))
      omega
    have : d * 1 < d * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := Nat.mul_lt_mul_of_pos_left hgt1 hd_pos
    have heqn : n = d * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by dsimp [n, A, d8]; ring
    omega
  have hdef_d8 : sigma 1 d8 < 2 * d8 := by
    apply deficient_sigma (Nat.ne_of_gt hd8_pos)
    apply hdef_all d8
    rw [Nat.mem_properDivisors]
    refine ⟨⟨p9 ^ e9 * p10 ^ e10, by dsimp [n, A]; ring⟩, ?_⟩
    have hgt1 : 1 < p9 ^ e9 * p10 ^ e10 := by
      have : 53 * 59 ≤ p9 ^ e9 * p10 ^ e10 :=
        Nat.mul_le_mul (le_trans h53_9 (Nat.le_self_pow (by omega) p9))
          (le_trans h59_10 (Nat.le_self_pow (by omega) p10))
      omega
    have : d8 * 1 < d8 * (p9 ^ e9 * p10 ^ e10) := Nat.mul_lt_mul_of_pos_left hgt1 hd8_pos
    have heqn : n = d8 * (p9 ^ e9 * p10 ^ e10) := by dsimp [n, A]; ring
    omega
  have hdef_A : sigma 1 A < 2 * A := by
    apply deficient_sigma (Nat.ne_of_gt hA_pos)
    apply hdef_all A
    rw [Nat.mem_properDivisors]
    refine ⟨⟨p10 ^ e10, by dsimp [n]⟩, ?_⟩
    have hgt1 : 1 < p10 ^ e10 := lt_of_lt_of_le (by decide : 1 < 59) (le_trans h59_10 (Nat.le_self_pow (by omega) p10))
    have : A * 1 < A * p10 ^ e10 := Nat.mul_lt_mul_of_pos_left hgt1 hA_pos
    dsimp [n]; omega
  rcases hweird with ⟨hab_n, hnot_pp⟩
  have hab_s : 2 * n < sigma 1 n := abundant_sigma hab_n
  set E := sigma 1 n - 2 * n
  have hE_lt_n : 29 * E < n := by
    have hr10 := powSum_ratio_le (e := e10) hp10 (by decide : 2 ≤ 59) h59_10
    have h58 : sigma 1 n * 58 < 2 * n * 59 := by
      calc sigma 1 n * 58 = sigma 1 A * (powSum p10 e10 * (59 - 1)) := by rw [hsig_n]; ring
        _ ≤ sigma 1 A * (p10 ^ e10 * 59) := Nat.mul_le_mul_left _ hr10
        _ < (2 * A) * (p10 ^ e10 * 59) := Nat.mul_lt_mul_of_pos_right hdef_A (Nat.mul_pos (pow_pos hp10.pos e10) (by decide))
        _ = 2 * n * 59 := by dsimp [n]; ring
    dsimp [E]; omega
  have hE_mod12 : E % 12 = 6 := by
    have hn_odd : Odd n := by
      have hd_odd : Odd d := by
        dsimp [d]
        exact ((((((by decide : Odd (3 * 169)).mul ((by decide : Odd 7).pow)).mul
          ((by decide : Odd 17).pow)).mul ((by decide : Odd 23).pow)).mul
          ((by decide : Odd 29).pow)).mul ((by decide : Odd 31).pow))
      exact ((hd_odd.mul hp8_odd.pow).mul hp9_odd.pow).mul hp10_odd.pow
    have h4_sig : 4 ∣ sigma 1 n := by
      rw [hsig_n, hsig_A, hsig_d8, hsig_d]
      exact ⟨powSum 7 e2 * 183 * powSum 17 e4 * powSum 23 e5 * powSum 29 e6 * powSum 31 e7 *
        powSum p8 e8 * powSum p9 e9 * powSum p10 e10, by ring⟩
    have h3_sig : 3 ∣ sigma 1 n := by
      rw [hsig_n, hsig_A, hsig_d8, hsig_d]
      exact ⟨4 * powSum 7 e2 * 61 * powSum 17 e4 * powSum 23 e5 * powSum 29 e6 * powSum 31 e7 *
        powSum p8 e8 * powSum p9 e9 * powSum p10 e10, by ring⟩
    have h3_n : 3 ∣ n := by
      dsimp [n, A, d8, d]
      exact ⟨169 * 7 ^ e2 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * 31 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10, by ring⟩
    have h3_E : 3 ∣ E := Nat.dvd_sub h3_sig (dvd_mul_of_dvd_right h3_n 2)
    have hE_mod4 : E % 4 = 2 := by
      rcases hn_odd with ⟨k, hk⟩
      rcases h4_sig with ⟨q, hq⟩
      dsimp [E]; omega
    rcases h3_E with ⟨k, hk⟩; omega
  have hpp_or_false : n.Pseudoperfect ∨ False := by
    by_cases hE_big : 37 ≤ E
    · left
      have hcov7 : Covers (3 * 13 ^ 2 * 17 * 7 ^ e2) 37 (7 ^ (e2 - 1) * 45038) := by
        have hbase : Covers (3 * 13 ^ 2 * 17 * 7 ^ 1) 37 45038 := by
          have : 3 * 13 ^ 2 * 17 * 7 ^ 1 = 60333 := by decide
          rw [this]; exact base_covers_60333
        have h := mul_lift_iter (by decide : 3 * 13 ^ 2 * 17 ≠ 0) (by decide : Nat.Prime 7)
          (by decide) resCovers_7 (by decide) hbase (e2 - 1)
        have h1e : 1 + (e2 - 1) = e2 := by omega
        rwa [h1e] at h
      have hne7 : 3 * 13 ^ 2 * 7 ^ e2 ≠ 0 := by positivity
      have hdvd7 : 3 * 7 * 13 ^ 2 ∣ 3 * 13 ^ 2 * 7 ^ e2 :=
        ⟨7 ^ (e2 - 1), by
          have hpow : 7 ^ e2 = 7 * 7 ^ (e2 - 1) := by
            calc 7 ^ e2 = 7 ^ (1 + (e2 - 1)) := by congr 1; omega
              _ = 7 * 7 ^ (e2 - 1) := by ring
          rw [hpow]; ring⟩
      have hcop17 : (3 * 13 ^ 2 * 7 ^ e2).Coprime 17 :=
        (by decide : (3 * 13 ^ 2 : ℕ).Coprime 17).mul_left ((by decide : Nat.Coprime 7 17).pow_left e2)
      have hrc17 : ResCovers (3 * 13 ^ 2 * 7 ^ e2) 17 53 := resCovers_mono_dvd hne7 hdvd7 resCovers_17
      have hSA7_ge : 45038 ≤ 7 ^ (e2 - 1) * 45038 := Nat.le_mul_of_pos_left 45038 (pow_pos (by decide) _)
      have hcov17 : Covers (3 * 13 ^ 2 * 7 ^ e2 * 17 ^ e4) 37 (17 ^ (e4 - 1) * (7 ^ (e2 - 1) * 45038)) := by
        have hbase : Covers (3 * 13 ^ 2 * 7 ^ e2 * 17 ^ 1) 37 (7 ^ (e2 - 1) * 45038) := by
          have heq : 3 * 13 ^ 2 * 7 ^ e2 * 17 ^ 1 = 3 * 13 ^ 2 * 17 * 7 ^ e2 := by ring
          rw [heq]; exact hcov7
        have h := mul_lift_iter hne7 (by decide : Nat.Prime 17) hcop17 hrc17 (by omega) hbase (e4 - 1)
        have h1e : 1 + (e4 - 1) = e4 := by omega
        rwa [h1e] at h
      set SA4 := 17 ^ (e4 - 1) * (7 ^ (e2 - 1) * 45038)
      have hSA4_ge : 45038 ≤ SA4 := le_trans hSA7_ge (Nat.le_mul_of_pos_left _ (pow_pos (by decide) _))
      have ha4 : 3 * 13 ^ 2 * 7 ^ e2 * 17 ^ e4 ≠ 0 := by positivity
      have hcop23 : (3 * 13 ^ 2 * 7 ^ e2 * 17 ^ e4).Coprime 23 :=
        (((by decide : (3 * 13 ^ 2 : ℕ).Coprime 23).mul_left ((by decide : Nat.Coprime 7 23).pow_left e2)).mul_left
          ((by decide : Nat.Coprime 17 23).pow_left e4))
      have hcov23 := lift_prime_pow ha4 (by decide : Nat.Prime 23) hcop23 (by decide) (by omega) (by omega) hcov17 e5
      set SA5 := SA4 * powSum 23 e5
      have hSA5_ge : 45038 * 24 ≤ SA5 := Nat.mul_le_mul hSA4_ge (powSum_ge_one_add 23 e5 he5)
      have ha5 : 3 * 13 ^ 2 * 7 ^ e2 * 17 ^ e4 * 23 ^ e5 ≠ 0 := by positivity
      have hcop29 : (3 * 13 ^ 2 * 7 ^ e2 * 17 ^ e4 * 23 ^ e5).Coprime 29 :=
        ((((by decide : (3 * 13 ^ 2 : ℕ).Coprime 29).mul_left ((by decide : Nat.Coprime 7 29).pow_left e2)).mul_left
          ((by decide : Nat.Coprime 17 29).pow_left e4)).mul_left ((by decide : Nat.Coprime 23 29).pow_left e5))
      have hcov29 := lift_prime_pow ha5 (by decide : Nat.Prime 29) hcop29 (by decide) (by omega) (by omega) hcov23 e6
      set SA6 := SA5 * powSum 29 e6
      have hSA6_ge : 45038 * 24 * 30 ≤ SA6 := Nat.mul_le_mul hSA5_ge (powSum_ge_one_add 29 e6 he6)
      have ha6 : 3 * 13 ^ 2 * 7 ^ e2 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 ≠ 0 := by positivity
      have hcop31 : (3 * 13 ^ 2 * 7 ^ e2 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6).Coprime 31 :=
        (((((by decide : (3 * 13 ^ 2 : ℕ).Coprime 31).mul_left ((by decide : Nat.Coprime 7 31).pow_left e2)).mul_left
          ((by decide : Nat.Coprime 17 31).pow_left e4)).mul_left ((by decide : Nat.Coprime 23 31).pow_left e5)).mul_left
          ((by decide : Nat.Coprime 29 31).pow_left e6))
      have hcov31 := lift_prime_pow ha6 (by decide : Nat.Prime 31) hcop31 (by decide) (by omega) (by omega) hcov29 e7
      have hcov_d : Covers d 37 (SA6 * powSum 31 e7) := by
        have : d = 3 * 13 ^ 2 * 7 ^ e2 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * 31 ^ e7 := rfl
        rwa [this]
      set SA7 := SA6 * powSum 31 e7
      have hSA7_ge' : 1037675520 ≤ SA7 := by
        calc 1037675520 = (45038 * 24 * 30) * 32 := by decide
          _ ≤ SA6 * powSum 31 e7 := Nat.mul_le_mul hSA6_ge (powSum_ge_one_add 31 e7 he7)
      have hd_ge : 1247505441 ≤ d := by
        dsimp [d]
        have h1 : 7 * 17 * 23 * 29 * 31 ≤ 7 ^ e2 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * 31 ^ e7 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_self_pow (by omega) 7)
            (Nat.le_self_pow (by omega) 17)) (Nat.le_self_pow (by omega) 23))
            (Nat.le_self_pow (by omega) 29)) (Nat.le_self_pow (by omega) 31)
        have h2 : 1247505441 = (3 * 169) * (7 * 17 * 23 * 29 * 31) := by decide
        have h3 : 3 * 169 * 7 ^ e2 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * 31 ^ e7 =
          (3 * 169) * (7 ^ e2 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * 31 ^ e7) := by ring
        rw [h2, h3]; exact Nat.mul_le_mul_left _ h1
      have hp8_ub : p8 ≤ 10000 := by
        have h1 : d * p8 * p8 * p8 ≤ n := by
          have ha : p8 * p8 * p8 ≤ p8 ^ e8 * p9 ^ e9 * p10 ^ e10 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_self_pow (by omega) p8)
              (le_trans (by omega) (Nat.le_self_pow (by omega) p9)))
              (le_trans (by omega) (Nat.le_self_pow (by omega) p10))
          have h2 : d * p8 * p8 * p8 = d * (p8 * p8 * p8) := by ring
          have h3 : n = d * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by dsimp [n, A, d8]; ring
          rw [h2, h3]; exact Nat.mul_le_mul_left d ha
        by_contra hgt; push Not at hgt
        have : 1247505441 * 10001 * 10001 * 10001 ≤ d * p8 * p8 * p8 := by
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hd_ge (by omega)) (by omega)) (by omega)
        have : LIM < 1247505441 * 10001 * 10001 * 10001 := by unfold LIM; decide
        omega
      have hcov8 := lift_prime_pow (Nat.ne_of_gt hd_pos) hp8 (hcop_base p8 hp8 (by omega))
        (by decide) (by omega) (by omega) hcov_d e8
      set SA8 := SA7 * powSum p8 e8
      have hSA8_ge : 49808424960 ≤ SA8 := by
        calc 49808424960 = 1037675520 * 48 := by decide
          _ ≤ SA7 * powSum p8 e8 := Nat.mul_le_mul hSA7_ge' (le_trans (by omega) (powSum_ge_one_add p8 e8 he8))
      have hp9_ub : p9 ≤ 200000 := by
        have h1 : d * 47 * p9 * p9 ≤ n := by
          have ha : 47 * p9 * p9 ≤ p8 ^ e8 * p9 ^ e9 * p10 ^ e10 :=
            Nat.mul_le_mul (Nat.mul_le_mul (le_trans h47_8 (Nat.le_self_pow (by omega) p8))
              (Nat.le_self_pow (by omega) p9))
              (le_trans (by omega) (Nat.le_self_pow (by omega) p10))
          have h2 : d * 47 * p9 * p9 = d * (47 * p9 * p9) := by ring
          have h3 : n = d * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by dsimp [n, A, d8]; ring
          rw [h2, h3]; exact Nat.mul_le_mul_left d ha
        by_contra hgt; push Not at hgt
        have : 1247505441 * 47 * 200001 * 200001 ≤ d * 47 * p9 * p9 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right 47 hd_ge) (by omega)) (by omega)
        have : LIM < 1247505441 * 47 * 200001 * 200001 := by unfold LIM; decide
        omega
      have hcop9_1 : d8.Coprime p9 :=
        (hcop_base p9 hp9 (by omega)).mul_left ((cop_p p8 p9 hp8 hp9 (by omega)).pow_left e8)
      have hcov9 := lift_prime_pow (Nat.ne_of_gt hd8_pos) hp9 hcop9_1
        (by decide) (by omega) (by omega) hcov8 e9
      set SA9 := SA8 * powSum p9 e9
      have hSA9_ge : 2689654947840 ≤ SA9 := by
        calc 2689654947840 = 49808424960 * 54 := by decide
          _ ≤ SA8 * powSum p9 e9 := Nat.mul_le_mul hSA8_ge (le_trans (by omega) (powSum_ge_one_add p9 e9 he9))
      have hp10_ub : p10 ≤ 400000000 := by
        have h1 : d * 47 * 53 * p10 ≤ n := by
          have ha : 47 * 53 * p10 ≤ p8 ^ e8 * p9 ^ e9 * p10 ^ e10 :=
            Nat.mul_le_mul (Nat.mul_le_mul (le_trans h47_8 (Nat.le_self_pow (by omega) p8))
              (le_trans h53_9 (Nat.le_self_pow (by omega) p9)))
              (Nat.le_self_pow (by omega) p10)
          have h2 : d * 47 * 53 * p10 = d * (47 * 53 * p10) := by ring
          have h3 : n = d * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by dsimp [n, A, d8]; ring
          rw [h2, h3]; exact Nat.mul_le_mul_left d ha
        by_contra hgt; push Not at hgt
        have : 1247505441 * 47 * 53 * 400000001 ≤ d * 47 * 53 * p10 :=
          Nat.mul_le_mul (Nat.mul_le_mul_right 53 (Nat.mul_le_mul_right 47 hd_ge)) (by omega)
        have : LIM < 1247505441 * 47 * 53 * 400000001 := by unfold LIM; decide
        omega
      have hcop10_1 : A.Coprime p10 :=
        ((hcop_base p10 hp10 (by omega)).mul_left ((cop_p p8 p10 hp8 hp10 (by omega)).pow_left e8)).mul_left
          ((cop_p p9 p10 hp9 hp10 (by omega)).pow_left e9)
      have hcov10 := lift_prime_pow (Nat.ne_of_gt hA_pos) hp10 hcop10_1
        (by decide) (by omega) (by omega) hcov9 e10
      have hn_le : n ≤ 2 * (SA9 * powSum p10 e10) := by
        have h7_pow : 7 ^ e2 = 7 * 7 ^ (e2 - 1) := by
          calc 7 ^ e2 = 7 ^ (1 + (e2 - 1)) := by congr 1; omega
            _ = 7 * 7 ^ (e2 - 1) := by ring
        have h17_pow : 17 ^ e4 = 17 * 17 ^ (e4 - 1) := by
          calc 17 ^ e4 = 17 ^ (1 + (e4 - 1)) := by congr 1; omega
            _ = 17 * 17 ^ (e4 - 1) := by ring
        have hcoeff : 3 * 169 * 7 * 17 ≤ 2 * 45038 := by decide
        have hprod_le : 23 ^ e5 * 29 ^ e6 * 31 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 ≤
            powSum 23 e5 * powSum 29 e6 * powSum 31 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (pow_le_powSum 23 e5) (pow_le_powSum 29 e6)) (pow_le_powSum 31 e7))
            (pow_le_powSum p8 e8)) (pow_le_powSum p9 e9)) (pow_le_powSum p10 e10)
        calc n = (3 * 169 * 7 * 17) * (7 ^ (e2 - 1) * 17 ^ (e4 - 1)) *
              (23 ^ e5 * 29 ^ e6 * 31 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by
              dsimp [n, A, d8, d]; rw [h7_pow, h17_pow]; ring
          _ ≤ (2 * 45038) * (7 ^ (e2 - 1) * 17 ^ (e4 - 1)) *
              (powSum 23 e5 * powSum 29 e6 * powSum 31 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) :=
              Nat.mul_le_mul (Nat.mul_le_mul_right _ hcoeff) hprod_le
          _ = 2 * (SA9 * powSum p10 e10) := by dsimp [SA9, SA8, SA7, SA6, SA5, SA4]; ring
      have hE_le_SA : E ≤ SA9 * powSum p10 e10 := by omega
      rcases hcov10 E hE_big hE_le_SA with ⟨T, hTsub, hTsum⟩
      exact pseudoperfect_of_divisor_sum hab_n (by omega) T hTsub hTsum
    · have hE_cases : E = 6 ∨ E = 18 ∨ E = 30 := by omega
      rcases hE_cases with hE6 | hE18 | hE30
      · right
        have heq_E6 : 4 * powSum 7 e2 * 183 * powSum 17 e4 * powSum 23 e5 * powSum 29 e6 * powSum 31 e7 *
            powSum p8 e8 * powSum p9 e9 * powSum p10 e10 =
            2 * (3 * 169 * 7 ^ e2 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * 31 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) + 6 := by
          have : sigma 1 n = 2 * n + 6 := by dsimp [E] at hE6; omega
          rw [hsig_n, hsig_A, hsig_d8, hsig_d] at this
          simpa [n, A, d8, d] using this
        have hd_def' : 4 * powSum 7 e2 * 183 * powSum 17 e4 * powSum 23 e5 * powSum 29 e6 * powSum 31 e7 <
            2 * (3 * 169 * 7 ^ e2 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * 31 ^ e7) := by
          rwa [hsig_d] at hdef_d
        have hd8_def' : 4 * powSum 7 e2 * 183 * powSum 17 e4 * powSum 23 e5 * powSum 29 e6 * powSum 31 e7 * powSum p8 e8 <
            2 * (3 * 169 * 7 ^ e2 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * 31 ^ e7 * p8 ^ e8) := by
          rw [hsig_d8, hsig_d] at hdef_d8; simpa [d8, d] using hdef_d8
        have hd9_def' : 4 * powSum 7 e2 * 183 * powSum 17 e4 * powSum 23 e5 * powSum 29 e6 * powSum 31 e7 * powSum p8 e8 * powSum p9 e9 <
            2 * (3 * 169 * 7 ^ e2 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * 31 ^ e7 * p8 ^ e8 * p9 ^ e9) := by
          rw [hsig_A, hsig_d8, hsig_d] at hdef_A; simpa [A, d8, d] using hdef_A
        exact no_E6_case he2 he4 he5 he6 he7 hp8 h47_8 he8 hp9 h53_9 h89 he9 hp10 h59_10 h910 he10
          hd_def' hd8_def' hd9_def' hlt heq_E6
      · left
        have h17n : 17 ∣ n := by
          dsimp [n, A, d8, d]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_right (dvd_pow_self 17 (by omega)) _) _) _) _) _) _) _
        refine pseudoperfect_of_divisor_sum hab_n (by omega) ({1, 17} : Finset ℕ) ?_ ?_
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Nat.mem_divisors.mpr ⟨one_dvd n, Nat.ne_of_gt hn_pos⟩
          · exact Nat.mem_divisors.mpr ⟨h17n, Nat.ne_of_gt hn_pos⟩
        · change ({1, 17} : Finset ℕ).sum id = E
          rw [hE18]; decide
      · left
        have h29n : 29 ∣ n := by
          dsimp [n, A, d8, d]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 29 (by omega)) _) _) _) _) _
        refine pseudoperfect_of_divisor_sum hab_n (by omega) ({1, 29} : Finset ℕ) ?_ ?_
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Nat.mem_divisors.mpr ⟨one_dvd n, Nat.ne_of_gt hn_pos⟩
          · exact Nat.mem_divisors.mpr ⟨h29n, Nat.ne_of_gt hn_pos⟩
        · change ({1, 29} : Finset ℕ).sum id = E
          rw [hE30]; decide
  rcases hpp_or_false with hpp | hfalse
  · exact hnot_pp hpp
  · exact hfalse

private theorem main_solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro xs ys ⟨hxs, hys_fold, hys_len⟩ _ n0 hlt hweird hdef
  rcases ys with _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | _⟩⟩⟩ <;> simp at hys_len
  simp only [List.foldr_cons, List.foldr_nil] at hys_fold
  rcases hys_fold with ⟨h45_8, _, hp8, hp8_odd, he8_pos, h89, _, hp9, hp9_odd, he9_pos, h910, _, hp10, hp10_odd, he10_pos, _⟩
  rcases xs with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> simp at hxs
  rcases hxs with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  rcases h1 with ⟨_, hx1_p, _, he1⟩
  rcases h2 with ⟨_, hx2_p, he2⟩
  rcases h3 with ⟨_, hx3_p, _, he3⟩
  rcases h4 with ⟨_, hx4_p, he4⟩
  rcases h5 with ⟨_, hx5_p, he5⟩
  rcases h6 with ⟨_, hx6_p, he6⟩
  rcases h7 with ⟨_, hx7_p, he7⟩
  have hn_eq : n0 = 3 * 169 * 7 ^ x2.2 * 17 ^ x4.2 * 23 ^ x5.2 * 29 ^ x6.2 * 31 ^ x7.2 *
      y1.1 ^ y1.2 * y2.1 ^ y2.2 * y3.1 ^ y3.2 := by
    dsimp only [n0]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, ← hx1_p, ← hx2_p, ← hx3_p, ← hx4_p, ← hx5_p, ← hx6_p, ← hx7_p, ← he1, ← he3]
    ring
  rw [hn_eq] at hlt hweird hdef
  exact solve_case he2 he4 he5 he6 he7 hp8 hp8_odd h45_8 he8_pos
    hp9 hp9_odd h89 he9_pos hp10 hp10_odd h910 he10_pos hlt hweird hdef

end Erdos470Case3_7_13sq_45

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H4 :=
  Erdos470Case3_7_13sq_45.main_solution
