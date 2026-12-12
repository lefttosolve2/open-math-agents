import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-!
Proof of `closes [(3,1,true),(7,1,false),(13,1,false),(17,1,false),(23,1,false),(29,1,false)] 33 4 (10^21)`.

1. The first 8 divisors of `M5 = 3 * 7 * 13 * 17 * 23 = 106743` cover `[20, 104]` via bitmask DP,
   and greedy extension over the remaining 23 proper divisors yields `Covers M5 20 86773`.
2. `mul_lift_iter` lifts `7^(e2-1), 13^(e3-1), 17^(e4-1), 23^(e5-1)` via small residue-covering
   divisor subsets (`R = 42`), and `lift_prime_pow` lifts `29^e6, p7^e7, p8^e8, p9^e9, p10^e10`
   using `n < 10^21`, covering all excesses `E = sigma(n) - 2*n >= 20`.
3. Since `3^1 || n` and `Odd n`, `4 | sigma(n)` and `E % 4 = 2`. For `E < 20`:
   - `E in {10, 14, 18}` are 2-divisor sums (`3 + 7`, `1 + 13`, `1 + 17`).
   - `E = 2` forces `3 nmid sigma(n)` and `7 nmid sigma(n)`, hence `e3 >= 4, e4 >= 2, e5 >= 4, e6 >= 2`,
     contradicting `n < 10^21`.
   - `E = 6` (`sigma(n) = 2*n + 6`) forces `e3 >= 2` and `q nmid sigma(n)` for `q in {7,13,17,23,29,p7,p8}`,
     and is ruled out by a certified prime-tail search with O(1) unique `p10` elimination (`decide +kernel`).
-/

namespace Erdos470Case3_7To29_33

open ArithmeticFunction Finset

private abbrev LIM : ℕ := 1000000000000000000000
private abbrev M5 : ℕ := 106743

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

/- ### Part 2: Bitmask DP + greedy extension for M5 = 106743 on [20, 86773] -/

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

private def CoversList (ds : List ℕ) (L U : ℕ) : Prop :=
  ∀ t, L ≤ t → t ≤ U → ∃ T ⊆ ds.toFinset, T.sum id = t

private def Covers (a L U : ℕ) : Prop :=
  ∀ t, L ≤ t → t ≤ U → ∃ T ⊆ a.divisors, T.sum id = t

private def greedyCheck (L : ℕ) : ℕ → List ℕ → ℕ → Bool
  | U, [], target => U == target
  | U, d :: ds, target =>
    decide (d ≤ U - L + 1) && greedyCheck L (U + d) ds target

private lemma greedyCheck_sound {L : ℕ} :
    ∀ (rest acc : List ℕ) (U target : ℕ),
      L ≤ U →
      (∀ d ∈ rest, d ∉ acc) → rest.Nodup →
      CoversList acc L U →
      greedyCheck L U rest target = true →
      CoversList (acc ++ rest) L target
  | [], acc, U, target, _, _, _, hcov, hchk => by
    simp only [greedyCheck, beq_iff_eq] at hchk
    subst hchk
    simpa using hcov
  | d :: ds, acc, U, target, hLU, hdisj, hnd, hcov, hchk => by
    rw [List.nodup_cons] at hnd
    simp only [greedyCheck, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hd_not : d ∉ acc := hdisj d (by simp)
    have hcov' : CoversList (d :: acc) L (U + d) := by
      intro t hL hU
      by_cases hle : t ≤ U
      · rcases hcov t hL hle with ⟨T, hTsub, hTsum⟩
        exact ⟨T, hTsub.trans (by intro x hx; simp [List.mem_toFinset.mp hx]), hTsum⟩
      · rcases hcov (t - d) (by omega) (by omega) with ⟨T, hTsub, hTsum⟩
        have hd_not_T : d ∉ T := fun hm => hd_not (List.mem_toFinset.mp (hTsub hm))
        refine ⟨insert d T, ?_, ?_⟩
        · intro x hx
          simp only [Finset.mem_insert, List.mem_toFinset, List.mem_cons] at hx ⊢
          rcases hx with rfl | hx'
          · exact Or.inl rfl
          · exact Or.inr (List.mem_toFinset.mp (hTsub hx'))
        · rw [Finset.sum_insert hd_not_T, id_eq, hTsum]; omega
    have hdisj' : ∀ x ∈ ds, x ∉ d :: acc := by
      intro x hx hmem
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hm
      · exact hnd.1 hx
      · exact hdisj x (List.mem_cons_of_mem d hx) hm
    have hres := greedyCheck_sound ds (d :: acc) (U + d) target (by omega) hdisj' hnd.2 hcov' hchk.2
    intro t hL hU
    rcases hres t hL hU with ⟨T, hTsub, hTsum⟩
    refine ⟨T, hTsub.trans ?_, hTsum⟩
    intro x hx
    simp only [List.mem_toFinset, List.mem_append, List.mem_cons] at hx ⊢
    rcases hx with (rfl | hx1) | hx2
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl hx1
    · exact Or.inr (Or.inr hx2)

private def divs8 : List ℕ :=
  [1, 3, 7, 13, 17, 21, 23, 39]

private def divs23 : List ℕ :=
  [51, 69, 91, 119, 161, 221, 273, 299, 357, 391, 483, 663, 897, 1173, 1547,
   2093, 2737, 4641, 5083, 6279, 8211, 15249, 35581]

private def checkDivs8 : Bool :=
  let b := ssBits divs8
  (List.range 105).all fun t =>
    if 20 ≤ t then b.testBit t else true

private lemma checkDivs8_ok : checkDivs8 = true := by decide +kernel
private lemma divs8_nodup : divs8.Nodup := by decide
private lemma divs23_nodup : divs23.Nodup := by decide
private lemma divs23_disj : ∀ d ∈ divs23, d ∉ divs8 := by decide
private lemma all_divs_dvd_M5 : ∀ d ∈ divs8 ++ divs23, d ∣ M5 := by decide
private lemma greedy23_ok : greedyCheck 20 104 divs23 86773 = true := by decide +kernel

private lemma base_covers_M5 : Covers M5 20 86773 := by
  have hcov8 : CoversList divs8 20 104 := by
    intro t hL hU
    have h1 := List.all_eq_true.mp checkDivs8_ok t (List.mem_range.mpr (by omega))
    simp only [hL, ↓reduceIte] at h1
    exact ssBits_sound divs8 divs8_nodup t h1
  have hcovAll := greedyCheck_sound divs23 divs8 104 86773 (by decide) divs23_disj divs23_nodup hcov8 greedy23_ok
  intro t hL hU
  rcases hcovAll t hL hU with ⟨T, hTsub, hTsum⟩
  refine ⟨T, ?_, hTsum⟩
  intro d hd
  exact Nat.mem_divisors.mpr ⟨all_divs_dvd_M5 d (List.mem_toFinset.mp (hTsub hd)), by decide⟩

/- ### Part 3: ResCovers, mul_lift_iter, and lift_prime_pow -/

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
    (List.range (R + 1)).any fun c => c % p == r && b.testBit c

private lemma resCovers_of_check {u p R : ℕ} {ds : List ℕ}
    (hu0 : u ≠ 0) (hnd : ds.Nodup) (hdvd : ∀ d ∈ ds, d ∣ u)
    (hchk : checkResBits ds p R = true) : ResCovers u p R := by
  intro r hr
  have h1 := List.all_eq_true.mp hchk r (List.mem_range.mpr hr)
  rcases List.any_eq_true.mp h1 with ⟨c, hc_mem, hc_ok⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hc_ok
  have hc_le : c ≤ R := Nat.lt_succ_iff.mp (List.mem_range.mp hc_mem)
  rcases ssBits_sound ds hnd c hc_ok.2 with ⟨T, hTsub, hTsum⟩
  refine ⟨c, hc_le, hc_ok.1, T, ?_, hTsum⟩
  intro d hd
  exact Nat.mem_divisors.mpr ⟨hdvd d (List.mem_toFinset.mp (hTsub hd)), hu0⟩

private lemma rc_7 : ResCovers (3 * 13 * 17 * 23) 7 42 :=
  resCovers_of_check (ds := [1, 3, 13, 17]) (by decide) (by decide) (by decide) (by decide +kernel)

private lemma rc_13 : ResCovers (3 * 7 * 17 * 23) 13 42 :=
  resCovers_of_check (ds := [1, 3, 7, 17, 21]) (by decide) (by decide) (by decide) (by decide +kernel)

private lemma rc_17 : ResCovers (3 * 7 * 13 * 23) 17 42 :=
  resCovers_of_check (ds := [1, 3, 7, 13, 21, 23]) (by decide) (by decide) (by decide) (by decide +kernel)

private lemma rc_23 : ResCovers (3 * 7 * 13 * 17) 23 42 :=
  resCovers_of_check (ds := [1, 3, 7, 13, 17, 21]) (by decide) (by decide) (by decide) (by decide +kernel)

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

/- ### Part 4: Certified prime list [37..5897] and O(1)-p10 search ruling out E = 6 -/

private def primesAll : List ℕ := [
   37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127,
   131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233,
   239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353,
   359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467,
   479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607,
   613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739,
   743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877,
   881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019,
   1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153,
   1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297,
   1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453,
   1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597,
   1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741,
   1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901,
   1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063,
   2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221,
   2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371,
   2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539,
   2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689,
   2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833,
   2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001,
   3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187,
   3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343,
   3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517,
   3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659,
   3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823,
   3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001,
   4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153,
   4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327,
   4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507,
   4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663,
   4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861,
   4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009,
   5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189,
   5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393,
   5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527,
   5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701,
   5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861,
   5867, 5869, 5879, 5881, 5897
]

private def hasDivLoop (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d =>
    if d * d > n then false
    else if n % d == 0 then true
    else hasDivLoop n fuel (d + 2)

private lemma hasDivLoop_sound {n : ℕ} :
    ∀ fuel d, 2 ≤ d → hasDivLoop n fuel d = true → ¬ n.Prime
  | 0, _, _, h => by simp [hasDivLoop] at h
  | fuel + 1, d, hd2, h => by
    rw [hasDivLoop] at h
    by_cases hgt : d * d > n
    · simp [hgt] at h
    · simp only [hgt, ↓reduceIte] at h
      by_cases hdvd : n % d == 0
      · intro hnp
        have hdn : d ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hdvd)
        rcases hnp.eq_one_or_self_of_dvd d hdn with rfl | rfl
        · omega
        · nlinarith
      · simp only [hdvd, Bool.false_eq_true, ↓reduceIte] at h
        exact hasDivLoop_sound fuel (d + 2) (by omega) h

private def isComp (n : ℕ) : Bool :=
  if n < 2 then true
  else if n == 2 then false
  else if n % 2 == 0 then true
  else hasDivLoop n 40 3

private lemma isComp_sound {n : ℕ} (h : isComp n = true) : ¬ n.Prime := by
  unfold isComp at h
  by_cases h2 : n < 2
  · intro hp; have := hp.two_le; omega
  · simp only [h2, ↓reduceIte] at h
    by_cases heq2 : n == 2
    · simp [heq2] at h
    · simp only [heq2, Bool.false_eq_true, ↓reduceIte] at h
      by_cases heven : n % 2 == 0
      · intro hp
        have h2n : 2 ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp heven)
        rcases hp.eq_one_or_self_of_dvd 2 h2n with h1 | h1
        · omega
        · exact heq2 (beq_iff_eq.mpr h1.symm)
      · simp only [heven, Bool.false_eq_true, ↓reduceIte] at h
        exact hasDivLoop_sound 40 3 (by decide) h

private def checkPrimesFrom : ℕ → ℕ → List ℕ → Bool
  | 0, _, ps => ps.isEmpty
  | fuel + 1, n, ps =>
    match ps with
    | p :: rest =>
      if n == p then checkPrimesFrom fuel (n + 1) rest
      else isComp n && checkPrimesFrom fuel (n + 1) (p :: rest)
    | [] => isComp n && checkPrimesFrom fuel (n + 1) []

private lemma checkPrimesFrom_ok : checkPrimesFrom (5898 - 37) 37 primesAll = true := by
  decide +kernel

private def CoversPrimesFrom (lo : ℕ) (l : List ℕ) : Prop :=
  (∀ p, p.Prime → lo ≤ p → p ≤ 5897 → p ∈ l) ∧
  (∀ x ∈ l, lo ≤ x ∧ x ≤ 5897) ∧
  l.Pairwise (· < ·)

private lemma checkPrimesFrom_sound :
    ∀ fuel n ps, checkPrimesFrom fuel n ps = true →
      (∀ p, p.Prime → n ≤ p → p < n + fuel → p ∈ ps) ∧
      (∀ x ∈ ps, n ≤ x ∧ x < n + fuel) ∧
      ps.Pairwise (· < ·)
  | 0, n, ps, h => by
    dsimp only [checkPrimesFrom] at h
    cases ps with
    | nil => exact ⟨fun _ _ _ _ => by omega, fun _ hx => by simp at hx, List.Pairwise.nil⟩
    | cons _ _ => simp at h
  | fuel + 1, n, ps, h => by
    dsimp only [checkPrimesFrom] at h
    cases ps with
    | nil =>
      simp only [Bool.and_eq_true] at h
      have hnp := isComp_sound h.1
      have ih := checkPrimesFrom_sound fuel (n + 1) [] h.2
      refine ⟨fun p hp hlo hhi => ?_, fun _ hx => by simp at hx, List.Pairwise.nil⟩
      have hne : p ≠ n := fun hpn => hnp (hpn ▸ hp)
      exact ih.1 p hp (by omega) (by omega)
    | cons a rest =>
      by_cases hna : n = a
      · subst hna
        simp only [beq_self_eq_true, ↓reduceIte] at h
        have ih := checkPrimesFrom_sound fuel (n + 1) rest h
        refine ⟨?_, ?_, ?_⟩
        · intro p hp hlo hhi
          rcases Nat.eq_or_lt_of_le hlo with rfl | hlt
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem n (ih.1 p hp hlt (by omega))
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hxr
          · omega
          · have := ih.2.1 x hxr; omega
        · rw [List.pairwise_cons]
          exact ⟨fun x hx => (ih.2.1 x hx).1, ih.2.2⟩
      · have hbeq : (n == a) = false := beq_false_of_ne hna
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
        have hnp := isComp_sound h.1
        have ih := checkPrimesFrom_sound fuel (n + 1) (a :: rest) h.2
        refine ⟨?_, ?_, ih.2.2⟩
        · intro p hp hlo hhi
          have hne : p ≠ n := fun hpn => hnp (hpn ▸ hp)
          exact ih.1 p hp (by omega) (by omega)
        · intro x hx
          have := ih.2.1 x hx; omega

private lemma primesAll_covers : CoversPrimesFrom 37 primesAll := by
  have h := checkPrimesFrom_sound (5898 - 37) 37 primesAll checkPrimesFrom_ok
  refine ⟨fun p hp hlo hhi => h.1 p hp hlo (by omega),
    fun x hx => by have := h.2.1 x hx; omega, h.2.2⟩

private lemma coversPrimesFrom_step {lo a : ℕ} {rest : List ℕ}
    (h : CoversPrimesFrom lo (a :: rest)) : CoversPrimesFrom (a + 1) rest := by
  have hpw := List.pairwise_cons.mp h.2.2
  refine ⟨?_, ?_, hpw.2⟩
  · intro p hp hlo hhi
    have ha_lo : lo ≤ a := (h.2.1 a List.mem_cons_self).1
    have hmem := h.1 p hp (by omega) hhi
    rcases List.mem_cons.mp hmem with rfl | hxr
    · omega
    · exact hxr
  · intro x hx
    exact ⟨hpw.1 x hx, (h.2.1 x (List.mem_cons_of_mem a hx)).2⟩

private lemma coversPrimesFrom_head_le {lo a p : ℕ} {rest : List ℕ}
    (h : CoversPrimesFrom lo (a :: rest)) (hp : p.Prime) (hlo : lo ≤ p) : a ≤ p := by
  by_contra hlt
  push Not at hlt
  have ha_hi : a ≤ 5897 := (h.2.1 a List.mem_cons_self).2
  have hmem := h.1 p hp hlo (by omega)
  have hpw := List.pairwise_cons.mp h.2.2
  rcases List.mem_cons.mp hmem with rfl | hxr
  · omega
  · have := hpw.1 p hxr; omega

private lemma coversPrimesFrom_nil_ge {lo p : ℕ}
    (h : CoversPrimesFrom lo []) (hp : p.Prime) (hlo : lo ≤ p) : 5899 ≤ p := by
  by_contra hlt
  push Not at hlt
  by_cases h5898 : p = 5898
  · rw [h5898] at hp
    rcases hp.eq_one_or_self_of_dvd 2 ⟨2949, rfl⟩ with h1 | h1 <;> omega
  · have hmem := h.1 p hp hlo (by omega)
    simp at hmem

private def spBad (sp : ℕ) : Bool :=
  sp % 7 == 0 || sp % 13 == 0 || sp % 17 == 0 || sp % 23 == 0 || sp % 29 == 0

private def checkE10Pow (A B p10 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe, sp =>
    if A * pe ≥ LIM then true
    else if B * sp == 2 * A * pe + 6 then false
    else checkE10Pow A B p10 fuel (pe * p10) (sp * p10 + 1)

private def checkA (A B p9 : ℕ) : Bool :=
  if B ≥ 2 * A then true
  else if B * (p9 + 2) ≤ 2 * A * (p9 + 1) then true
  else
    let k := 2 * A - B
    let ok1 :=
      if (B - 6) % k != 0 then true
      else
        let p10 := (B - 6) / k
        !(p9 + 2 ≤ p10 && A * p10 < LIM)
    if !ok1 then false
    else if B % k == 0 then true
    else
      let p10 := B / k + 1
      if p10 < p9 + 2 || A * p10 * p10 ≥ LIM || (B - 6) % p10 != 0 then true
      else checkE10Pow A B p10 8 (p10 * p10) (p10 * p10 + p10 + 1)

private def checkE9 (d8 s8 p7 p8 p9 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe, sp =>
    let A := d8 * pe
    if A * (p9 + 2) ≥ LIM then true
    else
      let B := s8 * sp
      if B ≥ 2 * A then true
      else
        let ok :=
          if spBad sp || sp % p7 == 0 || sp % p8 == 0 then true
          else checkA A B p9
        if ok then checkE9 d8 s8 p7 p8 p9 fuel (pe * p9) (sp * p9 + 1) else false

private def checkP9List (d8 s8 p7 p8 : ℕ) : List ℕ → Bool
  | [] => d8 * 5899 * 5901 ≥ LIM || s8 * 5899 * 5901 ≤ 2 * d8 * 5898 * 5900
  | p9 :: rest =>
    if d8 * p9 * (p9 + 2) ≥ LIM then true
    else if s8 * p9 * (p9 + 2) ≤ 2 * d8 * (p9 - 1) * (p9 + 1) then true
    else checkE9 d8 s8 p7 p8 p9 6 p9 (p9 + 1) && checkP9List d8 s8 p7 p8 rest

private def checkE8 (d7 s7 p7 p8 : ℕ) (rest8 : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe, sp =>
    let d8 := d7 * pe
    if d8 * (p8 + 2) * (p8 + 4) ≥ LIM then true
    else
      let s8 := s7 * sp
      if s8 ≥ 2 * d8 then true
      else
        let ok :=
          if spBad sp || sp % p7 == 0 then true
          else checkP9List d8 s8 p7 p8 rest8
        if ok then checkE8 d7 s7 p7 p8 rest8 fuel (pe * p8) (sp * p8 + 1) else false

private def checkP8List (d7 s7 p7 : ℕ) : List ℕ → Bool
  | [] => d7 * 5899 * 5901 * 5903 ≥ LIM || s7 * 5899 * 5901 * 5903 ≤ 2 * d7 * 5898 * 5900 * 5902
  | p8 :: rest =>
    if d7 * p8 * (p8 + 2) * (p8 + 4) ≥ LIM then true
    else if s7 * p8 * (p8 + 2) * (p8 + 4) ≤ 2 * d7 * (p8 - 1) * (p8 + 1) * (p8 + 3) then true
    else checkE8 d7 s7 p7 p8 rest 6 p8 (p8 + 1) && checkP8List d7 s7 p7 rest

private def checkE7 (d6 s6 p7 : ℕ) (rest7 : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe, sp =>
    let d7 := d6 * pe
    if d7 * (p7 + 2) * (p7 + 4) * (p7 + 6) ≥ LIM then true
    else
      let s7 := s6 * sp
      if s7 ≥ 2 * d7 then true
      else
        let ok :=
          if spBad sp then true
          else checkP8List d7 s7 p7 rest7
        if ok then checkE7 d6 s6 p7 rest7 fuel (pe * p7) (sp * p7 + 1) else false

private def checkP7List (d6 s6 : ℕ) : List ℕ → Bool
  | [] => d6 * 5899 * 5901 * 5903 * 5905 ≥ LIM || s6 * 5899 * 5901 * 5903 * 5905 ≤ 2 * d6 * 5898 * 5900 * 5902 * 5904
  | p7 :: rest =>
    if d6 * p7 * (p7 + 2) * (p7 + 4) * (p7 + 6) ≥ LIM then true
    else if s6 * p7 * (p7 + 2) * (p7 + 4) * (p7 + 6) ≤ 2 * d6 * (p7 - 1) * (p7 + 1) * (p7 + 3) * (p7 + 5) then true
    else checkE7 d6 s6 p7 rest 6 p7 (p7 + 1) && checkP7List d6 s6 rest

private def checkP7 (d6 s6 : ℕ) : Bool :=
  if s6 ≥ 2 * d6 then true
  else if s6 * 37 * 41 * 43 * 47 ≤ 2 * d6 * 36 * 40 * 42 * 46 then true
  else checkP7List d6 s6 primesAll

private def checkPowFixed (p remMin curD curS : ℕ) (f : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe, sp =>
    let d := curD * pe
    if d * remMin ≥ LIM then true
    else
      let s := curS * sp
      let ok := if spBad sp then true else f d s
      if ok then checkPowFixed p remMin curD curS f fuel (pe * p) (sp * p + 1) else false

private def checkAllE6 : Bool :=
  checkPowFixed 7 (169 * 17 * 23 * 29 * 37 * 41 * 43 * 47) 3 4 (fun d2 s2 =>
    checkPowFixed 13 (17 * 23 * 29 * 37 * 41 * 43 * 47) d2 s2 (fun d3 s3 =>
      checkPowFixed 17 (23 * 29 * 37 * 41 * 43 * 47) d3 s3 (fun d4 s4 =>
        checkPowFixed 23 (29 * 37 * 41 * 43 * 47) d4 s4 (fun d5 s5 =>
          checkPowFixed 29 (37 * 41 * 43 * 47) d5 s5 checkP7 8 29 30)
        8 23 24)
      8 17 18)
    10 13 14)
  12 7 8

private lemma checkAllE6_ok : checkAllE6 = true := by decide +kernel

private lemma eq_true_of_if_then_else_false {c : Prop} [Decidable c] {r : Bool}
    (h : (if c then r else false) = true) : r = true := by
  by_cases hc : c <;> simp_all

private structure DivBase (d : ℕ) : Prop where
  d7 : 7 ∣ d
  d13 : 13 ∣ d
  d17 : 17 ∣ d
  d23 : 23 ∣ d
  d29 : 29 ∣ d

private lemma divBase_mul_right {d m : ℕ} (h : DivBase d) : DivBase (d * m) :=
  ⟨dvd_mul_of_dvd_left h.d7 m, dvd_mul_of_dvd_left h.d13 m, dvd_mul_of_dvd_left h.d17 m,
   dvd_mul_of_dvd_left h.d23 m, dvd_mul_of_dvd_left h.d29 m⟩

private lemma not_dvd_sp_of_E6 {n S sp q : ℕ} (hE6 : S = 2 * n + 6)
    (hsp_dvd : sp ∣ S) (hq7 : 7 ≤ q) (hqn : q ∣ n) : sp % q ≠ 0 := by
  intro hmod
  have hqS : q ∣ S := dvd_trans (Nat.dvd_of_mod_eq_zero hmod) hsp_dvd
  have hq6 : q ∣ 6 := by
    have hsub : q ∣ S - 2 * n := Nat.dvd_sub hqS (dvd_mul_of_dvd_right hqn 2)
    have : S - 2 * n = 6 := by rw [hE6]; exact Nat.add_sub_cancel_left (2 * n) 6
    rwa [this] at hsub
  have hle := Nat.le_of_dvd (by decide) hq6
  omega

private lemma spBad_false_of_E6 {n S sp : ℕ} (hE6 : S = 2 * n + 6)
    (hsp_dvd : sp ∣ S) (hD : DivBase n) : spBad sp = false := by
  unfold spBad
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
  exact ⟨⟨⟨⟨not_dvd_sp_of_E6 hE6 hsp_dvd (by decide) hD.d7,
    not_dvd_sp_of_E6 hE6 hsp_dvd (by decide) hD.d13⟩,
    not_dvd_sp_of_E6 hE6 hsp_dvd (by decide) hD.d17⟩,
    not_dvd_sp_of_E6 hE6 hsp_dvd (by decide) hD.d23⟩,
    not_dvd_sp_of_E6 hE6 hsp_dvd (by decide) hD.d29⟩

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

private lemma checkA_sound {A B p9 p10 e10 : ℕ}
    (hp10 : p10.Prime) (h47 : 47 ≤ p10) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hBgt6 : 6 < B) (hdefA : B < 2 * A) (hlt : A * p10 ^ e10 < LIM)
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
    have hkp : k * p10 = B - 6 := by
      clear h; dsimp [k]; zify [le_of_lt hdefA, le_of_lt hBgt6]; linarith
    have hmod : (B - 6) % k = 0 := by rw [← hkp, Nat.mul_mod_right]
    have hdiv : (B - 6) / k = p10 := by rw [← hkp, Nat.mul_div_cancel_left p10 hk_pos]
    simp only [hmod, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hdiv] at h
    have hcond : (decide (p9 + 2 ≤ p10) && decide (A * p10 < LIM)) = true := by
      clear h; simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨h910, hlt⟩
    simp only [hcond, Bool.not_true, Bool.not_false, ↓reduceIte] at h
    exact Bool.false_ne_true h
  · have hok1_eq : (if (B - 6) % k != 0 then true else !(p9 + 2 ≤ (B - 6) / k && A * ((B - 6) / k) < LIM)) = true := by
      by_contra hne
      have hf : (if (B - 6) % k != 0 then true else !(p9 + 2 ≤ (B - 6) / k && A * ((B - 6) / k) < LIM)) = false := by
        cases hval : (if (B - 6) % k != 0 then true else !(p9 + 2 ≤ (B - 6) / k && A * ((B - 6) / k) < LIM))
        · rfl
        · exact absurd hval hne
      simp only [hf, Bool.not_false, ↓reduceIte] at h
      exact Bool.false_ne_true h
    simp only [hok1_eq, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    -- Unique p10 = B / k + 1 for e10 >= 2
    have hlo_hi : B < k * p10 ∧ k * (p10 - 1) < B := by
      clear h hok1_eq
      set m := e10 - 1
      have hm1 : 1 ≤ m := by omega
      have he_eq : e10 = m + 1 := by omega
      have hps_split : powSum p10 e10 = powSum p10 m + p10 ^ e10 := by
        rw [he_eq, powSum_add_pow]
      have h2A_eq : 2 * A = B + k := by dsimp [k]; omega
      have hcancel : B * powSum p10 m = k * p10 ^ e10 + 6 := by
        rw [hps_split, h2A_eq] at heq; linarith
      have hps_ge : p10 ^ m + 1 ≤ powSum p10 m := by
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨m', hm'⟩
        rw [hm', Nat.succ_eq_add_one, powSum_add_pow]
        have := powSum_pos p10 m'
        omega
      have hlo : B < k * p10 := by
        have hmul : B * p10 ^ m < k * p10 * p10 ^ m := by
          have h1 : B * p10 ^ m + B ≤ B * powSum p10 m := by
            calc B * p10 ^ m + B = B * (p10 ^ m + 1) := by ring
              _ ≤ B * powSum p10 m := Nat.mul_le_mul_left B hps_ge
          have h2 : p10 ^ e10 = p10 * p10 ^ m := by rw [he_eq]; ring
          rw [h2] at hcancel
          have h3 : k * (p10 * p10 ^ m) = k * p10 * p10 ^ m := by ring
          omega
        exact Nat.lt_of_mul_lt_mul_right hmul
      have hhi : k * (p10 - 1) < B := by
        have hlt_ps := powSum_mul_pred_lt p10 m hp10.two_le
        have hp_e : p10 * p10 ^ m = p10 ^ e10 := by rw [he_eq]; ring
        have hmul : k * (p10 - 1) * p10 ^ e10 < B * p10 ^ e10 := by
          calc k * (p10 - 1) * p10 ^ e10 = (k * p10 ^ e10) * (p10 - 1) := by ring
            _ < (B * powSum p10 m) * (p10 - 1) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
            _ = B * (powSum p10 m * (p10 - 1)) := by ring
            _ < B * (p10 * p10 ^ m) := Nat.mul_lt_mul_of_pos_left hlt_ps (by omega)
            _ = B * p10 ^ e10 := by rw [hp_e]
        exact Nat.lt_of_mul_lt_mul_right hmul
      exact ⟨hlo, hhi⟩
    have hdivmod := Nat.div_add_mod B k
    have hmodlt := Nat.mod_lt B hk_pos
    have hB_mod_ne : B % k ≠ 0 := by
      clear h hok1_eq
      intro h0
      have hB_eq : B = k * (B / k) := by omega
      have h1 : B / k < p10 := Nat.lt_of_mul_lt_mul_left (by rw [← hB_eq]; exact hlo_hi.1)
      have h2 : p10 - 1 < B / k := Nat.lt_of_mul_lt_mul_left (by rw [← hB_eq]; exact hlo_hi.2)
      omega
    have hp10_eq : B / k + 1 = p10 := by
      clear h hok1_eq
      have h1 : B / k < p10 := by
        by_contra hle; push Not at hle
        have : k * p10 ≤ k * (B / k) := Nat.mul_le_mul_left k hle
        omega
      have h2 : p10 - 1 < B / k + 1 := by
        have hlt' : k * (p10 - 1) < k * (B / k + 1) := by
          have : k * (B / k + 1) = k * (B / k) + k := by ring
          omega
        exact Nat.lt_of_mul_lt_mul_left hlt'
      omega
    have hBk_false : (B % k == 0) = false := beq_false_of_ne hB_mod_ne
    simp only [hBk_false, Bool.false_eq_true, ↓reduceIte, hp10_eq] at h
    have hdvd_B6 : p10 ∣ (B - 6) := by
      clear h hok1_eq
      have hps_mod : powSum p10 e10 % p10 = 1 := by
        cases e10 with
        | zero => omega
        | succ m =>
          rw [powSum, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
      have hmod_eq : (B * powSum p10 e10) % p10 = (2 * A * p10 ^ e10 + 6) % p10 := congrArg (· % p10) heq
      rw [Nat.mul_mod, hps_mod, mul_one, Nat.mod_mod] at hmod_eq
      have hpow_dvd : p10 ∣ p10 ^ e10 := dvd_pow_self p10 (by omega)
      rcases dvd_mul_of_dvd_right hpow_dvd (2 * A) with ⟨q, hq⟩
      rw [hq, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod] at hmod_eq
      rw [Nat.mod_eq_of_lt (by omega : 6 < p10)] at hmod_eq
      have hBdiv := Nat.div_add_mod B p10
      exact ⟨B / p10, by omega⟩
    have hsq_lt : A * p10 * p10 < LIM := by
      clear h hok1_eq
      have h1 : A * p10 * p10 = A * p10 ^ 2 := by ring
      have h2 : p10 ^ 2 ≤ p10 ^ e10 := Nat.pow_le_pow_right hp10.pos he2
      have h4 : A * p10 ^ 2 ≤ A * p10 ^ e10 := Nat.mul_le_mul_left A h2
      rw [h1]
      exact lt_of_le_of_lt h4 hlt
    have hguard : (decide (p10 < p9 + 2) || decide (A * p10 * p10 ≥ LIM) || (B - 6) % p10 != 0) = false := by
      clear h hok1_eq
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq]
      exact ⟨⟨by omega, by omega⟩, Nat.mod_eq_zero_of_dvd hdvd_B6⟩
    simp only [hguard, Bool.false_eq_true, ↓reduceIte] at h
    have hpe2 : p10 * p10 = p10 ^ 2 := by ring
    have hsp2 : p10 ^ 2 + p10 + 1 = powSum p10 2 := by simp [powSum]; ring
    rw [hpe2, hsp2] at h
    exact checkE10Pow_sound hp10.pos 8 2 h e10 he2 hlt heq

private lemma checkE9_sound {d8 s8 p7 p8 p9 p10 e10 : ℕ}
    (hp9 : p9.Prime) (hp10 : p10.Prime) (h47_10 : 47 ≤ p10) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hs8_gt6 : 6 < s8) (hD : DivBase d8) (hp7_dvd : p7 ∣ d8) (hp7_ge7 : 7 ≤ p7)
    (hp8_dvd : p8 ∣ d8) (hp8_ge7 : 7 ≤ p8) :
    ∀ fuel k, checkE9 d8 s8 p7 p8 p9 fuel (p9 ^ k) (powSum p9 k) = true →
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
      have hp7_mod : powSum p9 k % p7 ≠ 0 :=
        not_dvd_sp_of_E6 heq hsp_dvd hp7_ge7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp7_dvd _) _)
      have hp8_mod : powSum p9 k % p8 ≠ 0 :=
        not_dvd_sp_of_E6 heq hsp_dvd hp8_ge7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp8_dvd _) _)
      have hskip : (spBad (powSum p9 k) || (powSum p9 k % p7 == 0) || (powSum p9 k % p8 == 0)) = false := by
        simp [hbad, hp7_mod, hp8_mod]
      simp only [hskip, Bool.false_eq_true, ↓reduceIte] at h
      have hA_true : checkA (d8 * p9 ^ k) (s8 * powSum p9 k) p9 = true := by
        cases hc : checkA (d8 * p9 ^ k) (s8 * powSum p9 k) p9
        · simp [hc] at h
        · rfl
      have hBgt6 : 6 < s8 * powSum p9 k := by
        have := powSum_pos p9 k
        calc 6 < s8 := hs8_gt6
          _ ≤ s8 * powSum p9 k := Nat.le_mul_of_pos_right s8 this
      exact checkA_sound hp10 h47_10 h910 he10 hBgt6 hdef hlt (by clear h hA_true; linarith) hA_true
    · have hrec : checkE9 d8 s8 p7 p8 p9 fuel (p9 ^ k * p9) (powSum p9 k * p9 + 1) = true :=
        eq_true_of_if_then_else_false h
      have hpe : p9 ^ k * p9 = p9 ^ (k + 1) := by ring
      have hsp : powSum p9 k * p9 + 1 = powSum p9 (k + 1) := rfl
      rw [hpe, hsp] at hrec
      exact checkE9_sound hp9 hp10 h47_10 h910 he10 hs8_gt6 hD hp7_dvd hp7_ge7 hp8_dvd hp8_ge7
        fuel (k + 1) hrec e9 hlt_ke hdef hlt heq

private lemma checkP9List_sound {d8 s8 p7 p8 p9 e9 p10 e10 : ℕ}
    (hp9 : p9.Prime) (he9 : 1 ≤ e9)
    (hp10 : p10.Prime) (h47_10 : 47 ≤ p10) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hs8_gt6 : 6 < s8) (hD : DivBase d8) (hp7_dvd : p7 ∣ d8) (hp7_ge7 : 7 ≤ p7)
    (hp8_dvd : p8 ∣ d8) (hp8_ge7 : 7 ≤ p8)
    (hdef9 : s8 * powSum p9 e9 < 2 * (d8 * p9 ^ e9))
    (hlt : d8 * p9 ^ e9 * p10 ^ e10 < LIM)
    (heq : s8 * powSum p9 e9 * powSum p10 e10 = 2 * (d8 * p9 ^ e9 * p10 ^ e10) + 6) :
    ∀ l lo, 2 ≤ lo → CoversPrimesFrom lo l → lo ≤ p9 →
      checkP9List d8 s8 p7 p8 l = true → False := by
  have hab : 2 * (d8 * p9 ^ e9 * p10 ^ e10) < s8 * powSum p9 e9 * powSum p10 e10 := by omega
  have hkill_at : ∀ a, 2 ≤ a → a ≤ p9 →
      ¬ (d8 * a * (a + 2) ≥ LIM ∨ s8 * a * (a + 2) ≤ 2 * d8 * (a - 1) * (a + 1)) := by
    intro a ha2 hap
    rintro (hbig | hrat)
    · have h1 : a ≤ p9 ^ e9 := le_trans hap (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have h2 : a + 2 ≤ p10 ^ e10 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he10) p10)
      have h3 : d8 * a * (a + 2) ≤ d8 * p9 ^ e9 * p10 ^ e10 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left d8 h1) h2
      omega
    · have hr9 := powSum_ratio_le (e := e9) hp9 ha2 hap
      have hr10 := powSum_ratio_le (e := e10) hp10 (by omega : 2 ≤ a + 2) (by omega)
      have hsub1 : a + 2 - 1 = a + 1 := by omega
      rw [hsub1] at hr10
      have hcontra : s8 * powSum p9 e9 * powSum p10 e10 * ((a - 1) * (a + 1)) ≤
          2 * (d8 * p9 ^ e9 * p10 ^ e10) * ((a - 1) * (a + 1)) := by
        calc s8 * powSum p9 e9 * powSum p10 e10 * ((a - 1) * (a + 1))
            = s8 * ((powSum p9 e9 * (a - 1)) * (powSum p10 e10 * (a + 1))) := by ring
          _ ≤ s8 * ((p9 ^ e9 * a) * (p10 ^ e10 * (a + 2))) := Nat.mul_le_mul_left s8 (Nat.mul_le_mul hr9 hr10)
          _ = (s8 * a * (a + 2)) * (p9 ^ e9 * p10 ^ e10) := by ring
          _ ≤ (2 * d8 * (a - 1) * (a + 1)) * (p9 ^ e9 * p10 ^ e10) := Nat.mul_le_mul_right _ hrat
          _ = 2 * (d8 * p9 ^ e9 * p10 ^ e10) * ((a - 1) * (a + 1)) := by ring
      have hpos : 0 < (a - 1) * (a + 1) := Nat.mul_pos (by omega) (by omega)
      have := Nat.le_of_mul_le_mul_right hcontra hpos
      omega
  intro l
  induction l with
  | nil =>
    intro lo _ hcov hlo h
    have hge := coversPrimesFrom_nil_ge hcov hp9 hlo
    rw [checkP9List] at h
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    exact hkill_at 5899 (by decide) hge h
  | cons a rest ih =>
    intro lo hlo2 hcov hlo h
    have ha_le : a ≤ p9 := coversPrimesFrom_head_le hcov hp9 hlo
    have ha2 : 2 ≤ a := le_trans hlo2 (hcov.2.1 a List.mem_cons_self).1
    have hnot := hkill_at a ha2 ha_le
    rw [checkP9List] at h
    have hnot1 : ¬ d8 * a * (a + 2) ≥ LIM := fun hc => hnot (Or.inl hc)
    have hnot2 : ¬ s8 * a * (a + 2) ≤ 2 * d8 * (a - 1) * (a + 1) := fun hc => hnot (Or.inr hc)
    simp only [hnot1, hnot2, ↓reduceIte, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le ha_le with rfl | hlt_a
    · have h' : checkE9 d8 s8 p7 p8 a 6 (a ^ 1) (powSum a 1) = true := by
        simpa [pow_one, powSum] using h.1
      exact checkE9_sound hp9 hp10 h47_10 h910 he10 hs8_gt6 hD hp7_dvd hp7_ge7 hp8_dvd hp8_ge7
        6 1 h' e9 he9 hdef9 hlt heq
    · exact ih (a + 1) (by omega) (coversPrimesFrom_step hcov) hlt_a h.2

private lemma checkE8_sound {d7 s7 p7 p8 p9 e9 p10 e10 : ℕ}
    (hp8 : p8.Prime) (h8_ge7 : 7 ≤ p8)
    (hp9 : p9.Prime) (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hp10 : p10.Prime) (h47_10 : 47 ≤ p10) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hs7_gt6 : 6 < s7) (hD : DivBase d7) (hp7_dvd : p7 ∣ d7) (hp7_ge7 : 7 ≤ p7)
    {rest8 : List ℕ} (hcov8 : CoversPrimesFrom (p8 + 1) rest8) :
    ∀ fuel k, 1 ≤ k → checkE8 d7 s7 p7 p8 rest8 fuel (p8 ^ k) (powSum p8 k) = true →
      ∀ e8, k ≤ e8 →
        s7 * powSum p8 e8 < 2 * (d7 * p8 ^ e8) →
        s7 * powSum p8 e8 * powSum p9 e9 < 2 * (d7 * p8 ^ e8 * p9 ^ e9) →
        d7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIM →
        s7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 = 2 * (d7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) + 6 → False
  | 0, _, _, h, _, _, _, _, _, _ => by simp [checkE8] at h
  | fuel + 1, k, hk1, h, e8, hke, hdef8, hdef9, hlt, heq => by
    have hpow_le : p8 ^ k ≤ p8 ^ e8 := Nat.pow_le_pow_right hp8.pos hke
    have hlt_k : d7 * p8 ^ k * (p8 + 2) * (p8 + 4) < LIM := by
      clear h
      have h1 : p8 + 2 ≤ p9 ^ e9 := le_trans h89 (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have h2 : p8 + 4 ≤ p10 ^ e10 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he10) p10)
      have h3 : d7 * p8 ^ k * (p8 + 2) * (p8 + 4) ≤ d7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left d7 hpow_le) h1) h2
      exact lt_of_le_of_lt h3 hlt
    have hdef_k : s7 * powSum p8 k < 2 * (d7 * p8 ^ k) := by
      have hm := powSum_mono_ratio p8 hke
      have h1 : s7 * powSum p8 k * p8 ^ e8 < 2 * (d7 * p8 ^ k) * p8 ^ e8 := by
        calc s7 * powSum p8 k * p8 ^ e8 = s7 * (powSum p8 k * p8 ^ e8) := by ring
          _ ≤ s7 * (powSum p8 e8 * p8 ^ k) := Nat.mul_le_mul_left s7 hm
          _ = (s7 * powSum p8 e8) * p8 ^ k := by ring
          _ < (2 * (d7 * p8 ^ e8)) * p8 ^ k := Nat.mul_lt_mul_of_pos_right hdef8 (pow_pos hp8.pos k)
          _ = 2 * (d7 * p8 ^ k) * p8 ^ e8 := by ring
      exact Nat.lt_of_mul_lt_mul_right h1
    have hnotlim : ¬ d7 * p8 ^ k * (p8 + 2) * (p8 + 4) ≥ LIM := Nat.not_le.mpr hlt_k
    have hnotdef : ¬ s7 * powSum p8 k ≥ 2 * (d7 * p8 ^ k) := Nat.not_le.mpr hdef_k
    rw [checkE8] at h
    simp only [hnotlim, hnotdef, ↓reduceIte] at h
    rcases Nat.eq_or_lt_of_le hke with rfl | hlt_ke
    · have hsp_dvd : powSum p8 k ∣ s7 * powSum p8 k * powSum p9 e9 * powSum p10 e10 :=
        ⟨s7 * powSum p9 e9 * powSum p10 e10, by ring⟩
      have hbad := spBad_false_of_E6 heq hsp_dvd (divBase_mul_right (divBase_mul_right (divBase_mul_right hD)))
      have hp7_mod : powSum p8 k % p7 ≠ 0 :=
        not_dvd_sp_of_E6 heq hsp_dvd hp7_ge7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp7_dvd _) _) _)
      have hskip : (spBad (powSum p8 k) || (powSum p8 k % p7 == 0)) = false := by
        simp [hbad, hp7_mod]
      simp only [hskip, Bool.false_eq_true, ↓reduceIte] at h
      have hp9_true : checkP9List (d7 * p8 ^ k) (s7 * powSum p8 k) p7 p8 rest8 = true := by
        cases hc : checkP9List (d7 * p8 ^ k) (s7 * powSum p8 k) p7 p8 rest8
        · simp [hc] at h
        · rfl
      have hs8_gt6 : 6 < s7 * powSum p8 k :=
        lt_of_lt_of_le hs7_gt6 (Nat.le_mul_of_pos_right s7 (powSum_pos p8 k))
      exact checkP9List_sound hp9 he9 hp10 h47_10 h910 he10 hs8_gt6 (divBase_mul_right hD)
        (dvd_mul_of_dvd_left hp7_dvd _) hp7_ge7
        (dvd_mul_of_dvd_right (dvd_pow_self p8 (Nat.ne_of_gt hk1)) d7) h8_ge7
        hdef9 hlt heq rest8 (p8 + 1) (by omega) hcov8 (by omega) hp9_true
    · have hrec : checkE8 d7 s7 p7 p8 rest8 fuel (p8 ^ k * p8) (powSum p8 k * p8 + 1) = true :=
        eq_true_of_if_then_else_false h
      have hpe : p8 ^ k * p8 = p8 ^ (k + 1) := by ring
      have hsp : powSum p8 k * p8 + 1 = powSum p8 (k + 1) := rfl
      rw [hpe, hsp] at hrec
      exact checkE8_sound hp8 h8_ge7 hp9 h89 he9 hp10 h47_10 h910 he10 hs7_gt6 hD hp7_dvd hp7_ge7 hcov8
        fuel (k + 1) (by omega) hrec e8 hlt_ke hdef8 hdef9 hlt heq

private lemma checkP8List_sound {d7 s7 p7 p8 e8 p9 e9 p10 e10 : ℕ}
    (hp8 : p8.Prime) (he8 : 1 ≤ e8)
    (hp9 : p9.Prime) (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hp10 : p10.Prime) (h47_10 : 47 ≤ p10) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hs7_gt6 : 6 < s7) (hD : DivBase d7) (hp7_dvd : p7 ∣ d7) (hp7_ge7 : 7 ≤ p7)
    (hdef8 : s7 * powSum p8 e8 < 2 * (d7 * p8 ^ e8))
    (hdef9 : s7 * powSum p8 e8 * powSum p9 e9 < 2 * (d7 * p8 ^ e8 * p9 ^ e9))
    (hlt : d7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIM)
    (heq : s7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 = 2 * (d7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) + 6) :
    ∀ l lo, 7 ≤ lo → CoversPrimesFrom lo l → lo ≤ p8 →
      checkP8List d7 s7 p7 l = true → False := by
  have hab : 2 * (d7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) < s7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 := by omega
  have hkill_at : ∀ a, 2 ≤ a → a ≤ p8 →
      ¬ (d7 * a * (a + 2) * (a + 4) ≥ LIM ∨ s7 * a * (a + 2) * (a + 4) ≤ 2 * d7 * (a - 1) * (a + 1) * (a + 3)) := by
    intro a ha2 hap
    rintro (hbig | hrat)
    · have h1 : a ≤ p8 ^ e8 := le_trans hap (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h2 : a + 2 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have h3 : a + 4 ≤ p10 ^ e10 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he10) p10)
      have h4 : d7 * a * (a + 2) * (a + 4) ≤ d7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left d7 h1) h2) h3
      omega
    · have hr8 := powSum_ratio_le (e := e8) hp8 ha2 hap
      have hr9 := powSum_ratio_le (e := e9) hp9 (by omega : 2 ≤ a + 2) (by omega)
      have hr10 := powSum_ratio_le (e := e10) hp10 (by omega : 2 ≤ a + 4) (by omega)
      have hsub1 : a + 2 - 1 = a + 1 := by omega
      have hsub2 : a + 4 - 1 = a + 3 := by omega
      rw [hsub1] at hr9; rw [hsub2] at hr10
      have hcontra : s7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 * ((a - 1) * (a + 1) * (a + 3)) ≤
          2 * (d7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) * ((a - 1) * (a + 1) * (a + 3)) := by
        calc s7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 * ((a - 1) * (a + 1) * (a + 3))
            = s7 * ((powSum p8 e8 * (a - 1)) * ((powSum p9 e9 * (a + 1)) * (powSum p10 e10 * (a + 3)))) := by ring
          _ ≤ s7 * ((p8 ^ e8 * a) * ((p9 ^ e9 * (a + 2)) * (p10 ^ e10 * (a + 4)))) :=
              Nat.mul_le_mul_left s7 (Nat.mul_le_mul hr8 (Nat.mul_le_mul hr9 hr10))
          _ = (s7 * a * (a + 2) * (a + 4)) * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by ring
          _ ≤ (2 * d7 * (a - 1) * (a + 1) * (a + 3)) * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := Nat.mul_le_mul_right _ hrat
          _ = 2 * (d7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) * ((a - 1) * (a + 1) * (a + 3)) := by ring
      have hpos : 0 < (a - 1) * (a + 1) * (a + 3) := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
      have := Nat.le_of_mul_le_mul_right hcontra hpos
      omega
  intro l
  induction l with
  | nil =>
    intro lo _ hcov hlo h
    have hge := coversPrimesFrom_nil_ge hcov hp8 hlo
    rw [checkP8List] at h
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    exact hkill_at 5899 (by decide) hge h
  | cons a rest ih =>
    intro lo hlo7 hcov hlo h
    have ha_le : a ≤ p8 := coversPrimesFrom_head_le hcov hp8 hlo
    have ha7 : 7 ≤ a := le_trans hlo7 (hcov.2.1 a List.mem_cons_self).1
    have hnot := hkill_at a (by omega) ha_le
    rw [checkP8List] at h
    have hnot1 : ¬ d7 * a * (a + 2) * (a + 4) ≥ LIM := fun hc => hnot (Or.inl hc)
    have hnot2 : ¬ s7 * a * (a + 2) * (a + 4) ≤ 2 * d7 * (a - 1) * (a + 1) * (a + 3) := fun hc => hnot (Or.inr hc)
    simp only [hnot1, hnot2, ↓reduceIte, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le ha_le with rfl | hlt_a
    · have h' : checkE8 d7 s7 p7 a rest 6 (a ^ 1) (powSum a 1) = true := by
        simpa [pow_one, powSum] using h.1
      exact checkE8_sound hp8 ha7 hp9 h89 he9 hp10 h47_10 h910 he10 hs7_gt6 hD hp7_dvd hp7_ge7
        (coversPrimesFrom_step hcov) 6 1 (le_refl 1) h' e8 he8 hdef8 hdef9 hlt heq
    · exact ih (a + 1) (by omega) (coversPrimesFrom_step hcov) hlt_a h.2

private lemma checkE7_sound {d6 s6 p7 p8 e8 p9 e9 p10 e10 : ℕ}
    (hp7 : p7.Prime) (h7_ge7 : 7 ≤ p7)
    (hp8 : p8.Prime) (h78 : p7 + 2 ≤ p8) (he8 : 1 ≤ e8)
    (hp9 : p9.Prime) (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hp10 : p10.Prime) (h47_10 : 47 ≤ p10) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hs6_gt6 : 6 < s6) (hD : DivBase d6)
    {rest7 : List ℕ} (hcov7 : CoversPrimesFrom (p7 + 1) rest7) :
    ∀ fuel k, 1 ≤ k → checkE7 d6 s6 p7 rest7 fuel (p7 ^ k) (powSum p7 k) = true →
      ∀ e7, k ≤ e7 →
        s6 * powSum p7 e7 < 2 * (d6 * p7 ^ e7) →
        s6 * powSum p7 e7 * powSum p8 e8 < 2 * (d6 * p7 ^ e7 * p8 ^ e8) →
        s6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 < 2 * (d6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) →
        d6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIM →
        s6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 =
          2 * (d6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) + 6 → False
  | 0, _, _, h, _, _, _, _, _, _, _ => by simp [checkE7] at h
  | fuel + 1, k, hk1, h, e7, hke, hdef7, hdef8, hdef9, hlt, heq => by
    have hpow_le : p7 ^ k ≤ p7 ^ e7 := Nat.pow_le_pow_right hp7.pos hke
    have hlt_k : d6 * p7 ^ k * (p7 + 2) * (p7 + 4) * (p7 + 6) < LIM := by
      clear h
      have h1 : p7 + 2 ≤ p8 ^ e8 := le_trans h78 (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h2 : p7 + 4 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have h3 : p7 + 6 ≤ p10 ^ e10 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he10) p10)
      have h4 : d6 * p7 ^ k * (p7 + 2) * (p7 + 4) * (p7 + 6) ≤ d6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left d6 hpow_le) h1) h2) h3
      exact lt_of_le_of_lt h4 hlt
    have hdef_k : s6 * powSum p7 k < 2 * (d6 * p7 ^ k) := by
      have hm := powSum_mono_ratio p7 hke
      have h1 : s6 * powSum p7 k * p7 ^ e7 < 2 * (d6 * p7 ^ k) * p7 ^ e7 := by
        calc s6 * powSum p7 k * p7 ^ e7 = s6 * (powSum p7 k * p7 ^ e7) := by ring
          _ ≤ s6 * (powSum p7 e7 * p7 ^ k) := Nat.mul_le_mul_left s6 hm
          _ = (s6 * powSum p7 e7) * p7 ^ k := by ring
          _ < (2 * (d6 * p7 ^ e7)) * p7 ^ k := Nat.mul_lt_mul_of_pos_right hdef7 (pow_pos hp7.pos k)
          _ = 2 * (d6 * p7 ^ k) * p7 ^ e7 := by ring
      exact Nat.lt_of_mul_lt_mul_right h1
    have hnotlim : ¬ d6 * p7 ^ k * (p7 + 2) * (p7 + 4) * (p7 + 6) ≥ LIM := Nat.not_le.mpr hlt_k
    have hnotdef : ¬ s6 * powSum p7 k ≥ 2 * (d6 * p7 ^ k) := Nat.not_le.mpr hdef_k
    rw [checkE7] at h
    simp only [hnotlim, hnotdef, ↓reduceIte] at h
    rcases Nat.eq_or_lt_of_le hke with rfl | hlt_ke
    · have hsp_dvd : powSum p7 k ∣ s6 * powSum p7 k * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 :=
        ⟨s6 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10, by ring⟩
      have hbad := spBad_false_of_E6 heq hsp_dvd
        (divBase_mul_right (divBase_mul_right (divBase_mul_right (divBase_mul_right hD))))
      simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
      have hp8_true : checkP8List (d6 * p7 ^ k) (s6 * powSum p7 k) p7 rest7 = true := by
        cases hc : checkP8List (d6 * p7 ^ k) (s6 * powSum p7 k) p7 rest7
        · simp [hc] at h
        · rfl
      have hs7_gt6 : 6 < s6 * powSum p7 k :=
        lt_of_lt_of_le hs6_gt6 (Nat.le_mul_of_pos_right s6 (powSum_pos p7 k))
      exact checkP8List_sound hp8 he8 hp9 h89 he9 hp10 h47_10 h910 he10 hs7_gt6 (divBase_mul_right hD)
        (dvd_mul_of_dvd_right (dvd_pow_self p7 (Nat.ne_of_gt hk1)) d6) h7_ge7
        hdef8 hdef9 hlt heq rest7 (p7 + 1) (by omega) hcov7 (by omega) hp8_true
    · have hrec : checkE7 d6 s6 p7 rest7 fuel (p7 ^ k * p7) (powSum p7 k * p7 + 1) = true :=
        eq_true_of_if_then_else_false h
      have hpe : p7 ^ k * p7 = p7 ^ (k + 1) := by ring
      have hsp : powSum p7 k * p7 + 1 = powSum p7 (k + 1) := rfl
      rw [hpe, hsp] at hrec
      exact checkE7_sound hp7 h7_ge7 hp8 h78 he8 hp9 h89 he9 hp10 h47_10 h910 he10 hs6_gt6 hD hcov7
        fuel (k + 1) (by omega) hrec e7 hlt_ke hdef7 hdef8 hdef9 hlt heq

private lemma checkP7List_sound {d6 s6 p7 e7 p8 e8 p9 e9 p10 e10 : ℕ}
    (hp7 : p7.Prime) (he7 : 1 ≤ e7)
    (hp8 : p8.Prime) (h78 : p7 + 2 ≤ p8) (he8 : 1 ≤ e8)
    (hp9 : p9.Prime) (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hp10 : p10.Prime) (h47_10 : 47 ≤ p10) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hs6_gt6 : 6 < s6) (hD : DivBase d6)
    (hdef7 : s6 * powSum p7 e7 < 2 * (d6 * p7 ^ e7))
    (hdef8 : s6 * powSum p7 e7 * powSum p8 e8 < 2 * (d6 * p7 ^ e7 * p8 ^ e8))
    (hdef9 : s6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 < 2 * (d6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9))
    (hlt : d6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIM)
    (heq : s6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 =
      2 * (d6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) + 6) :
    ∀ l lo, 7 ≤ lo → CoversPrimesFrom lo l → lo ≤ p7 →
      checkP7List d6 s6 l = true → False := by
  have hab : 2 * (d6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) <
      s6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 := by omega
  have hkill_at : ∀ a, 2 ≤ a → a ≤ p7 →
      ¬ (d6 * a * (a + 2) * (a + 4) * (a + 6) ≥ LIM ∨
         s6 * a * (a + 2) * (a + 4) * (a + 6) ≤ 2 * d6 * (a - 1) * (a + 1) * (a + 3) * (a + 5)) := by
    intro a ha2 hap
    rintro (hbig | hrat)
    · have h1 : a ≤ p7 ^ e7 := le_trans hap (Nat.le_self_pow (Nat.ne_of_gt he7) p7)
      have h2 : a + 2 ≤ p8 ^ e8 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he8) p8)
      have h3 : a + 4 ≤ p9 ^ e9 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he9) p9)
      have h4 : a + 6 ≤ p10 ^ e10 := le_trans (by omega) (Nat.le_self_pow (Nat.ne_of_gt he10) p10)
      have h5 : d6 * a * (a + 2) * (a + 4) * (a + 6) ≤ d6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left d6 h1) h2) h3) h4
      omega
    · have hr7 := powSum_ratio_le (e := e7) hp7 ha2 hap
      have hr8 := powSum_ratio_le (e := e8) hp8 (by omega : 2 ≤ a + 2) (by omega)
      have hr9 := powSum_ratio_le (e := e9) hp9 (by omega : 2 ≤ a + 4) (by omega)
      have hr10 := powSum_ratio_le (e := e10) hp10 (by omega : 2 ≤ a + 6) (by omega)
      have hsub1 : a + 2 - 1 = a + 1 := by omega
      have hsub2 : a + 4 - 1 = a + 3 := by omega
      have hsub3 : a + 6 - 1 = a + 5 := by omega
      rw [hsub1] at hr8; rw [hsub2] at hr9; rw [hsub3] at hr10
      have hcontra : s6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 *
            ((a - 1) * (a + 1) * (a + 3) * (a + 5)) ≤
          2 * (d6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) *
            ((a - 1) * (a + 1) * (a + 3) * (a + 5)) := by
        calc s6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 *
                ((a - 1) * (a + 1) * (a + 3) * (a + 5))
            = s6 * (((powSum p7 e7 * (a - 1)) * (powSum p8 e8 * (a + 1))) *
                ((powSum p9 e9 * (a + 3)) * (powSum p10 e10 * (a + 5)))) := by ring
          _ ≤ s6 * (((p7 ^ e7 * a) * (p8 ^ e8 * (a + 2))) *
                ((p9 ^ e9 * (a + 4)) * (p10 ^ e10 * (a + 6)))) :=
              Nat.mul_le_mul_left s6 (Nat.mul_le_mul (Nat.mul_le_mul hr7 hr8) (Nat.mul_le_mul hr9 hr10))
          _ = (s6 * a * (a + 2) * (a + 4) * (a + 6)) * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by ring
          _ ≤ (2 * d6 * (a - 1) * (a + 1) * (a + 3) * (a + 5)) * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) :=
              Nat.mul_le_mul_right _ hrat
          _ = 2 * (d6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) *
                ((a - 1) * (a + 1) * (a + 3) * (a + 5)) := by ring
      have hpos : 0 < (a - 1) * (a + 1) * (a + 3) * (a + 5) :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
      have := Nat.le_of_mul_le_mul_right hcontra hpos
      omega
  intro l
  induction l with
  | nil =>
    intro lo _ hcov hlo h
    have hge := coversPrimesFrom_nil_ge hcov hp7 hlo
    rw [checkP7List] at h
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    exact hkill_at 5899 (by decide) hge h
  | cons a rest ih =>
    intro lo hlo7 hcov hlo h
    have ha_le : a ≤ p7 := coversPrimesFrom_head_le hcov hp7 hlo
    have ha7 : 7 ≤ a := le_trans hlo7 (hcov.2.1 a List.mem_cons_self).1
    have hnot := hkill_at a (by omega) ha_le
    rw [checkP7List] at h
    have hnot1 : ¬ d6 * a * (a + 2) * (a + 4) * (a + 6) ≥ LIM := fun hc => hnot (Or.inl hc)
    have hnot2 : ¬ s6 * a * (a + 2) * (a + 4) * (a + 6) ≤ 2 * d6 * (a - 1) * (a + 1) * (a + 3) * (a + 5) :=
      fun hc => hnot (Or.inr hc)
    simp only [hnot1, hnot2, ↓reduceIte, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le ha_le with rfl | hlt_a
    · have h' : checkE7 d6 s6 a rest 6 (a ^ 1) (powSum a 1) = true := by
        simpa [pow_one, powSum] using h.1
      exact checkE7_sound hp7 ha7 hp8 h78 he8 hp9 h89 he9 hp10 h47_10 h910 he10 hs6_gt6 hD
        (coversPrimesFrom_step hcov) 6 1 (le_refl 1) h' e7 he7 hdef7 hdef8 hdef9 hlt heq
    · exact ih (a + 1) (by omega) (coversPrimesFrom_step hcov) hlt_a h.2

private lemma checkP7_sound {d6 s6 p7 e7 p8 e8 p9 e9 p10 e10 : ℕ}
    (hp7 : p7.Prime) (h37_7 : 37 ≤ p7) (he7 : 1 ≤ e7)
    (hp8 : p8.Prime) (h41_8 : 41 ≤ p8) (h78 : p7 + 2 ≤ p8) (he8 : 1 ≤ e8)
    (hp9 : p9.Prime) (h43_9 : 43 ≤ p9) (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hp10 : p10.Prime) (h47_10 : 47 ≤ p10) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hs6_gt6 : 6 < s6) (hD : DivBase d6)
    (hdef6 : s6 < 2 * d6)
    (hdef7 : s6 * powSum p7 e7 < 2 * (d6 * p7 ^ e7))
    (hdef8 : s6 * powSum p7 e7 * powSum p8 e8 < 2 * (d6 * p7 ^ e7 * p8 ^ e8))
    (hdef9 : s6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 < 2 * (d6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9))
    (hlt : d6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIM)
    (heq : s6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 =
      2 * (d6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) + 6)
    (h : checkP7 d6 s6 = true) : False := by
  have hab : 2 * (d6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) <
      s6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 := by clear h; omega
  have hnot_rat : ¬ s6 * 37 * 41 * 43 * 47 ≤ 2 * d6 * 36 * 40 * 42 * 46 := by
    clear h
    intro hrat
    have hr7 := powSum_ratio_le (e := e7) hp7 (by decide : 2 ≤ 37) h37_7
    have hr8 := powSum_ratio_le (e := e8) hp8 (by decide : 2 ≤ 41) h41_8
    have hr9 := powSum_ratio_le (e := e9) hp9 (by decide : 2 ≤ 43) h43_9
    have hr10 := powSum_ratio_le (e := e10) hp10 (by decide : 2 ≤ 47) h47_10
    have hcontra : s6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 * (36 * 40 * 42 * 46) ≤
        2 * (d6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) * (36 * 40 * 42 * 46) := by
      calc s6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 * (36 * 40 * 42 * 46)
          = s6 * (((powSum p7 e7 * (37 - 1)) * (powSum p8 e8 * (41 - 1))) *
              ((powSum p9 e9 * (43 - 1)) * (powSum p10 e10 * (47 - 1)))) := by ring
        _ ≤ s6 * (((p7 ^ e7 * 37) * (p8 ^ e8 * 41)) * ((p9 ^ e9 * 43) * (p10 ^ e10 * 47))) :=
            Nat.mul_le_mul_left s6 (Nat.mul_le_mul (Nat.mul_le_mul hr7 hr8) (Nat.mul_le_mul hr9 hr10))
        _ = (s6 * 37 * 41 * 43 * 47) * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by ring
        _ ≤ (2 * d6 * 36 * 40 * 42 * 46) * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) :=
            Nat.mul_le_mul_right _ hrat
        _ = 2 * (d6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) * (36 * 40 * 42 * 46) := by ring
    have := Nat.le_of_mul_le_mul_right hcontra (by decide)
    omega
  have hnot_def : ¬ s6 ≥ 2 * d6 := Nat.not_le.mpr hdef6
  rw [checkP7] at h
  simp only [hnot_def, hnot_rat, ↓reduceIte] at h
  exact checkP7List_sound hp7 he7 hp8 h78 he8 hp9 h89 he9 hp10 h47_10 h910 he10
    hs6_gt6 hD hdef7 hdef8 hdef9 hlt heq primesAll 37 (by decide) primesAll_covers h37_7 h

private lemma checkPowFixed_sound {p remMin curD curS : ℕ} {f : ℕ → ℕ → Bool}
    (hp_pos : 0 < p) {e : ℕ} (hlt : curD * p ^ e * remMin < LIM)
    (hbad : spBad (powSum p e) = false) :
    ∀ fuel k, k ≤ e → checkPowFixed p remMin curD curS f fuel (p ^ k) (powSum p k) = true →
      f (curD * p ^ e) (curS * powSum p e) = true
  | 0, _, _, h => by simp [checkPowFixed] at h
  | fuel + 1, k, hke, h => by
    have hpow_le : p ^ k ≤ p ^ e := Nat.pow_le_pow_right hp_pos hke
    have hlt_k : curD * p ^ k * remMin < LIM :=
      lt_of_le_of_lt (Nat.mul_le_mul_right remMin (Nat.mul_le_mul_left curD hpow_le)) hlt
    have hnotlim : ¬ curD * p ^ k * remMin ≥ LIM := Nat.not_le.mpr hlt_k
    rw [checkPowFixed] at h
    simp only [hnotlim, ↓reduceIte] at h
    rcases Nat.eq_or_lt_of_le hke with rfl | hlt_ke
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
      cases hc : f (curD * p ^ k) (curS * powSum p k)
      · simp [hc] at h
      · rfl
    · have hrec : checkPowFixed p remMin curD curS f fuel (p ^ k * p) (powSum p k * p + 1) = true :=
        eq_true_of_if_then_else_false h
      have hpe : p ^ k * p = p ^ (k + 1) := by ring
      have hsp : powSum p k * p + 1 = powSum p (k + 1) := rfl
      rw [hpe, hsp] at hrec
      exact checkPowFixed_sound hp_pos hlt hbad fuel (k + 1) hlt_ke hrec

private lemma no_E6_case {e2 e3 e4 e5 e6 p7 e7 p8 e8 p9 e9 p10 e10 : ℕ}
    (he2 : 1 ≤ e2) (he3 : 2 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hp7 : p7.Prime) (h37_7 : 37 ≤ p7) (he7 : 1 ≤ e7)
    (hp8 : p8.Prime) (h41_8 : 41 ≤ p8) (h78 : p7 + 2 ≤ p8) (he8 : 1 ≤ e8)
    (hp9 : p9.Prime) (h43_9 : 43 ≤ p9) (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hp10 : p10.Prime) (h47_10 : 47 ≤ p10) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hdef6 : 4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum 23 e5 * powSum 29 e6 <
      2 * (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6))
    (hdef7 : 4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum 23 e5 * powSum 29 e6 * powSum p7 e7 <
      2 * (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * p7 ^ e7))
    (hdef8 : 4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum 23 e5 * powSum 29 e6 * powSum p7 e7 * powSum p8 e8 <
      2 * (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * p7 ^ e7 * p8 ^ e8))
    (hdef9 : 4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum 23 e5 * powSum 29 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 <
      2 * (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9))
    (hlt : 3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIM)
    (heq : 4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum 23 e5 * powSum 29 e6 *
      powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 =
      2 * (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) + 6) : False := by
  set d2 := 3 * 7 ^ e2
  set s2 := 4 * powSum 7 e2
  set d3 := d2 * 13 ^ e3
  set s3 := s2 * powSum 13 e3
  set d4 := d3 * 17 ^ e4
  set s4 := s3 * powSum 17 e4
  set d5 := d4 * 23 ^ e5
  set s5 := s4 * powSum 23 e5
  set d6 := d5 * 29 ^ e6
  set s6 := s5 * powSum 29 e6
  have hD6 : DivBase d6 :=
    ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self 7 (by omega)) 3) _) _) _) _,
     dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self 13 (by omega)) _) _) _) _,
     dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self 17 (by omega)) _) _) _,
     dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 23 (by omega)) _) _,
     dvd_mul_of_dvd_right (dvd_pow_self 29 (by omega)) _⟩
  have hDn : DivBase (d6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) :=
    divBase_mul_right (divBase_mul_right (divBase_mul_right (divBase_mul_right hD6)))
  have hbad_of : ∀ sp, sp ∣ s6 → spBad sp = false := fun sp hsp =>
    spBad_false_of_E6 heq
      (dvd_trans hsp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_refl s6) _) _) _) _)) hDn
  have htail : 37 * 41 * 43 * 47 ≤ p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (le_trans h37_7 (Nat.le_self_pow (by omega) p7))
      (le_trans h41_8 (Nat.le_self_pow (by omega) p8)))
      (le_trans h43_9 (Nat.le_self_pow (by omega) p9)))
      (le_trans h47_10 (Nat.le_self_pow (by omega) p10))
  have h13_ge : 169 ≤ 13 ^ e3 := by
    calc (169 : ℕ) = 13 ^ 2 := by decide
      _ ≤ 13 ^ e3 := Nat.pow_le_pow_right (by decide) he3
  have h17_ge : 17 ≤ 17 ^ e4 := Nat.le_self_pow (by omega) 17
  have h23_ge : 23 ≤ 23 ^ e5 := Nat.le_self_pow (by omega) 23
  have h29_ge : 29 ≤ 29 ^ e6 := Nat.le_self_pow (by omega) 29
  have hlt2 : d2 * (169 * 17 * 23 * 29 * 37 * 41 * 43 * 47) < LIM := by
    have h1 : 169 * 17 * 23 * 29 * 37 * 41 * 43 * 47 ≤
        13 ^ e3 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by
      calc 169 * 17 * 23 * 29 * 37 * 41 * 43 * 47
          = (169 * 17 * 23 * 29) * (37 * 41 * 43 * 47) := by ring
        _ ≤ (13 ^ e3 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6) * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h13_ge h17_ge) h23_ge) h29_ge |> fun h =>
              Nat.mul_le_mul h htail
    have h2 : d6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 =
        d2 * (13 ^ e3 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10)) := by
      dsimp [d6, d5, d4, d3]; ring
    exact lt_of_le_of_lt (by rw [h2]; exact Nat.mul_le_mul_left d2 h1) hlt
  have hlt3 : d3 * (17 * 23 * 29 * 37 * 41 * 43 * 47) < LIM := by
    have h1 : 17 * 23 * 29 * 37 * 41 * 43 * 47 ≤
        17 ^ e4 * 23 ^ e5 * 29 ^ e6 * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by
      calc 17 * 23 * 29 * 37 * 41 * 43 * 47 = (17 * 23 * 29) * (37 * 41 * 43 * 47) := by ring
        _ ≤ (17 ^ e4 * 23 ^ e5 * 29 ^ e6) * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h17_ge h23_ge) h29_ge) htail
    have h2 : d6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 =
        d3 * (17 ^ e4 * 23 ^ e5 * 29 ^ e6 * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10)) := by
      dsimp [d6, d5, d4]; ring
    exact lt_of_le_of_lt (by rw [h2]; exact Nat.mul_le_mul_left d3 h1) hlt
  have hlt4 : d4 * (23 * 29 * 37 * 41 * 43 * 47) < LIM := by
    have h1 : 23 * 29 * 37 * 41 * 43 * 47 ≤
        23 ^ e5 * 29 ^ e6 * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by
      calc 23 * 29 * 37 * 41 * 43 * 47 = (23 * 29) * (37 * 41 * 43 * 47) := by ring
        _ ≤ (23 ^ e5 * 29 ^ e6) * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) :=
            Nat.mul_le_mul (Nat.mul_le_mul h23_ge h29_ge) htail
    have h2 : d6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 =
        d4 * (23 ^ e5 * 29 ^ e6 * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10)) := by
      dsimp [d6, d5]; ring
    exact lt_of_le_of_lt (by rw [h2]; exact Nat.mul_le_mul_left d4 h1) hlt
  have hlt5 : d5 * (29 * 37 * 41 * 43 * 47) < LIM := by
    have h1 : 29 * 37 * 41 * 43 * 47 ≤ 29 ^ e6 * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by
      calc 29 * 37 * 41 * 43 * 47 = 29 * (37 * 41 * 43 * 47) := by ring
        _ ≤ 29 ^ e6 * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := Nat.mul_le_mul h29_ge htail
    have h2 : d6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 =
        d5 * (29 ^ e6 * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10)) := by
      dsimp [d6]; ring
    exact lt_of_le_of_lt (by rw [h2]; exact Nat.mul_le_mul_left d5 h1) hlt
  have hlt6 : d6 * (37 * 41 * 43 * 47) < LIM := by
    have h2 : d6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 =
        d6 * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by ring
    exact lt_of_le_of_lt (by rw [h2]; exact Nat.mul_le_mul_left d6 htail) hlt
  have hbad2 : spBad (powSum 7 e2) = false :=
    hbad_of _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _)
  have hbad3 : spBad (powSum 13 e3) = false :=
    hbad_of _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _)
  have hbad4 : spBad (powSum 17 e4) = false :=
    hbad_of _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
  have hbad5 : spBad (powSum 23 e5) = false :=
    hbad_of _ (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have hbad6 : spBad (powSum 29 e6) = false :=
    hbad_of _ (dvd_mul_left _ _)
  have h2 := checkPowFixed_sound (by decide : 0 < 7) hlt2 hbad2 12 1 he2 (by simpa [checkAllE6, powSum] using checkAllE6_ok)
  have h3 := checkPowFixed_sound (by decide : 0 < 13) hlt3 hbad3 10 1 (by omega) (by simpa [powSum] using h2)
  have h4 := checkPowFixed_sound (by decide : 0 < 17) hlt4 hbad4 8 1 he4 (by simpa [powSum] using h3)
  have h5 := checkPowFixed_sound (by decide : 0 < 23) hlt5 hbad5 8 1 he5 (by simpa [powSum] using h4)
  have h6 := checkPowFixed_sound (by decide : 0 < 29) hlt6 hbad6 8 1 he6 (by simpa [powSum] using h5)
  have hs6_gt6 : 6 < s6 := by
    have h7 : 8 ≤ powSum 7 e2 := powSum_ge_one_add 7 e2 he2
    have h13 : 1 ≤ powSum 13 e3 := powSum_pos 13 e3
    have h17 : 1 ≤ powSum 17 e4 := powSum_pos 17 e4
    have h23 : 1 ≤ powSum 23 e5 := powSum_pos 23 e5
    have h29 : 1 ≤ powSum 29 e6 := powSum_pos 29 e6
    have : 4 * 8 * 1 * 1 * 1 * 1 ≤ s6 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 h7) h13) h17) h23) h29
    omega
  exact checkP7_sound hp7 h37_7 he7 hp8 h41_8 h78 he8 hp9 h43_9 h89 he9 hp10 h47_10 h910 he10
    hs6_gt6 hD6 hdef6 hdef7 hdef8 hdef9 hlt heq h6

/- ### Part 5: Main assembly -/

private lemma covers_n_ge20 {e2 e3 e4 e5 e6 p7 e7 p8 e8 p9 e9 p10 e10 : ℕ}
    (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hp7 : p7.Prime) (h37_7 : 37 ≤ p7) (he7 : 1 ≤ e7)
    (hp8 : p8.Prime) (h41_8 : 41 ≤ p8) (h78 : p7 + 2 ≤ p8) (he8 : 1 ≤ e8)
    (hp9 : p9.Prime) (h43_9 : 43 ≤ p9) (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hp10 : p10.Prime) (h47_10 : 47 ≤ p10) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hlt : 3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIM) :
    ∃ SA, 3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 ≤ 2 * SA ∧
      Covers (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) 20 SA := by
  set d5 := 3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5
  set d6 := d5 * 29 ^ e6
  set d7 := d6 * p7 ^ e7
  set d8 := d7 * p8 ^ e8
  set d9 := d8 * p9 ^ e9
  set n := d9 * p10 ^ e10
  have hd6_pos : 0 < d6 := by dsimp [d6, d5]; positivity
  have hd7_pos : 0 < d7 := Nat.mul_pos hd6_pos (pow_pos hp7.pos e7)
  have hd8_pos : 0 < d8 := Nat.mul_pos hd7_pos (pow_pos hp8.pos e8)
  have hd9_pos : 0 < d9 := Nat.mul_pos hd8_pos (pow_pos hp9.pos e9)
  have cop_p : ∀ q r : ℕ, q.Prime → r.Prime → q ≠ r → q.Coprime r :=
    fun q r hq hr hne => hq.coprime_iff_not_dvd.mpr fun hd => hne ((Nat.prime_dvd_prime_iff_eq hq hr).mp hd)
  have hcop_base : ∀ p : ℕ, p.Prime → 30 < p → d6.Coprime p := by
    intro p hp h30
    dsimp [d6, d5]
    exact (((((cop_p 3 p (by decide) hp (by omega)).mul_left
      ((cop_p 7 p (by decide) hp (by omega)).pow_left e2)).mul_left
      ((cop_p 13 p (by decide) hp (by omega)).pow_left e3)).mul_left
      ((cop_p 17 p (by decide) hp (by omega)).pow_left e4)).mul_left
      ((cop_p 23 p (by decide) hp (by omega)).pow_left e5)).mul_left
      ((cop_p 29 p (by decide) hp (by omega)).pow_left e6)
  have hpow_split : ∀ p e : ℕ, 1 ≤ e → p ^ e = p * p ^ (e - 1) := by
    intro p e he
    calc p ^ e = p ^ (1 + (e - 1)) := by congr 1; omega
      _ = p * p ^ (e - 1) := by ring
  have hcov7 : Covers (3 * 13 * 17 * 23 * 7 ^ e2) 20 (7 ^ (e2 - 1) * 86773) := by
    have hbase : Covers (3 * 13 * 17 * 23 * 7 ^ 1) 20 86773 := by
      have : 3 * 13 * 17 * 23 * 7 ^ 1 = M5 := by decide
      rw [this]; exact base_covers_M5
    have h := mul_lift_iter (by decide : 3 * 13 * 17 * 23 ≠ 0) (by decide : Nat.Prime 7)
      (by decide) rc_7 (by decide) hbase (e2 - 1)
    have h1e : 1 + (e2 - 1) = e2 := by omega
    rwa [h1e] at h
  set U7 := 7 ^ (e2 - 1) * 86773
  have hU7_ge : 86773 ≤ U7 := Nat.le_mul_of_pos_left 86773 (pow_pos (by decide) _)
  have hne13 : 3 * 7 ^ e2 * 17 * 23 ≠ 0 := by positivity
  have hdvd13 : 3 * 7 * 17 * 23 ∣ 3 * 7 ^ e2 * 17 * 23 :=
    ⟨7 ^ (e2 - 1), by rw [hpow_split 7 e2 he2]; ring⟩
  have hcop13 : (3 * 7 ^ e2 * 17 * 23).Coprime 13 :=
    (((by decide : Nat.Coprime 3 13).mul_left ((by decide : Nat.Coprime 7 13).pow_left e2)).mul_left
      (by decide)).mul_left (by decide)
  have hcov13 : Covers (3 * 7 ^ e2 * 17 * 23 * 13 ^ e3) 20 (13 ^ (e3 - 1) * U7) := by
    have hbase : Covers (3 * 7 ^ e2 * 17 * 23 * 13 ^ 1) 20 U7 := by
      have : 3 * 7 ^ e2 * 17 * 23 * 13 ^ 1 = 3 * 13 * 17 * 23 * 7 ^ e2 := by ring
      rw [this]; exact hcov7
    have h := mul_lift_iter hne13 (by decide : Nat.Prime 13) hcop13
      (resCovers_mono_dvd hne13 hdvd13 rc_13) (by omega) hbase (e3 - 1)
    have h1e : 1 + (e3 - 1) = e3 := by omega
    rwa [h1e] at h
  set U13 := 13 ^ (e3 - 1) * U7
  have hU13_ge : 86773 ≤ U13 := le_trans hU7_ge (Nat.le_mul_of_pos_left U7 (pow_pos (by decide) _))
  have hne17 : 3 * 7 ^ e2 * 13 ^ e3 * 23 ≠ 0 := by positivity
  have hdvd17 : 3 * 7 * 13 * 23 ∣ 3 * 7 ^ e2 * 13 ^ e3 * 23 :=
    ⟨7 ^ (e2 - 1) * 13 ^ (e3 - 1), by rw [hpow_split 7 e2 he2, hpow_split 13 e3 he3]; ring⟩
  have hcop17 : (3 * 7 ^ e2 * 13 ^ e3 * 23).Coprime 17 :=
    (((by decide : Nat.Coprime 3 17).mul_left ((by decide : Nat.Coprime 7 17).pow_left e2)).mul_left
      ((by decide : Nat.Coprime 13 17).pow_left e3)).mul_left (by decide)
  have hcov17 : Covers (3 * 7 ^ e2 * 13 ^ e3 * 23 * 17 ^ e4) 20 (17 ^ (e4 - 1) * U13) := by
    have hbase : Covers (3 * 7 ^ e2 * 13 ^ e3 * 23 * 17 ^ 1) 20 U13 := by
      have : 3 * 7 ^ e2 * 13 ^ e3 * 23 * 17 ^ 1 = 3 * 7 ^ e2 * 17 * 23 * 13 ^ e3 := by ring
      rw [this]; exact hcov13
    have h := mul_lift_iter hne17 (by decide : Nat.Prime 17) hcop17
      (resCovers_mono_dvd hne17 hdvd17 rc_17) (by omega) hbase (e4 - 1)
    have h1e : 1 + (e4 - 1) = e4 := by omega
    rwa [h1e] at h
  set U17 := 17 ^ (e4 - 1) * U13
  have hU17_ge : 86773 ≤ U17 := le_trans hU13_ge (Nat.le_mul_of_pos_left U13 (pow_pos (by decide) _))
  have hne23 : 3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 ≠ 0 := by positivity
  have hdvd23 : 3 * 7 * 13 * 17 ∣ 3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 :=
    ⟨7 ^ (e2 - 1) * 13 ^ (e3 - 1) * 17 ^ (e4 - 1),
      by rw [hpow_split 7 e2 he2, hpow_split 13 e3 he3, hpow_split 17 e4 he4]; ring⟩
  have hcop23 : (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4).Coprime 23 :=
    (((by decide : Nat.Coprime 3 23).mul_left ((by decide : Nat.Coprime 7 23).pow_left e2)).mul_left
      ((by decide : Nat.Coprime 13 23).pow_left e3)).mul_left ((by decide : Nat.Coprime 17 23).pow_left e4)
  have hcov_d5 : Covers d5 20 (23 ^ (e5 - 1) * U17) := by
    have hbase : Covers (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ 1) 20 U17 := by
      have : 3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ 1 = 3 * 7 ^ e2 * 13 ^ e3 * 23 * 17 ^ e4 := by ring
      rw [this]; exact hcov17
    have h := mul_lift_iter hne23 (by decide : Nat.Prime 23) hcop23
      (resCovers_mono_dvd hne23 hdvd23 rc_23) (by omega) hbase (e5 - 1)
    have h1e : 1 + (e5 - 1) = e5 := by omega
    rwa [h1e] at h
  set SA5 := 23 ^ (e5 - 1) * U17
  have hSA5_ge : 86773 ≤ SA5 := le_trans hU17_ge (Nat.le_mul_of_pos_left U17 (pow_pos (by decide) _))
  have hd5_ne : d5 ≠ 0 := by dsimp [d5]; positivity
  have hcop29 : d5.Coprime 29 :=
    ((((by decide : Nat.Coprime 3 29).mul_left ((by decide : Nat.Coprime 7 29).pow_left e2)).mul_left
      ((by decide : Nat.Coprime 13 29).pow_left e3)).mul_left
      ((by decide : Nat.Coprime 17 29).pow_left e4)).mul_left ((by decide : Nat.Coprime 23 29).pow_left e5)
  have hcov6 := lift_prime_pow hd5_ne (by decide : Nat.Prime 29) hcop29 (by decide) (by omega) (by omega) hcov_d5 e6
  set SA6 := SA5 * powSum 29 e6
  have hSA6_ge : 2603190 ≤ SA6 := by
    calc 2603190 = 86773 * 30 := by decide
      _ ≤ SA5 * powSum 29 e6 := Nat.mul_le_mul hSA5_ge (powSum_ge_one_add 29 e6 he6)
  have hd6_ge : 3095547 ≤ d6 := by
    have h1 : 7 * 13 * 17 * 23 * 29 ≤ 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.le_self_pow (by omega) 7) (Nat.le_self_pow (by omega) 13))
        (Nat.le_self_pow (by omega) 17)) (Nat.le_self_pow (by omega) 23))
        (Nat.le_self_pow (by omega) 29)
    have h2 : 3095547 = 3 * (7 * 13 * 17 * 23 * 29) := by decide
    have h3 : d6 = 3 * (7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6) := by dsimp [d6, d5]; ring
    rw [h2, h3]; exact Nat.mul_le_mul_left 3 h1
  have hn_split : n = d6 * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by dsimp [n, d9, d8, d7]; ring
  have hp7_ub : p7 ≤ 4239 := by
    by_contra hgt; push Not at hgt
    have h1 : p7 * p7 * p7 * p7 ≤ p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_self_pow (by omega) p7)
        (le_trans (by omega) (Nat.le_self_pow (by omega) p8)))
        (le_trans (by omega) (Nat.le_self_pow (by omega) p9)))
        (le_trans (by omega) (Nat.le_self_pow (by omega) p10))
    have h2 : 3095547 * (4240 * 4240 * 4240 * 4240) ≤ d6 * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) :=
      Nat.mul_le_mul hd6_ge (le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)) (by omega)) h1)
    have h4 : LIM < 3095547 * (4240 * 4240 * 4240 * 4240) := by decide
    omega
  have hcov7' := lift_prime_pow (Nat.ne_of_gt hd6_pos) hp7 (hcop_base p7 hp7 (by omega))
    (by decide) (by omega) (by omega) hcov6 e7
  set SA7 := SA6 * powSum p7 e7
  have hSA7_ge : 98921220 ≤ SA7 := by
    calc 98921220 = 2603190 * 38 := by decide
      _ ≤ SA6 * powSum p7 e7 := Nat.mul_le_mul hSA6_ge (le_trans (by omega) (powSum_ge_one_add p7 e7 he7))
  have hp8_ub : p8 ≤ 20591 := by
    by_contra hgt; push Not at hgt
    have h1 : 37 * p8 * p8 * p8 ≤ p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_trans h37_7 (Nat.le_self_pow (by omega) p7))
        (Nat.le_self_pow (by omega) p8))
        (le_trans (by omega) (Nat.le_self_pow (by omega) p9)))
        (le_trans (by omega) (Nat.le_self_pow (by omega) p10))
    have h2 : 3095547 * (37 * 20592 * 20592 * 20592) ≤ d6 * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) :=
      Nat.mul_le_mul hd6_ge (le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 37 (by omega)) (by omega)) (by omega)) h1)
    have h4 : LIM < 3095547 * (37 * 20592 * 20592 * 20592) := by decide
    omega
  have hcop8_1 : d7.Coprime p8 :=
    (hcop_base p8 hp8 (by omega)).mul_left ((cop_p p7 p8 hp7 hp8 (by omega)).pow_left e7)
  have hcov8 := lift_prime_pow (Nat.ne_of_gt hd7_pos) hp8 hcop8_1
    (by decide) (by omega) (by omega) hcov7' e8
  set SA8 := SA7 * powSum p8 e8
  have hSA8_ge : 4154691240 ≤ SA8 := by
    calc 4154691240 = 98921220 * 42 := by decide
      _ ≤ SA7 * powSum p8 e8 := Nat.mul_le_mul hSA7_ge (le_trans (by omega) (powSum_ge_one_add p8 e8 he8))
  have hp9_ub : p9 ≤ 461464 := by
    by_contra hgt; push Not at hgt
    have h1 : 37 * 41 * p9 * p9 ≤ p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (le_trans h37_7 (Nat.le_self_pow (by omega) p7))
        (le_trans h41_8 (Nat.le_self_pow (by omega) p8)))
        (Nat.le_self_pow (by omega) p9))
        (le_trans (by omega) (Nat.le_self_pow (by omega) p10))
    have h2 : 3095547 * (37 * 41 * 461465 * 461465) ≤ d6 * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) :=
      Nat.mul_le_mul hd6_ge (le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left (37 * 41) (by omega)) (by omega)) h1)
    have h4 : LIM < 3095547 * (37 * 41 * 461465 * 461465) := by decide
    omega
  have hcop9_1 : d8.Coprime p9 :=
    ((hcop_base p9 hp9 (by omega)).mul_left ((cop_p p7 p9 hp7 hp9 (by omega)).pow_left e7)).mul_left
      ((cop_p p8 p9 hp8 hp9 (by omega)).pow_left e8)
  have hcov9 := lift_prime_pow (Nat.ne_of_gt hd8_pos) hp9 hcop9_1
    (by decide) (by omega) (by omega) hcov8 e9
  set SA9 := SA8 * powSum p9 e9
  have hSA9_ge : 182806414560 ≤ SA9 := by
    calc 182806414560 = 4154691240 * 44 := by decide
      _ ≤ SA8 * powSum p9 e9 := Nat.mul_le_mul hSA8_ge (le_trans (by omega) (powSum_ge_one_add p9 e9 he9))
  have hp10_ub : p10 ≤ 4952318425 := by
    by_contra hgt; push Not at hgt
    have h1 : 37 * 41 * 43 * p10 ≤ p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (le_trans h37_7 (Nat.le_self_pow (by omega) p7))
        (le_trans h41_8 (Nat.le_self_pow (by omega) p8)))
        (le_trans h43_9 (Nat.le_self_pow (by omega) p9)))
        (Nat.le_self_pow (by omega) p10)
    have h2 : 3095547 * (37 * 41 * 43 * 4952318426) ≤ d6 * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) :=
      Nat.mul_le_mul hd6_ge (le_trans (Nat.mul_le_mul_left (37 * 41 * 43) (by omega)) h1)
    have h4 : LIM < 3095547 * (37 * 41 * 43 * 4952318426) := by decide
    omega
  have hcop10_1 : d9.Coprime p10 :=
    (((hcop_base p10 hp10 (by omega)).mul_left ((cop_p p7 p10 hp7 hp10 (by omega)).pow_left e7)).mul_left
      ((cop_p p8 p10 hp8 hp10 (by omega)).pow_left e8)).mul_left
      ((cop_p p9 p10 hp9 hp10 (by omega)).pow_left e9)
  have hcov10 := lift_prime_pow (Nat.ne_of_gt hd9_pos) hp10 hcop10_1
    (by decide) (by omega) (by omega) hcov9 e10
  have hn_le : n ≤ 2 * (SA9 * powSum p10 e10) := by
    have hcoeff : 3 * 7 * 13 * 17 * 23 ≤ 2 * 86773 := by decide
    have hprod_le : 29 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 ≤
        powSum 29 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (pow_le_powSum 29 e6) (pow_le_powSum p7 e7)) (pow_le_powSum p8 e8))
        (pow_le_powSum p9 e9)) (pow_le_powSum p10 e10)
    calc n = (3 * 7 * 13 * 17 * 23) * (7 ^ (e2 - 1) * 13 ^ (e3 - 1) * 17 ^ (e4 - 1) * 23 ^ (e5 - 1)) *
          (29 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by
          dsimp [n, d9, d8, d7, d6, d5]
          rw [hpow_split 7 e2 he2, hpow_split 13 e3 he3, hpow_split 17 e4 he4, hpow_split 23 e5 he5]
          ring
      _ ≤ (2 * 86773) * (7 ^ (e2 - 1) * 13 ^ (e3 - 1) * 17 ^ (e4 - 1) * 23 ^ (e5 - 1)) *
          (powSum 29 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ hcoeff) hprod_le
      _ = 2 * (SA9 * powSum p10 e10) := by dsimp [SA9, SA8, SA7, SA6, SA5, U17, U13, U7]; ring
  exact ⟨SA9 * powSum p10 e10, hn_le, hcov10⟩

private lemma sigma_decomp {e2 e3 e4 e5 e6 p7 e7 p8 e8 p9 e9 p10 e10 : ℕ}
    (hp7 : p7.Prime) (h37_7 : 37 ≤ p7)
    (hp8 : p8.Prime) (h78 : p7 + 2 ≤ p8)
    (hp9 : p9.Prime) (h89 : p8 + 2 ≤ p9)
    (hp10 : p10.Prime) (h910 : p9 + 2 ≤ p10) :
    let d6 := 3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6
    let d7 := d6 * p7 ^ e7
    let d8 := d7 * p8 ^ e8
    let d9 := d8 * p9 ^ e9
    let n := d9 * p10 ^ e10
    sigma 1 d6 = 4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum 23 e5 * powSum 29 e6 ∧
    sigma 1 d7 = sigma 1 d6 * powSum p7 e7 ∧
    sigma 1 d8 = sigma 1 d7 * powSum p8 e8 ∧
    sigma 1 d9 = sigma 1 d8 * powSum p9 e9 ∧
    sigma 1 n = sigma 1 d9 * powSum p10 e10 := by
  intro d6 d7 d8 d9 n
  have cop_p : ∀ q r : ℕ, q.Prime → r.Prime → q ≠ r → q.Coprime r :=
    fun q r hq hr hne => hq.coprime_iff_not_dvd.mpr fun hd => hne ((Nat.prime_dvd_prime_iff_eq hq hr).mp hd)
  have hcop_base : ∀ p : ℕ, p.Prime → 30 < p → d6.Coprime p := by
    intro p hp h30
    dsimp [d6]
    exact (((((cop_p 3 p (by decide) hp (by omega)).mul_left
      ((cop_p 7 p (by decide) hp (by omega)).pow_left e2)).mul_left
      ((cop_p 13 p (by decide) hp (by omega)).pow_left e3)).mul_left
      ((cop_p 17 p (by decide) hp (by omega)).pow_left e4)).mul_left
      ((cop_p 23 p (by decide) hp (by omega)).pow_left e5)).mul_left
      ((cop_p 29 p (by decide) hp (by omega)).pow_left e6)
  have hsig_d6 : sigma 1 d6 = 4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum 23 e5 * powSum 29 e6 := by
    dsimp [d6]
    have c1 : (3 : ℕ).Coprime (7 ^ e2) := (by decide : Nat.Coprime 3 7).pow_right e2
    have c2 : (3 * 7 ^ e2).Coprime (13 ^ e3) :=
      ((by decide : Nat.Coprime 3 13).mul_left ((by decide : Nat.Coprime 7 13).pow_left e2)).pow_right e3
    have c3 : (3 * 7 ^ e2 * 13 ^ e3).Coprime (17 ^ e4) :=
      (((by decide : Nat.Coprime 3 17).mul_left ((by decide : Nat.Coprime 7 17).pow_left e2)).mul_left
        ((by decide : Nat.Coprime 13 17).pow_left e3)).pow_right e4
    have c4 : (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4).Coprime (23 ^ e5) :=
      ((((by decide : Nat.Coprime 3 23).mul_left ((by decide : Nat.Coprime 7 23).pow_left e2)).mul_left
        ((by decide : Nat.Coprime 13 23).pow_left e3)).mul_left
        ((by decide : Nat.Coprime 17 23).pow_left e4)).pow_right e5
    have c5 : (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5).Coprime (29 ^ e6) :=
      (((((by decide : Nat.Coprime 3 29).mul_left ((by decide : Nat.Coprime 7 29).pow_left e2)).mul_left
        ((by decide : Nat.Coprime 13 29).pow_left e3)).mul_left
        ((by decide : Nat.Coprime 17 29).pow_left e4)).mul_left
        ((by decide : Nat.Coprime 23 29).pow_left e5)).pow_right e6
    rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime c5,
      (isMultiplicative_sigma (k := 1)).map_mul_of_coprime c4,
      (isMultiplicative_sigma (k := 1)).map_mul_of_coprime c3,
      (isMultiplicative_sigma (k := 1)).map_mul_of_coprime c2,
      (isMultiplicative_sigma (k := 1)).map_mul_of_coprime c1,
      (by decide : sigma 1 3 = 4),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 7),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 13),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 17),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 23),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 29)]
  have hcop7 : d6.Coprime (p7 ^ e7) := (hcop_base p7 hp7 (by omega)).pow_right e7
  have hcop8 : d7.Coprime (p8 ^ e8) :=
    ((hcop_base p8 hp8 (by omega)).mul_left ((cop_p p7 p8 hp7 hp8 (by omega)).pow_left e7)).pow_right e8
  have hcop9 : d8.Coprime (p9 ^ e9) :=
    (((hcop_base p9 hp9 (by omega)).mul_left ((cop_p p7 p9 hp7 hp9 (by omega)).pow_left e7)).mul_left
      ((cop_p p8 p9 hp8 hp9 (by omega)).pow_left e8)).pow_right e9
  have hcop10 : d9.Coprime (p10 ^ e10) :=
    ((((hcop_base p10 hp10 (by omega)).mul_left ((cop_p p7 p10 hp7 hp10 (by omega)).pow_left e7)).mul_left
      ((cop_p p8 p10 hp8 hp10 (by omega)).pow_left e8)).mul_left
      ((cop_p p9 p10 hp9 hp10 (by omega)).pow_left e9)).pow_right e10
  refine ⟨hsig_d6, ?_, ?_, ?_, ?_⟩
  · dsimp [d7]; rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop7, sigma_one_apply_prime_pow hp7]
  · dsimp [d8]; rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop8, sigma_one_apply_prime_pow hp8]
  · dsimp [d9]; rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop9, sigma_one_apply_prime_pow hp9]
  · dsimp [n]; rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop10, sigma_one_apply_prime_pow hp10]

private lemma no_E2_case {e2 e3 e4 e5 e6 p7 e7 p8 e8 p9 e9 p10 e10 : ℕ}
    (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (h37_7 : 37 ≤ p7) (he7 : 1 ≤ e7) (h41_8 : 41 ≤ p8) (he8 : 1 ≤ e8)
    (h43_9 : 43 ≤ p9) (he9 : 1 ≤ e9) (h47_10 : 47 ≤ p10) (he10 : 1 ≤ e10)
    (hlt : 3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIM)
    (heq : 4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum 23 e5 * powSum 29 e6 *
      powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 =
      2 * (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) + 2) : False := by
  set n := 3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10
  set S := 4 * powSum 7 e2 * powSum 13 e3 * powSum 17 e4 * powSum 23 e5 * powSum 29 e6 *
    powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10
  have h3n : 3 ∣ n :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_right 3 _) _) _) _) _) _) _) _) _
  have h7n : 7 ∣ n :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (dvd_pow_self 7 (by omega)) 3) _) _) _) _) _) _) _) _
  have hnot3 : ¬ 3 ∣ S := by
    intro h3s
    have h32 : 3 ∣ 2 := by
      have := Nat.dvd_sub h3s (dvd_mul_of_dvd_right h3n 2)
      have heq2 : S - 2 * n = 2 := by rw [heq]; exact Nat.add_sub_cancel_left _ 2
      rwa [heq2] at this
    have := Nat.le_of_dvd (by decide) h32; omega
  have hnot7 : ¬ 7 ∣ S := by
    intro h7s
    have h72 : 7 ∣ 2 := by
      have := Nat.dvd_sub h7s (dvd_mul_of_dvd_right h7n 2)
      have heq2 : S - 2 * n = 2 := by rw [heq]; exact Nat.add_sub_cancel_left _ 2
      rwa [heq2] at this
    have := Nat.le_of_dvd (by decide) h72; omega
  have hps13_dvd : powSum 13 e3 ∣ S :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _) _) _) _
  have hps17_dvd : powSum 17 e4 ∣ S :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _) _) _
  have hps23_dvd : powSum 23 e5 ∣ S :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _) _
  have hps29_dvd : powSum 29 e6 ∣ S :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_left _ _) _) _) _) _
  have he3_4 : 4 ≤ e3 := by
    by_contra hlt4
    have hc : e3 = 1 ∨ e3 = 2 ∨ e3 = 3 := by omega
    rcases hc with rfl | rfl | rfl
    · exact hnot7 (dvd_trans ⟨2, by decide⟩ hps13_dvd)
    · exact hnot3 (dvd_trans ⟨61, by decide⟩ hps13_dvd)
    · exact hnot7 (dvd_trans ⟨340, by decide⟩ hps13_dvd)
  have he4_2 : 2 ≤ e4 := by
    by_contra hlt2; have : e4 = 1 := by omega
    subst this; exact hnot3 (dvd_trans ⟨6, by decide⟩ hps17_dvd)
  have he5_4 : 4 ≤ e5 := by
    by_contra hlt4
    have hc : e5 = 1 ∨ e5 = 2 ∨ e5 = 3 := by omega
    rcases hc with rfl | rfl | rfl
    · exact hnot3 (dvd_trans ⟨8, by decide⟩ hps23_dvd)
    · exact hnot7 (dvd_trans ⟨79, by decide⟩ hps23_dvd)
    · exact hnot3 (dvd_trans ⟨4240, by decide⟩ hps23_dvd)
  have he6_2 : 2 ≤ e6 := by
    by_contra hlt2; have : e6 = 1 := by omega
    subst this; exact hnot3 (dvd_trans ⟨10, by decide⟩ hps29_dvd)
  have hmin : 3 * 7 * 13 ^ 4 * 17 ^ 2 * 23 ^ 4 * 29 ^ 2 * 37 * 41 * 43 * 47 ≤ n := by
    dsimp [n]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 3 (Nat.le_self_pow (Nat.ne_of_gt he2) 7))
        (Nat.pow_le_pow_right (by decide : 0 < 13) he3_4))
        (Nat.pow_le_pow_right (by decide : 0 < 17) he4_2))
        (Nat.pow_le_pow_right (by decide : 0 < 23) he5_4))
        (Nat.pow_le_pow_right (by decide : 0 < 29) he6_2))
        (le_trans h37_7 (Nat.le_self_pow (Nat.ne_of_gt he7) p7)))
        (le_trans h41_8 (Nat.le_self_pow (Nat.ne_of_gt he8) p8)))
        (le_trans h43_9 (Nat.le_self_pow (Nat.ne_of_gt he9) p9)))
        (le_trans h47_10 (Nat.le_self_pow (Nat.ne_of_gt he10) p10))
  have hbig : LIM < 3 * 7 * 13 ^ 4 * 17 ^ 2 * 23 ^ 4 * 29 ^ 2 * 37 * 41 * 43 * 47 := by norm_num
  omega

private theorem solve_case {e2 e3 e4 e5 e6 p7 e7 p8 e8 p9 e9 p10 e10 : ℕ}
    (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hp7 : p7.Prime) (hp7_odd : Odd p7) (h33_7 : 33 ≤ p7) (he7 : 1 ≤ e7)
    (hp8 : p8.Prime) (hp8_odd : Odd p8) (h78 : p7 + 2 ≤ p8) (he8 : 1 ≤ e8)
    (hp9 : p9.Prime) (hp9_odd : Odd p9) (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hp10 : p10.Prime) (hp10_odd : Odd p10) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hlt : 3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIM)
    (hweird : (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10).Weird)
    (hdef_all : ∀ d ∈ (3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5 * 29 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10).properDivisors, d.Deficient) : False := by
  have h37_7 : 37 ≤ p7 := by
    rcases hp7_odd with ⟨k, hk⟩
    by_contra hlt'
    have hc : p7 = 33 ∨ p7 = 35 := by omega
    rcases hc with h | h
    · rw [h] at hp7; rcases hp7.eq_one_or_self_of_dvd 3 ⟨11, rfl⟩ with h1 | h1 <;> omega
    · rw [h] at hp7; rcases hp7.eq_one_or_self_of_dvd 5 ⟨7, rfl⟩ with h1 | h1 <;> omega
  have h41_8 : 41 ≤ p8 := by
    rcases hp8_odd with ⟨k, hk⟩
    by_contra hlt'
    have h39 : p8 = 39 := by omega
    rw [h39] at hp8; rcases hp8.eq_one_or_self_of_dvd 3 ⟨13, rfl⟩ with h1 | h1 <;> omega
  have h43_9 : 43 ≤ p9 := by omega
  have h47_10 : 47 ≤ p10 := by
    rcases hp10_odd with ⟨k, hk⟩
    by_contra hlt'
    have h45 : p10 = 45 := by omega
    rw [h45] at hp10; rcases hp10.eq_one_or_self_of_dvd 3 ⟨15, rfl⟩ with h1 | h1 <;> omega
  set d5 := 3 * 7 ^ e2 * 13 ^ e3 * 17 ^ e4 * 23 ^ e5
  set d6 := d5 * 29 ^ e6
  set d7 := d6 * p7 ^ e7
  set d8 := d7 * p8 ^ e8
  set d9 := d8 * p9 ^ e9
  set n := d9 * p10 ^ e10
  obtain ⟨hsig_d6, hsig_d7, hsig_d8, hsig_d9, hsig_n⟩ :=
    sigma_decomp (e2 := e2) (e3 := e3) (e4 := e4) (e5 := e5) (e6 := e6)
      (e7 := e7) (e8 := e8) (e9 := e9) (e10 := e10) hp7 h37_7 hp8 h78 hp9 h89 hp10 h910
  have hd6_pos : 0 < d6 := by dsimp [d6, d5]; positivity
  have hd7_pos : 0 < d7 := Nat.mul_pos hd6_pos (pow_pos hp7.pos e7)
  have hd8_pos : 0 < d8 := Nat.mul_pos hd7_pos (pow_pos hp8.pos e8)
  have hd9_pos : 0 < d9 := Nat.mul_pos hd8_pos (pow_pos hp9.pos e9)
  have hn_pos : 0 < n := Nat.mul_pos hd9_pos (pow_pos hp10.pos e10)
  have hdef_sub : ∀ {a b : ℕ}, 0 < a → 1 < b → n = a * b → sigma 1 a < 2 * a := by
    intro a b ha hb hnab
    apply deficient_sigma (Nat.ne_of_gt ha)
    apply hdef_all a
    rw [Nat.mem_properDivisors]
    refine ⟨⟨b, hnab⟩, ?_⟩
    have : a * 1 < a * b := Nat.mul_lt_mul_of_pos_left hb ha
    omega
  have hp7_gt1 : 1 < p7 ^ e7 := lt_of_lt_of_le (by decide : 1 < 37) (le_trans h37_7 (Nat.le_self_pow (by omega) p7))
  have hp8_gt1 : 1 < p8 ^ e8 := lt_of_lt_of_le (by decide : 1 < 41) (le_trans h41_8 (Nat.le_self_pow (by omega) p8))
  have hp9_gt1 : 1 < p9 ^ e9 := lt_of_lt_of_le (by decide : 1 < 43) (le_trans h43_9 (Nat.le_self_pow (by omega) p9))
  have hp10_gt1 : 1 < p10 ^ e10 := lt_of_lt_of_le (by decide : 1 < 47) (le_trans h47_10 (Nat.le_self_pow (by omega) p10))
  have hp910_gt1 : 1 < p9 ^ e9 * p10 ^ e10 :=
    one_lt_mul_of_lt_of_le hp9_gt1 (le_of_lt hp10_gt1)
  have hp8910_gt1 : 1 < p8 ^ e8 * p9 ^ e9 * p10 ^ e10 :=
    one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le hp8_gt1 (le_of_lt hp9_gt1)) (le_of_lt hp10_gt1)
  have hp78910_gt1 : 1 < p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 :=
    one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le hp7_gt1 (le_of_lt hp8_gt1)) (le_of_lt hp9_gt1)) (le_of_lt hp10_gt1)
  have hdef_d6 : sigma 1 d6 < 2 * d6 :=
    hdef_sub hd6_pos hp78910_gt1 (by dsimp [n, d9, d8, d7]; ring)
  have hdef_d7 : sigma 1 d7 < 2 * d7 :=
    hdef_sub hd7_pos hp8910_gt1 (by dsimp [n, d9, d8]; ring)
  have hdef_d8 : sigma 1 d8 < 2 * d8 :=
    hdef_sub hd8_pos hp910_gt1 (by dsimp [n, d9]; ring)
  have hdef_d9 : sigma 1 d9 < 2 * d9 :=
    hdef_sub hd9_pos hp10_gt1 rfl
  rcases hweird with ⟨hab_n, hnot_pp⟩
  have hab_s : 2 * n < sigma 1 n := abundant_sigma hab_n
  set E := sigma 1 n - 2 * n
  have hE_lt_n : 23 * E < n := by
    have hr10 := powSum_ratio_le (e := e10) hp10 (by decide : 2 ≤ 47) h47_10
    have h46 : sigma 1 n * 46 < 2 * n * 47 := by
      calc sigma 1 n * 46 = sigma 1 d9 * (powSum p10 e10 * (47 - 1)) := by rw [hsig_n]; ring
        _ ≤ sigma 1 d9 * (p10 ^ e10 * 47) := Nat.mul_le_mul_left _ hr10
        _ < (2 * d9) * (p10 ^ e10 * 47) := Nat.mul_lt_mul_of_pos_right hdef_d9 (Nat.mul_pos (pow_pos hp10.pos e10) (by decide))
        _ = 2 * n * 47 := by dsimp [n]; ring
    dsimp [E]; omega
  have hE_mod4 : E % 4 = 2 := by
    have hn_odd : Odd n := by
      have hd6_odd : Odd d6 := by
        dsimp [d6, d5]
        exact (((((by decide : Odd 3).mul ((by decide : Odd 7).pow)).mul
          ((by decide : Odd 13).pow)).mul ((by decide : Odd 17).pow)).mul
          ((by decide : Odd 23).pow)).mul ((by decide : Odd 29).pow)
      exact (((hd6_odd.mul hp7_odd.pow).mul hp8_odd.pow).mul hp9_odd.pow).mul hp10_odd.pow
    have h4_sig : 4 ∣ sigma 1 n := by
      rw [hsig_n, hsig_d9, hsig_d8, hsig_d7, hsig_d6]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_right 4 _) _) _) _) _) _) _) _) _
    rcases hn_odd with ⟨k, hk⟩
    rcases h4_sig with ⟨q, hq⟩
    dsimp [E]; omega
  by_cases hE_big : 20 ≤ E
  · apply hnot_pp
    rcases covers_n_ge20 he2 he3 he4 he5 he6 hp7 h37_7 he7 hp8 h41_8 h78 he8
      hp9 h43_9 h89 he9 hp10 h47_10 h910 he10 hlt with ⟨SA, hn_le, hcov_n⟩
    change n ≤ 2 * SA at hn_le
    change Covers n 20 SA at hcov_n
    have hE_le_SA : E ≤ SA := by omega
    rcases hcov_n E hE_big hE_le_SA with ⟨T, hTsub, hTsum⟩
    exact pseudoperfect_of_divisor_sum hab_n (by omega) T hTsub hTsum
  · have hE_cases : E = 2 ∨ E = 6 ∨ E = 10 ∨ E = 14 ∨ E = 18 := by omega
    have hElt_n : sigma 1 n - 2 * n < n := by dsimp [E] at hE_lt_n; omega
    have hsig_add : sigma 1 n = 2 * n + E := by dsimp [E]; omega
    have hd5_dvd_n : d5 ∣ n :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right d5 _) _) _) _) _
    have h3n : 3 ∣ n := dvd_trans
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 3 _) _) _) _) hd5_dvd_n
    have h7n : 7 ∣ n := dvd_trans
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 7 (Nat.ne_of_gt he2)) _) _) _) _) hd5_dvd_n
    have h13n : 13 ∣ n := dvd_trans
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 13 (Nat.ne_of_gt he3)) _) _) _) hd5_dvd_n
    have h17n : 17 ∣ n := dvd_trans
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 17 (Nat.ne_of_gt he4)) _) _) hd5_dvd_n
    rcases hE_cases with hE2 | hE6 | hE10 | hE14 | hE18
    · have hsig_eq : sigma 1 n = 2 * n + 2 := by rw [hsig_add, hE2]
      rw [hsig_n, hsig_d9, hsig_d8, hsig_d7, hsig_d6] at hsig_eq
      exact no_E2_case he2 he3 he4 he5 he6 h37_7 he7 h41_8 he8 h43_9 he9 h47_10 he10 hlt hsig_eq
    · have hsig_eq : sigma 1 n = 2 * n + 6 := by rw [hsig_add, hE6]
      have hsig_d6_dvd : sigma 1 d6 ∣ sigma 1 n := by
        rw [hsig_n, hsig_d9, hsig_d8, hsig_d7]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _
      have he3_2 : 2 ≤ e3 := by
        by_contra hlt2
        have he3_1 : e3 = 1 := le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt2)) he3
        have hps13_dvd : powSum 13 e3 ∣ sigma 1 n := dvd_trans
          (by rw [hsig_d6]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) hsig_d6_dvd
        have h7s : 7 ∣ sigma 1 n := dvd_trans (by rw [he3_1]; exact ⟨2, by decide⟩) hps13_dvd
        have h76 : 7 ∣ 6 := by
          have := Nat.dvd_sub h7s (dvd_mul_of_dvd_right h7n 2)
          have heq6 : sigma 1 n - 2 * n = 6 := by rw [hsig_eq]; exact Nat.add_sub_cancel_left _ 6
          rwa [heq6] at this
        exact absurd (Nat.le_of_dvd (by decide) h76) (by decide)
      rw [hsig_n, hsig_d9, hsig_d8, hsig_d7, hsig_d6] at hsig_eq
      rw [hsig_d6] at hdef_d6
      rw [hsig_d7, hsig_d6] at hdef_d7
      rw [hsig_d8, hsig_d7, hsig_d6] at hdef_d8
      rw [hsig_d9, hsig_d8, hsig_d7, hsig_d6] at hdef_d9
      exact no_E6_case he2 he3_2 he4 he5 he6 hp7 h37_7 he7 hp8 h41_8 h78 he8 hp9 h43_9 h89 he9 hp10 h47_10 h910 he10
        hdef_d6 hdef_d7 hdef_d8 hdef_d9 hlt hsig_eq
    · -- E = 10 = 3 + 7
      apply hnot_pp
      refine pseudoperfect_of_divisor_sum hab_n hElt_n ({3, 7} : Finset ℕ) ?_ ?_
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Nat.mem_divisors.mpr ⟨h3n, Nat.ne_of_gt hn_pos⟩
        · exact Nat.mem_divisors.mpr ⟨h7n, Nat.ne_of_gt hn_pos⟩
      · change ({3, 7} : Finset ℕ).sum id = E
        rw [hE10]; decide
    · -- E = 14 = 1 + 13
      apply hnot_pp
      refine pseudoperfect_of_divisor_sum hab_n hElt_n ({1, 13} : Finset ℕ) ?_ ?_
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Nat.mem_divisors.mpr ⟨one_dvd n, Nat.ne_of_gt hn_pos⟩
        · exact Nat.mem_divisors.mpr ⟨h13n, Nat.ne_of_gt hn_pos⟩
      · change ({1, 13} : Finset ℕ).sum id = E
        rw [hE14]; decide
    · -- E = 18 = 1 + 17
      apply hnot_pp
      refine pseudoperfect_of_divisor_sum hab_n hElt_n ({1, 17} : Finset ℕ) ?_ ?_
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Nat.mem_divisors.mpr ⟨one_dvd n, Nat.ne_of_gt hn_pos⟩
        · exact Nat.mem_divisors.mpr ⟨h17n, Nat.ne_of_gt hn_pos⟩
      · change ({1, 17} : Finset ℕ).sum id = E
        rw [hE18]; decide

private theorem main_solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro xs ys ⟨hxs, hys_fold, hys_len⟩ _ n0 hlt hweird hdef
  rcases ys with _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | ⟨y4, _ | _⟩⟩⟩⟩ <;> simp at hys_len
  simp only [List.foldr_cons, List.foldr_nil] at hys_fold
  rcases hys_fold with ⟨h33_7, _, hp7, hp7_odd, he7_pos, h78, _, hp8, hp8_odd, he8_pos,
    h89, _, hp9, hp9_odd, he9_pos, h910, _, hp10, hp10_odd, he10_pos, _⟩
  rcases xs with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at hxs
  rcases hxs with ⟨h1, h2, h3, h4, h5, h6⟩
  rcases h1 with ⟨_, hx1_p, _, he1⟩
  rcases h2 with ⟨_, hx2_p, he2⟩
  rcases h3 with ⟨_, hx3_p, he3⟩
  rcases h4 with ⟨_, hx4_p, he4⟩
  rcases h5 with ⟨_, hx5_p, he5⟩
  rcases h6 with ⟨_, hx6_p, he6⟩
  have hn_eq : n0 = 3 * 7 ^ x2.2 * 13 ^ x3.2 * 17 ^ x4.2 * 23 ^ x5.2 * 29 ^ x6.2 *
      y1.1 ^ y1.2 * y2.1 ^ y2.2 * y3.1 ^ y3.2 * y4.1 ^ y4.2 := by
    dsimp only [n0]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, ← hx1_p, ← hx2_p, ← hx3_p, ← hx4_p, ← hx5_p, ← hx6_p, ← he1]
    ring
  rw [hn_eq] at hlt hweird hdef
  exact solve_case he2 he3 he4 he5 he6 hp7 hp7_odd h33_7 he7_pos
    hp8 hp8_odd h78 he8_pos hp9 hp9_odd h89 he9_pos hp10 hp10_odd h910 he10_pos hlt hweird hdef

end Erdos470Case3_7To29_33

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 :=
  Erdos470Case3_7To29_33.main_solution
