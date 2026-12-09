import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-!
Proof of the three-part 10-prime conjunction:
- `closes [(3,2,true),(7,1,false),(11,1,false),(17,1,false),(31,1,false)] 33 5 (10^21)`
- `closes [(3,2,true),(7,1,false),(11,1,false),(17,1,false)] 39 6 (10^21)`
- `closes [(3,2,true),(7,1,true),(11,1,false),(17,2,true),(37,1,false)] 105 5 (10^21)`

1. For `M0 = 3^2 * 7 * 11 * 17 = 11781`, the first 5 divisors `[1, 3, 7, 9, 11]` cover `[7, 24]`,
   and greedy extension over the remaining 18 proper divisors yields `Covers M0 7 10676` (90.6%).
2. `mul_lift_iter` lifts `7^(e2-1), 11^(e3-1), 17^(e4-1)` using tiny residue-covering divisor sets
   (`R <= 23`). From `n < 10^21` alone, `p5 <= 667`, `p6 <= 1223`, `p7 <= 2933`, `p8 <= 12175`,
   `p9 <= 204959`, and `7 * (p10 + 1) <= SA9 + 1` (since `m9 >= 1.119e12`), so `lift_prime_pow`
   universally covers every excess `E >= 7` across all three conjuncts in one unified theorem.
3. For `E < 7`: `n < 10^21` forces `4 | sigma(n)` and hence `E % 4 = 2`, leaving only `E in {2, 6}`.
   Since `9, 7, 11, 17, p5, p6, p7, p8 | n`, none of them divides `sigma(n)` (forcing `e4 >= 2`).
   A certified flat `decide +kernel` scan (using deficiency lower bounds `s/d + 1 <= p`,
   `v3 <= 1` filtering, `primesM1` for `e9 = 1`, and the unique `p10 = sM / delta + 1` for
   `e10 >= 2`) rules out all `E < 7` for all three conjuncts.
-/

namespace OMA.Erdos470M11781

open ArithmeticFunction Finset

private abbrev M0 : ℕ := 11781
private abbrev L0 : ℕ := 7
private abbrev SA0 : ℕ := 10676
private abbrev LIM : ℕ := 1000000000000000000000

/- ### Part 1: Basic powSum, sigma, deficient/abundant/pseudoperfect lemmas -/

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

private lemma powSum_add_two (p k : ℕ) :
    powSum p (k + 2) = p ^ (k + 2) + p ^ (k + 1) + powSum p k := by
  rw [powSum_add_pow, powSum_add_pow]; ring

private lemma pow_le_powSum (p e : ℕ) : p ^ e ≤ powSum p e := by
  rw [powSum_eq_sum_range]
  exact Finset.single_le_sum (f := fun i => p ^ i) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.lt_succ_self e))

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
    have h1 : (q - 1) * p + p = q * p := by
      cases q with | zero => omega | succ q' => simp; ring
    have h2 : (p - 1) * q + q = p * q := by
      cases p with | zero => have := hp.two_le; omega | succ p' => simp; ring
    nlinarith
  have h1 : powSum p e * (q - 1) * p ≤ p ^ e * q * p := by
    calc powSum p e * (q - 1) * p = powSum p e * ((q - 1) * p) := by ring
      _ ≤ powSum p e * ((p - 1) * q) := Nat.mul_le_mul_left _ hcross
      _ = (powSum p e * (p - 1)) * q := by ring
      _ ≤ (p * p ^ e) * q := Nat.mul_le_mul_right q (le_of_lt hlt)
      _ = p ^ e * q * p := by ring
  exact Nat.le_of_mul_le_mul_right h1 hp.pos

private lemma even_powSum_of_odd {p e : ℕ} (hp : Odd p) (he : Odd e) : 2 ∣ powSum p e := by
  rcases he with ⟨k, rfl⟩
  induction k with
  | zero =>
    change 2 ∣ (1 * p + 1)
    rcases hp with ⟨m, rfl⟩
    exact ⟨m + 1, by ring⟩
  | succ k ih =>
    have heq : powSum p (2 * (k + 1) + 1) = powSum p (2 * k + 1) * (p * p) + (p + 1) := by
      have : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
      rw [this, powSum, powSum]; ring
    rw [heq]
    rcases ih with ⟨a, ha⟩
    rcases hp with ⟨m, rfl⟩
    exact ⟨a * ((2 * m + 1) * (2 * m + 1)) + (m + 1), by rw [ha]; ring⟩

private lemma two_pow_mod_dvd_powSum {p e : ℕ} (hp : Odd p) : 2 ^ (e % 2) ∣ powSum p e := by
  by_cases h : e % 2 = 0
  · rw [h, pow_zero]; exact one_dvd _
  · have h1 : e % 2 = 1 := by omega
    rw [h1, pow_one]
    exact even_powSum_of_odd hp (Nat.odd_iff.mpr h1)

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

private lemma deficient_sigma {n : ℕ} (hn0 : n ≠ 0) (hd : n.Deficient) : sigma 1 n < 2 * n := by
  rw [Nat.Deficient] at hd
  rw [sigma_eq_properDivisors_add_self hn0]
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

/- ### Part 2: Bitmask DP + greedy extension for M0 = 11781 -/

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

private def divs5 : List ℕ := [1, 3, 7, 9, 11]

private def divs18 : List ℕ :=
  [17, 21, 33, 51, 63, 77, 99, 119, 153, 187, 231, 357, 561, 693, 1071, 1309, 1683, 3927]

private def checkDivs5 : Bool :=
  let b := ssBits divs5
  (List.range 25).all fun t =>
    if 7 ≤ t then b.testBit t else true

private lemma checkDivs5_ok : checkDivs5 = true := by decide +kernel
private lemma divs5_nodup : divs5.Nodup := by decide +kernel
private lemma divs18_nodup : divs18.Nodup := by decide +kernel
private lemma divs18_disj : ∀ d ∈ divs18, d ∉ divs5 := by decide +kernel
private lemma all_divs_dvd_M0 : ∀ d ∈ divs5 ++ divs18, d ∣ M0 := by decide +kernel
private lemma greedy18_ok : greedyCheck 7 24 divs18 SA0 = true := by decide +kernel

private lemma base_covers_M0 : Covers M0 L0 SA0 := by
  have hcov5 : CoversList divs5 7 24 := by
    intro t hL hU
    have h1 := List.all_eq_true.mp checkDivs5_ok t (List.mem_range.mpr (by omega))
    simp only [hL, ↓reduceIte] at h1
    exact ssBits_sound divs5 divs5_nodup t h1
  have hcovAll := greedyCheck_sound divs18 divs5 24 SA0 (by decide) divs18_disj divs18_nodup hcov5 greedy18_ok
  intro t hL hU
  rcases hcovAll t hL hU with ⟨T, hTsub, hTsum⟩
  refine ⟨T, ?_, hTsum⟩
  intro d hd
  exact Nat.mem_divisors.mpr ⟨all_divs_dvd_M0 d (List.mem_toFinset.mp (hTsub hd)), by decide⟩

/- ### Part 3: ResCovers, mul_lift_iter, lift_prime_pow, and unified E >= 7 theorem -/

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

private lemma rc_7 : ResCovers (9 * 11 * 17) 7 13 :=
  resCovers_of_check (ds := [1, 3, 9]) (by decide) (by decide) (by decide) (by decide +kernel)

private lemma rc_11 : ResCovers (9 * 7 * 17) 11 17 :=
  resCovers_of_check (ds := [1, 3, 7, 9]) (by decide) (by decide) (by decide) (by decide +kernel)

private lemma rc_17 : ResCovers (9 * 7 * 11) 17 23 :=
  resCovers_of_check (ds := [1, 3, 7, 9, 11]) (by decide) (by decide) (by decide) (by decide +kernel)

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

private lemma mul10_le {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : ℕ}
    (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) (h4 : a4 ≤ b4) (h5 : a5 ≤ b5)
    (h6 : a6 ≤ b6) (h7 : a7 ≤ b7) (h8 : a8 ≤ b8) (h9 : a9 ≤ b9) (h10 : a10 ≤ b10) :
    a1 * a2 * a3 * a4 * a5 * a6 * a7 * a8 * a9 * a10 ≤
    b1 * b2 * b3 * b4 * b5 * b6 * b7 * b8 * b9 * b10 :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5) h6) h7) h8) h9) h10

private lemma solve_E_ge_7
    {e2 e3 e4 p5 e5 p6 e6 p7 e7 p8 e8 p9 e9 p10 e10 : ℕ}
    (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hp5 : p5.Prime) (hp5_lo : 31 ≤ p5) (he5 : 1 ≤ e5)
    (hp6 : p6.Prime) (hp6_lo : 37 ≤ p6) (h56 : p5 + 2 ≤ p6) (he6 : 1 ≤ e6)
    (hp7 : p7.Prime) (hp7_lo : 41 ≤ p7) (h67 : p6 + 2 ≤ p7) (he7 : 1 ≤ e7)
    (hp8 : p8.Prime) (hp8_lo : 43 ≤ p8) (h78 : p7 + 2 ≤ p8) (he8 : 1 ≤ e8)
    (hp9 : p9.Prime) (hp9_lo : 47 ≤ p9) (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hp10 : p10.Prime) (hp10_lo : 53 ≤ p10) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hn_lt : 3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIM)
    (hweird : (3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10).Weird)
    (hsig_n : sigma 1 (3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) =
      13 * powSum 7 e2 * powSum 11 e3 * powSum 17 e4 * powSum p5 e5 * powSum p6 e6 *
      powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10)
    (hE7 : 7 ≤ sigma 1 (3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) -
      2 * (3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10)) :
    False := by
  set n := 3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10
  set S := 13 * powSum 7 e2 * powSum 11 e3 * powSum 17 e4 * powSum p5 e5 * powSum p6 e6 *
    powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10
  have hn_pos : 0 < n := by
    dsimp [n]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) e2))
      (pow_pos (by decide) e3)) (pow_pos (by decide) e4)) (pow_pos hp5.pos e5))
      (pow_pos hp6.pos e6)) (pow_pos hp7.pos e7)) (pow_pos hp8.pos e8))
      (pow_pos hp9.pos e9)) (pow_pos hp10.pos e10)
  have hpow : ∀ q e a, 1 ≤ a → a ≤ q → 1 ≤ e → a ≤ q ^ e := fun q e a ha1 ha he =>
    calc a ≤ q := ha
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ e := Nat.pow_le_pow_right (by omega) he
  have h7_lb : 7 ≤ 7 ^ e2 := hpow 7 e2 7 (by decide) (le_refl _) he2
  have h11_lb : 11 ≤ 11 ^ e3 := hpow 11 e3 11 (by decide) (le_refl _) he3
  have h17_lb : 17 ≤ 17 ^ e4 := hpow 17 e4 17 (by decide) (le_refl _) he4
  have h5_lb : 31 ≤ p5 ^ e5 := hpow p5 e5 31 (by decide) hp5_lo he5
  have h6_lb : 37 ≤ p6 ^ e6 := hpow p6 e6 37 (by decide) hp6_lo he6
  have h7p_lb : 41 ≤ p7 ^ e7 := hpow p7 e7 41 (by decide) hp7_lo he7
  have h8_lb : 43 ≤ p8 ^ e8 := hpow p8 e8 43 (by decide) hp8_lo he8
  have h9_lb : 47 ≤ p9 ^ e9 := hpow p9 e9 47 (by decide) hp9_lo he9
  have h10_lb : 53 ≤ p10 ^ e10 := hpow p10 e10 53 (by decide) hp10_lo he10
  have hp5_hi : p5 ≤ 667 := by
    by_contra! hgt
    have a5 := hpow p5 e5 668 (by decide) hgt he5
    have a6 := hpow p6 e6 668 (by decide) (by omega) he6
    have a7 := hpow p7 e7 668 (by decide) (by omega) he7
    have a8 := hpow p8 e8 668 (by decide) (by omega) he8
    have a9 := hpow p9 e9 668 (by decide) (by omega) he9
    have a10 := hpow p10 e10 668 (by decide) (by omega) he10
    have hmul := mul10_le (le_refl (3 ^ 2)) h7_lb h11_lb h17_lb a5 a6 a7 a8 a9 a10
    have hbig : LIM ≤ 3 ^ 2 * 7 * 11 * 17 * 668 * 668 * 668 * 668 * 668 * 668 := by decide
    omega
  have hp6_hi : p6 ≤ 1223 := by
    by_contra! hgt
    have a6 := hpow p6 e6 1224 (by decide) hgt he6
    have a7 := hpow p7 e7 1224 (by decide) (by omega) he7
    have a8 := hpow p8 e8 1224 (by decide) (by omega) he8
    have a9 := hpow p9 e9 1224 (by decide) (by omega) he9
    have a10 := hpow p10 e10 1224 (by decide) (by omega) he10
    have hmul := mul10_le (le_refl (3 ^ 2)) h7_lb h11_lb h17_lb h5_lb a6 a7 a8 a9 a10
    have hbig : LIM ≤ 3 ^ 2 * 7 * 11 * 17 * 31 * 1224 * 1224 * 1224 * 1224 * 1224 := by decide
    omega
  have hp7_hi : p7 ≤ 2933 := by
    by_contra! hgt
    have a7 := hpow p7 e7 2934 (by decide) hgt he7
    have a8 := hpow p8 e8 2934 (by decide) (by omega) he8
    have a9 := hpow p9 e9 2934 (by decide) (by omega) he9
    have a10 := hpow p10 e10 2934 (by decide) (by omega) he10
    have hmul := mul10_le (le_refl (3 ^ 2)) h7_lb h11_lb h17_lb h5_lb h6_lb a7 a8 a9 a10
    have hbig : LIM ≤ 3 ^ 2 * 7 * 11 * 17 * 31 * 37 * 2934 * 2934 * 2934 * 2934 := by decide
    omega
  have hp8_hi : p8 ≤ 12175 := by
    by_contra! hgt
    have a8 := hpow p8 e8 12176 (by decide) hgt he8
    have a9 := hpow p9 e9 12176 (by decide) (by omega) he9
    have a10 := hpow p10 e10 12176 (by decide) (by omega) he10
    have hmul := mul10_le (le_refl (3 ^ 2)) h7_lb h11_lb h17_lb h5_lb h6_lb h7p_lb a8 a9 a10
    have hbig : LIM ≤ 3 ^ 2 * 7 * 11 * 17 * 31 * 37 * 41 * 12176 * 12176 * 12176 := by decide
    omega
  have hp9_hi : p9 ≤ 204959 := by
    by_contra! hgt
    have a9 := hpow p9 e9 204960 (by decide) hgt he9
    have a10 := hpow p10 e10 204960 (by decide) (by omega) he10
    have hmul := mul10_le (le_refl (3 ^ 2)) h7_lb h11_lb h17_lb h5_lb h6_lb h7p_lb h8_lb a9 a10
    have hbig : LIM ≤ 3 ^ 2 * 7 * 11 * 17 * 31 * 37 * 41 * 43 * 204960 * 204960 := by decide
    omega
  have h25 : 2 * S < 5 * n := by
    have r2 := powSum_ratio_le (e := e2) (by decide : Nat.Prime 7) (by decide) (le_refl 7)
    have r3 := powSum_ratio_le (e := e3) (by decide : Nat.Prime 11) (by decide) (le_refl 11)
    have r4 := powSum_ratio_le (e := e4) (by decide : Nat.Prime 17) (by decide) (le_refl 17)
    have r5 := powSum_ratio_le (e := e5) hp5 (by decide) hp5_lo
    have r6 := powSum_ratio_le (e := e6) hp6 (by decide) hp6_lo
    have r7 := powSum_ratio_le (e := e7) hp7 (by decide) hp7_lo
    have r8 := powSum_ratio_le (e := e8) hp8 (by decide) hp8_lo
    have r9 := powSum_ratio_le (e := e9) hp9 (by decide) hp9_lo
    have r10 := powSum_ratio_le (e := e10) hp10 (by decide) hp10_lo
    have hc := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul r2 r3) r4) r5) r6) r7) r8) r9) r10
    have hD : 0 < 9 * 6 * 10 * 16 * 30 * 36 * 40 * 42 * 46 * 52 := by decide
    have hnum : 2 * (13 * 7 * 11 * 17 * 31 * 37 * 41 * 43 * 47 * 53) <
        5 * (9 * 6 * 10 * 16 * 30 * 36 * 40 * 42 * 46 * 52) := by decide
    have hle : S * (9 * 6 * 10 * 16 * 30 * 36 * 40 * 42 * 46 * 52) ≤
        n * (13 * 7 * 11 * 17 * 31 * 37 * 41 * 43 * 47 * 53) := by
      calc _ = 13 * 9 * (((((((((powSum 7 e2 * (7 - 1)) * (powSum 11 e3 * (11 - 1))) *
              (powSum 17 e4 * (17 - 1))) * (powSum p5 e5 * (31 - 1))) *
              (powSum p6 e6 * (37 - 1))) * (powSum p7 e7 * (41 - 1))) *
              (powSum p8 e8 * (43 - 1))) * (powSum p9 e9 * (47 - 1))) *
              (powSum p10 e10 * (53 - 1))) := by dsimp [S]; ring
        _ ≤ 13 * 9 * (((((((((7 ^ e2 * 7) * (11 ^ e3 * 11)) * (17 ^ e4 * 17)) *
              (p5 ^ e5 * 31)) * (p6 ^ e6 * 37)) * (p7 ^ e7 * 41)) *
              (p8 ^ e8 * 43)) * (p9 ^ e9 * 47)) * (p10 ^ e10 * 53)) := Nat.mul_le_mul_left _ hc
        _ = _ := by dsimp [n]; ring
    have hlt : 2 * S * (9 * 6 * 10 * 16 * 30 * 36 * 40 * 42 * 46 * 52) <
        5 * n * (9 * 6 * 10 * 16 * 30 * 36 * 40 * 42 * 46 * 52) := by
      calc _ = 2 * (S * (9 * 6 * 10 * 16 * 30 * 36 * 40 * 42 * 46 * 52)) := by ring
        _ ≤ 2 * (n * (13 * 7 * 11 * 17 * 31 * 37 * 41 * 43 * 47 * 53)) := Nat.mul_le_mul_left 2 hle
        _ = n * (2 * (13 * 7 * 11 * 17 * 31 * 37 * 41 * 43 * 47 * 53)) := by ring
        _ < n * (5 * (9 * 6 * 10 * 16 * 30 * 36 * 40 * 42 * 46 * 52)) := Nat.mul_lt_mul_of_pos_left hnum hn_pos
        _ = _ := by ring
    exact Nat.lt_of_mul_lt_mul_right hlt
  have hcov0 : Covers ((9 * 11 * 17) * 7 ^ 1) L0 SA0 := by
    have : (9 * 11 * 17) * 7 ^ 1 = M0 := by decide
    rw [this]; exact base_covers_M0
  have hcov1 : Covers ((9 * 11 * 17) * 7 ^ e2) L0 (7 ^ (e2 - 1) * SA0) := by
    have h := mul_lift_iter (u := 9 * 11 * 17) (p := 7) (k := 1) (L := L0) (U := SA0) (R := 13)
      (by decide) (by decide) (by decide) rc_7 (by decide) hcov0 (e2 - 1)
    rwa [Nat.add_sub_of_le he2] at h
  have hcov1' : Covers ((9 * 7 ^ e2 * 17) * 11 ^ 1) L0 (7 ^ (e2 - 1) * SA0) := by
    convert hcov1 using 1; ring
  have h7_ge1 : 1 ≤ 7 ^ (e2 - 1) := Nat.one_le_pow _ _ (by decide)
  have hrc11 : ResCovers (9 * 7 ^ e2 * 17) 11 17 :=
    resCovers_mono_dvd (by positivity)
      (by rcases dvd_pow_self 7 (n := e2) (by omega) with ⟨k, hk⟩
          exact ⟨k, by rw [hk]; ring⟩) rc_11
  have hcop11 : (9 * 7 ^ e2 * 17).Coprime 11 :=
    ((by decide : Nat.Coprime 9 11).mul_left ((by decide : Nat.Coprime 7 11).pow_left e2)).mul_left (by decide)
  have hcov2 : Covers ((9 * 7 ^ e2 * 17) * 11 ^ e3) L0 (11 ^ (e3 - 1) * (7 ^ (e2 - 1) * SA0)) := by
    have h := mul_lift_iter (u := 9 * 7 ^ e2 * 17) (p := 11) (k := 1) (L := L0)
      (U := 7 ^ (e2 - 1) * SA0) (R := 17) (by positivity) (by decide) hcop11 hrc11
      (le_trans (by decide : 11 * L0 + 17 ≤ SA0) (Nat.le_mul_of_pos_left SA0 h7_ge1))
      hcov1' (e3 - 1)
    rwa [Nat.add_sub_of_le he3] at h
  have hcov2' : Covers ((9 * 7 ^ e2 * 11 ^ e3) * 17 ^ 1) L0 (11 ^ (e3 - 1) * (7 ^ (e2 - 1) * SA0)) := by
    convert hcov2 using 1; ring
  have h11_ge1 : 1 ≤ 11 ^ (e3 - 1) := Nat.one_le_pow _ _ (by decide)
  have hrc17 : ResCovers (9 * 7 ^ e2 * 11 ^ e3) 17 23 :=
    resCovers_mono_dvd (by positivity)
      (by rcases dvd_pow_self 7 (n := e2) (by omega) with ⟨a, ha⟩
          rcases dvd_pow_self 11 (n := e3) (by omega) with ⟨b, hb⟩
          exact ⟨a * b, by rw [ha, hb]; ring⟩) rc_17
  have hcop17 : (9 * 7 ^ e2 * 11 ^ e3).Coprime 17 :=
    ((by decide : Nat.Coprime 9 17).mul_left ((by decide : Nat.Coprime 7 17).pow_left e2)).mul_left
      ((by decide : Nat.Coprime 11 17).pow_left e3)
  have hcov3_raw : Covers ((9 * 7 ^ e2 * 11 ^ e3) * 17 ^ e4) L0
      (17 ^ (e4 - 1) * (11 ^ (e3 - 1) * (7 ^ (e2 - 1) * SA0))) := by
    have h := mul_lift_iter (u := 9 * 7 ^ e2 * 11 ^ e3) (p := 17) (k := 1) (L := L0)
      (U := 11 ^ (e3 - 1) * (7 ^ (e2 - 1) * SA0)) (R := 23) (by positivity) (by decide) hcop17 hrc17
      (le_trans (by decide : 17 * L0 + 23 ≤ SA0)
        (le_trans (Nat.le_mul_of_pos_left SA0 h7_ge1) (Nat.le_mul_of_pos_left _ h11_ge1)))
      hcov2' (e4 - 1)
    rwa [Nat.add_sub_of_le he4] at h
  set SA4 := SA0 * 7 ^ (e2 - 1) * 11 ^ (e3 - 1) * 17 ^ (e4 - 1)
  have hcov4 : Covers (3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 17 ^ e4) L0 SA4 := by
    convert hcov3_raw using 1
    · norm_num
    · dsimp [SA4]; ring
  have h17_ge1 : 1 ≤ 17 ^ (e4 - 1) := Nat.one_le_pow _ _ (by decide)
  have hSA4_ge : SA0 ≤ SA4 := by
    calc SA0 = SA0 * 1 * 1 * 1 := by ring
      _ ≤ SA4 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl SA0) h7_ge1) h11_ge1) h17_ge1
  have cop_p : ∀ {p q a : ℕ}, p.Prime → q.Prime → p ≠ q → (p ^ a).Coprime q :=
    fun {p _ _} hp hq hne => (hp.coprime_iff_not_dvd.mpr fun h =>
      hne ((hq.eq_one_or_self_of_dvd p h).resolve_left hp.ne_one)).pow_left _
  have hcop5 : (3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 17 ^ e4).Coprime p5 :=
    (((cop_p (by decide) hp5 (by omega)).mul_left (cop_p (by decide) hp5 (by omega))).mul_left
      (cop_p (by decide) hp5 (by omega))).mul_left (cop_p (by decide) hp5 (by omega))
  have hcov5 : Covers (3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 17 ^ e4 * p5 ^ e5) L0 (SA4 * powSum p5 e5) :=
    lift_prime_pow (by positivity) hp5 hcop5 (by decide)
      (le_trans (by decide : L0 ≤ SA0) hSA4_ge)
      (by have : L0 * (p5 + 1) ≤ SA0 + 1 := by dsimp [L0, SA0]; omega
          omega) hcov4 e5
  have hSA5_ge : SA0 * 31 ≤ SA4 * powSum p5 e5 :=
    Nat.mul_le_mul hSA4_ge (le_trans h5_lb (pow_le_powSum p5 e5))
  have hcop6 : (3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 17 ^ e4 * p5 ^ e5).Coprime p6 :=
    ((((cop_p (by decide) hp6 (by omega)).mul_left (cop_p (by decide) hp6 (by omega))).mul_left
      (cop_p (by decide) hp6 (by omega))).mul_left (cop_p (by decide) hp6 (by omega))).mul_left
      (cop_p hp5 hp6 (by omega))
  have hcov6 : Covers (3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6) L0
      (SA4 * powSum p5 e5 * powSum p6 e6) :=
    lift_prime_pow (by positivity) hp6 hcop6 (by decide)
      (le_trans (by decide : L0 ≤ SA0 * 31) hSA5_ge)
      (by have : L0 * (p6 + 1) ≤ SA0 * 31 + 1 := by dsimp [L0, SA0]; omega
          omega) hcov5 e6
  have hSA6_ge : SA0 * 31 * 37 ≤ SA4 * powSum p5 e5 * powSum p6 e6 :=
    Nat.mul_le_mul hSA5_ge (le_trans h6_lb (pow_le_powSum p6 e6))
  have hcop7 : (3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6).Coprime p7 :=
    (((((cop_p (by decide) hp7 (by omega)).mul_left (cop_p (by decide) hp7 (by omega))).mul_left
      (cop_p (by decide) hp7 (by omega))).mul_left (cop_p (by decide) hp7 (by omega))).mul_left
      (cop_p hp5 hp7 (by omega))).mul_left (cop_p hp6 hp7 (by omega))
  have hcov7 : Covers (3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) L0
      (SA4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7) :=
    lift_prime_pow (by positivity) hp7 hcop7 (by decide)
      (le_trans (by decide : L0 ≤ SA0 * 31 * 37) hSA6_ge)
      (by have : L0 * (p7 + 1) ≤ SA0 * 31 * 37 + 1 := by dsimp [L0, SA0]; omega
          omega) hcov6 e7
  have hSA7_ge : SA0 * 31 * 37 * 41 ≤ SA4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 :=
    Nat.mul_le_mul hSA6_ge (le_trans h7p_lb (pow_le_powSum p7 e7))
  have hcop8 : (3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7).Coprime p8 :=
    ((((((cop_p (by decide) hp8 (by omega)).mul_left (cop_p (by decide) hp8 (by omega))).mul_left
      (cop_p (by decide) hp8 (by omega))).mul_left (cop_p (by decide) hp8 (by omega))).mul_left
      (cop_p hp5 hp8 (by omega))).mul_left (cop_p hp6 hp8 (by omega))).mul_left (cop_p hp7 hp8 (by omega))
  have hcov8 : Covers (3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) L0
      (SA4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8) :=
    lift_prime_pow (by positivity) hp8 hcop8 (by decide)
      (le_trans (by decide : L0 ≤ SA0 * 31 * 37 * 41) hSA7_ge)
      (by have : L0 * (p8 + 1) ≤ SA0 * 31 * 37 * 41 + 1 := by dsimp [L0, SA0]; omega
          omega) hcov7 e8
  have hSA8_ge : SA0 * 31 * 37 * 41 * 43 ≤ SA4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 :=
    Nat.mul_le_mul hSA7_ge (le_trans h8_lb (pow_le_powSum p8 e8))
  have hcop9 : (3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8).Coprime p9 :=
    (((((((cop_p (by decide) hp9 (by omega)).mul_left (cop_p (by decide) hp9 (by omega))).mul_left
      (cop_p (by decide) hp9 (by omega))).mul_left (cop_p (by decide) hp9 (by omega))).mul_left
      (cop_p hp5 hp9 (by omega))).mul_left (cop_p hp6 hp9 (by omega))).mul_left
      (cop_p hp7 hp9 (by omega))).mul_left (cop_p hp8 hp9 (by omega))
  set m9 := 3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9
  set SA9 := SA4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9
  have hcov9 : Covers m9 L0 SA9 :=
    lift_prime_pow (by positivity) hp9 hcop9 (by decide)
      (le_trans (by decide : L0 ≤ SA0 * 31 * 37 * 41 * 43) hSA8_ge)
      (by have : L0 * (p9 + 1) ≤ SA0 * 31 * 37 * 41 * 43 + 1 := by dsimp [L0, SA0]; omega
          omega) hcov8 e9
  have hSA9_ge : SA0 * 31 * 37 * 41 * 43 * 47 ≤ SA9 :=
    Nat.mul_le_mul hSA8_ge (le_trans h9_lb (pow_le_powSum p9 e9))
  have hM0_SA4 : M0 * SA4 = SA0 * (3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 17 ^ e4) := by
    have h7eq : 7 * 7 ^ (e2 - 1) = 7 ^ e2 := by
      calc 7 * 7 ^ (e2 - 1) = 7 ^ 1 * 7 ^ (e2 - 1) := by ring
        _ = 7 ^ (1 + (e2 - 1)) := (pow_add 7 1 (e2 - 1)).symm
        _ = 7 ^ e2 := by rw [Nat.add_sub_of_le he2]
    have h11eq : 11 * 11 ^ (e3 - 1) = 11 ^ e3 := by
      calc 11 * 11 ^ (e3 - 1) = 11 ^ 1 * 11 ^ (e3 - 1) := by ring
        _ = 11 ^ (1 + (e3 - 1)) := (pow_add 11 1 (e3 - 1)).symm
        _ = 11 ^ e3 := by rw [Nat.add_sub_of_le he3]
    have h17eq : 17 * 17 ^ (e4 - 1) = 17 ^ e4 := by
      calc 17 * 17 ^ (e4 - 1) = 17 ^ 1 * 17 ^ (e4 - 1) := by ring
        _ = 17 ^ (1 + (e4 - 1)) := (pow_add 17 1 (e4 - 1)).symm
        _ = 17 ^ e4 := by rw [Nat.add_sub_of_le he4]
    calc M0 * SA4 = SA0 * (3 ^ 2 * (7 * 7 ^ (e2 - 1)) * (11 * 11 ^ (e3 - 1)) * (17 * 17 ^ (e4 - 1))) := by
          dsimp [M0, SA4]; ring
      _ = SA0 * (3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 17 ^ e4) := by rw [h7eq, h11eq, h17eq]
  have hm9_SA9 : SA0 * m9 ≤ M0 * SA9 := by
    have hmul5 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (pow_le_powSum p5 e5) (pow_le_powSum p6 e6)) (pow_le_powSum p7 e7))
      (pow_le_powSum p8 e8)) (pow_le_powSum p9 e9)
    calc SA0 * m9 = (SA0 * (3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 17 ^ e4)) *
            (p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) := by dsimp [m9]; ring
      _ = (M0 * SA4) * (p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) := by rw [← hM0_SA4]
      _ ≤ (M0 * SA4) * (powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9) :=
          Nat.mul_le_mul_left _ hmul5
      _ = M0 * SA9 := by dsimp [SA9]; ring
  have hp10_cond : L0 * (p10 + 1) ≤ SA9 + 1 := by
    by_contra! hlt
    have hm9_min : 1119684700827 ≤ m9 := by
      have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (3 ^ 2)) h7_lb) h11_lb) h17_lb)
        h5_lb) h6_lb) h7p_lb) h8_lb) h9_lb
      have heq : 1119684700827 = 3 ^ 2 * 7 * 11 * 17 * 31 * 37 * 41 * 43 * 47 := by decide
      rw [heq]; exact hmul
    have hp10_lt : m9 * p10 < LIM := by
      have hp10_pow : p10 ≤ p10 ^ e10 := hpow p10 e10 p10 (by omega) (le_refl _) he10
      calc m9 * p10 ≤ m9 * p10 ^ e10 := Nat.mul_le_mul_left m9 hp10_pow
        _ < LIM := hn_lt
    have h1 : SA0 * m9 * m9 < M0 * L0 * LIM + M0 * L0 * m9 := by
      have hSA_lt : SA9 < L0 * (p10 + 1) := by omega
      calc SA0 * m9 * m9 ≤ M0 * SA9 * m9 := Nat.mul_le_mul_right m9 hm9_SA9
        _ < M0 * (L0 * (p10 + 1)) * m9 :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hSA_lt (by decide)) (by omega)
        _ = M0 * L0 * (m9 * p10 + m9) := by ring
        _ < M0 * L0 * (LIM + m9) := Nat.mul_lt_mul_of_pos_left (by omega) (by decide)
        _ = M0 * L0 * LIM + M0 * L0 * m9 := by ring
    have h2 : M0 * L0 * LIM + M0 * L0 * m9 ≤ SA0 * m9 * m9 := by
      have hnum : M0 * L0 * LIM ≤ (SA0 * 1119684700827 - M0 * L0) * 1119684700827 := by decide
      have hSV : SA0 * 1119684700827 ≤ SA0 * m9 := Nat.mul_le_mul_left SA0 hm9_min
      have hle1 : SA0 * 1119684700827 - M0 * L0 ≤ SA0 * m9 - M0 * L0 := Nat.sub_le_sub_right hSV _
      have hle2 : (SA0 * 1119684700827 - M0 * L0) * 1119684700827 ≤ (SA0 * m9 - M0 * L0) * m9 :=
        Nat.mul_le_mul hle1 hm9_min
      have hsub : M0 * L0 ≤ SA0 * m9 := le_trans (by decide : M0 * L0 ≤ SA0 * 1119684700827) hSV
      have heq : (SA0 * m9 - M0 * L0) * m9 + M0 * L0 * m9 = SA0 * m9 * m9 := by
        rw [← add_mul, Nat.sub_add_cancel hsub]
      omega
    omega
  have hcop10 : m9.Coprime p10 :=
    ((((((((cop_p (by decide) hp10 (by omega)).mul_left (cop_p (by decide) hp10 (by omega))).mul_left
      (cop_p (by decide) hp10 (by omega))).mul_left (cop_p (by decide) hp10 (by omega))).mul_left
      (cop_p hp5 hp10 (by omega))).mul_left (cop_p hp6 hp10 (by omega))).mul_left
      (cop_p hp7 hp10 (by omega))).mul_left (cop_p hp8 hp10 (by omega))).mul_left
      (cop_p hp9 hp10 (by omega))
  have hcov10 : Covers n L0 (SA9 * powSum p10 e10) :=
    lift_prime_pow (by positivity) hp10 hcop10 (by decide)
      (le_trans (by decide : L0 ≤ SA0 * 31 * 37 * 41 * 43 * 47) hSA9_ge) hp10_cond hcov9 e10
  have hE_le : sigma 1 n - 2 * n ≤ SA9 * powSum p10 e10 := by
    have hSA10_ge : SA0 * n ≤ M0 * (SA9 * powSum p10 e10) := by
      calc SA0 * n = (SA0 * m9) * p10 ^ e10 := by dsimp [n, m9]; ring
        _ ≤ (M0 * SA9) * powSum p10 e10 := Nat.mul_le_mul hm9_SA9 (pow_le_powSum p10 e10)
        _ = M0 * (SA9 * powSum p10 e10) := by ring
    have h2E_lt : 2 * (sigma 1 n - 2 * n) < n := by rw [hsig_n]; omega
    have hmul : 2 * M0 * (sigma 1 n - 2 * n) ≤ 2 * M0 * (SA9 * powSum p10 e10) := by
      calc 2 * M0 * (sigma 1 n - 2 * n) = M0 * (2 * (sigma 1 n - 2 * n)) := by ring
        _ ≤ M0 * n := Nat.mul_le_mul_left M0 (le_of_lt h2E_lt)
        _ ≤ (2 * SA0) * n := Nat.mul_le_mul_right n (by decide : M0 ≤ 2 * SA0)
        _ = 2 * (SA0 * n) := by ring
        _ ≤ 2 * (M0 * (SA9 * powSum p10 e10)) := Nat.mul_le_mul_left 2 hSA10_ge
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by decide)
  have hElt_n : sigma 1 n - 2 * n < n := by rw [hsig_n]; omega
  rcases hcov10 (sigma 1 n - 2 * n) hE7 hE_le with ⟨T, hTsub, hTsum⟩
  exact hweird.2 (pseudoperfect_of_divisor_sum hweird.1 hElt_n T hTsub hTsum)

/- ### Part 4: 4 | sigma(n), E in {2, 6} exclusions, and prime lists -/

private lemma four_dvd_sigma
    {e2 e3 e4 p5 e5 p6 e6 p7 e7 p8 e8 p9 e9 p10 e10 : ℕ}
    (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hp5_odd : Odd p5) (hp5_ge : 31 ≤ p5) (he5 : 1 ≤ e5)
    (hp6_odd : Odd p6) (hp6_ge : 37 ≤ p6) (he6 : 1 ≤ e6)
    (hp7_odd : Odd p7) (hp7_ge : 41 ≤ p7) (he7 : 1 ≤ e7)
    (hp8_odd : Odd p8) (hp8_ge : 43 ≤ p8) (he8 : 1 ≤ e8)
    (hp9_odd : Odd p9) (hp9_ge : 47 ≤ p9) (he9 : 1 ≤ e9)
    (hp10_odd : Odd p10) (hp10_ge : 53 ≤ p10) (he10 : 1 ≤ e10)
    (hn_lt : 3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIM) :
    4 ∣ 13 * powSum 7 e2 * powSum 11 e3 * powSum 17 e4 * powSum p5 e5 * powSum p6 e6 *
        powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 := by
  set c := e2 % 2 + e3 % 2 + e4 % 2 + e5 % 2 + e6 % 2 + e7 % 2 + e8 % 2 + e9 % 2 + e10 % 2
  have hc2 : 2 ≤ c := by
    by_contra! hlt
    have hfactor : ∀ (p q e : ℕ), 1 ≤ q → q ≤ p → q ≤ 53 → 1 ≤ e → q * q ≤ p ^ e * 53 ^ (e % 2) := by
      intro p q e hq1 hqp hq53 he
      by_cases hmod : e % 2 = 0
      · have h2 : 2 ≤ e := by omega
        rw [hmod, pow_zero, mul_one]
        calc q * q = q ^ 2 := (sq q).symm
          _ ≤ p ^ 2 := Nat.pow_le_pow_left hqp 2
          _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) h2
      · have h1 : e % 2 = 1 := by omega
        rw [h1, pow_one]
        have hp1 : q ≤ p ^ e := calc q ≤ p := hqp
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he
        exact Nat.mul_le_mul hp1 hq53
    have f2 := hfactor 7 7 e2 (by decide) (le_refl _) (by decide) he2
    have f3 := hfactor 11 11 e3 (by decide) (le_refl _) (by decide) he3
    have f4 := hfactor 17 17 e4 (by decide) (le_refl _) (by decide) he4
    have f5 := hfactor p5 31 e5 (by decide) hp5_ge (by decide) he5
    have f6 := hfactor p6 37 e6 (by decide) hp6_ge (by decide) he6
    have f7 := hfactor p7 41 e7 (by decide) hp7_ge (by decide) he7
    have f8 := hfactor p8 43 e8 (by decide) hp8_ge (by decide) he8
    have f9 := hfactor p9 47 e9 (by decide) hp9_ge (by decide) he9
    have f10 := hfactor p10 53 e10 (by decide) hp10_ge (by decide) he10
    have hprod : 3 ^ 2 * (7 * 7) * (11 * 11) * (17 * 17) * (31 * 31) * (37 * 37) *
        (41 * 41) * (43 * 43) * (47 * 47) * (53 * 53) ≤
        (3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) *
        53 ^ c := by
      have hmul := mul10_le (le_refl (3 ^ 2)) f2 f3 f4 f5 f6 f7 f8 f9 f10
      calc _ ≤ _ := hmul
        _ = (3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) *
            (53 ^ (e2 % 2) * 53 ^ (e3 % 2) * 53 ^ (e4 % 2) * 53 ^ (e5 % 2) * 53 ^ (e6 % 2) *
             53 ^ (e7 % 2) * 53 ^ (e8 % 2) * 53 ^ (e9 % 2) * 53 ^ (e10 % 2)) := by ring
        _ = _ := by dsimp [c]; simp only [pow_add]
    have h53c : 53 ^ c ≤ 53 := calc 53 ^ c ≤ 53 ^ 1 := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 53 := pow_one 53
    have hlt53 : (3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) *
        53 ^ c < LIM * 53 :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ h53c) (Nat.mul_lt_mul_of_pos_right hn_lt (by decide))
    have hbig : LIM * 53 ≤ 3 ^ 2 * (7 * 7) * (11 * 11) * (17 * 17) * (31 * 31) * (37 * 37) *
        (41 * 41) * (43 * 43) * (47 * 47) * (53 * 53) := by decide
    omega
  have d2 := two_pow_mod_dvd_powSum (p := 7) (e := e2) (by decide)
  have d3 := two_pow_mod_dvd_powSum (p := 11) (e := e3) (by decide)
  have d4 := two_pow_mod_dvd_powSum (p := 17) (e := e4) (by decide)
  have d5 := two_pow_mod_dvd_powSum (p := p5) (e := e5) hp5_odd
  have d6 := two_pow_mod_dvd_powSum (p := p6) (e := e6) hp6_odd
  have d7 := two_pow_mod_dvd_powSum (p := p7) (e := e7) hp7_odd
  have d8 := two_pow_mod_dvd_powSum (p := p8) (e := e8) hp8_odd
  have d9 := two_pow_mod_dvd_powSum (p := p9) (e := e9) hp9_odd
  have d10 := two_pow_mod_dvd_powSum (p := p10) (e := e10) hp10_odd
  have h2c : 2 ^ c ∣ powSum 7 e2 * powSum 11 e3 * powSum 17 e4 * powSum p5 e5 * powSum p6 e6 *
      powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 := by
    have hprod := mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul
      (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul d2 d3) d4) d5) d6) d7) d8) d9) d10
    simpa [c, pow_add] using hprod
  have h4_tail : 4 ∣ powSum 7 e2 * powSum 11 e3 * powSum 17 e4 * powSum p5 e5 * powSum p6 e6 *
      powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 :=
    dvd_trans (calc 4 = 2 ^ 2 := by decide
      _ ∣ 2 ^ c := Nat.pow_dvd_pow 2 hc2) h2c
  rcases h4_tail with ⟨q, hq⟩
  refine ⟨13 * q, ?_⟩
  calc 13 * powSum 7 e2 * powSum 11 e3 * powSum 17 e4 * powSum p5 e5 * powSum p6 e6 *
        powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10
      = 13 * (powSum 7 e2 * powSum 11 e3 * powSum 17 e4 * powSum p5 e5 * powSum p6 e6 *
        powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) := by ring
    _ = 13 * (4 * q) := by rw [hq]
    _ = 4 * (13 * q) := by ring

private lemma not_dvd_of_e_2_6 {n S p5 p6 p7 p8 : ℕ}
    (hab : 2 * n < S) (hE7 : S - 2 * n < 7) (hmod : (S - 2 * n) % 4 = 2)
    (h9n : 9 ∣ n) (h7n : 7 ∣ n) (h11n : 11 ∣ n) (h17n : 17 ∣ n)
    (hp5_ge : 7 ≤ p5) (hp5n : p5 ∣ n)
    (hp6_ge : 7 ≤ p6) (hp6n : p6 ∣ n)
    (hp7_ge : 7 ≤ p7) (hp7n : p7 ∣ n)
    (hp8_ge : 7 ≤ p8) (hp8n : p8 ∣ n) :
    ¬ 9 ∣ S ∧ ¬ 7 ∣ S ∧ ¬ 11 ∣ S ∧ ¬ 17 ∣ S ∧ ¬ p5 ∣ S ∧ ¬ p6 ∣ S ∧ ¬ p7 ∣ S ∧ ¬ p8 ∣ S := by
  have hEpos : 0 < S - 2 * n := by omega
  have aux : ∀ d, 7 ≤ d → d ∣ n → ¬ d ∣ S := by
    intro d hd7 hdn hdS
    have hdE : d ∣ S - 2 * n := (Nat.dvd_sub_iff_left (le_of_lt hab) (dvd_mul_of_dvd_right hdn 2)).mpr hdS
    have := Nat.le_of_dvd hEpos hdE
    omega
  exact ⟨aux 9 (by decide) h9n, aux 7 (by decide) h7n, aux 11 (by decide) h11n,
         aux 17 (by decide) h17n, aux p5 hp5_ge hp5n, aux p6 hp6_ge hp6n,
         aux p7 hp7_ge hp7n, aux p8 hp8_ge hp8n⟩

private def smallPrimes89 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89]

private def checkPrimeList89 (ps : List ℕ) (lo hi : ℕ) : Bool :=
  (List.range (hi + 1)).all fun p =>
    if lo ≤ p then
      smallPrimes89.any (fun d => d < p && p % d == 0) || ps.contains p
    else true

private def checkPrimeListM1 (ps : List ℕ) (lo hi : ℕ) : Bool :=
  (List.range (hi + 1)).all fun p =>
    if lo ≤ p && p % 3 == 1 then
      smallPrimes89.any (fun d => d < p && p % d == 0) || ps.contains p
    else true

private lemma mem_of_checkPrimeList89 {ps : List ℕ} {lo hi p : ℕ}
    (hchk : checkPrimeList89 ps lo hi = true)
    (hp : p.Prime) (hlo : lo ≤ p) (hhi : p ≤ hi) : p ∈ ps := by
  have h1 := List.all_eq_true.mp hchk p (List.mem_range.mpr (Nat.lt_succ_of_le hhi))
  simp only [hlo, ↓reduceIte, Bool.or_eq_true] at h1
  rcases h1 with hcomp | hmem
  · rcases List.any_eq_true.mp hcomp with ⟨d, hd_mem, hd_ok⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd_ok
    have hd2 : 2 ≤ d := by
      have hall : smallPrimes89.all (fun x => decide (2 ≤ x)) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp hall d hd_mem)
    have hd_dvd : d ∣ p := Nat.dvd_of_mod_eq_zero hd_ok.2
    rcases hp.eq_one_or_self_of_dvd d hd_dvd with h | h <;> omega
  · exact List.mem_of_elem_eq_true hmem

private lemma mem_of_checkPrimeListM1 {ps : List ℕ} {lo hi p : ℕ}
    (hchk : checkPrimeListM1 ps lo hi = true)
    (hp : p.Prime) (hlo : lo ≤ p) (hhi : p ≤ hi) (hm1 : p % 3 = 1) : p ∈ ps := by
  have h1 := List.all_eq_true.mp hchk p (List.mem_range.mpr (Nat.lt_succ_of_le hhi))
  have hcond : (decide (lo ≤ p) && (p % 3 == 1)) = true := by simp [hlo, hm1]
  rw [hcond] at h1
  simp only [↓reduceIte, Bool.or_eq_true] at h1
  rcases h1 with hcomp | hmem
  · rcases List.any_eq_true.mp hcomp with ⟨d, hd_mem, hd_ok⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd_ok
    have hd2 : 2 ≤ d := by
      have hall : smallPrimes89.all (fun x => decide (2 ≤ x)) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp hall d hd_mem)
    have hd_dvd : d ∣ p := Nat.dvd_of_mod_eq_zero hd_ok.2
    rcases hp.eq_one_or_self_of_dvd d hd_dvd with h | h <;> omega
  · exact List.mem_of_elem_eq_true hmem

private def primes1800 : List ℕ :=
  [37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127,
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
   1747, 1753, 1759, 1777, 1783, 1787, 1789]

private def primesM1 : List ℕ :=
  [37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199, 211, 223, 229,
   241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439, 457, 463, 487,
   499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709, 727, 733, 739, 751,
   757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997, 1009, 1021, 1033, 1039,
   1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279, 1291, 1297, 1303, 1321,
   1327, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549, 1567, 1579, 1597, 1609, 1621, 1627,
   1657, 1663, 1669, 1693, 1699, 1723, 1741, 1747, 1753, 1759, 1777, 1783, 1789, 1801, 1831, 1861, 1867, 1873, 1879, 1933,
   1951, 1987, 1993, 1999, 2011, 2017, 2029, 2053, 2083, 2089, 2113, 2131, 2137, 2143, 2161, 2179, 2203, 2221, 2239, 2251,
   2269, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2389, 2437, 2467, 2473, 2503, 2521, 2539, 2551, 2557, 2593,
   2617, 2647, 2659, 2671, 2677, 2683, 2689, 2707, 2713, 2719, 2731, 2749, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887,
   2917, 2953, 2971, 3001, 3019, 3037, 3049, 3061, 3067, 3079, 3109, 3121, 3163, 3169, 3181, 3187, 3217, 3229, 3253, 3259,
   3271, 3301, 3307, 3313, 3319, 3331, 3343, 3361, 3373, 3391, 3433, 3457, 3463, 3469, 3499, 3511, 3517, 3529, 3541, 3547,
   3559, 3571, 3583, 3607, 3613, 3631, 3637, 3643, 3673, 3691, 3697, 3709, 3727, 3733, 3739, 3769, 3793, 3823, 3847, 3853,
   3877, 3889, 3907, 3919, 3931, 3943, 3967, 4003, 4021, 4027, 4051, 4057, 4093, 4099, 4111, 4129, 4153, 4159, 4177, 4201,
   4219, 4231, 4243, 4261, 4273, 4297, 4327, 4339, 4357, 4363, 4423, 4441, 4447, 4483, 4507, 4513, 4519, 4549, 4561, 4567,
   4591, 4597, 4603, 4621, 4639, 4651, 4657, 4663, 4723, 4729, 4759, 4783, 4789, 4801, 4813, 4831, 4861, 4903, 4909, 4933,
   4951, 4957, 4969, 4987, 4993, 4999, 5011, 5023, 5059, 5077, 5101, 5107, 5113, 5119, 5167, 5179, 5197, 5209, 5227, 5233,
   5281, 5323, 5347, 5407, 5413, 5419, 5431, 5437, 5443, 5449, 5479, 5503, 5521, 5527, 5557, 5563, 5569, 5581, 5623, 5641,
   5647, 5653, 5659, 5683, 5689, 5701, 5737, 5743, 5749, 5779, 5791, 5821, 5827, 5839, 5851, 5857, 5869, 5881, 5923, 5953,
   6007, 6037, 6043, 6067, 6073, 6079, 6091, 6121, 6133, 6151, 6163, 6199, 6211, 6217, 6229, 6247, 6271, 6277, 6301, 6337,
   6343, 6361, 6367, 6373, 6379, 6397, 6421, 6427, 6451, 6469, 6481, 6529, 6547, 6553, 6571, 6577, 6607, 6619, 6637, 6661,
   6673, 6679, 6691, 6703, 6709, 6733, 6763, 6781, 6793, 6823, 6829, 6841, 6871, 6883, 6907, 6949, 6961, 6967, 6991, 6997,
   7027, 7039, 7057, 7069, 7129, 7159, 7177, 7207, 7213, 7219, 7237, 7243, 7297, 7309, 7321, 7333, 7351, 7369, 7393, 7411,
   7417, 7459, 7477, 7489, 7507, 7537, 7549, 7561, 7573, 7591, 7603, 7621, 7639]

private def isStrictSorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isStrictSorted (b :: rest)

private lemma mem_gt_of_isStrictSorted : ∀ {a : ℕ} {xs : List ℕ},
    isStrictSorted (a :: xs) = true → ∀ x ∈ xs, a < x
  | _, [], _, _, h => by simp at h
  | a, b :: rest, hs, x, hx => by
    simp only [isStrictSorted, Bool.and_eq_true, decide_eq_true_eq] at hs
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hmem
    · exact hs.1
    · exact lt_trans hs.1 (mem_gt_of_isStrictSorted hs.2 x hmem)

private lemma isStrictSorted_tail : ∀ {a : ℕ} {xs : List ℕ},
    isStrictSorted (a :: xs) = true → isStrictSorted xs = true
  | _, [], _ => rfl
  | _, _ :: _, hs => by
    simp only [isStrictSorted, Bool.and_eq_true] at hs
    exact hs.2

private lemma checkP1800_ok : checkPrimeList89 primes1800 37 1800 = true := by decide +kernel
private lemma checkPM1_ok : checkPrimeListM1 primesM1 37 7650 = true := by decide +kernel
private lemma primes1800_sorted : isStrictSorted primes1800 = true := by decide +kernel
private lemma primes1800_le : primes1800.all (fun x => decide (x ≤ 1800)) = true := by decide +kernel
private lemma primes1800_ge37 : primes1800.all (fun x => decide (37 ≤ x)) = true := by decide +kernel
private lemma primesM1_sorted : isStrictSorted primesM1 = true := by decide +kernel
private lemma primesM1_le : primesM1.all (fun x => decide (x ≤ 7650)) = true := by decide +kernel

/- ### Part 5: Flat certified checker for E < 7 across all 3 conjuncts -/

private def checkE10 (M sM p10 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | k + 1, pe, se =>
    if LIM ≤ M * pe then true
    else
      let n := M * pe
      let sn := sM * se
      if sn ≤ 2 * n || 7 ≤ sn - 2 * n then
        checkE10 M sM p10 k (pe * p10) (se * p10 + 1)
      else false

private def checkM (M sM p9 : ℕ) : Bool :=
  if 2 * M ≤ sM then true
  else
    let delta := 2 * M - sM
    if sM ≤ delta * (p9 + 1) then true
    else if delta < 7 || sM % delta < 7 then false
    else
      let p10 := sM / delta + 1
      if p10 < p9 + 2 || LIM ≤ M * (p10 * p10) then true
      else checkE10 M sM p10 6 (p10 * p10) (p10 * p10 + p10 + 1)

private def loopP9E1 (m8 s8 d8 lim8 lo hi p5 p6 p7 p8 : ℕ) : List ℕ → Bool
  | [] =>
    let b := max lo 7651
    hi < b || lim8 < b * (b + 2)
  | p9 :: rest =>
    if p9 < lo then loopP9E1 m8 s8 d8 lim8 lo hi p5 p6 p7 p8 rest
    else if hi < p9 || lim8 < p9 * (p9 + 2) then true
    else
      let se := p9 + 1
      let bad := se % 7 == 0 || se % 11 == 0 || se % 17 == 0 ||
                 se % p5 == 0 || se % p6 == 0 || se % p7 == 0 || se % p8 == 0
      let ok :=
        if bad then true
        else
          let delta := d8 * p9 - s8
          let sM := s8 * se
          if delta < 7 || sM % delta < 7 then false
          else if lim8 < p9 * (p9 + 2) * (p9 + 2) then true
          else
            let p10 := sM / delta + 1
            if p10 < p9 + 2 || lim8 < p9 * p10 * p10 then true
            else checkE10 (m8 * p9) sM p10 6 (p10 * p10) (p10 * p10 + p10 + 1)
      if ok then loopP9E1 m8 s8 d8 lim8 lo hi p5 p6 p7 p8 rest else false

private def loopE9Ge2 (m8 s8 lim9 p5 p6 p7 p8 p9 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | k + 1, pe, se =>
    if lim9 < pe then true
    else
      let bad := se % 3 == 0 || se % 7 == 0 || se % 11 == 0 || se % 17 == 0 ||
                 se % p5 == 0 || se % p6 == 0 || se % p7 == 0 || se % p8 == 0
      let ok := if bad then true else checkM (m8 * pe) (s8 * se) p9
      if ok then loopE9Ge2 m8 s8 lim9 p5 p6 p7 p8 p9 k (pe * p9) (se * p9 + 1) else false

private def loopP9Ge2 (m8 s8 d8 lim8 p5 p6 p7 p8 : ℕ) : List ℕ → Bool
  | [] => lim8 < 1801 * 1801 * 1803 || s8 * (2 * 1801 + 1) ≤ d8 * (1801 * 1801 - 1)
  | p9 :: rest =>
    if lim8 < p9 * p9 * (p9 + 2) || s8 * (2 * p9 + 1) ≤ d8 * (p9 * p9 - 1) then true
    else
      let lim9 := (LIM - 1) / (m8 * (p9 + 2))
      let ok := if lim9 < p9 * p9 then true
                else loopE9Ge2 m8 s8 lim9 p5 p6 p7 p8 p9 6 (p9 * p9) (p9 * p9 + p9 + 1)
      if ok then loopP9Ge2 m8 s8 d8 lim8 p5 p6 p7 p8 rest else false

private def checkM8 (m8 s8 p5 p6 p7 p8 : ℕ) (rest8 : List ℕ) (has3 : Bool) : Bool :=
  if 2 * m8 ≤ s8 then true
  else if !has3 then false
  else
    let d8 := 2 * m8 - s8
    let lim8 := (LIM - 1) / m8
    let lo := max (p8 + 2) (s8 / d8 + 1)
    let hi := (2 * s8 - 1) / d8
    let ok1 := if hi < lo || lim8 < lo * (lo + 2) then true
               else loopP9E1 m8 s8 d8 lim8 lo hi p5 p6 p7 p8 primesM1
    if ok1 then loopP9Ge2 m8 s8 d8 lim8 p5 p6 p7 p8 rest8 else false

private def loopE8 (m7 s7 lim7 p5 p6 p7 p8 : ℕ) (has3 : Bool) (rest8 : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | k + 1, pe, se =>
    if lim7 < pe * ((p8 + 2) * (p8 + 4)) then true
    else
      let bad := (if has3 then se % 3 == 0 else se % 9 == 0) ||
                 se % 7 == 0 || se % 11 == 0 || se % 17 == 0 ||
                 se % p5 == 0 || se % p6 == 0 || se % p7 == 0
      let ok := if bad then true else checkM8 (m7 * pe) (s7 * se) p5 p6 p7 p8 rest8 (has3 || se % 3 == 0)
      if ok then loopE8 m7 s7 lim7 p5 p6 p7 p8 has3 rest8 k (pe * p8) (se * p8 + 1) else false

private def loopP8 (m7 s7 lim7 lo p5 p6 p7 : ℕ) (has3 : Bool) : List ℕ → Bool
  | [] =>
    let b := max lo 1801
    lim7 < b * (b + 2) * (b + 4) || s7 * (b * (b + 2) * (b + 4)) ≤ 2 * m7 * ((b - 1) * (b + 1) * (b + 3))
  | p8 :: rest =>
    if p8 < lo then loopP8 m7 s7 lim7 lo p5 p6 p7 has3 rest
    else if lim7 < p8 * (p8 + 2) * (p8 + 4) ||
            s7 * (p8 * (p8 + 2) * (p8 + 4)) ≤ 2 * m7 * ((p8 - 1) * (p8 + 1) * (p8 + 3)) then true
    else
      let ok :=
        if has3 && p8 % 3 == 2 then
          if lim7 < p8 * p8 * ((p8 + 2) * (p8 + 4)) then true
          else loopE8 m7 s7 lim7 p5 p6 p7 p8 has3 rest 6 (p8 * p8) (p8 * p8 + p8 + 1)
        else
          loopE8 m7 s7 lim7 p5 p6 p7 p8 has3 rest 8 p8 (p8 + 1)
      if ok then loopP8 m7 s7 lim7 lo p5 p6 p7 has3 rest else false

private def checkM7 (m7 s7 p5 p6 p7 : ℕ) (rest7 : List ℕ) (has3 : Bool) : Bool :=
  if 2 * m7 ≤ s7 then true
  else
    let d7 := 2 * m7 - s7
    let lim7 := (LIM - 1) / m7
    let lo := max (p7 + 2) (s7 / d7 + 1)
    if lim7 < lo * (lo + 2) * (lo + 4) then true
    else loopP8 m7 s7 lim7 lo p5 p6 p7 has3 rest7

private def loopE7 (m6 s6 lim6 p5 p6 p7 : ℕ) (has3 : Bool) (rest7 : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | k + 1, pe, se =>
    if lim6 < pe * ((p7 + 2) * (p7 + 4) * (p7 + 6)) then true
    else
      let bad := (if has3 then se % 3 == 0 else se % 9 == 0) ||
                 se % 7 == 0 || se % 11 == 0 || se % 17 == 0 || se % p5 == 0 || se % p6 == 0
      let ok := if bad then true else checkM7 (m6 * pe) (s6 * se) p5 p6 p7 rest7 (has3 || se % 3 == 0)
      if ok then loopE7 m6 s6 lim6 p5 p6 p7 has3 rest7 k (pe * p7) (se * p7 + 1) else false

private def loopP7 (m6 s6 lim6 lo p5 p6 : ℕ) (has3 : Bool) : List ℕ → Bool
  | [] =>
    let b := max lo 1801
    lim6 < b * (b + 2) * (b + 4) * (b + 6) ||
    s6 * (b * (b + 2) * (b + 4) * (b + 6)) ≤ 2 * m6 * ((b - 1) * (b + 1) * (b + 3) * (b + 5))
  | p7 :: rest =>
    if p7 < lo then loopP7 m6 s6 lim6 lo p5 p6 has3 rest
    else if lim6 < p7 * (p7 + 2) * (p7 + 4) * (p7 + 6) ||
            s6 * (p7 * (p7 + 2) * (p7 + 4) * (p7 + 6)) ≤
            2 * m6 * ((p7 - 1) * (p7 + 1) * (p7 + 3) * (p7 + 5)) then true
    else
      let ok :=
        if has3 && p7 % 3 == 2 then
          if lim6 < p7 * p7 * ((p7 + 2) * (p7 + 4) * (p7 + 6)) then true
          else loopE7 m6 s6 lim6 p5 p6 p7 has3 rest 6 (p7 * p7) (p7 * p7 + p7 + 1)
        else
          loopE7 m6 s6 lim6 p5 p6 p7 has3 rest 8 p7 (p7 + 1)
      if ok then loopP7 m6 s6 lim6 lo p5 p6 has3 rest else false

private def checkM6 (m6 s6 p5 p6 : ℕ) (rest6 : List ℕ) (has3 : Bool) : Bool :=
  if 2 * m6 ≤ s6 then true
  else
    let d6 := 2 * m6 - s6
    let lim6 := (LIM - 1) / m6
    let lo := max (p6 + 2) (s6 / d6 + 1)
    if lim6 < lo * (lo + 2) * (lo + 4) * (lo + 6) then true
    else loopP7 m6 s6 lim6 lo p5 p6 has3 rest6

private def loopE6 (m5 s5 lim5 p5 p6 : ℕ) (has3 : Bool) (rest6 : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | k + 1, pe, se =>
    if lim5 < pe * ((p6 + 2) * (p6 + 4) * (p6 + 6) * (p6 + 8)) then true
    else
      let bad := (if has3 then se % 3 == 0 else se % 9 == 0) ||
                 se % 7 == 0 || se % 11 == 0 || se % 17 == 0 || se % p5 == 0
      let ok := if bad then true else checkM6 (m5 * pe) (s5 * se) p5 p6 rest6 (has3 || se % 3 == 0)
      if ok then loopE6 m5 s5 lim5 p5 p6 has3 rest6 k (pe * p6) (se * p6 + 1) else false

private def loopP6 (m5 s5 lim5 lo p5 : ℕ) (has3 : Bool) : List ℕ → Bool
  | [] =>
    let b := max lo 1801
    lim5 < b * (b + 2) * (b + 4) * (b + 6) * (b + 8) ||
    s5 * (b * (b + 2) * (b + 4) * (b + 6) * (b + 8)) ≤
    2 * m5 * ((b - 1) * (b + 1) * (b + 3) * (b + 5) * (b + 7))
  | p6 :: rest =>
    if p6 < lo then loopP6 m5 s5 lim5 lo p5 has3 rest
    else if lim5 < p6 * (p6 + 2) * (p6 + 4) * (p6 + 6) * (p6 + 8) ||
            s5 * (p6 * (p6 + 2) * (p6 + 4) * (p6 + 6) * (p6 + 8)) ≤
            2 * m5 * ((p6 - 1) * (p6 + 1) * (p6 + 3) * (p6 + 5) * (p6 + 7)) then true
    else
      let ok :=
        if has3 && p6 % 3 == 2 then
          if lim5 < p6 * p6 * ((p6 + 2) * (p6 + 4) * (p6 + 6) * (p6 + 8)) then true
          else loopE6 m5 s5 lim5 p5 p6 has3 rest 6 (p6 * p6) (p6 * p6 + p6 + 1)
        else
          loopE6 m5 s5 lim5 p5 p6 has3 rest 8 p6 (p6 + 1)
      if ok then loopP6 m5 s5 lim5 lo p5 has3 rest else false

private def checkM5 (m5 s5 p5 p6Min : ℕ) (rest5 : List ℕ) (has3 : Bool) : Bool :=
  if 2 * m5 ≤ s5 then true
  else
    let d5 := 2 * m5 - s5
    let lim5 := (LIM - 1) / m5
    let lo := max p6Min (s5 / d5 + 1)
    if lim5 < lo * (lo + 2) * (lo + 4) * (lo + 6) * (lo + 8) then true
    else loopP6 m5 s5 lim5 lo p5 has3 rest5

private def loopE5 (m4 s4 lim4 p5 : ℕ) (has3 : Bool) (rest5 : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | k + 1, pe, se =>
    if lim4 < pe * ((p5 + 2) * (p5 + 4) * (p5 + 6) * (p5 + 8) * (p5 + 10)) then true
    else
      let bad := (if has3 then se % 3 == 0 else se % 9 == 0) ||
                 se % 7 == 0 || se % 11 == 0 || se % 17 == 0
      let ok := if bad then true else checkM5 (m4 * pe) (s4 * se) p5 (p5 + 2) rest5 (has3 || se % 3 == 0)
      if ok then loopE5 m4 s4 lim4 p5 has3 rest5 k (pe * p5) (se * p5 + 1) else false

private def loopP5 (m4 s4 lim4 lo : ℕ) (has3 : Bool) : List ℕ → Bool
  | [] =>
    let b := max lo 1801
    lim4 < b * (b + 2) * (b + 4) * (b + 6) * (b + 8) * (b + 10) ||
    s4 * (b * (b + 2) * (b + 4) * (b + 6) * (b + 8) * (b + 10)) ≤
    2 * m4 * ((b - 1) * (b + 1) * (b + 3) * (b + 5) * (b + 7) * (b + 9))
  | p5 :: rest =>
    if p5 < lo then loopP5 m4 s4 lim4 lo has3 rest
    else if lim4 < p5 * (p5 + 2) * (p5 + 4) * (p5 + 6) * (p5 + 8) * (p5 + 10) ||
            s4 * (p5 * (p5 + 2) * (p5 + 4) * (p5 + 6) * (p5 + 8) * (p5 + 10)) ≤
            2 * m4 * ((p5 - 1) * (p5 + 1) * (p5 + 3) * (p5 + 5) * (p5 + 7) * (p5 + 9)) then true
    else
      let ok :=
        if has3 && p5 % 3 == 2 then
          if lim4 < p5 * p5 * ((p5 + 2) * (p5 + 4) * (p5 + 6) * (p5 + 8) * (p5 + 10)) then true
          else loopE5 m4 s4 lim4 p5 has3 rest 6 (p5 * p5) (p5 * p5 + p5 + 1)
        else
          loopE5 m4 s4 lim4 p5 has3 rest 8 p5 (p5 + 1)
      if ok then loopP5 m4 s4 lim4 lo has3 rest else false

private def checkM4C2 (m4 s4 : ℕ) (has3 : Bool) : Bool :=
  if 2 * m4 ≤ s4 then true
  else
    let d4 := 2 * m4 - s4
    let lim4 := (LIM - 1) / m4
    let lo := max 41 (s4 / d4 + 1)
    if lim4 < lo * (lo + 2) * (lo + 4) * (lo + 6) * (lo + 8) * (lo + 10) then true
    else loopP5 m4 s4 lim4 lo has3 primes1800

private def loopOuter (p remMin curM curS : ℕ) (has3 : Bool) (f : ℕ → ℕ → Bool → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | k + 1, pe, se =>
    if LIM ≤ curM * pe * remMin then true
    else
      let bad := (if has3 then se % 3 == 0 else se % 9 == 0) ||
                 se % 7 == 0 || se % 11 == 0 || se % 17 == 0
      let ok := if bad then true else f (curM * pe) (curS * se) (has3 || se % 3 == 0)
      if ok then loopOuter p remMin curM curS has3 f k (pe * p) (se * p + 1) else false

private def checkConj1 : Bool :=
  loopOuter 7 (11 * 289 * 31 * 37 * 41 * 43 * 47 * 53) 9 13 false (fun m2 s2 h2 =>
    loopOuter 11 (289 * 31 * 37 * 41 * 43 * 47 * 53) m2 s2 h2 (fun m3 s3 h3 =>
      loopOuter 17 (31 * 37 * 41 * 43 * 47 * 53) m3 s3 h3 (fun m4 s4 h4 =>
        if 2 * m4 ≤ s4 then true
        else loopOuter 31 (37 * 41 * 43 * 47 * 53) m4 s4 h4
          (fun m5 s5 h5 => checkM5 m5 s5 31 37 primes1800 h5) 8 31 32)
      8 289 307)
    10 11 12)
  12 7 8

private def checkConj2 : Bool :=
  loopOuter 7 (11 * 289 * 41 * 43 * 47 * 53 * 59 * 61) 9 13 false (fun m2 s2 h2 =>
    loopOuter 11 (289 * 41 * 43 * 47 * 53 * 59 * 61) m2 s2 h2 (fun m3 s3 h3 =>
      loopOuter 17 (41 * 43 * 47 * 53 * 59 * 61) m3 s3 h3 checkM4C2 8 289 307)
    10 11 12)
  12 7 8

private def checkConj3 : Bool :=
  loopOuter 11 (289 * 37 * 107 * 109 * 113 * 127 * 131) 63 104 false (fun m3 s3 h3 =>
    if 2 * (m3 * 289) ≤ s3 * 307 then true
    else loopOuter 37 (107 * 109 * 113 * 127 * 131) (m3 * 289) (s3 * 307) h3
      (fun m5 s5 h5 => checkM5 m5 s5 37 107 primes1800 h5) 8 37 38)
  10 11 12

private lemma checkConj3_ok : checkConj3 = true := by decide +kernel
private lemma checkConj2_ok : checkConj2 = true := by decide +kernel
private lemma checkConj1_ok : checkConj1 = true := by decide +kernel

/- ### Part 6: Soundness proofs for the certified checker -/

private lemma div_lim_lt_iff {A B : ℕ} (hA : 0 < A) : (LIM - 1) / A < B ↔ LIM ≤ A * B := by
  rw [Nat.div_lt_iff_lt_mul hA, mul_comm]
  have : 0 < LIM := by decide
  omega

private lemma bad3_false {curS se : ℕ} {has3 : Bool}
    (hhas3 : has3 = true ↔ 3 ∣ curS) (hnot9 : ¬ 9 ∣ curS * se) :
    (if has3 then se % 3 == 0 else se % 9 == 0) = false := by
  cases h : has3
  · simp only [Bool.false_eq_true, ↓reduceIte, beq_eq_false_iff_ne]
    intro hmod
    exact hnot9 (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hmod) curS)
  · simp only [↓reduceIte, beq_eq_false_iff_ne]
    intro hmod
    rcases hhas3.mp h with ⟨x, hx⟩
    rcases Nat.dvd_of_mod_eq_zero hmod with ⟨y, hy⟩
    exact hnot9 ⟨x * y, by rw [hx, hy]; ring⟩

private lemma has3_step {curS se : ℕ} {has3 : Bool} (hhas3 : has3 = true ↔ 3 ∣ curS) :
    (has3 || se % 3 == 0) = true ↔ 3 ∣ curS * se := by
  rw [Bool.or_eq_true, beq_iff_eq, hhas3, Nat.Prime.dvd_mul (by decide : Nat.Prime 3)]
  simp only [Nat.dvd_iff_mod_eq_zero]

private lemma def_jump_le {m s p : ℕ} (hdef_m : s < 2 * m) (hdef_mp : s * (p + 1) < 2 * (m * p)) :
    s / (2 * m - s) + 1 ≤ p := by
  set d := 2 * m - s
  have hd_pos : 0 < d := by omega
  have h1 : s * p + d * p = 2 * (m * p) := by
    have : (s + d) * p = (2 * m) * p := by dsimp [d]; rw [Nat.add_sub_of_le (le_of_lt hdef_m)]
    linarith
  have h2 : s * (p + 1) = s * p + s := by ring
  have hlt : s < p * d := by rw [mul_comm]; omega
  have hdiv : s / d < p := (Nat.div_lt_iff_lt_mul hd_pos).mpr hlt
  omega

private lemma checkE10_sound {M sM p10 : ℕ} (hp10 : 1 ≤ p10) :
    ∀ k e0,
      checkE10 M sM p10 k (p10 ^ e0) (powSum p10 e0) = true →
      ∀ e, e0 ≤ e → M * p10 ^ e < LIM → 2 * (M * p10 ^ e) < sM * powSum p10 e →
        7 ≤ sM * powSum p10 e - 2 * (M * p10 ^ e)
  | 0, _, h => by simp [checkE10] at h
  | k + 1, e0, h => by
    intro e he hlt hab
    simp only [checkE10] at h
    by_cases hstop : LIM ≤ M * p10 ^ e0
    · have hpow : p10 ^ e0 ≤ p10 ^ e := Nat.pow_le_pow_right hp10 he
      have : M * p10 ^ e0 ≤ M * p10 ^ e := Nat.mul_le_mul_left M hpow
      omega
    · rw [if_neg hstop] at h
      by_cases hcond : (sM * powSum p10 e0 ≤ 2 * (M * p10 ^ e0) ||
          7 ≤ sM * powSum p10 e0 - 2 * (M * p10 ^ e0)) = true
      · rw [if_pos hcond] at h
        by_cases heq : e = e0
        · subst heq
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hcond
          rcases hcond with hle | h7
          · omega
          · exact h7
        · have h2 : checkE10 M sM p10 k (p10 ^ (e0 + 1)) (powSum p10 (e0 + 1)) = true := by
            simpa [pow_succ, powSum] using h
          exact checkE10_sound hp10 k (e0 + 1) h2 e (by omega) hlt hab
      · rw [if_neg hcond] at h; simp at h

private lemma unique_p10_of_ge2 {M sM p10 e10 : ℕ}
    (hsM7 : 7 ≤ sM) (hdef : sM < 2 * M) (hp10 : p10.Prime) (he10 : 2 ≤ e10)
    (hab : 2 * (M * p10 ^ e10) < sM * powSum p10 e10)
    (hE : sM * powSum p10 e10 - 2 * (M * p10 ^ e10) < 7) :
    p10 = sM / (2 * M - sM) + 1 := by
  set delta := 2 * M - sM
  have hdp : sM < delta * p10 := by
    by_contra! hle
    obtain ⟨k, rfl⟩ : ∃ k, e10 = k + 2 := ⟨e10 - 2, by omega⟩
    rw [powSum_add_two] at hE
    have h2M : 2 * M = sM + delta := by dsimp [delta]; omega
    have h1 : 2 * (M * p10 ^ (k + 2)) = sM * p10 ^ (k + 2) + (delta * p10) * p10 ^ (k + 1) := by
      calc 2 * (M * p10 ^ (k + 2)) = (2 * M) * p10 ^ (k + 2) := by ring
        _ = (sM + delta) * p10 ^ (k + 2) := by rw [h2M]
        _ = sM * p10 ^ (k + 2) + (delta * p10) * p10 ^ (k + 1) := by ring
    have h2 : (delta * p10) * p10 ^ (k + 1) ≤ sM * p10 ^ (k + 1) := Nat.mul_le_mul_right _ hle
    have h3 : sM ≤ sM * powSum p10 k := Nat.le_mul_of_pos_right sM (powSum_pos p10 k)
    have h4 : sM * (p10 ^ (k + 2) + p10 ^ (k + 1) + powSum p10 k) =
        sM * p10 ^ (k + 2) + sM * p10 ^ (k + 1) + sM * powSum p10 k := by ring
    omega
  have hr10 := powSum_mul_pred_lt p10 e10 hp10.two_le
  have hdp_lo : delta * (p10 - 1) < sM := by
    have hsM_pos : 0 < sM := by omega
    have hmul : 2 * (M * p10 ^ e10) * (p10 - 1) < sM * (p10 * p10 ^ e10) := by
      calc 2 * (M * p10 ^ e10) * (p10 - 1)
          < sM * powSum p10 e10 * (p10 - 1) := Nat.mul_lt_mul_of_pos_right hab (by have := hp10.two_le; omega)
        _ = sM * (powSum p10 e10 * (p10 - 1)) := by ring
        _ < sM * (p10 * p10 ^ e10) := Nat.mul_lt_mul_of_pos_left hr10 hsM_pos
    have hmul' : (2 * M * (p10 - 1)) * p10 ^ e10 < (sM * p10) * p10 ^ e10 := by
      convert hmul using 1 <;> ring
    have hlt' : 2 * M * (p10 - 1) < sM * p10 := Nat.lt_of_mul_lt_mul_right hmul'
    have h1 : sM * (p10 - 1) + delta * (p10 - 1) = 2 * M * (p10 - 1) := by
      rw [← add_mul]; dsimp [delta]; rw [Nat.add_sub_of_le (le_of_lt hdef)]
    have h2 : sM * (p10 - 1) + sM = sM * p10 := by
      cases p10 with | zero => have := hp10.two_le; omega | succ m => simp [Nat.mul_succ]
    omega
  have hdelta_pos : 0 < delta := by omega
  have hlo : p10 - 1 ≤ sM / delta := (Nat.le_div_iff_mul_le hdelta_pos).mpr (by rw [mul_comm]; omega)
  have hhi : sM / delta < p10 := (Nat.div_lt_iff_lt_mul hdelta_pos).mpr (by rw [mul_comm]; exact hdp)
  have := hp10.two_le
  omega

private lemma checkM_sound {M sM p9 p10 e10 : ℕ}
    (hchk : checkM M sM p9 = true)
    (hsM7 : 7 ≤ sM) (hdef : sM < 2 * M) (hp10 : p10.Prime)
    (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hlt : M * p10 ^ e10 < LIM) (hab : 2 * (M * p10 ^ e10) < sM * powSum p10 e10) :
    7 ≤ sM * powSum p10 e10 - 2 * (M * p10 ^ e10) := by
  simp only [checkM] at hchk
  rw [if_neg (by omega : ¬ 2 * M ≤ sM)] at hchk
  set delta := 2 * M - sM
  by_cases hsmall : sM ≤ delta * (p9 + 1)
  · have hsp : sM * (p9 + 2) ≤ 2 * M * (p9 + 1) := by
      have : sM * (p9 + 1) + delta * (p9 + 1) = 2 * M * (p9 + 1) := by
        rw [← add_mul]; dsimp [delta]; rw [Nat.add_sub_of_le (le_of_lt hdef)]
      have : sM * (p9 + 1) + sM = sM * (p9 + 2) := by ring
      omega
    have hr10 := powSum_ratio_le (e := e10) hp10 (by omega : 2 ≤ p9 + 2) h910
    have hcontra : sM * powSum p10 e10 * (p9 + 1) ≤ 2 * (M * p10 ^ e10) * (p9 + 1) := by
      calc sM * powSum p10 e10 * (p9 + 1) = sM * (powSum p10 e10 * ((p9 + 2) - 1)) := by simp; ring
        _ ≤ sM * (p10 ^ e10 * (p9 + 2)) := Nat.mul_le_mul_left sM hr10
        _ = (sM * (p9 + 2)) * p10 ^ e10 := by ring
        _ ≤ (2 * M * (p9 + 1)) * p10 ^ e10 := Nat.mul_le_mul_right _ hsp
        _ = 2 * (M * p10 ^ e10) * (p9 + 1) := by ring
    have := Nat.le_of_mul_le_mul_right hcontra (by omega)
    omega
  · rw [if_neg hsmall] at hchk
    by_cases hbad : (delta < 7 || sM % delta < 7) = true
    · rw [if_pos hbad] at hchk; simp at hchk
    · rw [if_neg hbad] at hchk
      have hgood : 7 ≤ delta ∧ 7 ≤ sM % delta := by
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad; omega
      by_cases he1 : e10 = 1
      · subst he1
        have hps1 : powSum p10 1 = p10 + 1 := by simp [powSum]
        rw [hps1, pow_one] at hab ⊢
        set E := sM * (p10 + 1) - 2 * (M * p10)
        have hEq : sM = E + delta * p10 := by
          have h1 : delta * p10 + sM * p10 = 2 * (M * p10) := by
            have : (delta + sM) * p10 = (2 * M) * p10 := by
              dsimp [delta]; rw [Nat.sub_add_cancel (le_of_lt hdef)]
            linarith
          have h2 : sM * (p10 + 1) = sM * p10 + sM := by ring
          omega
        by_contra! hlt7
        have hmod : sM % delta = E := by
          rw [hEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        omega
      · by_contra! hlt7
        have hp10_eq : p10 = sM / delta + 1 := unique_p10_of_ge2 hsM7 hdef hp10 (by omega) hab hlt7
        rw [← hp10_eq] at hchk
        by_cases hstop : (p10 < p9 + 2 || LIM ≤ M * (p10 * p10)) = true
        · simp only [Bool.or_eq_true, decide_eq_true_eq] at hstop
          rcases hstop with hlt910 | hbig
          · omega
          · have hsq : p10 * p10 ≤ p10 ^ e10 := calc p10 * p10 = p10 ^ 2 := (sq p10).symm
              _ ≤ p10 ^ e10 := Nat.pow_le_pow_right hp10.pos (by omega)
            have : M * (p10 * p10) ≤ M * p10 ^ e10 := Nat.mul_le_mul_left M hsq
            omega
        · rw [if_neg hstop] at hchk
          have he10_chk : checkE10 M sM p10 6 (p10 ^ 2) (powSum p10 2) = true := by
            have hps2 : powSum p10 2 = p10 * p10 + p10 + 1 := by simp [powSum]; ring
            simpa [sq, hps2] using hchk
          have := checkE10_sound hp10.pos 6 2 he10_chk e10 (by omega) hlt hab
          omega

private lemma loopP9E1_sound {m8 s8 lo hi p5 p6 p7 p8 p9 p10 e10 : ℕ}
    (hm8_pos : 0 < m8) (hs8_7 : 7 ≤ s8) (hdef8 : s8 < 2 * m8)
    (hlo : lo ≤ p9) (hhi : p9 ≤ hi)
    (_hp9 : p9.Prime) (hdef9 : s8 * (p9 + 1) < 2 * (m8 * p9))
    (hp10 : p10.Prime) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hlt : m8 * p9 * p10 ^ e10 < LIM)
    (hab : 2 * (m8 * p9 * p10 ^ e10) < s8 * (p9 + 1) * powSum p10 e10)
    (hnot7 : ¬ 7 ∣ p9 + 1) (hnot11 : ¬ 11 ∣ p9 + 1) (hnot17 : ¬ 17 ∣ p9 + 1)
    (hnot5 : ¬ p5 ∣ p9 + 1) (hnot6 : ¬ p6 ∣ p9 + 1) (hnotp7 : ¬ p7 ∣ p9 + 1) (hnot8 : ¬ p8 ∣ p9 + 1) :
    ∀ ps : List ℕ, isStrictSorted ps = true → ps.all (fun x => decide (x ≤ 7650)) = true →
      (p9 ∈ ps ∨ 7651 ≤ p9) →
      loopP9E1 m8 s8 (2 * m8 - s8) ((LIM - 1) / m8) lo hi p5 p6 p7 p8 ps = true →
      7 ≤ s8 * (p9 + 1) * powSum p10 e10 - 2 * (m8 * p9 * p10 ^ e10) := by
  set d8 := 2 * m8 - s8
  set lim8 := (LIM - 1) / m8
  have kill_b : ∀ q, q ≤ p9 → ¬ (hi < q ∨ lim8 < q * (q + 2)) := by
    intro q hqp hdisj
    rcases hdisj with hhi_lt | hbig
    · omega
    · rw [div_lim_lt_iff hm8_pos] at hbig
      have hq10 : q + 2 ≤ p10 ^ e10 := calc q + 2 ≤ p10 := by omega
        _ = p10 ^ 1 := (pow_one p10).symm
        _ ≤ p10 ^ e10 := Nat.pow_le_pow_right hp10.pos he10
      have : m8 * (q * (q + 2)) ≤ m8 * p9 * p10 ^ e10 := by
        calc m8 * (q * (q + 2)) = m8 * q * (q + 2) := by ring
          _ ≤ m8 * p9 * p10 ^ e10 := Nat.mul_le_mul (Nat.mul_le_mul_left m8 hqp) hq10
      omega
  intro ps
  induction ps with
  | nil =>
    intro _ _ hmem hchk
    rcases hmem with hnil | hge
    · simp at hnil
    · simp only [loopP9E1, Bool.or_eq_true, decide_eq_true_eq] at hchk
      exact absurd hchk (kill_b (max lo 7651) (max_le hlo hge))
  | cons q rest ih =>
    intro hsort hle hmem hchk
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hle
    simp only [loopP9E1] at hchk
    by_cases hq_lt : q < lo
    · rw [if_pos hq_lt] at hchk
      have hmem' : p9 ∈ rest ∨ 7651 ≤ p9 := by
        rcases hmem with h | h
        · simp only [List.mem_cons] at h
          exact Or.inl (h.resolve_left (by omega))
        · exact Or.inr h
      exact ih (isStrictSorted_tail hsort) hle.2 hmem' hchk
    · rw [if_neg hq_lt] at hchk
      have hq_le : q ≤ p9 := by
        rcases hmem with h | h
        · simp only [List.mem_cons] at h
          rcases h with rfl | hrest
          · exact le_refl _
          · exact le_of_lt (mem_gt_of_isStrictSorted hsort p9 hrest)
        · omega
      by_cases hcut : (hi < q || lim8 < q * (q + 2)) = true
      · simp only [Bool.or_eq_true, decide_eq_true_eq] at hcut
        exact absurd hcut (kill_b q hq_le)
      · rw [if_neg (by simpa using hcut)] at hchk
        by_cases hok : (if (((q + 1) % 7 == 0 || (q + 1) % 11 == 0 || (q + 1) % 17 == 0 ||
              (q + 1) % p5 == 0 || (q + 1) % p6 == 0 || (q + 1) % p7 == 0 || (q + 1) % p8 == 0)) = true
            then true
            else if (d8 * q - s8 < 7 || (s8 * (q + 1)) % (d8 * q - s8) < 7) = true then false
            else if lim8 < q * (q + 2) * (q + 2) then true
            else if (s8 * (q + 1) / (d8 * q - s8) + 1 < q + 2 ||
                lim8 < q * (s8 * (q + 1) / (d8 * q - s8) + 1) * (s8 * (q + 1) / (d8 * q - s8) + 1)) = true
              then true
            else checkE10 (m8 * q) (s8 * (q + 1)) (s8 * (q + 1) / (d8 * q - s8) + 1) 6
              ((s8 * (q + 1) / (d8 * q - s8) + 1) * (s8 * (q + 1) / (d8 * q - s8) + 1))
              ((s8 * (q + 1) / (d8 * q - s8) + 1) * (s8 * (q + 1) / (d8 * q - s8) + 1) +
               (s8 * (q + 1) / (d8 * q - s8) + 1) + 1)) = true
        · rw [if_pos hok] at hchk
          by_cases heq : p9 = q
          · subst heq
            have hbad_f : (((p9 + 1) % 7 == 0 || (p9 + 1) % 11 == 0 || (p9 + 1) % 17 == 0 ||
                (p9 + 1) % p5 == 0 || (p9 + 1) % p6 == 0 || (p9 + 1) % p7 == 0 || (p9 + 1) % p8 == 0)) = false := by
              simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
              exact ⟨⟨⟨⟨⟨⟨fun hm => hnot7 (Nat.dvd_of_mod_eq_zero hm),
                          fun hm => hnot11 (Nat.dvd_of_mod_eq_zero hm)⟩,
                          fun hm => hnot17 (Nat.dvd_of_mod_eq_zero hm)⟩,
                          fun hm => hnot5 (Nat.dvd_of_mod_eq_zero hm)⟩,
                          fun hm => hnot6 (Nat.dvd_of_mod_eq_zero hm)⟩,
                          fun hm => hnotp7 (Nat.dvd_of_mod_eq_zero hm)⟩,
                          fun hm => hnot8 (Nat.dvd_of_mod_eq_zero hm)⟩
            rw [hbad_f] at hok
            simp only [Bool.false_eq_true, ↓reduceIte] at hok
            set M := m8 * p9
            set sM := s8 * (p9 + 1)
            have hdelta_eq : d8 * p9 - s8 = 2 * M - sM := by
              have h2m : 2 * m8 = s8 + d8 := by dsimp [d8]; omega
              have h1 : 2 * M = s8 * p9 + d8 * p9 := by
                calc 2 * M = (2 * m8) * p9 := by dsimp [M]; ring
                  _ = (s8 + d8) * p9 := by rw [h2m]
                  _ = _ := by ring
              have h2 : sM = s8 * p9 + s8 := by dsimp [sM]; ring
              omega
            set delta := 2 * M - sM
            rw [hdelta_eq] at hok
            by_cases hbadm : (delta < 7 || sM % delta < 7) = true
            · rw [if_pos hbadm] at hok; simp at hok
            · rw [if_neg hbadm] at hok
              have hgood : 7 ≤ delta ∧ 7 ≤ sM % delta := by
                simp only [Bool.or_eq_true, decide_eq_true_eq] at hbadm; omega
              by_cases he1 : e10 = 1
              · subst he1
                have hps1 : powSum p10 1 = p10 + 1 := by simp [powSum]
                rw [hps1, pow_one] at hab ⊢
                set E := sM * (p10 + 1) - 2 * (M * p10)
                have hEq : sM = E + delta * p10 := by
                  have h1 : delta * p10 + sM * p10 = 2 * (M * p10) := by
                    have : (delta + sM) * p10 = (2 * M) * p10 := by
                      dsimp [delta]; rw [Nat.sub_add_cancel (le_of_lt hdef9)]
                    linarith
                  have h2 : sM * (p10 + 1) = sM * p10 + sM := by ring
                  omega
                by_contra! hlt7
                have hmod : sM % delta = E := by
                  rw [hEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
                omega
              · by_contra! hlt7
                have hsM7 : 7 ≤ sM := le_trans hs8_7 (Nat.le_mul_of_pos_right s8 (by omega))
                have hp10_eq : p10 = sM / delta + 1 := unique_p10_of_ge2 hsM7 hdef9 hp10 (by omega) hab hlt7
                have hnot_lim : ¬ lim8 < p9 * (p9 + 2) * (p9 + 2) := by
                  rw [div_lim_lt_iff hm8_pos]
                  have hsq : (p9 + 2) * (p9 + 2) ≤ p10 ^ e10 := by
                    calc (p9 + 2) * (p9 + 2) = (p9 + 2) ^ 2 := (sq _).symm
                      _ ≤ p10 ^ 2 := Nat.pow_le_pow_left h910 2
                      _ ≤ p10 ^ e10 := Nat.pow_le_pow_right hp10.pos (by omega)
                  have : m8 * (p9 * (p9 + 2) * (p9 + 2)) ≤ M * p10 ^ e10 := by
                    calc m8 * (p9 * (p9 + 2) * (p9 + 2)) = M * ((p9 + 2) * (p9 + 2)) := by dsimp [M]; ring
                      _ ≤ M * p10 ^ e10 := Nat.mul_le_mul_left _ hsq
                  omega
                rw [if_neg hnot_lim] at hok
                rw [← hp10_eq] at hok
                have hnot_stop : ¬ (p10 < p9 + 2 || lim8 < p9 * p10 * p10) = true := by
                  simp only [Bool.or_eq_true, decide_eq_true_eq]
                  rintro (h1 | h2)
                  · omega
                  · rw [div_lim_lt_iff hm8_pos] at h2
                    have hsq : p10 * p10 ≤ p10 ^ e10 := calc p10 * p10 = p10 ^ 2 := (sq _).symm
                      _ ≤ p10 ^ e10 := Nat.pow_le_pow_right hp10.pos (by omega)
                    have : m8 * (p9 * p10 * p10) ≤ M * p10 ^ e10 := by
                      calc m8 * (p9 * p10 * p10) = M * (p10 * p10) := by dsimp [M]; ring
                        _ ≤ M * p10 ^ e10 := Nat.mul_le_mul_left _ hsq
                    omega
                rw [if_neg hnot_stop] at hok
                have he10_chk : checkE10 M sM p10 6 (p10 ^ 2) (powSum p10 2) = true := by
                  have hps2 : powSum p10 2 = p10 * p10 + p10 + 1 := by simp [powSum]; ring
                  simpa [sq, hps2] using hok
                have := checkE10_sound hp10.pos 6 2 he10_chk e10 (by omega) hlt hab
                omega
          · have hmem' : p9 ∈ rest ∨ 7651 ≤ p9 := by
              rcases hmem with h | h
              · simp only [List.mem_cons] at h
                exact Or.inl (h.resolve_left heq)
              · exact Or.inr h
            exact ih (isStrictSorted_tail hsort) hle.2 hmem' hchk
        · rw [if_neg hok] at hchk; simp at hchk

private lemma loopE9Ge2_sound {m8 s8 lim9 p5 p6 p7 p8 p9 : ℕ} (hp9 : 1 ≤ p9) :
    ∀ k e0,
      loopE9Ge2 m8 s8 lim9 p5 p6 p7 p8 p9 k (p9 ^ e0) (powSum p9 e0) = true →
      ∀ e9, e0 ≤ e9 → p9 ^ e9 ≤ lim9 →
        ¬ 3 ∣ powSum p9 e9 → ¬ 7 ∣ powSum p9 e9 → ¬ 11 ∣ powSum p9 e9 → ¬ 17 ∣ powSum p9 e9 →
        ¬ p5 ∣ powSum p9 e9 → ¬ p6 ∣ powSum p9 e9 → ¬ p7 ∣ powSum p9 e9 → ¬ p8 ∣ powSum p9 e9 →
        checkM (m8 * p9 ^ e9) (s8 * powSum p9 e9) p9 = true
  | 0, _, h => by simp [loopE9Ge2] at h
  | k + 1, e0, h => by
    intro e9 he hle h3 h7 h11 h17 hp5d hp6d hp7d hp8d
    simp only [loopE9Ge2] at h
    by_cases hstop : lim9 < p9 ^ e0
    · have : p9 ^ e0 ≤ p9 ^ e9 := Nat.pow_le_pow_right hp9 he
      omega
    · rw [if_neg hstop] at h
      by_cases hok : (if (powSum p9 e0 % 3 == 0 || powSum p9 e0 % 7 == 0 || powSum p9 e0 % 11 == 0 ||
            powSum p9 e0 % 17 == 0 || powSum p9 e0 % p5 == 0 || powSum p9 e0 % p6 == 0 ||
            powSum p9 e0 % p7 == 0 || powSum p9 e0 % p8 == 0) = true
          then true else checkM (m8 * p9 ^ e0) (s8 * powSum p9 e0) p9) = true
      · rw [if_pos hok] at h
        by_cases heq : e9 = e0
        · subst heq
          have hbad_f : (powSum p9 e9 % 3 == 0 || powSum p9 e9 % 7 == 0 || powSum p9 e9 % 11 == 0 ||
              powSum p9 e9 % 17 == 0 || powSum p9 e9 % p5 == 0 || powSum p9 e9 % p6 == 0 ||
              powSum p9 e9 % p7 == 0 || powSum p9 e9 % p8 == 0) = false := by
            simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
            exact ⟨⟨⟨⟨⟨⟨⟨fun hm => h3 (Nat.dvd_of_mod_eq_zero hm),
                        fun hm => h7 (Nat.dvd_of_mod_eq_zero hm)⟩,
                        fun hm => h11 (Nat.dvd_of_mod_eq_zero hm)⟩,
                        fun hm => h17 (Nat.dvd_of_mod_eq_zero hm)⟩,
                        fun hm => hp5d (Nat.dvd_of_mod_eq_zero hm)⟩,
                        fun hm => hp6d (Nat.dvd_of_mod_eq_zero hm)⟩,
                        fun hm => hp7d (Nat.dvd_of_mod_eq_zero hm)⟩,
                        fun hm => hp8d (Nat.dvd_of_mod_eq_zero hm)⟩
          rw [hbad_f] at hok; simpa using hok
        · have h2 : loopE9Ge2 m8 s8 lim9 p5 p6 p7 p8 p9 k (p9 ^ (e0 + 1)) (powSum p9 (e0 + 1)) = true := by
            simpa [pow_succ, powSum] using h
          exact loopE9Ge2_sound hp9 k (e0 + 1) h2 e9 (by omega) hle h3 h7 h11 h17 hp5d hp6d hp7d hp8d
      · rw [if_neg hok] at h; simp at h

private lemma loopP9Ge2_sound {m8 s8 p5 p6 p7 p8 p9 e9 p10 e10 : ℕ}
    (hm8_pos : 0 < m8) (hs8_7 : 7 ≤ s8) (hdef8 : s8 < 2 * m8)
    (hp9 : p9.Prime) (he9 : 2 ≤ e9)
    (hp10 : p10.Prime) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hdef9 : s8 * powSum p9 e9 < 2 * (m8 * p9 ^ e9))
    (hlt : m8 * p9 ^ e9 * p10 ^ e10 < LIM)
    (hab : 2 * (m8 * p9 ^ e9 * p10 ^ e10) < s8 * powSum p9 e9 * powSum p10 e10)
    (h3 : ¬ 3 ∣ powSum p9 e9) (h7 : ¬ 7 ∣ powSum p9 e9) (h11 : ¬ 11 ∣ powSum p9 e9) (h17 : ¬ 17 ∣ powSum p9 e9)
    (hp5d : ¬ p5 ∣ powSum p9 e9) (hp6d : ¬ p6 ∣ powSum p9 e9) (hp7d : ¬ p7 ∣ powSum p9 e9) (hp8d : ¬ p8 ∣ powSum p9 e9) :
    ∀ ps : List ℕ, isStrictSorted ps = true → ps.all (fun x => decide (x ≤ 1800)) = true →
      ps.all (fun x => decide (37 ≤ x)) = true → (p9 ∈ ps ∨ 1801 ≤ p9) →
      loopP9Ge2 m8 s8 (2 * m8 - s8) ((LIM - 1) / m8) p5 p6 p7 p8 ps = true →
      7 ≤ s8 * powSum p9 e9 * powSum p10 e10 - 2 * (m8 * p9 ^ e9 * p10 ^ e10) := by
  set d8 := 2 * m8 - s8
  set lim8 := (LIM - 1) / m8
  have kill_q : ∀ q, 2 ≤ q → q ≤ p9 →
      ¬ (lim8 < q * q * (q + 2) ∨ s8 * (2 * q + 1) ≤ d8 * (q * q - 1)) := by
    intro q hq2 hqp hdisj
    rcases hdisj with hbig | hab_cut
    · rw [div_lim_lt_iff hm8_pos] at hbig
      have hq9 : q * q ≤ p9 ^ e9 := calc q * q = q ^ 2 := (sq q).symm
        _ ≤ p9 ^ 2 := Nat.pow_le_pow_left hqp 2
        _ ≤ p9 ^ e9 := Nat.pow_le_pow_right hp9.pos he9
      have hq10 : q + 2 ≤ p10 ^ e10 := calc q + 2 ≤ p10 := by omega
        _ = p10 ^ 1 := (pow_one p10).symm
        _ ≤ p10 ^ e10 := Nat.pow_le_pow_right hp10.pos he10
      have : m8 * (q * q * (q + 2)) ≤ m8 * p9 ^ e9 * p10 ^ e10 := by
        calc m8 * (q * q * (q + 2)) = m8 * (q * q) * (q + 2) := by ring
          _ ≤ m8 * p9 ^ e9 * p10 ^ e10 := Nat.mul_le_mul (Nat.mul_le_mul_left m8 hq9) hq10
      omega
    · have hqq : (q - 1) * (q + 1) = q * q - 1 := by
        cases q with
        | zero => omega
        | succ m =>
          have h1 : (m + 1) * (m + 1) = m * (m + 2) + 1 := by ring
          rw [Nat.add_sub_cancel, h1, Nat.add_sub_cancel]
      have hcut : s8 * q * (q + 2) ≤ 2 * m8 * (q - 1) * (q + 1) := by
        have h2m : 2 * m8 = s8 + d8 := by dsimp [d8]; omega
        have h1 : 2 * m8 * (q - 1) * (q + 1) = s8 * (q * q - 1) + d8 * (q * q - 1) := by
          calc 2 * m8 * (q - 1) * (q + 1) = (s8 + d8) * ((q - 1) * (q + 1)) := by rw [h2m]; ring
            _ = (s8 + d8) * (q * q - 1) := by rw [hqq]
            _ = _ := by ring
        have h2 : s8 * q * (q + 2) = s8 * (q * q - 1) + s8 * (2 * q + 1) := by
          have hqeq : q * (q + 2) = (q * q - 1) + (2 * q + 1) := by
            cases q with
            | zero => omega
            | succ m =>
              have hm : (m + 1) * (m + 1) = m * (m + 2) + 1 := by ring
              rw [hm, Nat.add_sub_cancel]; ring
          calc s8 * q * (q + 2) = s8 * (q * (q + 2)) := by ring
            _ = s8 * ((q * q - 1) + (2 * q + 1)) := by rw [hqeq]
            _ = _ := by ring
        omega
      have r9 := powSum_ratio_le (e := e9) hp9 hq2 hqp
      have r10 := powSum_ratio_le (e := e10) hp10 (by omega : 2 ≤ q + 2) (by omega)
      have hc := Nat.mul_le_mul r9 r10
      have hcontra : (s8 * powSum p9 e9 * powSum p10 e10) * ((q - 1) * (q + 1)) ≤
          (2 * (m8 * p9 ^ e9 * p10 ^ e10)) * ((q - 1) * (q + 1)) := by
        calc _ = s8 * ((powSum p9 e9 * (q - 1)) * (powSum p10 e10 * ((q + 2) - 1))) := by simp; ring
          _ ≤ s8 * ((p9 ^ e9 * q) * (p10 ^ e10 * (q + 2))) := Nat.mul_le_mul_left s8 hc
          _ = (s8 * q * (q + 2)) * (p9 ^ e9 * p10 ^ e10) := by ring
          _ ≤ (2 * m8 * (q - 1) * (q + 1)) * (p9 ^ e9 * p10 ^ e10) := Nat.mul_le_mul_right _ hcut
          _ = _ := by ring
      have := Nat.le_of_mul_le_mul_right hcontra (Nat.mul_pos (by omega) (by omega))
      omega
  intro ps
  induction ps with
  | nil =>
    intro _ _ _ hmem hchk
    rcases hmem with hnil | hge
    · simp at hnil
    · simp only [loopP9Ge2, Bool.or_eq_true, decide_eq_true_eq] at hchk
      exact absurd hchk (kill_q 1801 (by decide) hge)
  | cons q rest ih =>
    intro hsort hle hge hmem hchk
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hle hge
    simp only [loopP9Ge2] at hchk
    have hq_le : q ≤ p9 := by
      rcases hmem with h | h
      · simp only [List.mem_cons] at h
        rcases h with rfl | hrest
        · exact le_refl _
        · exact le_of_lt (mem_gt_of_isStrictSorted hsort p9 hrest)
      · omega
    by_cases hcut : (lim8 < q * q * (q + 2) || s8 * (2 * q + 1) ≤ d8 * (q * q - 1)) = true
    · simp only [Bool.or_eq_true, decide_eq_true_eq] at hcut
      exact absurd hcut (kill_q q (by omega) hq_le)
    · rw [if_neg (by simpa using hcut)] at hchk
      set lim9 := (LIM - 1) / (m8 * (q + 2))
      by_cases hok : (if lim9 < q * q then true
          else loopE9Ge2 m8 s8 lim9 p5 p6 p7 p8 q 6 (q * q) (q * q + q + 1)) = true
      · rw [if_pos hok] at hchk
        by_cases heq : p9 = q
        · subst heq
          have hp10_le : p9 + 2 ≤ p10 ^ e10 := calc p9 + 2 ≤ p10 := h910
            _ = p10 ^ 1 := (pow_one p10).symm
            _ ≤ p10 ^ e10 := Nat.pow_le_pow_right hp10.pos he10
          have hlim9_le : p9 ^ e9 ≤ lim9 := by
            have hlt' : m8 * (p9 + 2) * p9 ^ e9 < LIM := by
              calc m8 * (p9 + 2) * p9 ^ e9 = m8 * p9 ^ e9 * (p9 + 2) := by ring
                _ ≤ m8 * p9 ^ e9 * p10 ^ e10 := Nat.mul_le_mul_left _ hp10_le
                _ < LIM := hlt
            have : ¬ lim9 < p9 ^ e9 := by rw [div_lim_lt_iff (Nat.mul_pos hm8_pos (by omega))]; omega
            omega
          have hnot_sq : ¬ lim9 < p9 * p9 := by
            have hsq : p9 * p9 ≤ p9 ^ e9 := calc p9 * p9 = p9 ^ 2 := (sq p9).symm
              _ ≤ p9 ^ e9 := Nat.pow_le_pow_right hp9.pos he9
            omega
          rw [if_neg hnot_sq] at hok
          have hps2 : powSum p9 2 = p9 * p9 + p9 + 1 := by simp [powSum]; ring
          have hM_chk := loopE9Ge2_sound hp9.pos 6 2 (by simpa [sq, hps2] using hok) e9 he9
            hlim9_le h3 h7 h11 h17 hp5d hp6d hp7d hp8d
          have hs9_7 : 7 ≤ s8 * powSum p9 e9 := le_trans hs8_7 (Nat.le_mul_of_pos_right s8 (powSum_pos p9 e9))
          exact checkM_sound hM_chk hs9_7 hdef9 hp10 h910 he10 hlt hab
        · have hmem' : p9 ∈ rest ∨ 1801 ≤ p9 := by
            rcases hmem with h | h
            · simp only [List.mem_cons] at h
              exact Or.inl (h.resolve_left heq)
            · exact Or.inr h
          exact ih (isStrictSorted_tail hsort) hle.2 hge.2 hmem' hchk
      · rw [if_neg hok] at hchk; simp at hchk

private lemma checkM8_sound {m8 s8 p5 p6 p7 p8 p9 e9 p10 e10 : ℕ} {rest8 : List ℕ} {has3 : Bool}
    (hchk : checkM8 m8 s8 p5 p6 p7 p8 rest8 has3 = true)
    (hm8_pos : 0 < m8) (hs8_7 : 7 ≤ s8) (hdef8 : s8 < 2 * m8) (hhas3 : has3 = true ↔ 3 ∣ s8)
    (hsort8 : isStrictSorted rest8 = true) (hle8 : rest8.all (fun x => decide (x ≤ 1800)) = true)
    (hge8 : rest8.all (fun x => decide (37 ≤ x)) = true)
    (hp9 : p9.Prime) (hp9_lo : 37 ≤ p9) (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hp9_mem : p9 ∈ rest8 ∨ 1801 ≤ p9)
    (hdef9_p : s8 * (p9 + 1) < 2 * (m8 * p9))
    (hdef9 : s8 * powSum p9 e9 < 2 * (m8 * p9 ^ e9))
    (hp10 : p10.Prime) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hlt : m8 * p9 ^ e9 * p10 ^ e10 < LIM)
    (hab : 2 * (m8 * p9 ^ e9 * p10 ^ e10) < s8 * powSum p9 e9 * powSum p10 e10)
    (hnot9 : ¬ 9 ∣ s8 * powSum p9 e9)
    (h7 : ¬ 7 ∣ powSum p9 e9) (h11 : ¬ 11 ∣ powSum p9 e9) (h17 : ¬ 17 ∣ powSum p9 e9)
    (hp5d : ¬ p5 ∣ powSum p9 e9) (hp6d : ¬ p6 ∣ powSum p9 e9) (hp7d : ¬ p7 ∣ powSum p9 e9) (hp8d : ¬ p8 ∣ powSum p9 e9) :
    7 ≤ s8 * powSum p9 e9 * powSum p10 e10 - 2 * (m8 * p9 ^ e9 * p10 ^ e10) := by
  simp only [checkM8] at hchk
  rw [if_neg (by omega : ¬ 2 * m8 ≤ s8)] at hchk
  have hh3_true : has3 = true := by
    cases h : has3
    · rw [h] at hchk; simp at hchk
    · rfl
  rw [hh3_true] at hchk
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  have h3s8 : 3 ∣ s8 := hhas3.mp hh3_true
  have h3_ndvd : ¬ 3 ∣ powSum p9 e9 := by
    intro h3p
    rcases h3s8 with ⟨x, hx⟩; rcases h3p with ⟨y, hy⟩
    exact hnot9 ⟨x * y, by rw [hx, hy]; ring⟩
  set d8 := 2 * m8 - s8
  set lim8 := (LIM - 1) / m8
  set lo := max (p8 + 2) (s8 / d8 + 1)
  set hi := (2 * s8 - 1) / d8
  by_cases hok1 : (if (hi < lo || lim8 < lo * (lo + 2)) = true then true
      else loopP9E1 m8 s8 d8 lim8 lo hi p5 p6 p7 p8 primesM1) = true
  · rw [if_pos hok1] at hchk
    by_cases he1 : e9 = 1
    · subst he1
      have hps1 : powSum p9 1 = p9 + 1 := by simp [powSum]
      rw [hps1] at hab h3_ndvd h7 h11 h17 hp5d hp6d hp7d hp8d ⊢
      rw [pow_one] at hab hlt ⊢
      have hlo_le : lo ≤ p9 := max_le h89 (def_jump_le hdef8 hdef9_p)
      have hhi_ge : p9 ≤ hi := by
        have hr10 := powSum_ratio_le (e := e10) hp10 (by omega : 2 ≤ p9 + 2) h910
        have hM_eq : 2 * (m8 * p9) = s8 * (p9 + 1) + (d8 * p9 - s8) := by
          have h2m : 2 * m8 = s8 + d8 := by dsimp [d8]; omega
          have h1 : 2 * (m8 * p9) = s8 * p9 + d8 * p9 := by
            calc 2 * (m8 * p9) = (2 * m8) * p9 := by ring
              _ = (s8 + d8) * p9 := by rw [h2m]
              _ = _ := by ring
          have h2 : s8 * (p9 + 1) = s8 * p9 + s8 := by ring
          omega
        set delta := d8 * p9 - s8
        have hdelta_lt : delta < s8 := by
          by_contra! hle
          have hsp : s8 * (p9 + 1) * (p9 + 2) ≤ 2 * (m8 * p9) * (p9 + 1) := by
            have h1 : s8 * (p9 + 1) * (p9 + 1) + delta * (p9 + 1) = 2 * (m8 * p9) * (p9 + 1) := by
              rw [← add_mul, ← hM_eq]
            have h2 : s8 * (p9 + 1) * (p9 + 2) = s8 * (p9 + 1) * (p9 + 1) + s8 * (p9 + 1) := by ring
            have h3 : s8 * (p9 + 1) ≤ delta * (p9 + 1) := Nat.mul_le_mul_right _ hle
            omega
          have hcontra : s8 * (p9 + 1) * powSum p10 e10 * (p9 + 1) ≤
              2 * (m8 * p9 * p10 ^ e10) * (p9 + 1) := by
            calc s8 * (p9 + 1) * powSum p10 e10 * (p9 + 1)
                = s8 * (p9 + 1) * (powSum p10 e10 * ((p9 + 2) - 1)) := by simp; ring
              _ ≤ s8 * (p9 + 1) * (p10 ^ e10 * (p9 + 2)) := Nat.mul_le_mul_left _ hr10
              _ = (s8 * (p9 + 1) * (p9 + 2)) * p10 ^ e10 := by ring
              _ ≤ (2 * (m8 * p9) * (p9 + 1)) * p10 ^ e10 := Nat.mul_le_mul_right _ hsp
              _ = 2 * (m8 * p9 * p10 ^ e10) * (p9 + 1) := by ring
          have := Nat.le_of_mul_le_mul_right hcontra (by omega)
          omega
        have hd_pos : 0 < d8 := by omega
        have hd_mul : p9 * d8 ≤ 2 * s8 - 1 := by
          have : d8 * p9 < 2 * s8 := by omega
          rw [mul_comm]; omega
        exact (Nat.le_div_iff_mul_le hd_pos).mpr hd_mul
      have hnot_skip : ¬ (hi < lo || lim8 < lo * (lo + 2)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        rintro (h1 | h2)
        · omega
        · rw [div_lim_lt_iff hm8_pos] at h2
          have hq10 : lo + 2 ≤ p10 ^ e10 := calc lo + 2 ≤ p10 := by omega
            _ = p10 ^ 1 := (pow_one p10).symm
            _ ≤ p10 ^ e10 := Nat.pow_le_pow_right hp10.pos he10
          have : m8 * (lo * (lo + 2)) ≤ m8 * p9 * p10 ^ e10 := by
            calc m8 * (lo * (lo + 2)) = m8 * lo * (lo + 2) := by ring
              _ ≤ m8 * p9 * p10 ^ e10 := Nat.mul_le_mul (Nat.mul_le_mul_left m8 hlo_le) hq10
          omega
      rw [if_neg hnot_skip] at hok1
      have hp9_m1 : p9 % 3 = 1 := by
        have hnot0 : p9 % 3 ≠ 0 := by
          intro hm
          have h3dvd : 3 ∣ p9 := Nat.dvd_of_mod_eq_zero hm
          rcases hp9.eq_one_or_self_of_dvd 3 h3dvd with h | h <;> omega
        have hnot2 : p9 % 3 ≠ 2 := fun hm => h3_ndvd (by omega)
        omega
      have hp9_mem1 : p9 ∈ primesM1 ∨ 7651 ≤ p9 := by
        by_cases hle7 : p9 ≤ 7650
        · exact Or.inl (mem_of_checkPrimeListM1 checkPM1_ok hp9 hp9_lo hle7 hp9_m1)
        · exact Or.inr (by omega)
      exact loopP9E1_sound hm8_pos hs8_7 hdef8 hlo_le hhi_ge hp9 hdef9_p hp10 h910 he10 hlt hab
        h7 h11 h17 hp5d hp6d hp7d hp8d primesM1 primesM1_sorted primesM1_le hp9_mem1 hok1
    · exact loopP9Ge2_sound hm8_pos hs8_7 hdef8 hp9 (by omega) hp10 h910 he10 hdef9 hlt hab
        h3_ndvd h7 h11 h17 hp5d hp6d hp7d hp8d rest8 hsort8 hle8 hge8 hp9_mem hchk
  · rw [if_neg hok1] at hchk; simp at hchk

private lemma loopE8_sound {m7 s7 lim7 p5 p6 p7 p8 : ℕ} {has3 : Bool} {rest8 : List ℕ}
    (hp8 : 1 ≤ p8) (hhas3 : has3 = true ↔ 3 ∣ s7) :
    ∀ k e0,
      loopE8 m7 s7 lim7 p5 p6 p7 p8 has3 rest8 k (p8 ^ e0) (powSum p8 e0) = true →
      ∀ e8, e0 ≤ e8 → p8 ^ e8 * ((p8 + 2) * (p8 + 4)) ≤ lim7 →
        ¬ 9 ∣ s7 * powSum p8 e8 → ¬ 7 ∣ powSum p8 e8 → ¬ 11 ∣ powSum p8 e8 → ¬ 17 ∣ powSum p8 e8 →
        ¬ p5 ∣ powSum p8 e8 → ¬ p6 ∣ powSum p8 e8 → ¬ p7 ∣ powSum p8 e8 →
        checkM8 (m7 * p8 ^ e8) (s7 * powSum p8 e8) p5 p6 p7 p8 rest8 (has3 || powSum p8 e8 % 3 == 0) = true
  | 0, _, h => by simp [loopE8] at h
  | k + 1, e0, h => by
    intro e8 he hle h9 h7 h11 h17 hp5d hp6d hp7d
    simp only [loopE8] at h
    by_cases hstop : lim7 < p8 ^ e0 * ((p8 + 2) * (p8 + 4))
    · have : p8 ^ e0 * ((p8 + 2) * (p8 + 4)) ≤ p8 ^ e8 * ((p8 + 2) * (p8 + 4)) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp8 he)
      omega
    · rw [if_neg hstop] at h
      by_cases hok : (if ((if has3 then powSum p8 e0 % 3 == 0 else powSum p8 e0 % 9 == 0) ||
            powSum p8 e0 % 7 == 0 || powSum p8 e0 % 11 == 0 || powSum p8 e0 % 17 == 0 ||
            powSum p8 e0 % p5 == 0 || powSum p8 e0 % p6 == 0 || powSum p8 e0 % p7 == 0) = true
          then true
          else checkM8 (m7 * p8 ^ e0) (s7 * powSum p8 e0) p5 p6 p7 p8 rest8 (has3 || powSum p8 e0 % 3 == 0)) = true
      · rw [if_pos hok] at h
        by_cases heq : e8 = e0
        · subst heq
          have hb3 := bad3_false hhas3 h9
          have hbad_f : ((if has3 then powSum p8 e8 % 3 == 0 else powSum p8 e8 % 9 == 0) ||
              powSum p8 e8 % 7 == 0 || powSum p8 e8 % 11 == 0 || powSum p8 e8 % 17 == 0 ||
              powSum p8 e8 % p5 == 0 || powSum p8 e8 % p6 == 0 || powSum p8 e8 % p7 == 0) = false := by
            rw [hb3]
            simp only [Bool.false_or, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
            exact ⟨⟨⟨⟨⟨fun hm => h7 (Nat.dvd_of_mod_eq_zero hm),
                       fun hm => h11 (Nat.dvd_of_mod_eq_zero hm)⟩,
                       fun hm => h17 (Nat.dvd_of_mod_eq_zero hm)⟩,
                       fun hm => hp5d (Nat.dvd_of_mod_eq_zero hm)⟩,
                       fun hm => hp6d (Nat.dvd_of_mod_eq_zero hm)⟩,
                       fun hm => hp7d (Nat.dvd_of_mod_eq_zero hm)⟩
          rw [hbad_f] at hok; simpa using hok
        · have h2 : loopE8 m7 s7 lim7 p5 p6 p7 p8 has3 rest8 k (p8 ^ (e0 + 1)) (powSum p8 (e0 + 1)) = true := by
            simpa [pow_succ, powSum] using h
          exact loopE8_sound hp8 hhas3 k (e0 + 1) h2 e8 (by omega) hle h9 h7 h11 h17 hp5d hp6d hp7d
      · rw [if_neg hok] at h; simp at h

private lemma ge2_of_has3_mod2 {s p e : ℕ} {has3 : Bool}
    (hhas3 : has3 = true ↔ 3 ∣ s) (h32 : (has3 && p % 3 == 2) = true)
    (he : 1 ≤ e) (hnot9 : ¬ 9 ∣ s * powSum p e) : 2 ≤ e := by
  simp only [Bool.and_eq_true, beq_iff_eq] at h32
  by_contra! hlt
  have he1 : e = 1 := by omega
  subst he1
  rcases hhas3.mp h32.1 with ⟨x, hx⟩
  have h3p : 3 ∣ powSum p 1 := by simp [powSum]; omega
  rcases h3p with ⟨y, hy⟩
  exact hnot9 ⟨x * y, by rw [hx, hy]; ring⟩

private lemma loopP8_sound {m7 s7 lo p5 p6 p7 p8 e8 p9 e9 p10 e10 : ℕ} {has3 : Bool}
    (hm7_pos : 0 < m7) (hhas3 : has3 = true ↔ 3 ∣ s7) (hlo : lo ≤ p8)
    (hp8 : p8.Prime) (he8 : 1 ≤ e8)
    (hp9 : p9.Prime) (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hp10 : p10.Prime) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hlt : m7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIM)
    (hab : 2 * (m7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) < s7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10)
    (h9 : ¬ 9 ∣ s7 * powSum p8 e8) (h7 : ¬ 7 ∣ powSum p8 e8) (h11 : ¬ 11 ∣ powSum p8 e8)
    (h17 : ¬ 17 ∣ powSum p8 e8) (hp5d : ¬ p5 ∣ powSum p8 e8) (hp6d : ¬ p6 ∣ powSum p8 e8)
    (hp7d : ¬ p7 ∣ powSum p8 e8) :
    ∀ ps : List ℕ, isStrictSorted ps = true → ps.all (fun x => decide (x ≤ 1800)) = true →
      ps.all (fun x => decide (37 ≤ x)) = true →
      (p8 ∈ ps ∨ 1801 ≤ p8) → (p9 ∈ ps ∨ 1801 ≤ p9) →
      loopP8 m7 s7 ((LIM - 1) / m7) lo p5 p6 p7 has3 ps = true →
      ∃ rest8 : List ℕ, isStrictSorted rest8 = true ∧
        rest8.all (fun x => decide (x ≤ 1800)) = true ∧
        rest8.all (fun x => decide (37 ≤ x)) = true ∧
        (p9 ∈ rest8 ∨ 1801 ≤ p9) ∧
        checkM8 (m7 * p8 ^ e8) (s7 * powSum p8 e8) p5 p6 p7 p8 rest8 (has3 || powSum p8 e8 % 3 == 0) = true := by
  set lim7 := (LIM - 1) / m7
  have hpow : ∀ q e a, 1 ≤ a → a ≤ q → 1 ≤ e → a ≤ q ^ e := fun q e a ha1 ha he =>
    calc a ≤ q := ha
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ e := Nat.pow_le_pow_right (by omega) he
  have kill_q : ∀ q, 2 ≤ q → q ≤ p8 →
      ¬ (lim7 < q * (q + 2) * (q + 4) ∨
         s7 * (q * (q + 2) * (q + 4)) ≤ 2 * m7 * ((q - 1) * (q + 1) * (q + 3))) := by
    intro q hq2 hqp hdisj
    rcases hdisj with hbig | hcut
    · rw [div_lim_lt_iff hm7_pos] at hbig
      have a8 := hpow p8 e8 q (by omega) hqp he8
      have a9 := hpow p9 e9 (q + 2) (by omega) (by omega) he9
      have a10 := hpow p10 e10 (q + 4) (by omega) (by omega) he10
      have : m7 * (q * (q + 2) * (q + 4)) ≤ m7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by
        calc m7 * (q * (q + 2) * (q + 4)) = m7 * q * (q + 2) * (q + 4) := by ring
          _ ≤ m7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left m7 a8) a9) a10
      omega
    · have r8 := powSum_ratio_le (e := e8) hp8 hq2 hqp
      have r9 := powSum_ratio_le (e := e9) hp9 (by omega : 2 ≤ q + 2) (by omega)
      have r10 := powSum_ratio_le (e := e10) hp10 (by omega : 2 ≤ q + 4) (by omega)
      have hc := Nat.mul_le_mul (Nat.mul_le_mul r8 r9) r10
      have hcontra : (s7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) * ((q - 1) * (q + 1) * (q + 3)) ≤
          (2 * (m7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10)) * ((q - 1) * (q + 1) * (q + 3)) := by
        calc _ = s7 * (((powSum p8 e8 * (q - 1)) * (powSum p9 e9 * ((q + 2) - 1))) *
                (powSum p10 e10 * ((q + 4) - 1))) := by simp; ring
          _ ≤ s7 * (((p8 ^ e8 * q) * (p9 ^ e9 * (q + 2))) * (p10 ^ e10 * (q + 4))) := Nat.mul_le_mul_left s7 hc
          _ = (s7 * (q * (q + 2) * (q + 4))) * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by ring
          _ ≤ (2 * m7 * ((q - 1) * (q + 1) * (q + 3))) * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := Nat.mul_le_mul_right _ hcut
          _ = _ := by ring
      have := Nat.le_of_mul_le_mul_right hcontra (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
      omega
  intro ps
  induction ps with
  | nil =>
    intro _ _ _ hmem8 _ hchk
    rcases hmem8 with hnil | hge
    · simp at hnil
    · simp only [loopP8, Bool.or_eq_true, decide_eq_true_eq] at hchk
      exact absurd hchk (kill_q (max lo 1801) (by omega) (max_le hlo hge))
  | cons q rest ih =>
    intro hsort hle hge hmem8 hmem9 hchk
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hle hge
    simp only [loopP8] at hchk
    by_cases hq_lt : q < lo
    · rw [if_pos hq_lt] at hchk
      have hmem8' : p8 ∈ rest ∨ 1801 ≤ p8 := by
        rcases hmem8 with h | h
        · simp only [List.mem_cons] at h; exact Or.inl (h.resolve_left (by omega))
        · exact Or.inr h
      have hmem9' : p9 ∈ rest ∨ 1801 ≤ p9 := by
        rcases hmem9 with h | h
        · simp only [List.mem_cons] at h; exact Or.inl (h.resolve_left (by omega))
        · exact Or.inr h
      exact ih (isStrictSorted_tail hsort) hle.2 hge.2 hmem8' hmem9' hchk
    · rw [if_neg hq_lt] at hchk
      have hq_le : q ≤ p8 := by
        rcases hmem8 with h | h
        · simp only [List.mem_cons] at h
          rcases h with rfl | hrest
          · exact le_refl _
          · exact le_of_lt (mem_gt_of_isStrictSorted hsort p8 hrest)
        · omega
      by_cases hcut : (lim7 < q * (q + 2) * (q + 4) ||
          s7 * (q * (q + 2) * (q + 4)) ≤ 2 * m7 * ((q - 1) * (q + 1) * (q + 3))) = true
      · simp only [Bool.or_eq_true, decide_eq_true_eq] at hcut
        exact absurd hcut (kill_q q (by omega) hq_le)
      · rw [if_neg (by simpa using hcut)] at hchk
        by_cases hok : (if (has3 && q % 3 == 2) = true then
            if lim7 < q * q * ((q + 2) * (q + 4)) then true
            else loopE8 m7 s7 lim7 p5 p6 p7 q has3 rest 6 (q * q) (q * q + q + 1)
          else loopE8 m7 s7 lim7 p5 p6 p7 q has3 rest 8 q (q + 1)) = true
        · rw [if_pos hok] at hchk
          have hmem9' : p9 ∈ rest ∨ 1801 ≤ p9 := by
            rcases hmem9 with h | h
            · simp only [List.mem_cons] at h; exact Or.inl (h.resolve_left (by omega))
            · exact Or.inr h
          by_cases heq : p8 = q
          · subst heq
            have hlim7_le : p8 ^ e8 * ((p8 + 2) * (p8 + 4)) ≤ lim7 := by
              have a9 := hpow p9 e9 (p8 + 2) (by omega) h89 he9
              have a10 := hpow p10 e10 (p8 + 4) (by omega) (by omega) he10
              have hlt' : m7 * (p8 ^ e8 * ((p8 + 2) * (p8 + 4))) < LIM := by
                calc m7 * (p8 ^ e8 * ((p8 + 2) * (p8 + 4))) = m7 * p8 ^ e8 * (p8 + 2) * (p8 + 4) := by ring
                  _ ≤ m7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 :=
                      Nat.mul_le_mul (Nat.mul_le_mul_left _ a9) a10
                  _ < LIM := hlt
              have : ¬ lim7 < p8 ^ e8 * ((p8 + 2) * (p8 + 4)) := by rw [div_lim_lt_iff hm7_pos]; omega
              omega
            refine ⟨rest, isStrictSorted_tail hsort, hle.2, hge.2, hmem9', ?_⟩
            by_cases h32 : (has3 && p8 % 3 == 2) = true
            · rw [if_pos h32] at hok
              have he8_2 := ge2_of_has3_mod2 hhas3 h32 he8 h9
              have hnot_sq : ¬ lim7 < p8 * p8 * ((p8 + 2) * (p8 + 4)) := by
                have hsq : p8 * p8 ≤ p8 ^ e8 := calc p8 * p8 = p8 ^ 2 := (sq p8).symm
                  _ ≤ p8 ^ e8 := Nat.pow_le_pow_right hp8.pos he8_2
                have := Nat.mul_le_mul_right ((p8 + 2) * (p8 + 4)) hsq
                omega
              rw [if_neg hnot_sq] at hok
              have hps2 : powSum p8 2 = p8 * p8 + p8 + 1 := by simp [powSum]; ring
              exact loopE8_sound hp8.pos hhas3 6 2 (by simpa [sq, hps2] using hok) e8 he8_2
                hlim7_le h9 h7 h11 h17 hp5d hp6d hp7d
            · rw [if_neg h32] at hok
              exact loopE8_sound hp8.pos hhas3 8 1 (by simpa [powSum] using hok) e8 he8
                hlim7_le h9 h7 h11 h17 hp5d hp6d hp7d
          · have hmem8' : p8 ∈ rest ∨ 1801 ≤ p8 := by
              rcases hmem8 with h | h
              · simp only [List.mem_cons] at h; exact Or.inl (h.resolve_left heq)
              · exact Or.inr h
            exact ih (isStrictSorted_tail hsort) hle.2 hge.2 hmem8' hmem9' hchk
        · rw [if_neg hok] at hchk; simp at hchk

private lemma checkM7_sound {m7 s7 p5 p6 p7 p8 e8 p9 e9 p10 e10 : ℕ} {rest7 : List ℕ} {has3 : Bool}
    (hchk : checkM7 m7 s7 p5 p6 p7 rest7 has3 = true)
    (hm7_pos : 0 < m7) (hdef7 : s7 < 2 * m7) (hdef8_p : s7 * (p8 + 1) < 2 * (m7 * p8))
    (hhas3 : has3 = true ↔ 3 ∣ s7)
    (hsort7 : isStrictSorted rest7 = true) (hle7 : rest7.all (fun x => decide (x ≤ 1800)) = true)
    (hge7 : rest7.all (fun x => decide (37 ≤ x)) = true)
    (hp8 : p8.Prime) (h78 : p7 + 2 ≤ p8) (he8 : 1 ≤ e8)
    (hp9 : p9.Prime) (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hp10 : p10.Prime) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hp8_mem : p8 ∈ rest7 ∨ 1801 ≤ p8) (hp9_mem : p9 ∈ rest7 ∨ 1801 ≤ p9)
    (hlt : m7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIM)
    (hab : 2 * (m7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) < s7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10)
    (h9 : ¬ 9 ∣ s7 * powSum p8 e8) (h7 : ¬ 7 ∣ powSum p8 e8) (h11 : ¬ 11 ∣ powSum p8 e8)
    (h17 : ¬ 17 ∣ powSum p8 e8) (hp5d : ¬ p5 ∣ powSum p8 e8) (hp6d : ¬ p6 ∣ powSum p8 e8)
    (hp7d : ¬ p7 ∣ powSum p8 e8) :
    ∃ rest8 : List ℕ, isStrictSorted rest8 = true ∧
      rest8.all (fun x => decide (x ≤ 1800)) = true ∧
      rest8.all (fun x => decide (37 ≤ x)) = true ∧
      (p9 ∈ rest8 ∨ 1801 ≤ p9) ∧
      checkM8 (m7 * p8 ^ e8) (s7 * powSum p8 e8) p5 p6 p7 p8 rest8 (has3 || powSum p8 e8 % 3 == 0) = true := by
  simp only [checkM7] at hchk
  rw [if_neg (by omega : ¬ 2 * m7 ≤ s7)] at hchk
  set lo := max (p7 + 2) (s7 / (2 * m7 - s7) + 1)
  have hlo : lo ≤ p8 := max_le h78 (def_jump_le hdef7 hdef8_p)
  have hnot_lim : ¬ (LIM - 1) / m7 < lo * (lo + 2) * (lo + 4) := by
    rw [div_lim_lt_iff hm7_pos]
    have hpow : ∀ q e a, 1 ≤ a → a ≤ q → 1 ≤ e → a ≤ q ^ e := fun q e a ha1 ha he =>
      calc a ≤ q := ha
        _ = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ e := Nat.pow_le_pow_right (by omega) he
    have a8 := hpow p8 e8 lo (by omega) hlo he8
    have a9 := hpow p9 e9 (lo + 2) (by omega) (by omega) he9
    have a10 := hpow p10 e10 (lo + 4) (by omega) (by omega) he10
    have : m7 * (lo * (lo + 2) * (lo + 4)) ≤ m7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by
      calc m7 * (lo * (lo + 2) * (lo + 4)) = m7 * lo * (lo + 2) * (lo + 4) := by ring
        _ ≤ m7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left m7 a8) a9) a10
    omega
  rw [if_neg hnot_lim] at hchk
  exact loopP8_sound hm7_pos hhas3 hlo hp8 he8 hp9 h89 he9 hp10 h910 he10 hlt hab
    h9 h7 h11 h17 hp5d hp6d hp7d rest7 hsort7 hle7 hge7 hp8_mem hp9_mem hchk

private lemma loopE7_sound {m6 s6 lim6 p5 p6 p7 : ℕ} {has3 : Bool} {rest7 : List ℕ}
    (hp7 : 1 ≤ p7) (hhas3 : has3 = true ↔ 3 ∣ s6) :
    ∀ k e0,
      loopE7 m6 s6 lim6 p5 p6 p7 has3 rest7 k (p7 ^ e0) (powSum p7 e0) = true →
      ∀ e7, e0 ≤ e7 → p7 ^ e7 * ((p7 + 2) * (p7 + 4) * (p7 + 6)) ≤ lim6 →
        ¬ 9 ∣ s6 * powSum p7 e7 → ¬ 7 ∣ powSum p7 e7 → ¬ 11 ∣ powSum p7 e7 → ¬ 17 ∣ powSum p7 e7 →
        ¬ p5 ∣ powSum p7 e7 → ¬ p6 ∣ powSum p7 e7 →
        checkM7 (m6 * p7 ^ e7) (s6 * powSum p7 e7) p5 p6 p7 rest7 (has3 || powSum p7 e7 % 3 == 0) = true
  | 0, _, h => by simp [loopE7] at h
  | k + 1, e0, h => by
    intro e7 he hle h9 h7 h11 h17 hp5d hp6d
    simp only [loopE7] at h
    by_cases hstop : lim6 < p7 ^ e0 * ((p7 + 2) * (p7 + 4) * (p7 + 6))
    · have := Nat.mul_le_mul_right ((p7 + 2) * (p7 + 4) * (p7 + 6)) (Nat.pow_le_pow_right hp7 he)
      omega
    · rw [if_neg hstop] at h
      by_cases hok : (if ((if has3 then powSum p7 e0 % 3 == 0 else powSum p7 e0 % 9 == 0) ||
            powSum p7 e0 % 7 == 0 || powSum p7 e0 % 11 == 0 || powSum p7 e0 % 17 == 0 ||
            powSum p7 e0 % p5 == 0 || powSum p7 e0 % p6 == 0) = true
          then true
          else checkM7 (m6 * p7 ^ e0) (s6 * powSum p7 e0) p5 p6 p7 rest7 (has3 || powSum p7 e0 % 3 == 0)) = true
      · rw [if_pos hok] at h
        by_cases heq : e7 = e0
        · subst heq
          have hb3 := bad3_false hhas3 h9
          have hbad_f : ((if has3 then powSum p7 e7 % 3 == 0 else powSum p7 e7 % 9 == 0) ||
              powSum p7 e7 % 7 == 0 || powSum p7 e7 % 11 == 0 || powSum p7 e7 % 17 == 0 ||
              powSum p7 e7 % p5 == 0 || powSum p7 e7 % p6 == 0) = false := by
            rw [hb3]
            simp only [Bool.false_or, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
            exact ⟨⟨⟨⟨fun hm => h7 (Nat.dvd_of_mod_eq_zero hm),
                      fun hm => h11 (Nat.dvd_of_mod_eq_zero hm)⟩,
                      fun hm => h17 (Nat.dvd_of_mod_eq_zero hm)⟩,
                      fun hm => hp5d (Nat.dvd_of_mod_eq_zero hm)⟩,
                      fun hm => hp6d (Nat.dvd_of_mod_eq_zero hm)⟩
          rw [hbad_f] at hok; simpa using hok
        · have h2 : loopE7 m6 s6 lim6 p5 p6 p7 has3 rest7 k (p7 ^ (e0 + 1)) (powSum p7 (e0 + 1)) = true := by
            simpa [pow_succ, powSum] using h
          exact loopE7_sound hp7 hhas3 k (e0 + 1) h2 e7 (by omega) hle h9 h7 h11 h17 hp5d hp6d
      · rw [if_neg hok] at h; simp at h

private lemma loopP7_sound {m6 s6 lo p5 p6 p7 e7 p8 e8 p9 e9 p10 e10 : ℕ} {has3 : Bool}
    (hm6_pos : 0 < m6) (hhas3 : has3 = true ↔ 3 ∣ s6) (hlo : lo ≤ p7)
    (hp7 : p7.Prime) (he7 : 1 ≤ e7)
    (hp8 : p8.Prime) (h78 : p7 + 2 ≤ p8) (he8 : 1 ≤ e8)
    (hp9 : p9.Prime) (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hp10 : p10.Prime) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hlt : m6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIM)
    (hab : 2 * (m6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) <
           s6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10)
    (h9 : ¬ 9 ∣ s6 * powSum p7 e7) (h7 : ¬ 7 ∣ powSum p7 e7) (h11 : ¬ 11 ∣ powSum p7 e7)
    (h17 : ¬ 17 ∣ powSum p7 e7) (hp5d : ¬ p5 ∣ powSum p7 e7) (hp6d : ¬ p6 ∣ powSum p7 e7) :
    ∀ ps : List ℕ, isStrictSorted ps = true → ps.all (fun x => decide (x ≤ 1800)) = true →
      ps.all (fun x => decide (37 ≤ x)) = true →
      (p7 ∈ ps ∨ 1801 ≤ p7) → (p8 ∈ ps ∨ 1801 ≤ p8) → (p9 ∈ ps ∨ 1801 ≤ p9) →
      loopP7 m6 s6 ((LIM - 1) / m6) lo p5 p6 has3 ps = true →
      ∃ rest7 : List ℕ, isStrictSorted rest7 = true ∧
        rest7.all (fun x => decide (x ≤ 1800)) = true ∧
        rest7.all (fun x => decide (37 ≤ x)) = true ∧
        (p8 ∈ rest7 ∨ 1801 ≤ p8) ∧ (p9 ∈ rest7 ∨ 1801 ≤ p9) ∧
        checkM7 (m6 * p7 ^ e7) (s6 * powSum p7 e7) p5 p6 p7 rest7 (has3 || powSum p7 e7 % 3 == 0) = true := by
  set lim6 := (LIM - 1) / m6
  have hpow : ∀ q e a, 1 ≤ a → a ≤ q → 1 ≤ e → a ≤ q ^ e := fun q e a ha1 ha he =>
    calc a ≤ q := ha
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ e := Nat.pow_le_pow_right (by omega) he
  have kill_q : ∀ q, 2 ≤ q → q ≤ p7 →
      ¬ (lim6 < q * (q + 2) * (q + 4) * (q + 6) ∨
         s6 * (q * (q + 2) * (q + 4) * (q + 6)) ≤ 2 * m6 * ((q - 1) * (q + 1) * (q + 3) * (q + 5))) := by
    intro q hq2 hqp hdisj
    rcases hdisj with hbig | hcut
    · rw [div_lim_lt_iff hm6_pos] at hbig
      have a7 := hpow p7 e7 q (by omega) hqp he7
      have a8 := hpow p8 e8 (q + 2) (by omega) (by omega) he8
      have a9 := hpow p9 e9 (q + 4) (by omega) (by omega) he9
      have a10 := hpow p10 e10 (q + 6) (by omega) (by omega) he10
      have : m6 * (q * (q + 2) * (q + 4) * (q + 6)) ≤ m6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by
        calc _ = m6 * q * (q + 2) * (q + 4) * (q + 6) := by ring
          _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left m6 a7) a8) a9) a10
      omega
    · have r7 := powSum_ratio_le (e := e7) hp7 hq2 hqp
      have r8 := powSum_ratio_le (e := e8) hp8 (by omega : 2 ≤ q + 2) (by omega)
      have r9 := powSum_ratio_le (e := e9) hp9 (by omega : 2 ≤ q + 4) (by omega)
      have r10 := powSum_ratio_le (e := e10) hp10 (by omega : 2 ≤ q + 6) (by omega)
      have hc := Nat.mul_le_mul (Nat.mul_le_mul r7 r8) (Nat.mul_le_mul r9 r10)
      have hcontra : (s6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) *
          ((q - 1) * (q + 1) * (q + 3) * (q + 5)) ≤
          (2 * (m6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10)) * ((q - 1) * (q + 1) * (q + 3) * (q + 5)) := by
        calc _ = s6 * (((powSum p7 e7 * (q - 1)) * (powSum p8 e8 * ((q + 2) - 1))) *
                ((powSum p9 e9 * ((q + 4) - 1)) * (powSum p10 e10 * ((q + 6) - 1)))) := by simp; ring
          _ ≤ s6 * (((p7 ^ e7 * q) * (p8 ^ e8 * (q + 2))) *
                ((p9 ^ e9 * (q + 4)) * (p10 ^ e10 * (q + 6)))) := Nat.mul_le_mul_left s6 hc
          _ = (s6 * (q * (q + 2) * (q + 4) * (q + 6))) * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by ring
          _ ≤ (2 * m6 * ((q - 1) * (q + 1) * (q + 3) * (q + 5))) * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) :=
              Nat.mul_le_mul_right _ hcut
          _ = _ := by ring
      have hpos : 0 < (q - 1) * (q + 1) * (q + 3) * (q + 5) :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
      have := Nat.le_of_mul_le_mul_right hcontra hpos
      omega
  intro ps
  induction ps with
  | nil =>
    intro _ _ _ hmem7 _ _ hchk
    rcases hmem7 with hnil | hge
    · simp at hnil
    · simp only [loopP7, Bool.or_eq_true, decide_eq_true_eq] at hchk
      exact absurd hchk (kill_q (max lo 1801) (by omega) (max_le hlo hge))
  | cons q rest ih =>
    intro hsort hle hge hmem7 hmem8 hmem9 hchk
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hle hge
    simp only [loopP7] at hchk
    by_cases hq_lt : q < lo
    · rw [if_pos hq_lt] at hchk
      have hmem7' : p7 ∈ rest ∨ 1801 ≤ p7 := by
        rcases hmem7 with h | h
        · simp only [List.mem_cons] at h; exact Or.inl (h.resolve_left (by omega))
        · exact Or.inr h
      have hmem8' : p8 ∈ rest ∨ 1801 ≤ p8 := by
        rcases hmem8 with h | h
        · simp only [List.mem_cons] at h; exact Or.inl (h.resolve_left (by omega))
        · exact Or.inr h
      have hmem9' : p9 ∈ rest ∨ 1801 ≤ p9 := by
        rcases hmem9 with h | h
        · simp only [List.mem_cons] at h; exact Or.inl (h.resolve_left (by omega))
        · exact Or.inr h
      exact ih (isStrictSorted_tail hsort) hle.2 hge.2 hmem7' hmem8' hmem9' hchk
    · rw [if_neg hq_lt] at hchk
      have hq_le : q ≤ p7 := by
        rcases hmem7 with h | h
        · simp only [List.mem_cons] at h
          rcases h with rfl | hrest
          · exact le_refl _
          · exact le_of_lt (mem_gt_of_isStrictSorted hsort p7 hrest)
        · omega
      by_cases hcut : (lim6 < q * (q + 2) * (q + 4) * (q + 6) ||
          s6 * (q * (q + 2) * (q + 4) * (q + 6)) ≤ 2 * m6 * ((q - 1) * (q + 1) * (q + 3) * (q + 5))) = true
      · simp only [Bool.or_eq_true, decide_eq_true_eq] at hcut
        exact absurd hcut (kill_q q (by omega) hq_le)
      · rw [if_neg (by simpa using hcut)] at hchk
        by_cases hok : (if (has3 && q % 3 == 2) = true then
            if lim6 < q * q * ((q + 2) * (q + 4) * (q + 6)) then true
            else loopE7 m6 s6 lim6 p5 p6 q has3 rest 6 (q * q) (q * q + q + 1)
          else loopE7 m6 s6 lim6 p5 p6 q has3 rest 8 q (q + 1)) = true
        · rw [if_pos hok] at hchk
          have hmem8' : p8 ∈ rest ∨ 1801 ≤ p8 := by
            rcases hmem8 with h | h
            · simp only [List.mem_cons] at h; exact Or.inl (h.resolve_left (by omega))
            · exact Or.inr h
          have hmem9' : p9 ∈ rest ∨ 1801 ≤ p9 := by
            rcases hmem9 with h | h
            · simp only [List.mem_cons] at h; exact Or.inl (h.resolve_left (by omega))
            · exact Or.inr h
          by_cases heq : p7 = q
          · subst heq
            have hlim6_le : p7 ^ e7 * ((p7 + 2) * (p7 + 4) * (p7 + 6)) ≤ lim6 := by
              have a8 := hpow p8 e8 (p7 + 2) (by omega) h78 he8
              have a9 := hpow p9 e9 (p7 + 4) (by omega) (by omega) he9
              have a10 := hpow p10 e10 (p7 + 6) (by omega) (by omega) he10
              have hlt' : m6 * (p7 ^ e7 * ((p7 + 2) * (p7 + 4) * (p7 + 6))) < LIM := by
                calc _ = m6 * p7 ^ e7 * (p7 + 2) * (p7 + 4) * (p7 + 6) := by ring
                  _ ≤ m6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 :=
                      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ a8) a9) a10
                  _ < LIM := hlt
              have : ¬ lim6 < p7 ^ e7 * ((p7 + 2) * (p7 + 4) * (p7 + 6)) := by rw [div_lim_lt_iff hm6_pos]; omega
              omega
            refine ⟨rest, isStrictSorted_tail hsort, hle.2, hge.2, hmem8', hmem9', ?_⟩
            by_cases h32 : (has3 && p7 % 3 == 2) = true
            · rw [if_pos h32] at hok
              have he7_2 := ge2_of_has3_mod2 hhas3 h32 he7 h9
              have hnot_sq : ¬ lim6 < p7 * p7 * ((p7 + 2) * (p7 + 4) * (p7 + 6)) := by
                have hsq : p7 * p7 ≤ p7 ^ e7 := calc p7 * p7 = p7 ^ 2 := (sq p7).symm
                  _ ≤ p7 ^ e7 := Nat.pow_le_pow_right hp7.pos he7_2
                have := Nat.mul_le_mul_right ((p7 + 2) * (p7 + 4) * (p7 + 6)) hsq
                omega
              rw [if_neg hnot_sq] at hok
              have hps2 : powSum p7 2 = p7 * p7 + p7 + 1 := by simp [powSum]; ring
              exact loopE7_sound hp7.pos hhas3 6 2 (by simpa [sq, hps2] using hok) e7 he7_2
                hlim6_le h9 h7 h11 h17 hp5d hp6d
            · rw [if_neg h32] at hok
              exact loopE7_sound hp7.pos hhas3 8 1 (by simpa [powSum] using hok) e7 he7
                hlim6_le h9 h7 h11 h17 hp5d hp6d
          · have hmem7' : p7 ∈ rest ∨ 1801 ≤ p7 := by
              rcases hmem7 with h | h
              · simp only [List.mem_cons] at h; exact Or.inl (h.resolve_left heq)
              · exact Or.inr h
            exact ih (isStrictSorted_tail hsort) hle.2 hge.2 hmem7' hmem8' hmem9' hchk
        · rw [if_neg hok] at hchk; simp at hchk

private lemma checkM6_sound {m6 s6 p5 p6 p7 e7 p8 e8 p9 e9 p10 e10 : ℕ} {rest6 : List ℕ} {has3 : Bool}
    (hchk : checkM6 m6 s6 p5 p6 rest6 has3 = true)
    (hm6_pos : 0 < m6) (hdef6 : s6 < 2 * m6) (hdef7_p : s6 * (p7 + 1) < 2 * (m6 * p7))
    (hhas3 : has3 = true ↔ 3 ∣ s6)
    (hsort6 : isStrictSorted rest6 = true) (hle6 : rest6.all (fun x => decide (x ≤ 1800)) = true)
    (hge6 : rest6.all (fun x => decide (37 ≤ x)) = true)
    (hp7 : p7.Prime) (h67 : p6 + 2 ≤ p7) (he7 : 1 ≤ e7)
    (hp8 : p8.Prime) (h78 : p7 + 2 ≤ p8) (he8 : 1 ≤ e8)
    (hp9 : p9.Prime) (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hp10 : p10.Prime) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hp7_mem : p7 ∈ rest6 ∨ 1801 ≤ p7) (hp8_mem : p8 ∈ rest6 ∨ 1801 ≤ p8) (hp9_mem : p9 ∈ rest6 ∨ 1801 ≤ p9)
    (hlt : m6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIM)
    (hab : 2 * (m6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) <
           s6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10)
    (h9 : ¬ 9 ∣ s6 * powSum p7 e7) (h7 : ¬ 7 ∣ powSum p7 e7) (h11 : ¬ 11 ∣ powSum p7 e7)
    (h17 : ¬ 17 ∣ powSum p7 e7) (hp5d : ¬ p5 ∣ powSum p7 e7) (hp6d : ¬ p6 ∣ powSum p7 e7) :
    ∃ rest7 : List ℕ, isStrictSorted rest7 = true ∧
      rest7.all (fun x => decide (x ≤ 1800)) = true ∧
      rest7.all (fun x => decide (37 ≤ x)) = true ∧
      (p8 ∈ rest7 ∨ 1801 ≤ p8) ∧ (p9 ∈ rest7 ∨ 1801 ≤ p9) ∧
      checkM7 (m6 * p7 ^ e7) (s6 * powSum p7 e7) p5 p6 p7 rest7 (has3 || powSum p7 e7 % 3 == 0) = true := by
  simp only [checkM6] at hchk
  rw [if_neg (by omega : ¬ 2 * m6 ≤ s6)] at hchk
  set lo := max (p6 + 2) (s6 / (2 * m6 - s6) + 1)
  have hlo : lo ≤ p7 := max_le h67 (def_jump_le hdef6 hdef7_p)
  have hnot_lim : ¬ (LIM - 1) / m6 < lo * (lo + 2) * (lo + 4) * (lo + 6) := by
    rw [div_lim_lt_iff hm6_pos]
    have hpow : ∀ q e a, 1 ≤ a → a ≤ q → 1 ≤ e → a ≤ q ^ e := fun q e a ha1 ha he =>
      calc a ≤ q := ha
        _ = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ e := Nat.pow_le_pow_right (by omega) he
    have a7 := hpow p7 e7 lo (by omega) hlo he7
    have a8 := hpow p8 e8 (lo + 2) (by omega) (by omega) he8
    have a9 := hpow p9 e9 (lo + 4) (by omega) (by omega) he9
    have a10 := hpow p10 e10 (lo + 6) (by omega) (by omega) he10
    have : m6 * (lo * (lo + 2) * (lo + 4) * (lo + 6)) ≤ m6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by
      calc _ = m6 * lo * (lo + 2) * (lo + 4) * (lo + 6) := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left m6 a7) a8) a9) a10
    omega
  rw [if_neg hnot_lim] at hchk
  exact loopP7_sound hm6_pos hhas3 hlo hp7 he7 hp8 h78 he8 hp9 h89 he9 hp10 h910 he10 hlt hab
    h9 h7 h11 h17 hp5d hp6d rest6 hsort6 hle6 hge6 hp7_mem hp8_mem hp9_mem hchk

private lemma loopE6_sound {m5 s5 lim5 p5 p6 : ℕ} {has3 : Bool} {rest6 : List ℕ}
    (hp6 : 1 ≤ p6) (hhas3 : has3 = true ↔ 3 ∣ s5) :
    ∀ k e0,
      loopE6 m5 s5 lim5 p5 p6 has3 rest6 k (p6 ^ e0) (powSum p6 e0) = true →
      ∀ e6, e0 ≤ e6 → p6 ^ e6 * ((p6 + 2) * (p6 + 4) * (p6 + 6) * (p6 + 8)) ≤ lim5 →
        ¬ 9 ∣ s5 * powSum p6 e6 → ¬ 7 ∣ powSum p6 e6 → ¬ 11 ∣ powSum p6 e6 → ¬ 17 ∣ powSum p6 e6 →
        ¬ p5 ∣ powSum p6 e6 →
        checkM6 (m5 * p6 ^ e6) (s5 * powSum p6 e6) p5 p6 rest6 (has3 || powSum p6 e6 % 3 == 0) = true
  | 0, _, h => by simp [loopE6] at h
  | k + 1, e0, h => by
    intro e6 he hle h9 h7 h11 h17 hp5d
    simp only [loopE6] at h
    by_cases hstop : lim5 < p6 ^ e0 * ((p6 + 2) * (p6 + 4) * (p6 + 6) * (p6 + 8))
    · have := Nat.mul_le_mul_right ((p6 + 2) * (p6 + 4) * (p6 + 6) * (p6 + 8)) (Nat.pow_le_pow_right hp6 he)
      omega
    · rw [if_neg hstop] at h
      by_cases hok : (if ((if has3 then powSum p6 e0 % 3 == 0 else powSum p6 e0 % 9 == 0) ||
            powSum p6 e0 % 7 == 0 || powSum p6 e0 % 11 == 0 || powSum p6 e0 % 17 == 0 ||
            powSum p6 e0 % p5 == 0) = true
          then true
          else checkM6 (m5 * p6 ^ e0) (s5 * powSum p6 e0) p5 p6 rest6 (has3 || powSum p6 e0 % 3 == 0)) = true
      · rw [if_pos hok] at h
        by_cases heq : e6 = e0
        · subst heq
          have hb3 := bad3_false hhas3 h9
          have hbad_f : ((if has3 then powSum p6 e6 % 3 == 0 else powSum p6 e6 % 9 == 0) ||
              powSum p6 e6 % 7 == 0 || powSum p6 e6 % 11 == 0 || powSum p6 e6 % 17 == 0 ||
              powSum p6 e6 % p5 == 0) = false := by
            rw [hb3]
            simp only [Bool.false_or, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
            exact ⟨⟨⟨fun hm => h7 (Nat.dvd_of_mod_eq_zero hm),
                     fun hm => h11 (Nat.dvd_of_mod_eq_zero hm)⟩,
                     fun hm => h17 (Nat.dvd_of_mod_eq_zero hm)⟩,
                     fun hm => hp5d (Nat.dvd_of_mod_eq_zero hm)⟩
          rw [hbad_f] at hok; simpa using hok
        · have h2 : loopE6 m5 s5 lim5 p5 p6 has3 rest6 k (p6 ^ (e0 + 1)) (powSum p6 (e0 + 1)) = true := by
            simpa [pow_succ, powSum] using h
          exact loopE6_sound hp6 hhas3 k (e0 + 1) h2 e6 (by omega) hle h9 h7 h11 h17 hp5d
      · rw [if_neg hok] at h; simp at h

private lemma loopP6_sound {m5 s5 lo p5 p6 e6 p7 e7 p8 e8 p9 e9 p10 e10 : ℕ} {has3 : Bool}
    (hm5_pos : 0 < m5) (hhas3 : has3 = true ↔ 3 ∣ s5) (hlo : lo ≤ p6)
    (hp6 : p6.Prime) (he6 : 1 ≤ e6)
    (hp7 : p7.Prime) (h67 : p6 + 2 ≤ p7) (he7 : 1 ≤ e7)
    (hp8 : p8.Prime) (h78 : p7 + 2 ≤ p8) (he8 : 1 ≤ e8)
    (hp9 : p9.Prime) (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hp10 : p10.Prime) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hlt : m5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIM)
    (hab : 2 * (m5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) <
           s5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10)
    (h9 : ¬ 9 ∣ s5 * powSum p6 e6) (h7 : ¬ 7 ∣ powSum p6 e6) (h11 : ¬ 11 ∣ powSum p6 e6)
    (h17 : ¬ 17 ∣ powSum p6 e6) (hp5d : ¬ p5 ∣ powSum p6 e6) :
    ∀ ps : List ℕ, isStrictSorted ps = true → ps.all (fun x => decide (x ≤ 1800)) = true →
      ps.all (fun x => decide (37 ≤ x)) = true →
      (p6 ∈ ps ∨ 1801 ≤ p6) → (p7 ∈ ps ∨ 1801 ≤ p7) → (p8 ∈ ps ∨ 1801 ≤ p8) → (p9 ∈ ps ∨ 1801 ≤ p9) →
      loopP6 m5 s5 ((LIM - 1) / m5) lo p5 has3 ps = true →
      ∃ rest6 : List ℕ, isStrictSorted rest6 = true ∧
        rest6.all (fun x => decide (x ≤ 1800)) = true ∧
        rest6.all (fun x => decide (37 ≤ x)) = true ∧
        (p7 ∈ rest6 ∨ 1801 ≤ p7) ∧ (p8 ∈ rest6 ∨ 1801 ≤ p8) ∧ (p9 ∈ rest6 ∨ 1801 ≤ p9) ∧
        checkM6 (m5 * p6 ^ e6) (s5 * powSum p6 e6) p5 p6 rest6 (has3 || powSum p6 e6 % 3 == 0) = true := by
  set lim5 := (LIM - 1) / m5
  have hpow : ∀ q e a, 1 ≤ a → a ≤ q → 1 ≤ e → a ≤ q ^ e := fun q e a ha1 ha he =>
    calc a ≤ q := ha
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ e := Nat.pow_le_pow_right (by omega) he
  have kill_q : ∀ q, 2 ≤ q → q ≤ p6 →
      ¬ (lim5 < q * (q + 2) * (q + 4) * (q + 6) * (q + 8) ∨
         s5 * (q * (q + 2) * (q + 4) * (q + 6) * (q + 8)) ≤
         2 * m5 * ((q - 1) * (q + 1) * (q + 3) * (q + 5) * (q + 7))) := by
    intro q hq2 hqp hdisj
    rcases hdisj with hbig | hcut
    · rw [div_lim_lt_iff hm5_pos] at hbig
      have a6 := hpow p6 e6 q (by omega) hqp he6
      have a7 := hpow p7 e7 (q + 2) (by omega) (by omega) he7
      have a8 := hpow p8 e8 (q + 4) (by omega) (by omega) he8
      have a9 := hpow p9 e9 (q + 6) (by omega) (by omega) he9
      have a10 := hpow p10 e10 (q + 8) (by omega) (by omega) he10
      have : m5 * (q * (q + 2) * (q + 4) * (q + 6) * (q + 8)) ≤
          m5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by
        calc _ = m5 * q * (q + 2) * (q + 4) * (q + 6) * (q + 8) := by ring
          _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left m5 a6) a7) a8) a9) a10
      omega
    · have r6 := powSum_ratio_le (e := e6) hp6 hq2 hqp
      have r7 := powSum_ratio_le (e := e7) hp7 (by omega : 2 ≤ q + 2) (by omega)
      have r8 := powSum_ratio_le (e := e8) hp8 (by omega : 2 ≤ q + 4) (by omega)
      have r9 := powSum_ratio_le (e := e9) hp9 (by omega : 2 ≤ q + 6) (by omega)
      have r10 := powSum_ratio_le (e := e10) hp10 (by omega : 2 ≤ q + 8) (by omega)
      have hc := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul r6 r7) (Nat.mul_le_mul r8 r9)) r10
      have hcontra : (s5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) *
          ((q - 1) * (q + 1) * (q + 3) * (q + 5) * (q + 7)) ≤
          (2 * (m5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10)) *
          ((q - 1) * (q + 1) * (q + 3) * (q + 5) * (q + 7)) := by
        calc _ = s5 * ((((powSum p6 e6 * (q - 1)) * (powSum p7 e7 * ((q + 2) - 1))) *
                ((powSum p8 e8 * ((q + 4) - 1)) * (powSum p9 e9 * ((q + 6) - 1)))) *
                (powSum p10 e10 * ((q + 8) - 1))) := by simp; ring
          _ ≤ s5 * ((((p6 ^ e6 * q) * (p7 ^ e7 * (q + 2))) *
                ((p8 ^ e8 * (q + 4)) * (p9 ^ e9 * (q + 6)))) * (p10 ^ e10 * (q + 8))) := Nat.mul_le_mul_left s5 hc
          _ = (s5 * (q * (q + 2) * (q + 4) * (q + 6) * (q + 8))) *
              (p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by ring
          _ ≤ (2 * m5 * ((q - 1) * (q + 1) * (q + 3) * (q + 5) * (q + 7))) *
              (p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := Nat.mul_le_mul_right _ hcut
          _ = _ := by ring
      have hpos : 0 < (q - 1) * (q + 1) * (q + 3) * (q + 5) * (q + 7) :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)) (by omega)
      have := Nat.le_of_mul_le_mul_right hcontra hpos
      omega
  intro ps
  induction ps with
  | nil =>
    intro _ _ _ hmem6 _ _ _ hchk
    rcases hmem6 with hnil | hge
    · simp at hnil
    · simp only [loopP6, Bool.or_eq_true, decide_eq_true_eq] at hchk
      exact absurd hchk (kill_q (max lo 1801) (by omega) (max_le hlo hge))
  | cons q rest ih =>
    intro hsort hle hge hmem6 hmem7 hmem8 hmem9 hchk
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hle hge
    simp only [loopP6] at hchk
    by_cases hq_lt : q < lo
    · rw [if_pos hq_lt] at hchk
      have hmem6' : p6 ∈ rest ∨ 1801 ≤ p6 := by
        rcases hmem6 with h | h
        · simp only [List.mem_cons] at h; exact Or.inl (h.resolve_left (by omega))
        · exact Or.inr h
      have hmem7' : p7 ∈ rest ∨ 1801 ≤ p7 := by
        rcases hmem7 with h | h
        · simp only [List.mem_cons] at h; exact Or.inl (h.resolve_left (by omega))
        · exact Or.inr h
      have hmem8' : p8 ∈ rest ∨ 1801 ≤ p8 := by
        rcases hmem8 with h | h
        · simp only [List.mem_cons] at h; exact Or.inl (h.resolve_left (by omega))
        · exact Or.inr h
      have hmem9' : p9 ∈ rest ∨ 1801 ≤ p9 := by
        rcases hmem9 with h | h
        · simp only [List.mem_cons] at h; exact Or.inl (h.resolve_left (by omega))
        · exact Or.inr h
      exact ih (isStrictSorted_tail hsort) hle.2 hge.2 hmem6' hmem7' hmem8' hmem9' hchk
    · rw [if_neg hq_lt] at hchk
      have hq_le : q ≤ p6 := by
        rcases hmem6 with h | h
        · simp only [List.mem_cons] at h
          rcases h with rfl | hrest
          · exact le_refl _
          · exact le_of_lt (mem_gt_of_isStrictSorted hsort p6 hrest)
        · omega
      by_cases hcut : (lim5 < q * (q + 2) * (q + 4) * (q + 6) * (q + 8) ||
          s5 * (q * (q + 2) * (q + 4) * (q + 6) * (q + 8)) ≤
          2 * m5 * ((q - 1) * (q + 1) * (q + 3) * (q + 5) * (q + 7))) = true
      · simp only [Bool.or_eq_true, decide_eq_true_eq] at hcut
        exact absurd hcut (kill_q q (by omega) hq_le)
      · rw [if_neg (by simpa using hcut)] at hchk
        by_cases hok : (if (has3 && q % 3 == 2) = true then
            if lim5 < q * q * ((q + 2) * (q + 4) * (q + 6) * (q + 8)) then true
            else loopE6 m5 s5 lim5 p5 q has3 rest 6 (q * q) (q * q + q + 1)
          else loopE6 m5 s5 lim5 p5 q has3 rest 8 q (q + 1)) = true
        · rw [if_pos hok] at hchk
          have hmem7' : p7 ∈ rest ∨ 1801 ≤ p7 := by
            rcases hmem7 with h | h
            · simp only [List.mem_cons] at h; exact Or.inl (h.resolve_left (by omega))
            · exact Or.inr h
          have hmem8' : p8 ∈ rest ∨ 1801 ≤ p8 := by
            rcases hmem8 with h | h
            · simp only [List.mem_cons] at h; exact Or.inl (h.resolve_left (by omega))
            · exact Or.inr h
          have hmem9' : p9 ∈ rest ∨ 1801 ≤ p9 := by
            rcases hmem9 with h | h
            · simp only [List.mem_cons] at h; exact Or.inl (h.resolve_left (by omega))
            · exact Or.inr h
          by_cases heq : p6 = q
          · subst heq
            have hlim5_le : p6 ^ e6 * ((p6 + 2) * (p6 + 4) * (p6 + 6) * (p6 + 8)) ≤ lim5 := by
              have a7 := hpow p7 e7 (p6 + 2) (by omega) h67 he7
              have a8 := hpow p8 e8 (p6 + 4) (by omega) (by omega) he8
              have a9 := hpow p9 e9 (p6 + 6) (by omega) (by omega) he9
              have a10 := hpow p10 e10 (p6 + 8) (by omega) (by omega) he10
              have hlt' : m5 * (p6 ^ e6 * ((p6 + 2) * (p6 + 4) * (p6 + 6) * (p6 + 8))) < LIM := by
                calc _ = m5 * p6 ^ e6 * (p6 + 2) * (p6 + 4) * (p6 + 6) * (p6 + 8) := by ring
                  _ ≤ m5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 :=
                      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ a7) a8) a9) a10
                  _ < LIM := hlt
              have : ¬ lim5 < p6 ^ e6 * ((p6 + 2) * (p6 + 4) * (p6 + 6) * (p6 + 8)) := by
                rw [div_lim_lt_iff hm5_pos]; omega
              omega
            refine ⟨rest, isStrictSorted_tail hsort, hle.2, hge.2, hmem7', hmem8', hmem9', ?_⟩
            by_cases h32 : (has3 && p6 % 3 == 2) = true
            · rw [if_pos h32] at hok
              have he6_2 := ge2_of_has3_mod2 hhas3 h32 he6 h9
              have hnot_sq : ¬ lim5 < p6 * p6 * ((p6 + 2) * (p6 + 4) * (p6 + 6) * (p6 + 8)) := by
                have hsq : p6 * p6 ≤ p6 ^ e6 := calc p6 * p6 = p6 ^ 2 := (sq p6).symm
                  _ ≤ p6 ^ e6 := Nat.pow_le_pow_right hp6.pos he6_2
                have := Nat.mul_le_mul_right ((p6 + 2) * (p6 + 4) * (p6 + 6) * (p6 + 8)) hsq
                omega
              rw [if_neg hnot_sq] at hok
              have hps2 : powSum p6 2 = p6 * p6 + p6 + 1 := by simp [powSum]; ring
              exact loopE6_sound hp6.pos hhas3 6 2 (by simpa [sq, hps2] using hok) e6 he6_2
                hlim5_le h9 h7 h11 h17 hp5d
            · rw [if_neg h32] at hok
              exact loopE6_sound hp6.pos hhas3 8 1 (by simpa [powSum] using hok) e6 he6
                hlim5_le h9 h7 h11 h17 hp5d
          · have hmem6' : p6 ∈ rest ∨ 1801 ≤ p6 := by
              rcases hmem6 with h | h
              · simp only [List.mem_cons] at h; exact Or.inl (h.resolve_left heq)
              · exact Or.inr h
            exact ih (isStrictSorted_tail hsort) hle.2 hge.2 hmem6' hmem7' hmem8' hmem9' hchk
        · rw [if_neg hok] at hchk; simp at hchk

private lemma checkM5_sound {m5 s5 p5 p6Min p6 e6 p7 e7 p8 e8 p9 e9 p10 e10 : ℕ} {rest5 : List ℕ} {has3 : Bool}
    (hchk : checkM5 m5 s5 p5 p6Min rest5 has3 = true)
    (hm5_pos : 0 < m5) (hs5_7 : 7 ≤ s5) (hdef5 : s5 < 2 * m5)
    (hdef6_p : s5 * (p6 + 1) < 2 * (m5 * p6)) (hdef6 : s5 * powSum p6 e6 < 2 * (m5 * p6 ^ e6))
    (hdef7_p : s5 * powSum p6 e6 * (p7 + 1) < 2 * (m5 * p6 ^ e6 * p7))
    (hdef7 : s5 * powSum p6 e6 * powSum p7 e7 < 2 * (m5 * p6 ^ e6 * p7 ^ e7))
    (hdef8_p : s5 * powSum p6 e6 * powSum p7 e7 * (p8 + 1) < 2 * (m5 * p6 ^ e6 * p7 ^ e7 * p8))
    (hdef8 : s5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 < 2 * (m5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8))
    (hdef9_p : s5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * (p9 + 1) <
               2 * (m5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9))
    (hdef9 : s5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 <
             2 * (m5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9))
    (hhas3 : has3 = true ↔ 3 ∣ s5)
    (hsort5 : isStrictSorted rest5 = true) (hle5 : rest5.all (fun x => decide (x ≤ 1800)) = true)
    (hge5 : rest5.all (fun x => decide (37 ≤ x)) = true)
    (hp6 : p6.Prime) (hp6_min : p6Min ≤ p6) (he6 : 1 ≤ e6)
    (hp7 : p7.Prime) (h67 : p6 + 2 ≤ p7) (he7 : 1 ≤ e7)
    (hp8 : p8.Prime) (h78 : p7 + 2 ≤ p8) (he8 : 1 ≤ e8)
    (hp9 : p9.Prime) (hp9_lo : 37 ≤ p9) (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hp10 : p10.Prime) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hp6_mem : p6 ∈ rest5 ∨ 1801 ≤ p6) (hp7_mem : p7 ∈ rest5 ∨ 1801 ≤ p7)
    (hp8_mem : p8 ∈ rest5 ∨ 1801 ≤ p8) (hp9_mem : p9 ∈ rest5 ∨ 1801 ≤ p9)
    (hlt : m5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIM)
    (hab : 2 * (m5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) <
           s5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10)
    (hnot9 : ¬ 9 ∣ s5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10)
    (hnot7 : ¬ 7 ∣ s5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10)
    (hnot11 : ¬ 11 ∣ s5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10)
    (hnot17 : ¬ 17 ∣ s5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10)
    (hnot5 : ¬ p5 ∣ s5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10)
    (hnot6 : ¬ p6 ∣ s5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10)
    (hnotp7 : ¬ p7 ∣ s5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10)
    (hnot8 : ¬ p8 ∣ s5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) :
    7 ≤ s5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 -
        2 * (m5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by
  have ndvd_pref : ∀ d a b S : ℕ, S = a * b → ¬ d ∣ S → ¬ d ∣ a :=
    fun _ _ _ _ heq h ha => h (heq ▸ dvd_mul_of_dvd_left ha _)
  have ndvd_fac : ∀ d a b c S : ℕ, S = a * b * c → ¬ d ∣ S → ¬ d ∣ b :=
    fun _ _ _ _ _ heq h hb => h (heq ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hb _) _)
  simp only [checkM5] at hchk
  rw [if_neg (by omega : ¬ 2 * m5 ≤ s5)] at hchk
  set lo := max p6Min (s5 / (2 * m5 - s5) + 1)
  have hlo : lo ≤ p6 := max_le hp6_min (def_jump_le hdef5 hdef6_p)
  have hnot_lim : ¬ (LIM - 1) / m5 < lo * (lo + 2) * (lo + 4) * (lo + 6) * (lo + 8) := by
    rw [div_lim_lt_iff hm5_pos]
    have hpow : ∀ q e a, 1 ≤ a → a ≤ q → 1 ≤ e → a ≤ q ^ e := fun q e a ha1 ha he =>
      calc a ≤ q := ha
        _ = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ e := Nat.pow_le_pow_right (by omega) he
    have hlo1 : 1 ≤ lo := le_trans (Nat.succ_le_succ (Nat.zero_le _)) (le_max_right _ _)
    have a6 := hpow p6 e6 lo hlo1 hlo he6
    have a7 := hpow p7 e7 (lo + 2) (by omega) (by omega) he7
    have a8 := hpow p8 e8 (lo + 4) (by omega) (by omega) he8
    have a9 := hpow p9 e9 (lo + 6) (by omega) (by omega) he9
    have a10 := hpow p10 e10 (lo + 8) (by omega) (by omega) he10
    have : m5 * (lo * (lo + 2) * (lo + 4) * (lo + 6) * (lo + 8)) ≤
        m5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by
      calc _ = m5 * lo * (lo + 2) * (lo + 4) * (lo + 6) * (lo + 8) := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left m5 a6) a7) a8) a9) a10
    omega
  rw [if_neg hnot_lim] at hchk
  obtain ⟨rest6, hsort6, hle6, hge6, hp7_6, hp8_6, hp9_6, hM6⟩ :=
    loopP6_sound hm5_pos hhas3 hlo hp6 he6 hp7 h67 he7 hp8 h78 he8 hp9 h89 he9 hp10 h910 he10 hlt hab
      (ndvd_pref 9 _ (powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) _ (by ring) hnot9)
      (ndvd_fac 7 s5 (powSum p6 e6) (powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) _ (by ring) hnot7)
      (ndvd_fac 11 s5 (powSum p6 e6) (powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) _ (by ring) hnot11)
      (ndvd_fac 17 s5 (powSum p6 e6) (powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) _ (by ring) hnot17)
      (ndvd_fac p5 s5 (powSum p6 e6) (powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) _ (by ring) hnot5)
      rest5 hsort5 hle5 hge5 hp6_mem hp7_mem hp8_mem hp9_mem hchk
  have hh6 := has3_step (se := powSum p6 e6) hhas3
  have hm6_pos : 0 < m5 * p6 ^ e6 := Nat.mul_pos hm5_pos (pow_pos hp6.pos e6)
  obtain ⟨rest7, hsort7, hle7, hge7, hp8_7, hp9_7, hM7⟩ :=
    checkM6_sound hM6 hm6_pos hdef6 hdef7_p hh6 hsort6 hle6 hge6 hp7 h67 he7 hp8 h78 he8
      hp9 h89 he9 hp10 h910 he10 hp7_6 hp8_6 hp9_6 hlt hab
      (ndvd_pref 9 _ (powSum p8 e8 * powSum p9 e9 * powSum p10 e10) _ (by ring) hnot9)
      (ndvd_fac 7 (s5 * powSum p6 e6) (powSum p7 e7) (powSum p8 e8 * powSum p9 e9 * powSum p10 e10) _ (by ring) hnot7)
      (ndvd_fac 11 (s5 * powSum p6 e6) (powSum p7 e7) (powSum p8 e8 * powSum p9 e9 * powSum p10 e10) _ (by ring) hnot11)
      (ndvd_fac 17 (s5 * powSum p6 e6) (powSum p7 e7) (powSum p8 e8 * powSum p9 e9 * powSum p10 e10) _ (by ring) hnot17)
      (ndvd_fac p5 (s5 * powSum p6 e6) (powSum p7 e7) (powSum p8 e8 * powSum p9 e9 * powSum p10 e10) _ (by ring) hnot5)
      (ndvd_fac p6 (s5 * powSum p6 e6) (powSum p7 e7) (powSum p8 e8 * powSum p9 e9 * powSum p10 e10) _ (by ring) hnot6)
  have hh7 := has3_step (se := powSum p7 e7) hh6
  have hm7_pos : 0 < m5 * p6 ^ e6 * p7 ^ e7 := Nat.mul_pos hm6_pos (pow_pos hp7.pos e7)
  obtain ⟨rest8, hsort8, hle8, hge8, hp9_8, hM8⟩ :=
    checkM7_sound hM7 hm7_pos hdef7 hdef8_p hh7 hsort7 hle7 hge7 hp8 h78 he8 hp9 h89 he9
      hp10 h910 he10 hp8_7 hp9_7 hlt hab
      (ndvd_pref 9 _ (powSum p9 e9 * powSum p10 e10) _ (by ring) hnot9)
      (ndvd_fac 7 (s5 * powSum p6 e6 * powSum p7 e7) (powSum p8 e8) (powSum p9 e9 * powSum p10 e10) _ (by ring) hnot7)
      (ndvd_fac 11 (s5 * powSum p6 e6 * powSum p7 e7) (powSum p8 e8) (powSum p9 e9 * powSum p10 e10) _ (by ring) hnot11)
      (ndvd_fac 17 (s5 * powSum p6 e6 * powSum p7 e7) (powSum p8 e8) (powSum p9 e9 * powSum p10 e10) _ (by ring) hnot17)
      (ndvd_fac p5 (s5 * powSum p6 e6 * powSum p7 e7) (powSum p8 e8) (powSum p9 e9 * powSum p10 e10) _ (by ring) hnot5)
      (ndvd_fac p6 (s5 * powSum p6 e6 * powSum p7 e7) (powSum p8 e8) (powSum p9 e9 * powSum p10 e10) _ (by ring) hnot6)
      (ndvd_fac p7 (s5 * powSum p6 e6 * powSum p7 e7) (powSum p8 e8) (powSum p9 e9 * powSum p10 e10) _ (by ring) hnotp7)
  have hh8 := has3_step (se := powSum p8 e8) hh7
  have hm8_pos : 0 < m5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 := Nat.mul_pos hm7_pos (pow_pos hp8.pos e8)
  have hs8_7 : 7 ≤ s5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 :=
    le_trans hs5_7 (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.mul_pos (powSum_pos p6 e6) (powSum_pos p7 e7)) (powSum_pos p8 e8)) |>
      fun h => by simpa [mul_assoc] using h)
  exact checkM8_sound hM8 hm8_pos hs8_7 hdef8 hh8 hsort8 hle8 hge8 hp9 hp9_lo h89 he9 hp9_8
    hdef9_p hdef9 hp10 h910 he10 hlt hab
    (ndvd_pref 9 _ (powSum p10 e10) _ (by ring) hnot9)
    (ndvd_fac 7 (s5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8) (powSum p9 e9) (powSum p10 e10) _ (by ring) hnot7)
    (ndvd_fac 11 (s5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8) (powSum p9 e9) (powSum p10 e10) _ (by ring) hnot11)
    (ndvd_fac 17 (s5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8) (powSum p9 e9) (powSum p10 e10) _ (by ring) hnot17)
    (ndvd_fac p5 (s5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8) (powSum p9 e9) (powSum p10 e10) _ (by ring) hnot5)
    (ndvd_fac p6 (s5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8) (powSum p9 e9) (powSum p10 e10) _ (by ring) hnot6)
    (ndvd_fac p7 (s5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8) (powSum p9 e9) (powSum p10 e10) _ (by ring) hnotp7)
    (ndvd_fac p8 (s5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8) (powSum p9 e9) (powSum p10 e10) _ (by ring) hnot8)

private lemma loopE5_sound {m4 s4 lim4 p5 : ℕ} {has3 : Bool} {rest5 : List ℕ}
    (hp5 : 1 ≤ p5) (hhas3 : has3 = true ↔ 3 ∣ s4) :
    ∀ k e0,
      loopE5 m4 s4 lim4 p5 has3 rest5 k (p5 ^ e0) (powSum p5 e0) = true →
      ∀ e5, e0 ≤ e5 → p5 ^ e5 * ((p5 + 2) * (p5 + 4) * (p5 + 6) * (p5 + 8) * (p5 + 10)) ≤ lim4 →
        ¬ 9 ∣ s4 * powSum p5 e5 → ¬ 7 ∣ powSum p5 e5 → ¬ 11 ∣ powSum p5 e5 → ¬ 17 ∣ powSum p5 e5 →
        checkM5 (m4 * p5 ^ e5) (s4 * powSum p5 e5) p5 (p5 + 2) rest5 (has3 || powSum p5 e5 % 3 == 0) = true
  | 0, _, h => by simp [loopE5] at h
  | k + 1, e0, h => by
    intro e5 he hle h9 h7 h11 h17
    simp only [loopE5] at h
    by_cases hstop : lim4 < p5 ^ e0 * ((p5 + 2) * (p5 + 4) * (p5 + 6) * (p5 + 8) * (p5 + 10))
    · have := Nat.mul_le_mul_right ((p5 + 2) * (p5 + 4) * (p5 + 6) * (p5 + 8) * (p5 + 10)) (Nat.pow_le_pow_right hp5 he)
      omega
    · rw [if_neg hstop] at h
      by_cases hok : (if ((if has3 then powSum p5 e0 % 3 == 0 else powSum p5 e0 % 9 == 0) ||
            powSum p5 e0 % 7 == 0 || powSum p5 e0 % 11 == 0 || powSum p5 e0 % 17 == 0) = true
          then true
          else checkM5 (m4 * p5 ^ e0) (s4 * powSum p5 e0) p5 (p5 + 2) rest5 (has3 || powSum p5 e0 % 3 == 0)) = true
      · rw [if_pos hok] at h
        by_cases heq : e5 = e0
        · subst heq
          have hb3 := bad3_false hhas3 h9
          have hbad_f : ((if has3 then powSum p5 e5 % 3 == 0 else powSum p5 e5 % 9 == 0) ||
              powSum p5 e5 % 7 == 0 || powSum p5 e5 % 11 == 0 || powSum p5 e5 % 17 == 0) = false := by
            rw [hb3]
            simp only [Bool.false_or, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
            exact ⟨⟨fun hm => h7 (Nat.dvd_of_mod_eq_zero hm),
                    fun hm => h11 (Nat.dvd_of_mod_eq_zero hm)⟩,
                    fun hm => h17 (Nat.dvd_of_mod_eq_zero hm)⟩
          rw [hbad_f] at hok; simpa using hok
        · have h2 : loopE5 m4 s4 lim4 p5 has3 rest5 k (p5 ^ (e0 + 1)) (powSum p5 (e0 + 1)) = true := by
            simpa [pow_succ, powSum] using h
          exact loopE5_sound hp5 hhas3 k (e0 + 1) h2 e5 (by omega) hle h9 h7 h11 h17
      · rw [if_neg hok] at h; simp at h

private lemma loopP5_sound {m4 s4 lo p5 e5 p6 e6 p7 e7 p8 e8 p9 e9 p10 e10 : ℕ} {has3 : Bool}
    (hm4_pos : 0 < m4) (hhas3 : has3 = true ↔ 3 ∣ s4) (hlo : lo ≤ p5)
    (hp5 : p5.Prime) (he5 : 1 ≤ e5)
    (hp6 : p6.Prime) (h56 : p5 + 2 ≤ p6) (he6 : 1 ≤ e6)
    (hp7 : p7.Prime) (h67 : p6 + 2 ≤ p7) (he7 : 1 ≤ e7)
    (hp8 : p8.Prime) (h78 : p7 + 2 ≤ p8) (he8 : 1 ≤ e8)
    (hp9 : p9.Prime) (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hp10 : p10.Prime) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hlt : m4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIM)
    (hab : 2 * (m4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) <
           s4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10)
    (h9 : ¬ 9 ∣ s4 * powSum p5 e5) (h7 : ¬ 7 ∣ powSum p5 e5) (h11 : ¬ 11 ∣ powSum p5 e5) (h17 : ¬ 17 ∣ powSum p5 e5) :
    ∀ ps : List ℕ, isStrictSorted ps = true → ps.all (fun x => decide (x ≤ 1800)) = true →
      ps.all (fun x => decide (37 ≤ x)) = true →
      (p5 ∈ ps ∨ 1801 ≤ p5) → (p6 ∈ ps ∨ 1801 ≤ p6) → (p7 ∈ ps ∨ 1801 ≤ p7) →
      (p8 ∈ ps ∨ 1801 ≤ p8) → (p9 ∈ ps ∨ 1801 ≤ p9) →
      loopP5 m4 s4 ((LIM - 1) / m4) lo has3 ps = true →
      ∃ rest5 : List ℕ, isStrictSorted rest5 = true ∧
        rest5.all (fun x => decide (x ≤ 1800)) = true ∧
        rest5.all (fun x => decide (37 ≤ x)) = true ∧
        (p6 ∈ rest5 ∨ 1801 ≤ p6) ∧ (p7 ∈ rest5 ∨ 1801 ≤ p7) ∧
        (p8 ∈ rest5 ∨ 1801 ≤ p8) ∧ (p9 ∈ rest5 ∨ 1801 ≤ p9) ∧
        checkM5 (m4 * p5 ^ e5) (s4 * powSum p5 e5) p5 (p5 + 2) rest5 (has3 || powSum p5 e5 % 3 == 0) = true := by
  set lim4 := (LIM - 1) / m4
  have hpow : ∀ q e a, 1 ≤ a → a ≤ q → 1 ≤ e → a ≤ q ^ e := fun q e a ha1 ha he =>
    calc a ≤ q := ha
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ e := Nat.pow_le_pow_right (by omega) he
  have kill_q : ∀ q, 2 ≤ q → q ≤ p5 →
      ¬ (lim4 < q * (q + 2) * (q + 4) * (q + 6) * (q + 8) * (q + 10) ∨
         s4 * (q * (q + 2) * (q + 4) * (q + 6) * (q + 8) * (q + 10)) ≤
         2 * m4 * ((q - 1) * (q + 1) * (q + 3) * (q + 5) * (q + 7) * (q + 9))) := by
    intro q hq2 hqp hdisj
    rcases hdisj with hbig | hcut
    · rw [div_lim_lt_iff hm4_pos] at hbig
      have a5 := hpow p5 e5 q (by omega) hqp he5
      have a6 := hpow p6 e6 (q + 2) (by omega) (by omega) he6
      have a7 := hpow p7 e7 (q + 4) (by omega) (by omega) he7
      have a8 := hpow p8 e8 (q + 6) (by omega) (by omega) he8
      have a9 := hpow p9 e9 (q + 8) (by omega) (by omega) he9
      have a10 := hpow p10 e10 (q + 10) (by omega) (by omega) he10
      have : m4 * (q * (q + 2) * (q + 4) * (q + 6) * (q + 8) * (q + 10)) ≤
          m4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by
        calc _ = m4 * q * (q + 2) * (q + 4) * (q + 6) * (q + 8) * (q + 10) := by ring
          _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul (Nat.mul_le_mul_left m4 a5) a6) a7) a8) a9) a10
      omega
    · have r5 := powSum_ratio_le (e := e5) hp5 hq2 hqp
      have r6 := powSum_ratio_le (e := e6) hp6 (by omega : 2 ≤ q + 2) (by omega)
      have r7 := powSum_ratio_le (e := e7) hp7 (by omega : 2 ≤ q + 4) (by omega)
      have r8 := powSum_ratio_le (e := e8) hp8 (by omega : 2 ≤ q + 6) (by omega)
      have r9 := powSum_ratio_le (e := e9) hp9 (by omega : 2 ≤ q + 8) (by omega)
      have r10 := powSum_ratio_le (e := e10) hp10 (by omega : 2 ≤ q + 10) (by omega)
      have hc := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul r5 r6) (Nat.mul_le_mul r7 r8)) (Nat.mul_le_mul r9 r10)
      have hcontra : (s4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) *
          ((q - 1) * (q + 1) * (q + 3) * (q + 5) * (q + 7) * (q + 9)) ≤
          (2 * (m4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10)) *
          ((q - 1) * (q + 1) * (q + 3) * (q + 5) * (q + 7) * (q + 9)) := by
        calc _ = s4 * ((((powSum p5 e5 * (q - 1)) * (powSum p6 e6 * ((q + 2) - 1))) *
                ((powSum p7 e7 * ((q + 4) - 1)) * (powSum p8 e8 * ((q + 6) - 1)))) *
                ((powSum p9 e9 * ((q + 8) - 1)) * (powSum p10 e10 * ((q + 10) - 1)))) := by simp; ring
          _ ≤ s4 * ((((p5 ^ e5 * q) * (p6 ^ e6 * (q + 2))) *
                ((p7 ^ e7 * (q + 4)) * (p8 ^ e8 * (q + 6)))) *
                ((p9 ^ e9 * (q + 8)) * (p10 ^ e10 * (q + 10)))) := Nat.mul_le_mul_left s4 hc
          _ = (s4 * (q * (q + 2) * (q + 4) * (q + 6) * (q + 8) * (q + 10))) *
              (p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by ring
          _ ≤ (2 * m4 * ((q - 1) * (q + 1) * (q + 3) * (q + 5) * (q + 7) * (q + 9))) *
              (p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := Nat.mul_le_mul_right _ hcut
          _ = _ := by ring
      have hpos : 0 < (q - 1) * (q + 1) * (q + 3) * (q + 5) * (q + 7) * (q + 9) :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega))
          (by omega)) (by omega)) (by omega)) (by omega)
      have := Nat.le_of_mul_le_mul_right hcontra hpos
      omega
  intro ps
  induction ps with
  | nil =>
    intro _ _ _ hmem5 _ _ _ _ hchk
    rcases hmem5 with hnil | hge
    · simp at hnil
    · simp only [loopP5, Bool.or_eq_true, decide_eq_true_eq] at hchk
      exact absurd hchk (kill_q (max lo 1801) (by omega) (max_le hlo hge))
  | cons q rest ih =>
    intro hsort hle hge hmem5 hmem6 hmem7 hmem8 hmem9 hchk
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hle hge
    simp only [loopP5] at hchk
    by_cases hq_lt : q < lo
    · rw [if_pos hq_lt] at hchk
      have hmem5' : p5 ∈ rest ∨ 1801 ≤ p5 := by
        rcases hmem5 with h | h
        · simp only [List.mem_cons] at h; exact Or.inl (h.resolve_left (by omega))
        · exact Or.inr h
      have hmem6' : p6 ∈ rest ∨ 1801 ≤ p6 := by
        rcases hmem6 with h | h
        · simp only [List.mem_cons] at h; exact Or.inl (h.resolve_left (by omega))
        · exact Or.inr h
      have hmem7' : p7 ∈ rest ∨ 1801 ≤ p7 := by
        rcases hmem7 with h | h
        · simp only [List.mem_cons] at h; exact Or.inl (h.resolve_left (by omega))
        · exact Or.inr h
      have hmem8' : p8 ∈ rest ∨ 1801 ≤ p8 := by
        rcases hmem8 with h | h
        · simp only [List.mem_cons] at h; exact Or.inl (h.resolve_left (by omega))
        · exact Or.inr h
      have hmem9' : p9 ∈ rest ∨ 1801 ≤ p9 := by
        rcases hmem9 with h | h
        · simp only [List.mem_cons] at h; exact Or.inl (h.resolve_left (by omega))
        · exact Or.inr h
      exact ih (isStrictSorted_tail hsort) hle.2 hge.2 hmem5' hmem6' hmem7' hmem8' hmem9' hchk
    · rw [if_neg hq_lt] at hchk
      have hq_le : q ≤ p5 := by
        rcases hmem5 with h | h
        · simp only [List.mem_cons] at h
          rcases h with rfl | hrest
          · exact le_refl _
          · exact le_of_lt (mem_gt_of_isStrictSorted hsort p5 hrest)
        · omega
      by_cases hcut : (lim4 < q * (q + 2) * (q + 4) * (q + 6) * (q + 8) * (q + 10) ||
          s4 * (q * (q + 2) * (q + 4) * (q + 6) * (q + 8) * (q + 10)) ≤
          2 * m4 * ((q - 1) * (q + 1) * (q + 3) * (q + 5) * (q + 7) * (q + 9))) = true
      · simp only [Bool.or_eq_true, decide_eq_true_eq] at hcut
        exact absurd hcut (kill_q q (by omega) hq_le)
      · rw [if_neg (by simpa using hcut)] at hchk
        by_cases hok : (if (has3 && q % 3 == 2) = true then
            if lim4 < q * q * ((q + 2) * (q + 4) * (q + 6) * (q + 8) * (q + 10)) then true
            else loopE5 m4 s4 lim4 q has3 rest 6 (q * q) (q * q + q + 1)
          else loopE5 m4 s4 lim4 q has3 rest 8 q (q + 1)) = true
        · rw [if_pos hok] at hchk
          have hmem6' : p6 ∈ rest ∨ 1801 ≤ p6 := by
            rcases hmem6 with h | h
            · simp only [List.mem_cons] at h; exact Or.inl (h.resolve_left (by omega))
            · exact Or.inr h
          have hmem7' : p7 ∈ rest ∨ 1801 ≤ p7 := by
            rcases hmem7 with h | h
            · simp only [List.mem_cons] at h; exact Or.inl (h.resolve_left (by omega))
            · exact Or.inr h
          have hmem8' : p8 ∈ rest ∨ 1801 ≤ p8 := by
            rcases hmem8 with h | h
            · simp only [List.mem_cons] at h; exact Or.inl (h.resolve_left (by omega))
            · exact Or.inr h
          have hmem9' : p9 ∈ rest ∨ 1801 ≤ p9 := by
            rcases hmem9 with h | h
            · simp only [List.mem_cons] at h; exact Or.inl (h.resolve_left (by omega))
            · exact Or.inr h
          by_cases heq : p5 = q
          · subst heq
            have hlim4_le : p5 ^ e5 * ((p5 + 2) * (p5 + 4) * (p5 + 6) * (p5 + 8) * (p5 + 10)) ≤ lim4 := by
              have a6 := hpow p6 e6 (p5 + 2) (by omega) h56 he6
              have a7 := hpow p7 e7 (p5 + 4) (by omega) (by omega) he7
              have a8 := hpow p8 e8 (p5 + 6) (by omega) (by omega) he8
              have a9 := hpow p9 e9 (p5 + 8) (by omega) (by omega) he9
              have a10 := hpow p10 e10 (p5 + 10) (by omega) (by omega) he10
              have hlt' : m4 * (p5 ^ e5 * ((p5 + 2) * (p5 + 4) * (p5 + 6) * (p5 + 8) * (p5 + 10))) < LIM := by
                calc _ = m4 * p5 ^ e5 * (p5 + 2) * (p5 + 4) * (p5 + 6) * (p5 + 8) * (p5 + 10) := by ring
                  _ ≤ m4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 :=
                      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ a6) a7) a8) a9) a10
                  _ < LIM := hlt
              have : ¬ lim4 < p5 ^ e5 * ((p5 + 2) * (p5 + 4) * (p5 + 6) * (p5 + 8) * (p5 + 10)) := by
                rw [div_lim_lt_iff hm4_pos]; omega
              omega
            refine ⟨rest, isStrictSorted_tail hsort, hle.2, hge.2, hmem6', hmem7', hmem8', hmem9', ?_⟩
            by_cases h32 : (has3 && p5 % 3 == 2) = true
            · rw [if_pos h32] at hok
              have he5_2 := ge2_of_has3_mod2 hhas3 h32 he5 h9
              have hnot_sq : ¬ lim4 < p5 * p5 * ((p5 + 2) * (p5 + 4) * (p5 + 6) * (p5 + 8) * (p5 + 10)) := by
                have hsq : p5 * p5 ≤ p5 ^ e5 := calc p5 * p5 = p5 ^ 2 := (sq p5).symm
                  _ ≤ p5 ^ e5 := Nat.pow_le_pow_right hp5.pos he5_2
                have := Nat.mul_le_mul_right ((p5 + 2) * (p5 + 4) * (p5 + 6) * (p5 + 8) * (p5 + 10)) hsq
                omega
              rw [if_neg hnot_sq] at hok
              have hps2 : powSum p5 2 = p5 * p5 + p5 + 1 := by simp [powSum]; ring
              exact loopE5_sound hp5.pos hhas3 6 2 (by simpa [sq, hps2] using hok) e5 he5_2
                hlim4_le h9 h7 h11 h17
            · rw [if_neg h32] at hok
              exact loopE5_sound hp5.pos hhas3 8 1 (by simpa [powSum] using hok) e5 he5
                hlim4_le h9 h7 h11 h17
          · have hmem5' : p5 ∈ rest ∨ 1801 ≤ p5 := by
              rcases hmem5 with h | h
              · simp only [List.mem_cons] at h; exact Or.inl (h.resolve_left heq)
              · exact Or.inr h
            exact ih (isStrictSorted_tail hsort) hle.2 hge.2 hmem5' hmem6' hmem7' hmem8' hmem9' hchk
        · rw [if_neg hok] at hchk; simp at hchk

private lemma loopOuter_sound {p remMin curM curS : ℕ} {has3 : Bool} {f : ℕ → ℕ → Bool → Bool}
    (hp : 1 ≤ p) (hhas3 : has3 = true ↔ 3 ∣ curS) :
    ∀ k e0,
      loopOuter p remMin curM curS has3 f k (p ^ e0) (powSum p e0) = true →
      ∀ e, e0 ≤ e → curM * p ^ e * remMin < LIM →
        ¬ 9 ∣ curS * powSum p e → ¬ 7 ∣ powSum p e → ¬ 11 ∣ powSum p e → ¬ 17 ∣ powSum p e →
        f (curM * p ^ e) (curS * powSum p e) (has3 || powSum p e % 3 == 0) = true
  | 0, _, h => by simp [loopOuter] at h
  | k + 1, e0, h => by
    intro e he hlt h9 h7 h11 h17
    simp only [loopOuter] at h
    by_cases hstop : LIM ≤ curM * p ^ e0 * remMin
    · have : curM * p ^ e0 * remMin ≤ curM * p ^ e * remMin :=
        Nat.mul_le_mul_right remMin (Nat.mul_le_mul_left curM (Nat.pow_le_pow_right hp he))
      omega
    · rw [if_neg hstop] at h
      by_cases hok : (if ((if has3 then powSum p e0 % 3 == 0 else powSum p e0 % 9 == 0) ||
            powSum p e0 % 7 == 0 || powSum p e0 % 11 == 0 || powSum p e0 % 17 == 0) = true
          then true else f (curM * p ^ e0) (curS * powSum p e0) (has3 || powSum p e0 % 3 == 0)) = true
      · rw [if_pos hok] at h
        by_cases heq : e = e0
        · subst heq
          have hb3 := bad3_false hhas3 h9
          have hbad_f : ((if has3 then powSum p e % 3 == 0 else powSum p e % 9 == 0) ||
              powSum p e % 7 == 0 || powSum p e % 11 == 0 || powSum p e % 17 == 0) = false := by
            rw [hb3]
            simp only [Bool.false_or, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
            exact ⟨⟨fun hm => h7 (Nat.dvd_of_mod_eq_zero hm),
                    fun hm => h11 (Nat.dvd_of_mod_eq_zero hm)⟩,
                    fun hm => h17 (Nat.dvd_of_mod_eq_zero hm)⟩
          rw [hbad_f] at hok; simpa using hok
        · have h2 : loopOuter p remMin curM curS has3 f k (p ^ (e0 + 1)) (powSum p (e0 + 1)) = true := by
            simpa [pow_succ, powSum] using h
          exact loopOuter_sound hp hhas3 k (e0 + 1) h2 e (by omega) hlt h9 h7 h11 h17
      · rw [if_neg hok] at h; simp at h

/- ### Part 7: Shared setup and the three conjunct solvers -/

private lemma setup_common
    {e2 e3 e4 p5 e5 p6 e6 p7 e7 p8 e8 p9 e9 p10 e10 : ℕ}
    (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hp5 : p5.Prime) (hp5_odd : Odd p5) (hp5_lo : 31 ≤ p5) (he5 : 1 ≤ e5)
    (hp6 : p6.Prime) (hp6_odd : Odd p6) (hp6_lo : 37 ≤ p6) (h56 : p5 + 2 ≤ p6) (he6 : 1 ≤ e6)
    (hp7 : p7.Prime) (hp7_odd : Odd p7) (hp7_lo : 41 ≤ p7) (h67 : p6 + 2 ≤ p7) (he7 : 1 ≤ e7)
    (hp8 : p8.Prime) (hp8_odd : Odd p8) (hp8_lo : 43 ≤ p8) (h78 : p7 + 2 ≤ p8) (he8 : 1 ≤ e8)
    (hp9 : p9.Prime) (hp9_odd : Odd p9) (hp9_lo : 47 ≤ p9) (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hp10 : p10.Prime) (hp10_odd : Odd p10) (hp10_lo : 53 ≤ p10) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hn_lt : 3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIM)
    (hweird : (3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10).Weird)
    (hprim : ∀ d ∈ (3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10).properDivisors,
      d.Deficient)
    (hsmall :
      let m4 := 9 * 7 ^ e2 * 11 ^ e3 * 17 ^ e4
      let s4 := 13 * powSum 7 e2 * powSum 11 e3 * powSum 17 e4
      let S := s4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10
      let P := m4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10
      2 ≤ e4 →
      s4 < 2 * m4 →
      s4 * (p5 + 1) < 2 * (m4 * p5) →
      s4 * powSum p5 e5 < 2 * (m4 * p5 ^ e5) →
      s4 * powSum p5 e5 * (p6 + 1) < 2 * (m4 * p5 ^ e5 * p6) →
      s4 * powSum p5 e5 * powSum p6 e6 < 2 * (m4 * p5 ^ e5 * p6 ^ e6) →
      s4 * powSum p5 e5 * powSum p6 e6 * (p7 + 1) < 2 * (m4 * p5 ^ e5 * p6 ^ e6 * p7) →
      s4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 < 2 * (m4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) →
      s4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * (p8 + 1) <
        2 * (m4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8) →
      s4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 <
        2 * (m4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) →
      s4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * (p9 + 1) <
        2 * (m4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9) →
      s4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 <
        2 * (m4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) →
      P < LIM → 2 * P < S →
      ¬ 9 ∣ S → ¬ 7 ∣ S → ¬ 11 ∣ S → ¬ 17 ∣ S → ¬ p5 ∣ S → ¬ p6 ∣ S → ¬ p7 ∣ S → ¬ p8 ∣ S →
      7 ≤ S - 2 * P) :
    False := by
  have cop_pow : ∀ {p q a b : ℕ}, p.Prime → q.Prime → p ≠ q → (p ^ a).Coprime (q ^ b) :=
    fun {p _ _ _} hp hq hne => ((hp.coprime_iff_not_dvd.mpr fun h =>
      hne ((hq.eq_one_or_self_of_dvd p h).resolve_left hp.ne_one)).pow_left _).pow_right _
  have c1 : (3 ^ 2).Coprime (7 ^ e2) := cop_pow (by decide) (by decide) (by decide)
  have c2 : (3 ^ 2 * 7 ^ e2).Coprime (11 ^ e3) :=
    (cop_pow (by decide) (by decide) (by decide)).mul_left (cop_pow (by decide) (by decide) (by decide))
  have c3 : (3 ^ 2 * 7 ^ e2 * 11 ^ e3).Coprime (17 ^ e4) :=
    ((cop_pow (by decide) (by decide) (by decide)).mul_left (cop_pow (by decide) (by decide) (by decide))).mul_left
      (cop_pow (by decide) (by decide) (by decide))
  have c4 : ∀ b, (3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 17 ^ e4).Coprime (p5 ^ b) := fun b =>
    (((cop_pow (by decide) hp5 (by omega)).mul_left (cop_pow (by decide) hp5 (by omega))).mul_left
      (cop_pow (by decide) hp5 (by omega))).mul_left (cop_pow (by decide) hp5 (by omega))
  have c5 : ∀ b, (3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 17 ^ e4 * p5 ^ e5).Coprime (p6 ^ b) := fun b =>
    ((((cop_pow (by decide) hp6 (by omega)).mul_left (cop_pow (by decide) hp6 (by omega))).mul_left
      (cop_pow (by decide) hp6 (by omega))).mul_left (cop_pow (by decide) hp6 (by omega))).mul_left
      (cop_pow hp5 hp6 (by omega))
  have c6 : ∀ b, (3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6).Coprime (p7 ^ b) := fun b =>
    (((((cop_pow (by decide) hp7 (by omega)).mul_left (cop_pow (by decide) hp7 (by omega))).mul_left
      (cop_pow (by decide) hp7 (by omega))).mul_left (cop_pow (by decide) hp7 (by omega))).mul_left
      (cop_pow hp5 hp7 (by omega))).mul_left (cop_pow hp6 hp7 (by omega))
  have c7 : ∀ b, (3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7).Coprime (p8 ^ b) := fun b =>
    ((((((cop_pow (by decide) hp8 (by omega)).mul_left (cop_pow (by decide) hp8 (by omega))).mul_left
      (cop_pow (by decide) hp8 (by omega))).mul_left (cop_pow (by decide) hp8 (by omega))).mul_left
      (cop_pow hp5 hp8 (by omega))).mul_left (cop_pow hp6 hp8 (by omega))).mul_left
      (cop_pow hp7 hp8 (by omega))
  have c8 : ∀ b, (3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8).Coprime (p9 ^ b) := fun b =>
    (((((((cop_pow (by decide) hp9 (by omega)).mul_left (cop_pow (by decide) hp9 (by omega))).mul_left
      (cop_pow (by decide) hp9 (by omega))).mul_left (cop_pow (by decide) hp9 (by omega))).mul_left
      (cop_pow hp5 hp9 (by omega))).mul_left (cop_pow hp6 hp9 (by omega))).mul_left
      (cop_pow hp7 hp9 (by omega))).mul_left (cop_pow hp8 hp9 (by omega))
  have c9 : (3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9).Coprime (p10 ^ e10) :=
    ((((((((cop_pow (by decide) hp10 (by omega)).mul_left (cop_pow (by decide) hp10 (by omega))).mul_left
      (cop_pow (by decide) hp10 (by omega))).mul_left (cop_pow (by decide) hp10 (by omega))).mul_left
      (cop_pow hp5 hp10 (by omega))).mul_left (cop_pow hp6 hp10 (by omega))).mul_left
      (cop_pow hp7 hp10 (by omega))).mul_left (cop_pow hp8 hp10 (by omega))).mul_left
      (cop_pow hp9 hp10 (by omega))
  set m4 := 3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 17 ^ e4
  set m5 := m4 * p5 ^ e5
  set m6 := m5 * p6 ^ e6
  set m7 := m6 * p7 ^ e7
  set m8 := m7 * p8 ^ e8
  set m9 := m8 * p9 ^ e9
  set n := m9 * p10 ^ e10
  have hsig_m4 : sigma 1 m4 = 13 * powSum 7 e2 * powSum 11 e3 * powSum 17 e4 := by
    change sigma 1 (3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 17 ^ e4) = _
    rw [isMultiplicative_sigma.map_mul_of_coprime c3,
        isMultiplicative_sigma.map_mul_of_coprime c2,
        isMultiplicative_sigma.map_mul_of_coprime c1,
        sigma_one_apply_prime_pow (by decide), sigma_one_apply_prime_pow (by decide),
        sigma_one_apply_prime_pow (by decide), sigma_one_apply_prime_pow (by decide)]
    have : powSum 3 2 = 13 := by decide
    rw [this]
  have hsig_m5 : sigma 1 m5 = sigma 1 m4 * powSum p5 e5 := by
    dsimp [m5]; rw [isMultiplicative_sigma.map_mul_of_coprime (c4 e5), sigma_one_apply_prime_pow hp5]
  have hsig_m6 : sigma 1 m6 = sigma 1 m5 * powSum p6 e6 := by
    dsimp [m6]; rw [isMultiplicative_sigma.map_mul_of_coprime (c5 e6), sigma_one_apply_prime_pow hp6]
  have hsig_m7 : sigma 1 m7 = sigma 1 m6 * powSum p7 e7 := by
    dsimp [m7]; rw [isMultiplicative_sigma.map_mul_of_coprime (c6 e7), sigma_one_apply_prime_pow hp7]
  have hsig_m8 : sigma 1 m8 = sigma 1 m7 * powSum p8 e8 := by
    dsimp [m8]; rw [isMultiplicative_sigma.map_mul_of_coprime (c7 e8), sigma_one_apply_prime_pow hp8]
  have hsig_m9 : sigma 1 m9 = sigma 1 m8 * powSum p9 e9 := by
    dsimp [m9]; rw [isMultiplicative_sigma.map_mul_of_coprime (c8 e9), sigma_one_apply_prime_pow hp9]
  have hsig_n : sigma 1 n = 13 * powSum 7 e2 * powSum 11 e3 * powSum 17 e4 * powSum p5 e5 *
      powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 := by
    dsimp [n]
    rw [isMultiplicative_sigma.map_mul_of_coprime c9, hsig_m9, hsig_m8, hsig_m7, hsig_m6,
        hsig_m5, hsig_m4, sigma_one_apply_prime_pow hp10]
  by_cases hE7 : 7 ≤ sigma 1 n - 2 * n
  · exact solve_E_ge_7 he2 he3 he4 hp5 hp5_lo he5 hp6 hp6_lo h56 he6 hp7 hp7_lo h67 he7
      hp8 hp8_lo h78 he8 hp9 hp9_lo h89 he9 hp10 hp10_lo h910 he10 hn_lt hweird hsig_n hE7
  · push Not at hE7
    have hab : 2 * n < sigma 1 n := abundant_sigma hweird.1
    have h4_sig : 4 ∣ sigma 1 n := by
      rw [hsig_n]
      exact four_dvd_sigma he2 he3 he4 hp5_odd hp5_lo he5 hp6_odd hp6_lo he6 hp7_odd hp7_lo he7
        hp8_odd hp8_lo he8 hp9_odd hp9_lo he9 hp10_odd hp10_lo he10 hn_lt
    have hn_odd : Odd n := by
      have o1 : Odd (3 ^ 2) := by decide
      have o2 : Odd (7 ^ e2) := Odd.pow (by decide)
      have o3 : Odd (11 ^ e3) := Odd.pow (by decide)
      have o4 : Odd (17 ^ e4) := Odd.pow (by decide)
      have o5 : Odd (p5 ^ e5) := Odd.pow hp5_odd
      have o6 : Odd (p6 ^ e6) := Odd.pow hp6_odd
      have o7 : Odd (p7 ^ e7) := Odd.pow hp7_odd
      have o8 : Odd (p8 ^ e8) := Odd.pow hp8_odd
      have o9 : Odd (p9 ^ e9) := Odd.pow hp9_odd
      have o10 : Odd (p10 ^ e10) := Odd.pow hp10_odd
      exact ((((((((o1.mul o2).mul o3).mul o4).mul o5).mul o6).mul o7).mul o8).mul o9).mul o10
    have hE_mod4 : (sigma 1 n - 2 * n) % 4 = 2 := by
      rcases h4_sig with ⟨q, hq⟩; rcases hn_odd with ⟨r, hr⟩; omega
    have h9n : 9 ∣ n := ⟨7 ^ e2 * 11 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10,
      by dsimp [n, m9, m8, m7, m6, m5, m4]; ring⟩
    have h7n : 7 ∣ n := dvd_trans (dvd_pow_self 7 (n := e2) (by omega))
      ⟨9 * 11 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10,
       by dsimp [n, m9, m8, m7, m6, m5, m4]; ring⟩
    have h11n : 11 ∣ n := dvd_trans (dvd_pow_self 11 (n := e3) (by omega))
      ⟨9 * 7 ^ e2 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10,
       by dsimp [n, m9, m8, m7, m6, m5, m4]; ring⟩
    have h17n : 17 ∣ n := dvd_trans (dvd_pow_self 17 (n := e4) (by omega))
      ⟨9 * 7 ^ e2 * 11 ^ e3 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10,
       by dsimp [n, m9, m8, m7, m6, m5, m4]; ring⟩
    have hp5n : p5 ∣ n := dvd_trans (dvd_pow_self p5 (n := e5) (by omega))
      ⟨m4 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10, by dsimp [n, m9, m8, m7, m6, m5]; ring⟩
    have hp6n : p6 ∣ n := dvd_trans (dvd_pow_self p6 (n := e6) (by omega))
      ⟨m5 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10, by dsimp [n, m9, m8, m7, m6]; ring⟩
    have hp7n : p7 ∣ n := dvd_trans (dvd_pow_self p7 (n := e7) (by omega))
      ⟨m6 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10, by dsimp [n, m9, m8, m7]; ring⟩
    have hp8n : p8 ∣ n := dvd_trans (dvd_pow_self p8 (n := e8) (by omega))
      ⟨m7 * p9 ^ e9 * p10 ^ e10, by dsimp [n, m9, m8]; ring⟩
    obtain ⟨hnot9, hnot7, hnot11, hnot17, hnot5, hnot6, hnotp7, hnot8⟩ :=
      not_dvd_of_e_2_6 hab hE7 hE_mod4 h9n h7n h11n h17n (by omega) hp5n (by omega) hp6n (by omega) hp7n (by omega) hp8n
    rw [hsig_n] at hnot9 hnot7 hnot11 hnot17 hnot5 hnot6 hnotp7 hnot8
    have he4_ge2 : 2 ≤ e4 := by
      by_contra! hlt
      have he1 : e4 = 1 := by omega
      subst he1
      apply hnot9
      have : 9 ∣ powSum 17 1 := by decide
      rcases this with ⟨k, hk⟩
      exact ⟨13 * powSum 7 e2 * powSum 11 e3 * k * powSum p5 e5 * powSum p6 e6 *
        powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10, by rw [hk]; ring⟩
    have def_of : ∀ {d q : ℕ}, 0 < d → 1 < q → d * q = n → sigma 1 d < 2 * d := by
      intro d q hd hq heq
      have hd_lt : d < n := by
        have h1 : d * 1 < d * q := Nat.mul_lt_mul_of_pos_left hq hd
        simpa [heq] using h1
      exact deficient_sigma (Nat.ne_of_gt hd) (hprim d (Nat.mem_properDivisors.mpr ⟨⟨q, heq.symm⟩, hd_lt⟩))
    have pow_gt1 : ∀ {p e : ℕ}, p.Prime → 1 ≤ e → 1 < p ^ e := fun {p e} hp he =>
      calc 1 < 2 := by decide
        _ ≤ p := hp.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
    have mul_gt1 : ∀ {a b : ℕ}, 1 < a → 0 < b → 1 < a * b := fun {a _} ha hb =>
      lt_of_lt_of_le ha (Nat.le_mul_of_pos_right a hb)
    have hgt5 := pow_gt1 hp5 he5; have hgt6 := pow_gt1 hp6 he6; have hgt7 := pow_gt1 hp7 he7
    have hgt8 := pow_gt1 hp8 he8; have hgt9 := pow_gt1 hp9 he9; have hgt10 := pow_gt1 hp10 he10
    have hp6_pos : 0 < p6 ^ e6 := pow_pos hp6.pos e6
    have hp7_pos : 0 < p7 ^ e7 := pow_pos hp7.pos e7
    have hp8_pos : 0 < p8 ^ e8 := pow_pos hp8.pos e8
    have hp9_pos : 0 < p9 ^ e9 := pow_pos hp9.pos e9
    have hp10_pos : 0 < p10 ^ e10 := pow_pos hp10.pos e10
    have hm4_pos : 0 < m4 := by positivity
    have hm5_pos : 0 < m5 := Nat.mul_pos hm4_pos (pow_pos hp5.pos e5)
    have hm6_pos : 0 < m6 := Nat.mul_pos hm5_pos hp6_pos
    have hm7_pos : 0 < m7 := Nat.mul_pos hm6_pos hp7_pos
    have hm8_pos : 0 < m8 := Nat.mul_pos hm7_pos hp8_pos
    have hm9_pos : 0 < m9 := Nat.mul_pos hm8_pos hp9_pos
    have hdef4 : sigma 1 m4 < 2 * m4 :=
      def_of hm4_pos (mul_gt1 hgt5 (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp6_pos hp7_pos) hp8_pos) hp9_pos) hp10_pos))
        (by dsimp [n, m9, m8, m7, m6, m5]; ring)
    have hdef5 : sigma 1 m5 < 2 * m5 :=
      def_of hm5_pos (mul_gt1 hgt6 (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp7_pos hp8_pos) hp9_pos) hp10_pos))
        (by dsimp [n, m9, m8, m7, m6]; ring)
    have hdef6 : sigma 1 m6 < 2 * m6 :=
      def_of hm6_pos (mul_gt1 hgt7 (Nat.mul_pos (Nat.mul_pos hp8_pos hp9_pos) hp10_pos))
        (by dsimp [n, m9, m8, m7]; ring)
    have hdef7 : sigma 1 m7 < 2 * m7 :=
      def_of hm7_pos (mul_gt1 hgt8 (Nat.mul_pos hp9_pos hp10_pos))
        (by dsimp [n, m9, m8]; ring)
    have hdef8 : sigma 1 m8 < 2 * m8 :=
      def_of hm8_pos (mul_gt1 hgt9 hp10_pos)
        (by dsimp [n, m9]; ring)
    have hdef9 : sigma 1 m9 < 2 * m9 := def_of hm9_pos hgt10 rfl
    have hdef5_p : sigma 1 m4 * (p5 + 1) < 2 * (m4 * p5) := by
      have hsig : sigma 1 (m4 * p5) = sigma 1 m4 * (p5 + 1) := by
        have hc : m4.Coprime (p5 ^ 1) := c4 1
        rw [pow_one] at hc
        rw [isMultiplicative_sigma.map_mul_of_coprime hc, ← pow_one p5, sigma_one_apply_prime_pow hp5]
        simp [powSum]
      rw [← hsig]
      have hpe : p5 * p5 ^ (e5 - 1) = p5 ^ e5 := by
        calc p5 * p5 ^ (e5 - 1) = p5 ^ 1 * p5 ^ (e5 - 1) := by ring
          _ = p5 ^ (1 + (e5 - 1)) := (pow_add p5 1 (e5 - 1)).symm
          _ = p5 ^ e5 := by rw [Nat.add_sub_of_le he5]
      exact def_of (Nat.mul_pos hm4_pos hp5.pos)
        (mul_gt1 hgt10 (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos hp5.pos (e5 - 1)) hp6_pos) hp7_pos) hp8_pos) hp9_pos))
        (by calc (m4 * p5) * (p10 ^ e10 * (p5 ^ (e5 - 1) * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9))
              = m4 * (p5 * p5 ^ (e5 - 1)) * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by ring
            _ = n := by rw [hpe])
    have hdef6_p : sigma 1 m5 * (p6 + 1) < 2 * (m5 * p6) := by
      have hsig : sigma 1 (m5 * p6) = sigma 1 m5 * (p6 + 1) := by
        have hc : m5.Coprime (p6 ^ 1) := c5 1
        rw [pow_one] at hc
        rw [isMultiplicative_sigma.map_mul_of_coprime hc, ← pow_one p6, sigma_one_apply_prime_pow hp6]
        simp [powSum]
      rw [← hsig]
      have hpe : p6 * p6 ^ (e6 - 1) = p6 ^ e6 := by
        calc p6 * p6 ^ (e6 - 1) = p6 ^ 1 * p6 ^ (e6 - 1) := by ring
          _ = p6 ^ (1 + (e6 - 1)) := (pow_add p6 1 (e6 - 1)).symm
          _ = p6 ^ e6 := by rw [Nat.add_sub_of_le he6]
      exact def_of (Nat.mul_pos hm5_pos hp6.pos)
        (mul_gt1 hgt10 (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos hp6.pos (e6 - 1)) hp7_pos) hp8_pos) hp9_pos))
        (by calc (m5 * p6) * (p10 ^ e10 * (p6 ^ (e6 - 1) * p7 ^ e7 * p8 ^ e8 * p9 ^ e9))
              = m5 * (p6 * p6 ^ (e6 - 1)) * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by ring
            _ = n := by rw [hpe])
    have hdef7_p : sigma 1 m6 * (p7 + 1) < 2 * (m6 * p7) := by
      have hsig : sigma 1 (m6 * p7) = sigma 1 m6 * (p7 + 1) := by
        have hc : m6.Coprime (p7 ^ 1) := c6 1
        rw [pow_one] at hc
        rw [isMultiplicative_sigma.map_mul_of_coprime hc, ← pow_one p7, sigma_one_apply_prime_pow hp7]
        simp [powSum]
      rw [← hsig]
      have hpe : p7 * p7 ^ (e7 - 1) = p7 ^ e7 := by
        calc p7 * p7 ^ (e7 - 1) = p7 ^ 1 * p7 ^ (e7 - 1) := by ring
          _ = p7 ^ (1 + (e7 - 1)) := (pow_add p7 1 (e7 - 1)).symm
          _ = p7 ^ e7 := by rw [Nat.add_sub_of_le he7]
      exact def_of (Nat.mul_pos hm6_pos hp7.pos)
        (mul_gt1 hgt10 (Nat.mul_pos (Nat.mul_pos (pow_pos hp7.pos (e7 - 1)) hp8_pos) hp9_pos))
        (by calc (m6 * p7) * (p10 ^ e10 * (p7 ^ (e7 - 1) * p8 ^ e8 * p9 ^ e9))
              = m6 * (p7 * p7 ^ (e7 - 1)) * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by ring
            _ = n := by rw [hpe])
    have hdef8_p : sigma 1 m7 * (p8 + 1) < 2 * (m7 * p8) := by
      have hsig : sigma 1 (m7 * p8) = sigma 1 m7 * (p8 + 1) := by
        have hc : m7.Coprime (p8 ^ 1) := c7 1
        rw [pow_one] at hc
        rw [isMultiplicative_sigma.map_mul_of_coprime hc, ← pow_one p8, sigma_one_apply_prime_pow hp8]
        simp [powSum]
      rw [← hsig]
      have hpe : p8 * p8 ^ (e8 - 1) = p8 ^ e8 := by
        calc p8 * p8 ^ (e8 - 1) = p8 ^ 1 * p8 ^ (e8 - 1) := by ring
          _ = p8 ^ (1 + (e8 - 1)) := (pow_add p8 1 (e8 - 1)).symm
          _ = p8 ^ e8 := by rw [Nat.add_sub_of_le he8]
      exact def_of (Nat.mul_pos hm7_pos hp8.pos)
        (mul_gt1 hgt10 (Nat.mul_pos (pow_pos hp8.pos (e8 - 1)) hp9_pos))
        (by calc (m7 * p8) * (p10 ^ e10 * (p8 ^ (e8 - 1) * p9 ^ e9))
              = m7 * (p8 * p8 ^ (e8 - 1)) * p9 ^ e9 * p10 ^ e10 := by ring
            _ = n := by rw [hpe])
    have hdef9_p : sigma 1 m8 * (p9 + 1) < 2 * (m8 * p9) := by
      have hsig : sigma 1 (m8 * p9) = sigma 1 m8 * (p9 + 1) := by
        have hc : m8.Coprime (p9 ^ 1) := c8 1
        rw [pow_one] at hc
        rw [isMultiplicative_sigma.map_mul_of_coprime hc, ← pow_one p9, sigma_one_apply_prime_pow hp9]
        simp [powSum]
      rw [← hsig]
      have hpe : p9 * p9 ^ (e9 - 1) = p9 ^ e9 := by
        calc p9 * p9 ^ (e9 - 1) = p9 ^ 1 * p9 ^ (e9 - 1) := by ring
          _ = p9 ^ (1 + (e9 - 1)) := (pow_add p9 1 (e9 - 1)).symm
          _ = p9 ^ e9 := by rw [Nat.add_sub_of_le he9]
      exact def_of (Nat.mul_pos hm8_pos hp9.pos)
        (mul_gt1 hgt10 (pow_pos hp9.pos (e9 - 1)))
        (by calc (m8 * p9) * (p10 ^ e10 * p9 ^ (e9 - 1))
              = m8 * (p9 * p9 ^ (e9 - 1)) * p10 ^ e10 := by ring
            _ = n := by rw [hpe])
    have h9eq : (3 ^ 2 : ℕ) = 9 := by decide
    rw [hsig_m9, hsig_m8, hsig_m7, hsig_m6, hsig_m5, hsig_m4] at hdef9
    rw [hsig_m8, hsig_m7, hsig_m6, hsig_m5, hsig_m4] at hdef8 hdef9_p
    rw [hsig_m7, hsig_m6, hsig_m5, hsig_m4] at hdef7 hdef8_p
    rw [hsig_m6, hsig_m5, hsig_m4] at hdef6 hdef7_p
    rw [hsig_m5, hsig_m4] at hdef5 hdef6_p
    rw [hsig_m4] at hdef4 hdef5_p
    have hge7 := hsmall he4_ge2
      (by simpa [m4, h9eq] using hdef4)
      (by simpa [m4, h9eq] using hdef5_p)
      (by simpa [m5, m4, h9eq] using hdef5)
      (by simpa [m5, m4, h9eq] using hdef6_p)
      (by simpa [m6, m5, m4, h9eq] using hdef6)
      (by simpa [m6, m5, m4, h9eq] using hdef7_p)
      (by simpa [m7, m6, m5, m4, h9eq] using hdef7)
      (by simpa [m7, m6, m5, m4, h9eq] using hdef8_p)
      (by simpa [m8, m7, m6, m5, m4, h9eq] using hdef8)
      (by simpa [m8, m7, m6, m5, m4, h9eq] using hdef9_p)
      (by simpa [m9, m8, m7, m6, m5, m4, h9eq] using hdef9)
      (by simpa [n, m9, m8, m7, m6, m5, m4, h9eq] using hn_lt)
      (by rw [hsig_n] at hab; simpa [n, m9, m8, m7, m6, m5, m4, h9eq] using hab)
      hnot9 hnot7 hnot11 hnot17 hnot5 hnot6 hnotp7 hnot8
    have hE7' : 13 * powSum 7 e2 * powSum 11 e3 * powSum 17 e4 * powSum p5 e5 * powSum p6 e6 *
        powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 -
        2 * (9 * 7 ^ e2 * 11 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) < 7 := by
      rw [hsig_n] at hE7; simpa [n, m9, m8, m7, m6, m5, m4, h9eq] using hE7
    exact absurd hge7 (not_le.mpr hE7')

private lemma mem1800_or {p : ℕ} (hp : p.Prime) (hlo : 37 ≤ p) : p ∈ primes1800 ∨ 1801 ≤ p := by
  by_cases hle : p ≤ 1800
  · exact Or.inl (mem_of_checkPrimeList89 checkP1800_ok hp hlo hle)
  · exact Or.inr (by omega)

private lemma solve_conj1
    {e2 e3 e4 e5 p6 e6 p7 e7 p8 e8 p9 e9 p10 e10 : ℕ}
    (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5)
    (hp6 : p6.Prime) (hp6_odd : Odd p6) (hp6_33 : 33 ≤ p6) (he6 : 1 ≤ e6)
    (hp7 : p7.Prime) (hp7_odd : Odd p7) (h67 : p6 + 2 ≤ p7) (he7 : 1 ≤ e7)
    (hp8 : p8.Prime) (hp8_odd : Odd p8) (h78 : p7 + 2 ≤ p8) (he8 : 1 ≤ e8)
    (hp9 : p9.Prime) (hp9_odd : Odd p9) (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hp10 : p10.Prime) (hp10_odd : Odd p10) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hn_lt : 3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 17 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIM)
    (hweird : (3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 17 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10).Weird)
    (hprim : ∀ d ∈ (3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 17 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10).properDivisors,
      d.Deficient) : False := by
  have hp6_lo : 37 ≤ p6 := by
    have h33 : p6 ≠ 33 := fun h => by subst h; norm_num at hp6
    have h35 : p6 ≠ 35 := fun h => by subst h; norm_num at hp6
    obtain ⟨k, hk⟩ := hp6_odd; omega
  have hp7_lo : 41 ≤ p7 := by
    have h39 : p7 ≠ 39 := fun h => by subst h; norm_num at hp7
    obtain ⟨k, hk⟩ := hp7_odd; omega
  have hp8_lo : 43 ≤ p8 := by omega
  have hp9_lo : 47 ≤ p9 := by
    have h45 : p9 ≠ 45 := fun h => by subst h; norm_num at hp9
    obtain ⟨k, hk⟩ := hp9_odd; omega
  have hp10_lo : 53 ≤ p10 := by
    have h49 : p10 ≠ 49 := fun h => by subst h; norm_num at hp10
    have h51 : p10 ≠ 51 := fun h => by subst h; norm_num at hp10
    obtain ⟨k, hk⟩ := hp10_odd; omega
  refine setup_common he2 he3 he4 (by decide) (by decide) (le_refl 31) he5
    hp6 hp6_odd hp6_lo (by omega) he6 hp7 hp7_odd hp7_lo h67 he7
    hp8 hp8_odd hp8_lo h78 he8 hp9 hp9_odd hp9_lo h89 he9 hp10 hp10_odd hp10_lo h910 he10
    hn_lt hweird hprim ?_
  dsimp only
  intro he4_ge2 hdef4 _ hdef5 hdef6_p hdef6 hdef7_p hdef7 hdef8_p hdef8 hdef9_p hdef9
    hPlt hab hnot9 hnot7 hnot11 hnot17 hnot5 hnot6 hnotp7 hnot8
  have ndvd_pref : ∀ d a b S : ℕ, S = a * b → ¬ d ∣ S → ¬ d ∣ a :=
    fun _ _ _ _ heq h ha => h (heq ▸ dvd_mul_of_dvd_left ha _)
  have ndvd_fac : ∀ d a b c S : ℕ, S = a * b * c → ¬ d ∣ S → ¬ d ∣ b :=
    fun _ _ _ _ _ heq h hb => h (heq ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hb _) _)
  have hpow : ∀ q e a, 1 ≤ a → a ≤ q → 1 ≤ e → a ≤ q ^ e := fun q e a ha1 ha he =>
    calc a ≤ q := ha
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ e := Nat.pow_le_pow_right (by omega) he
  have a3 := hpow 11 e3 11 (by decide) (le_refl _) he3
  have a4 : 289 ≤ 17 ^ e4 := calc 289 = 17 ^ 2 := by decide
    _ ≤ 17 ^ e4 := Nat.pow_le_pow_right (by decide) he4_ge2
  have a5 := hpow 31 e5 31 (by decide) (le_refl _) he5
  have a6 := hpow p6 e6 37 (by decide) hp6_lo he6
  have a7 := hpow p7 e7 41 (by decide) hp7_lo he7
  have a8 := hpow p8 e8 43 (by decide) hp8_lo he8
  have a9 := hpow p9 e9 47 (by decide) hp9_lo he9
  have a10 := hpow p10 e10 53 (by decide) hp10_lo he10
  have hh0 : (false = true ↔ 3 ∣ (13 : ℕ)) := by decide
  have h1 := loopOuter_sound (by decide : 1 ≤ 7) hh0 12 1 checkConj1_ok e2 he2
    (by
      have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul a3 a4) a5) a6) a7) a8) a9) a10
      calc 9 * 7 ^ e2 * (11 * 289 * 31 * 37 * 41 * 43 * 47 * 53)
          ≤ 9 * 7 ^ e2 * (11 ^ e3 * 17 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) :=
            Nat.mul_le_mul_left _ hmul
        _ = _ := by ring
        _ < LIM := hPlt)
    (ndvd_pref 9 _ (powSum 11 e3 * powSum 17 e4 * powSum 31 e5 * powSum p6 e6 *
      powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) _ (by ring) hnot9)
    (ndvd_fac 7 13 (powSum 7 e2) (powSum 11 e3 * powSum 17 e4 * powSum 31 e5 * powSum p6 e6 *
      powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) _ (by ring) hnot7)
    (ndvd_fac 11 13 (powSum 7 e2) (powSum 11 e3 * powSum 17 e4 * powSum 31 e5 * powSum p6 e6 *
      powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) _ (by ring) hnot11)
    (ndvd_fac 17 13 (powSum 7 e2) (powSum 11 e3 * powSum 17 e4 * powSum 31 e5 * powSum p6 e6 *
      powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) _ (by ring) hnot17)
  have hh1 := has3_step (se := powSum 7 e2) hh0
  have h2 := loopOuter_sound (by decide : 1 ≤ 11) hh1 10 1 (by simpa [powSum] using h1) e3 he3
    (by
      have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul a4 a5) a6) a7) a8) a9) a10
      calc 9 * 7 ^ e2 * 11 ^ e3 * (289 * 31 * 37 * 41 * 43 * 47 * 53)
          ≤ 9 * 7 ^ e2 * 11 ^ e3 * (17 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) :=
            Nat.mul_le_mul_left _ hmul
        _ = _ := by ring
        _ < LIM := hPlt)
    (ndvd_pref 9 _ (powSum 17 e4 * powSum 31 e5 * powSum p6 e6 *
      powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) _ (by ring) hnot9)
    (ndvd_fac 7 (13 * powSum 7 e2) (powSum 11 e3) (powSum 17 e4 * powSum 31 e5 * powSum p6 e6 *
      powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) _ (by ring) hnot7)
    (ndvd_fac 11 (13 * powSum 7 e2) (powSum 11 e3) (powSum 17 e4 * powSum 31 e5 * powSum p6 e6 *
      powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) _ (by ring) hnot11)
    (ndvd_fac 17 (13 * powSum 7 e2) (powSum 11 e3) (powSum 17 e4 * powSum 31 e5 * powSum p6 e6 *
      powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) _ (by ring) hnot17)
  have hh2 := has3_step (se := powSum 11 e3) hh1
  have h289 : (289 : ℕ) = 17 ^ 2 := by decide
  have h307 : (307 : ℕ) = powSum 17 2 := by decide
  have h3 := loopOuter_sound (by decide : 1 ≤ 17) hh2 8 2 (by rw [← h289, ← h307]; exact h2) e4 he4_ge2
    (by
      have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul a5 a6) a7) a8) a9) a10
      calc 9 * 7 ^ e2 * 11 ^ e3 * 17 ^ e4 * (31 * 37 * 41 * 43 * 47 * 53)
          ≤ 9 * 7 ^ e2 * 11 ^ e3 * 17 ^ e4 * (31 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) :=
            Nat.mul_le_mul_left _ hmul
        _ = _ := by ring
        _ < LIM := hPlt)
    (ndvd_pref 9 _ (powSum 31 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) _ (by ring) hnot9)
    (ndvd_fac 7 (13 * powSum 7 e2 * powSum 11 e3) (powSum 17 e4)
      (powSum 31 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) _ (by ring) hnot7)
    (ndvd_fac 11 (13 * powSum 7 e2 * powSum 11 e3) (powSum 17 e4)
      (powSum 31 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) _ (by ring) hnot11)
    (ndvd_fac 17 (13 * powSum 7 e2 * powSum 11 e3) (powSum 17 e4)
      (powSum 31 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) _ (by ring) hnot17)
  have hh3 := has3_step (se := powSum 17 e4) hh2
  have hnot_ab4 : ¬ 2 * (9 * 7 ^ e2 * 11 ^ e3 * 17 ^ e4) ≤ 13 * powSum 7 e2 * powSum 11 e3 * powSum 17 e4 := by omega
  simp only [hnot_ab4, decide_false, Bool.false_or] at h3
  have h4 := loopOuter_sound (by decide : 1 ≤ 31) hh3 8 1 (by simpa [powSum] using h3) e5 he5
    (by
      have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul a6 a7) a8) a9) a10
      calc 9 * 7 ^ e2 * 11 ^ e3 * 17 ^ e4 * 31 ^ e5 * (37 * 41 * 43 * 47 * 53)
          ≤ 9 * 7 ^ e2 * 11 ^ e3 * 17 ^ e4 * 31 ^ e5 * (p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) :=
            Nat.mul_le_mul_left _ hmul
        _ = _ := by ring
        _ < LIM := hPlt)
    (ndvd_pref 9 _ (powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) _ (by ring) hnot9)
    (ndvd_fac 7 (13 * powSum 7 e2 * powSum 11 e3 * powSum 17 e4) (powSum 31 e5)
      (powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) _ (by ring) hnot7)
    (ndvd_fac 11 (13 * powSum 7 e2 * powSum 11 e3 * powSum 17 e4) (powSum 31 e5)
      (powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) _ (by ring) hnot11)
    (ndvd_fac 17 (13 * powSum 7 e2 * powSum 11 e3 * powSum 17 e4) (powSum 31 e5)
      (powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) _ (by ring) hnot17)
  have hh4 := has3_step (se := powSum 31 e5) hh3
  have hs5_7 : 7 ≤ 13 * powSum 7 e2 * powSum 11 e3 * powSum 17 e4 * powSum 31 e5 := by
    have : 1 ≤ powSum 7 e2 * powSum 11 e3 * powSum 17 e4 * powSum 31 e5 :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (powSum_pos 7 e2) (powSum_pos 11 e3)) (powSum_pos 17 e4)) (powSum_pos 31 e5)
    have hmul : 13 * 1 ≤ 13 * (powSum 7 e2 * powSum 11 e3 * powSum 17 e4 * powSum 31 e5) :=
      Nat.mul_le_mul_left 13 this
    have heq : 13 * (powSum 7 e2 * powSum 11 e3 * powSum 17 e4 * powSum 31 e5) =
        13 * powSum 7 e2 * powSum 11 e3 * powSum 17 e4 * powSum 31 e5 := by ring
    omega
  exact checkM5_sound h4 (by positivity) hs5_7 hdef5 hdef6_p hdef6 hdef7_p hdef7 hdef8_p hdef8
    hdef9_p hdef9 hh4 primes1800_sorted primes1800_le primes1800_ge37
    hp6 hp6_lo he6 hp7 h67 he7 hp8 h78 he8 hp9 (by omega) h89 he9 hp10 h910 he10
    (mem1800_or hp6 hp6_lo) (mem1800_or hp7 (by omega)) (mem1800_or hp8 (by omega)) (mem1800_or hp9 (by omega))
    hPlt hab hnot9 hnot7 hnot11 hnot17 hnot5 hnot6 hnotp7 hnot8

private lemma solve_conj2
    {e2 e3 e4 p5 e5 p6 e6 p7 e7 p8 e8 p9 e9 p10 e10 : ℕ}
    (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hp5 : p5.Prime) (hp5_odd : Odd p5) (hp5_39 : 39 ≤ p5) (he5 : 1 ≤ e5)
    (hp6 : p6.Prime) (hp6_odd : Odd p6) (h56 : p5 + 2 ≤ p6) (he6 : 1 ≤ e6)
    (hp7 : p7.Prime) (hp7_odd : Odd p7) (h67 : p6 + 2 ≤ p7) (he7 : 1 ≤ e7)
    (hp8 : p8.Prime) (hp8_odd : Odd p8) (h78 : p7 + 2 ≤ p8) (he8 : 1 ≤ e8)
    (hp9 : p9.Prime) (hp9_odd : Odd p9) (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hp10 : p10.Prime) (hp10_odd : Odd p10) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hn_lt : 3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIM)
    (hweird : (3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10).Weird)
    (hprim : ∀ d ∈ (3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10).properDivisors,
      d.Deficient) : False := by
  have hp5_lo : 41 ≤ p5 := by
    have h39 : p5 ≠ 39 := fun h => by subst h; norm_num at hp5
    obtain ⟨k, hk⟩ := hp5_odd; omega
  have hp6_lo : 43 ≤ p6 := by omega
  have hp7_lo : 47 ≤ p7 := by
    have h45 : p7 ≠ 45 := fun h => by subst h; norm_num at hp7
    obtain ⟨k, hk⟩ := hp7_odd; omega
  have hp8_lo : 53 ≤ p8 := by
    have h49 : p8 ≠ 49 := fun h => by subst h; norm_num at hp8
    have h51 : p8 ≠ 51 := fun h => by subst h; norm_num at hp8
    obtain ⟨k, hk⟩ := hp8_odd; omega
  have hp9_lo : 59 ≤ p9 := by
    have h55 : p9 ≠ 55 := fun h => by subst h; norm_num at hp9
    have h57 : p9 ≠ 57 := fun h => by subst h; norm_num at hp9
    obtain ⟨k, hk⟩ := hp9_odd; omega
  have hp10_lo : 61 ≤ p10 := by omega
  refine setup_common he2 he3 he4 hp5 hp5_odd (by omega) he5
    hp6 hp6_odd (by omega) h56 he6 hp7 hp7_odd (by omega) h67 he7
    hp8 hp8_odd (by omega) h78 he8 hp9 hp9_odd (by omega) h89 he9 hp10 hp10_odd (by omega) h910 he10
    hn_lt hweird hprim ?_
  dsimp only
  intro he4_ge2 hdef4 hdef5_p hdef5 hdef6_p hdef6 hdef7_p hdef7 hdef8_p hdef8 hdef9_p hdef9
    hPlt hab hnot9 hnot7 hnot11 hnot17 hnot5 hnot6 hnotp7 hnot8
  have ndvd_pref : ∀ d a b S : ℕ, S = a * b → ¬ d ∣ S → ¬ d ∣ a :=
    fun _ _ _ _ heq h ha => h (heq ▸ dvd_mul_of_dvd_left ha _)
  have ndvd_fac : ∀ d a b c S : ℕ, S = a * b * c → ¬ d ∣ S → ¬ d ∣ b :=
    fun _ _ _ _ _ heq h hb => h (heq ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hb _) _)
  have hpow : ∀ q e a, 1 ≤ a → a ≤ q → 1 ≤ e → a ≤ q ^ e := fun q e a ha1 ha he =>
    calc a ≤ q := ha
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ e := Nat.pow_le_pow_right (by omega) he
  have a3 := hpow 11 e3 11 (by decide) (le_refl _) he3
  have a4 : 289 ≤ 17 ^ e4 := calc 289 = 17 ^ 2 := by decide
    _ ≤ 17 ^ e4 := Nat.pow_le_pow_right (by decide) he4_ge2
  have a5 := hpow p5 e5 41 (by decide) hp5_lo he5
  have a6 := hpow p6 e6 43 (by decide) hp6_lo he6
  have a7 := hpow p7 e7 47 (by decide) hp7_lo he7
  have a8 := hpow p8 e8 53 (by decide) hp8_lo he8
  have a9 := hpow p9 e9 59 (by decide) hp9_lo he9
  have a10 := hpow p10 e10 61 (by decide) hp10_lo he10
  have hh0 : (false = true ↔ 3 ∣ (13 : ℕ)) := by decide
  have h1 := loopOuter_sound (by decide : 1 ≤ 7) hh0 12 1 (by simpa [checkConj2, powSum] using checkConj2_ok) e2 he2
    (by
      have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul a3 a4) a5) a6) a7) a8) a9) a10
      calc 9 * 7 ^ e2 * (11 * 289 * 41 * 43 * 47 * 53 * 59 * 61)
          ≤ 9 * 7 ^ e2 * (11 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) :=
            Nat.mul_le_mul_left _ hmul
        _ = _ := by ring
        _ < LIM := hPlt)
    (ndvd_pref 9 _ (powSum 11 e3 * powSum 17 e4 * powSum p5 e5 * powSum p6 e6 *
      powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) _ (by ring) hnot9)
    (ndvd_fac 7 13 (powSum 7 e2) (powSum 11 e3 * powSum 17 e4 * powSum p5 e5 * powSum p6 e6 *
      powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) _ (by ring) hnot7)
    (ndvd_fac 11 13 (powSum 7 e2) (powSum 11 e3 * powSum 17 e4 * powSum p5 e5 * powSum p6 e6 *
      powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) _ (by ring) hnot11)
    (ndvd_fac 17 13 (powSum 7 e2) (powSum 11 e3 * powSum 17 e4 * powSum p5 e5 * powSum p6 e6 *
      powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) _ (by ring) hnot17)
  have hh1 := has3_step (se := powSum 7 e2) hh0
  have h2 := loopOuter_sound (by decide : 1 ≤ 11) hh1 10 1 (by simpa [powSum] using h1) e3 he3
    (by
      have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul a4 a5) a6) a7) a8) a9) a10
      calc 9 * 7 ^ e2 * 11 ^ e3 * (289 * 41 * 43 * 47 * 53 * 59 * 61)
          ≤ 9 * 7 ^ e2 * 11 ^ e3 * (17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) :=
            Nat.mul_le_mul_left _ hmul
        _ = _ := by ring
        _ < LIM := hPlt)
    (ndvd_pref 9 _ (powSum 17 e4 * powSum p5 e5 * powSum p6 e6 *
      powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) _ (by ring) hnot9)
    (ndvd_fac 7 (13 * powSum 7 e2) (powSum 11 e3) (powSum 17 e4 * powSum p5 e5 * powSum p6 e6 *
      powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) _ (by ring) hnot7)
    (ndvd_fac 11 (13 * powSum 7 e2) (powSum 11 e3) (powSum 17 e4 * powSum p5 e5 * powSum p6 e6 *
      powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) _ (by ring) hnot11)
    (ndvd_fac 17 (13 * powSum 7 e2) (powSum 11 e3) (powSum 17 e4 * powSum p5 e5 * powSum p6 e6 *
      powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) _ (by ring) hnot17)
  have hh2 := has3_step (se := powSum 11 e3) hh1
  have h289 : (289 : ℕ) = 17 ^ 2 := by decide
  have h307 : (307 : ℕ) = powSum 17 2 := by decide
  have h3 := loopOuter_sound (by decide : 1 ≤ 17) hh2 8 2 (by rw [← h289, ← h307]; exact h2) e4 he4_ge2
    (by
      have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul a5 a6) a7) a8) a9) a10
      calc 9 * 7 ^ e2 * 11 ^ e3 * 17 ^ e4 * (41 * 43 * 47 * 53 * 59 * 61)
          ≤ 9 * 7 ^ e2 * 11 ^ e3 * 17 ^ e4 * (p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) :=
            Nat.mul_le_mul_left _ hmul
        _ = _ := by ring
        _ < LIM := hPlt)
    (ndvd_pref 9 _ (powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) _ (by ring) hnot9)
    (ndvd_fac 7 (13 * powSum 7 e2 * powSum 11 e3) (powSum 17 e4)
      (powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) _ (by ring) hnot7)
    (ndvd_fac 11 (13 * powSum 7 e2 * powSum 11 e3) (powSum 17 e4)
      (powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) _ (by ring) hnot11)
    (ndvd_fac 17 (13 * powSum 7 e2 * powSum 11 e3) (powSum 17 e4)
      (powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) _ (by ring) hnot17)
  have hh3 := has3_step (se := powSum 17 e4) hh2
  set m4 := 9 * 7 ^ e2 * 11 ^ e3 * 17 ^ e4
  set s4 := 13 * powSum 7 e2 * powSum 11 e3 * powSum 17 e4
  simp only [checkM4C2] at h3
  rw [if_neg (by omega : ¬ 2 * m4 ≤ s4)] at h3
  set lo := max 41 (s4 / (2 * m4 - s4) + 1)
  have hlo : lo ≤ p5 := max_le hp5_lo (def_jump_le hdef4 hdef5_p)
  have hm4_pos : 0 < m4 := by positivity
  have hnot_lim : ¬ (LIM - 1) / m4 < lo * (lo + 2) * (lo + 4) * (lo + 6) * (lo + 8) * (lo + 10) := by
    rw [div_lim_lt_iff hm4_pos]
    have hlo1 : 1 ≤ lo := le_trans (Nat.succ_le_succ (Nat.zero_le _)) (le_max_right _ _)
    have b5 := hpow p5 e5 lo hlo1 hlo he5
    have b6 := hpow p6 e6 (lo + 2) (by omega) (by omega) he6
    have b7 := hpow p7 e7 (lo + 4) (by omega) (by omega) he7
    have b8 := hpow p8 e8 (lo + 6) (by omega) (by omega) he8
    have b9 := hpow p9 e9 (lo + 8) (by omega) (by omega) he9
    have b10 := hpow p10 e10 (lo + 10) (by omega) (by omega) he10
    have : m4 * (lo * (lo + 2) * (lo + 4) * (lo + 6) * (lo + 8) * (lo + 10)) ≤
        m4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by
      calc _ = m4 * lo * (lo + 2) * (lo + 4) * (lo + 6) * (lo + 8) * (lo + 10) := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul (Nat.mul_le_mul_left m4 b5) b6) b7) b8) b9) b10
    omega
  rw [if_neg hnot_lim] at h3
  obtain ⟨rest5, hsort5, hle5, hge5, hp6_5, hp7_5, hp8_5, hp9_5, hM5⟩ :=
    loopP5_sound hm4_pos hh3 hlo hp5 he5 hp6 h56 he6 hp7 h67 he7 hp8 h78 he8 hp9 h89 he9 hp10 h910 he10 hPlt hab
      (ndvd_pref 9 _ (powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) _ (by ring) hnot9)
      (ndvd_fac 7 s4 (powSum p5 e5) (powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) _ (by ring) hnot7)
      (ndvd_fac 11 s4 (powSum p5 e5) (powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) _ (by ring) hnot11)
      (ndvd_fac 17 s4 (powSum p5 e5) (powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) _ (by ring) hnot17)
      primes1800 primes1800_sorted primes1800_le primes1800_ge37
      (mem1800_or hp5 (by omega)) (mem1800_or hp6 (by omega)) (mem1800_or hp7 (by omega))
      (mem1800_or hp8 (by omega)) (mem1800_or hp9 (by omega)) h3
  have hh4 := has3_step (se := powSum p5 e5) hh3
  have hs5_7 : 7 ≤ s4 * powSum p5 e5 := by
    have : 1 ≤ powSum 7 e2 * powSum 11 e3 * powSum 17 e4 * powSum p5 e5 :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (powSum_pos 7 e2) (powSum_pos 11 e3)) (powSum_pos 17 e4)) (powSum_pos p5 e5)
    have hmul : 13 * 1 ≤ 13 * (powSum 7 e2 * powSum 11 e3 * powSum 17 e4 * powSum p5 e5) :=
      Nat.mul_le_mul_left 13 this
    have heq : 13 * (powSum 7 e2 * powSum 11 e3 * powSum 17 e4 * powSum p5 e5) = s4 * powSum p5 e5 := by dsimp [s4]; ring
    omega
  exact checkM5_sound hM5 (Nat.mul_pos hm4_pos (pow_pos hp5.pos e5)) hs5_7 hdef5 hdef6_p hdef6
    hdef7_p hdef7 hdef8_p hdef8 hdef9_p hdef9 hh4 hsort5 hle5 hge5
    hp6 h56 he6 hp7 h67 he7 hp8 h78 he8 hp9 (by omega) h89 he9 hp10 h910 he10
    hp6_5 hp7_5 hp8_5 hp9_5 hPlt hab hnot9 hnot7 hnot11 hnot17 hnot5 hnot6 hnotp7 hnot8

private lemma solve_conj3
    {e3 e5 p6 e6 p7 e7 p8 e8 p9 e9 p10 e10 : ℕ}
    (he3 : 1 ≤ e3) (he5 : 1 ≤ e5)
    (hp6 : p6.Prime) (hp6_odd : Odd p6) (hp6_105 : 105 ≤ p6) (he6 : 1 ≤ e6)
    (hp7 : p7.Prime) (hp7_odd : Odd p7) (h67 : p6 + 2 ≤ p7) (he7 : 1 ≤ e7)
    (hp8 : p8.Prime) (hp8_odd : Odd p8) (h78 : p7 + 2 ≤ p8) (he8 : 1 ≤ e8)
    (hp9 : p9.Prime) (hp9_odd : Odd p9) (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hp10 : p10.Prime) (hp10_odd : Odd p10) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hn_lt : 3 ^ 2 * 7 ^ 1 * 11 ^ e3 * 17 ^ 2 * 37 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIM)
    (hweird : (3 ^ 2 * 7 ^ 1 * 11 ^ e3 * 17 ^ 2 * 37 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10).Weird)
    (hprim : ∀ d ∈ (3 ^ 2 * 7 ^ 1 * 11 ^ e3 * 17 ^ 2 * 37 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10).properDivisors,
      d.Deficient) : False := by
  have hp6_lo : 107 ≤ p6 := by
    have h105 : p6 ≠ 105 := fun h => by subst h; norm_num at hp6
    obtain ⟨k, hk⟩ := hp6_odd; omega
  have hp7_lo : 109 ≤ p7 := by omega
  have hp8_lo : 113 ≤ p8 := by
    have h111 : p8 ≠ 111 := fun h => by subst h; norm_num at hp8
    obtain ⟨k, hk⟩ := hp8_odd; omega
  have hp9_lo : 127 ≤ p9 := by
    have h115 : p9 ≠ 115 := fun h => by subst h; norm_num at hp9
    have h117 : p9 ≠ 117 := fun h => by subst h; norm_num at hp9
    have h119 : p9 ≠ 119 := fun h => by subst h; norm_num at hp9
    have h121 : p9 ≠ 121 := fun h => by subst h; norm_num at hp9
    have h123 : p9 ≠ 123 := fun h => by subst h; norm_num at hp9
    have h125 : p9 ≠ 125 := fun h => by subst h; norm_num at hp9
    obtain ⟨k, hk⟩ := hp9_odd; omega
  have hp10_lo : 131 ≤ p10 := by
    have h129 : p10 ≠ 129 := fun h => by subst h; norm_num at hp10
    obtain ⟨k, hk⟩ := hp10_odd; omega
  refine setup_common (le_refl 1) he3 (by decide) (by decide) (by decide) (by decide) he5
    hp6 hp6_odd (by omega) (by omega) he6 hp7 hp7_odd (by omega) h67 he7
    hp8 hp8_odd (by omega) h78 he8 hp9 hp9_odd (by omega) h89 he9 hp10 hp10_odd (by omega) h910 he10
    hn_lt hweird hprim ?_
  dsimp only
  intro _ hdef4 _ hdef5 hdef6_p hdef6 hdef7_p hdef7 hdef8_p hdef8 hdef9_p hdef9
    hPlt hab hnot9 hnot7 hnot11 hnot17 hnot5 hnot6 hnotp7 hnot8
  have ndvd_pref : ∀ d a b S : ℕ, S = a * b → ¬ d ∣ S → ¬ d ∣ a :=
    fun _ _ _ _ heq h ha => h (heq ▸ dvd_mul_of_dvd_left ha _)
  have ndvd_fac : ∀ d a b c S : ℕ, S = a * b * c → ¬ d ∣ S → ¬ d ∣ b :=
    fun _ _ _ _ _ heq h hb => h (heq ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hb _) _)
  have hpow : ∀ q e a, 1 ≤ a → a ≤ q → 1 ≤ e → a ≤ q ^ e := fun q e a ha1 ha he =>
    calc a ≤ q := ha
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ e := Nat.pow_le_pow_right (by omega) he
  have a5 := hpow 37 e5 37 (by decide) (le_refl _) he5
  have a6 := hpow p6 e6 107 (by decide) hp6_lo he6
  have a7 := hpow p7 e7 109 (by decide) hp7_lo he7
  have a8 := hpow p8 e8 113 (by decide) hp8_lo he8
  have a9 := hpow p9 e9 127 (by decide) hp9_lo he9
  have a10 := hpow p10 e10 131 (by decide) hp10_lo he10
  have hp7_1 : powSum 7 1 = 8 := by decide
  have hp17_2 : powSum 17 2 = 307 := by decide
  have hh0 : (false = true ↔ 3 ∣ (104 : ℕ)) := by decide
  have h1 := loopOuter_sound (by decide : 1 ≤ 11) hh0 10 1 checkConj3_ok e3 he3
    (by
      have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul a5 a6) a7) a8) a9) a10
      calc 63 * 11 ^ e3 * (289 * 37 * 107 * 109 * 113 * 127 * 131)
          = (63 * 11 ^ e3 * 289) * (37 * 107 * 109 * 113 * 127 * 131) := by ring
        _ ≤ (63 * 11 ^ e3 * 289) * (37 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) :=
            Nat.mul_le_mul_left _ hmul
        _ = 9 * 7 ^ 1 * 11 ^ e3 * 17 ^ 2 * 37 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by ring
        _ < LIM := hPlt)
    (ndvd_pref 9 _ (307 * powSum 37 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) _
      (by rw [hp7_1, hp17_2]; ring) hnot9)
    (ndvd_fac 7 104 (powSum 11 e3) (307 * powSum 37 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) _
      (by rw [hp7_1, hp17_2]; ring) hnot7)
    (ndvd_fac 11 104 (powSum 11 e3) (307 * powSum 37 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) _
      (by rw [hp7_1, hp17_2]; ring) hnot11)
    (ndvd_fac 17 104 (powSum 11 e3) (307 * powSum 37 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) _
      (by rw [hp7_1, hp17_2]; ring) hnot17)
  have hh1 := has3_step (se := powSum 11 e3) hh0
  have hh2 : (false || powSum 11 e3 % 3 == 0) = true ↔ 3 ∣ 104 * powSum 11 e3 * 307 := by
    rw [hh1]
    exact ⟨fun h => dvd_mul_of_dvd_left h _,
      fun h => ((Nat.Prime.dvd_mul (by decide : Nat.Prime 3)).mp h).resolve_right (by decide)⟩
  have hm4_eq : 63 * 11 ^ e3 * 289 = 9 * 7 ^ 1 * 11 ^ e3 * 17 ^ 2 := by ring
  have hs4_eq : 104 * powSum 11 e3 * 307 = 13 * powSum 7 1 * powSum 11 e3 * powSum 17 2 := by
    rw [hp7_1, hp17_2]
  rw [if_neg (by rw [hm4_eq, hs4_eq]; omega : ¬ 2 * (63 * 11 ^ e3 * 289) ≤ 104 * powSum 11 e3 * 307)] at h1
  have h2 := loopOuter_sound (by decide : 1 ≤ 37) hh2 8 1 (by simpa [powSum] using h1) e5 he5
    (by
      have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul a6 a7) a8) a9) a10
      calc 63 * 11 ^ e3 * 289 * 37 ^ e5 * (107 * 109 * 113 * 127 * 131)
          ≤ 63 * 11 ^ e3 * 289 * 37 ^ e5 * (p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) :=
            Nat.mul_le_mul_left _ hmul
        _ = 9 * 7 ^ 1 * 11 ^ e3 * 17 ^ 2 * 37 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by ring
        _ < LIM := hPlt)
    (ndvd_pref 9 _ (powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) _
      (by rw [hs4_eq]; ring) hnot9)
    (ndvd_fac 7 (104 * powSum 11 e3 * 307) (powSum 37 e5)
      (powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) _ (by rw [hs4_eq]; ring) hnot7)
    (ndvd_fac 11 (104 * powSum 11 e3 * 307) (powSum 37 e5)
      (powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) _ (by rw [hs4_eq]; ring) hnot11)
    (ndvd_fac 17 (104 * powSum 11 e3 * 307) (powSum 37 e5)
      (powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) _ (by rw [hs4_eq]; ring) hnot17)
  have hh3 := has3_step (se := powSum 37 e5) hh2
  rw [hm4_eq, hs4_eq] at h2
  rw [hs4_eq] at hh3
  have hs5_7 : 7 ≤ 13 * powSum 7 1 * powSum 11 e3 * powSum 17 2 * powSum 37 e5 := by
    have : 1 ≤ powSum 7 1 * powSum 11 e3 * powSum 17 2 * powSum 37 e5 :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (powSum_pos 7 1) (powSum_pos 11 e3)) (powSum_pos 17 2)) (powSum_pos 37 e5)
    have hmul : 13 * 1 ≤ 13 * (powSum 7 1 * powSum 11 e3 * powSum 17 2 * powSum 37 e5) :=
      Nat.mul_le_mul_left 13 this
    have heq : 13 * (powSum 7 1 * powSum 11 e3 * powSum 17 2 * powSum 37 e5) =
        13 * powSum 7 1 * powSum 11 e3 * powSum 17 2 * powSum 37 e5 := by ring
    omega
  exact checkM5_sound h2 (by positivity) hs5_7 hdef5 hdef6_p hdef6 hdef7_p hdef7 hdef8_p hdef8
    hdef9_p hdef9 hh3 primes1800_sorted primes1800_le primes1800_ge37
    hp6 hp6_lo he6 hp7 h67 he7 hp8 h78 he8 hp9 (by omega) h89 he9 hp10 h910 he10
    (mem1800_or hp6 (by omega)) (mem1800_or hp7 (by omega)) (mem1800_or hp8 (by omega)) (mem1800_or hp9 (by omega))
    hPlt hab hnot9 hnot7 hnot11 hnot17 hnot5 hnot6 hnotp7 hnot8

end OMA.Erdos470M11781

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H4 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H4]
  refine ⟨?_, ?_, ?_⟩
  · intro xs ys ⟨hxs, hys, hlen⟩ _ hn_lt hweird hprim
    rcases xs with _ | ⟨⟨p1, e1⟩, xs1⟩; · cases hxs
    rcases xs1 with _ | ⟨⟨p2, e2⟩, xs2⟩; · cases hxs with | cons _ h => cases h
    rcases xs2 with _ | ⟨⟨p3, e3⟩, xs3⟩; · cases hxs with | cons _ h => cases h with | cons _ h => cases h
    rcases xs3 with _ | ⟨⟨p4, e4⟩, xs4⟩; · cases hxs with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
    rcases xs4 with _ | ⟨⟨p5, e5⟩, xs5⟩; · cases hxs with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
    rcases xs5 with _ | ⟨_, _⟩
    · cases hxs with
      | cons h1 hxs => cases hxs with
        | cons h2 hxs => cases hxs with
          | cons h3 hxs => cases hxs with
            | cons h4 hxs => cases hxs with
              | cons h5 _ =>
                rcases h1 with ⟨_, rfl, _, he1eq⟩; have he1 : e1 = 2 := (he1eq rfl).symm; subst he1
                rcases h2 with ⟨_, rfl, he2, _⟩
                rcases h3 with ⟨_, rfl, he3, _⟩
                rcases h4 with ⟨_, rfl, he4, _⟩
                rcases h5 with ⟨_, rfl, he5, _⟩
                rcases ys with _ | ⟨⟨p6, e6⟩, ys1⟩; · simp at hlen
                rcases ys1 with _ | ⟨⟨p7, e7⟩, ys2⟩; · simp at hlen
                rcases ys2 with _ | ⟨⟨p8, e8⟩, ys3⟩; · simp at hlen
                rcases ys3 with _ | ⟨⟨p9, e9⟩, ys4⟩; · simp at hlen
                rcases ys4 with _ | ⟨⟨p10, e10⟩, ys5⟩; · simp at hlen
                rcases ys5 with _ | ⟨_, _⟩
                · simp only [List.foldr] at hys
                  rcases hys with ⟨hp6_33, _, hp6, hp6_odd, he6,
                    ⟨h67, _, hp7, hp7_odd, he7,
                    ⟨h78, _, hp8, hp8_odd, he8,
                    ⟨h89, _, hp9, hp9_odd, he9,
                    ⟨h910, _, hp10, hp10_odd, he10, _⟩⟩⟩⟩⟩
                  have hprod :
                      ((([(3, 2), (7, e2), (11, e3), (17, e4), (31, e5)] ++
                        [(p6, e6), (p7, e7), (p8, e8), (p9, e9), (p10, e10)]).map
                        fun (x : ℕ × ℕ) => x.1 ^ x.2).prod) =
                      3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 17 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by
                    simp [mul_assoc]
                  rw [hprod] at hn_lt hweird hprim
                  have hlim : (10 ^ 21 : ℕ) = OMA.Erdos470M11781.LIM := by decide
                  rw [hlim] at hn_lt
                  exact OMA.Erdos470M11781.solve_conj1 he2 he3 he4 he5
                    hp6 hp6_odd hp6_33 he6 hp7 hp7_odd h67 he7 hp8 hp8_odd h78 he8
                    hp9 hp9_odd h89 he9 hp10 hp10_odd h910 he10 hn_lt hweird hprim
                · simp at hlen
    · cases hxs with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  · intro xs ys ⟨hxs, hys, hlen⟩ _ hn_lt hweird hprim
    rcases xs with _ | ⟨⟨p1, e1⟩, xs1⟩; · cases hxs
    rcases xs1 with _ | ⟨⟨p2, e2⟩, xs2⟩; · cases hxs with | cons _ h => cases h
    rcases xs2 with _ | ⟨⟨p3, e3⟩, xs3⟩; · cases hxs with | cons _ h => cases h with | cons _ h => cases h
    rcases xs3 with _ | ⟨⟨p4, e4⟩, xs4⟩; · cases hxs with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
    rcases xs4 with _ | ⟨_, _⟩
    · cases hxs with
      | cons h1 hxs => cases hxs with
        | cons h2 hxs => cases hxs with
          | cons h3 hxs => cases hxs with
            | cons h4 _ =>
              rcases h1 with ⟨_, rfl, _, he1eq⟩; have he1 : e1 = 2 := (he1eq rfl).symm; subst he1
              rcases h2 with ⟨_, rfl, he2, _⟩
              rcases h3 with ⟨_, rfl, he3, _⟩
              rcases h4 with ⟨_, rfl, he4, _⟩
              rcases ys with _ | ⟨⟨p5, e5⟩, ys1⟩; · simp at hlen
              rcases ys1 with _ | ⟨⟨p6, e6⟩, ys2⟩; · simp at hlen
              rcases ys2 with _ | ⟨⟨p7, e7⟩, ys3⟩; · simp at hlen
              rcases ys3 with _ | ⟨⟨p8, e8⟩, ys4⟩; · simp at hlen
              rcases ys4 with _ | ⟨⟨p9, e9⟩, ys5⟩; · simp at hlen
              rcases ys5 with _ | ⟨⟨p10, e10⟩, ys6⟩; · simp at hlen
              rcases ys6 with _ | ⟨_, _⟩
              · simp only [List.foldr] at hys
                rcases hys with ⟨hp5_39, _, hp5, hp5_odd, he5,
                  ⟨h56, _, hp6, hp6_odd, he6,
                  ⟨h67, _, hp7, hp7_odd, he7,
                  ⟨h78, _, hp8, hp8_odd, he8,
                  ⟨h89, _, hp9, hp9_odd, he9,
                  ⟨h910, _, hp10, hp10_odd, he10, _⟩⟩⟩⟩⟩⟩
                have hprod :
                    ((([(3, 2), (7, e2), (11, e3), (17, e4)] ++
                      [(p5, e5), (p6, e6), (p7, e7), (p8, e8), (p9, e9), (p10, e10)]).map
                      fun (x : ℕ × ℕ) => x.1 ^ x.2).prod) =
                    3 ^ 2 * 7 ^ e2 * 11 ^ e3 * 17 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by
                  simp [mul_assoc]
                rw [hprod] at hn_lt hweird hprim
                have hlim : (10 ^ 21 : ℕ) = OMA.Erdos470M11781.LIM := by decide
                rw [hlim] at hn_lt
                exact OMA.Erdos470M11781.solve_conj2 he2 he3 he4
                  hp5 hp5_odd hp5_39 he5 hp6 hp6_odd h56 he6 hp7 hp7_odd h67 he7
                  hp8 hp8_odd h78 he8 hp9 hp9_odd h89 he9 hp10 hp10_odd h910 he10 hn_lt hweird hprim
              · simp at hlen
    · cases hxs with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
  · intro xs ys ⟨hxs, hys, hlen⟩ _ hn_lt hweird hprim
    rcases xs with _ | ⟨⟨p1, e1⟩, xs1⟩; · cases hxs
    rcases xs1 with _ | ⟨⟨p2, e2⟩, xs2⟩; · cases hxs with | cons _ h => cases h
    rcases xs2 with _ | ⟨⟨p3, e3⟩, xs3⟩; · cases hxs with | cons _ h => cases h with | cons _ h => cases h
    rcases xs3 with _ | ⟨⟨p4, e4⟩, xs4⟩; · cases hxs with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
    rcases xs4 with _ | ⟨⟨p5, e5⟩, xs5⟩; · cases hxs with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
    rcases xs5 with _ | ⟨_, _⟩
    · cases hxs with
      | cons h1 hxs => cases hxs with
        | cons h2 hxs => cases hxs with
          | cons h3 hxs => cases hxs with
            | cons h4 hxs => cases hxs with
              | cons h5 _ =>
                rcases h1 with ⟨_, rfl, _, he1eq⟩; have he1 : e1 = 2 := (he1eq rfl).symm; subst he1
                rcases h2 with ⟨_, rfl, _, he2eq⟩; have he2 : e2 = 1 := (he2eq rfl).symm; subst he2
                rcases h3 with ⟨_, rfl, he3, _⟩
                rcases h4 with ⟨_, rfl, _, he4eq⟩; have he4 : e4 = 2 := (he4eq rfl).symm; subst he4
                rcases h5 with ⟨_, rfl, he5, _⟩
                rcases ys with _ | ⟨⟨p6, e6⟩, ys1⟩; · simp at hlen
                rcases ys1 with _ | ⟨⟨p7, e7⟩, ys2⟩; · simp at hlen
                rcases ys2 with _ | ⟨⟨p8, e8⟩, ys3⟩; · simp at hlen
                rcases ys3 with _ | ⟨⟨p9, e9⟩, ys4⟩; · simp at hlen
                rcases ys4 with _ | ⟨⟨p10, e10⟩, ys5⟩; · simp at hlen
                rcases ys5 with _ | ⟨_, _⟩
                · simp only [List.foldr] at hys
                  rcases hys with ⟨hp6_105, _, hp6, hp6_odd, he6,
                    ⟨h67, _, hp7, hp7_odd, he7,
                    ⟨h78, _, hp8, hp8_odd, he8,
                    ⟨h89, _, hp9, hp9_odd, he9,
                    ⟨h910, _, hp10, hp10_odd, he10, _⟩⟩⟩⟩⟩
                  have hprod :
                      ((([(3, 2), (7, 1), (11, e3), (17, 2), (37, e5)] ++
                        [(p6, e6), (p7, e7), (p8, e8), (p9, e9), (p10, e10)]).map
                        fun (x : ℕ × ℕ) => x.1 ^ x.2).prod) =
                      3 ^ 2 * 7 ^ 1 * 11 ^ e3 * 17 ^ 2 * 37 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by
                    simp [mul_assoc]; ring
                  rw [hprod] at hn_lt hweird hprim
                  have hlim : (10 ^ 21 : ℕ) = OMA.Erdos470M11781.LIM := by decide
                  rw [hlim] at hn_lt
                  exact OMA.Erdos470M11781.solve_conj3 he3 he5
                    hp6 hp6_odd hp6_105 he6 hp7 hp7_odd h67 he7 hp8 hp8_odd h78 he8
                    hp9 hp9_odd h89 he9 hp10 hp10_odd h910 he10 hn_lt hweird hprim
                · simp at hlen
    · cases hxs with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h
