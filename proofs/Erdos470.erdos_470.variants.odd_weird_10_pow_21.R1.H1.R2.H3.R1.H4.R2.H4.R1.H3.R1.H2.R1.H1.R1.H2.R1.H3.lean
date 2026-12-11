import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-!
Proof of `closes [(3,3,false),(13,1,false),(17,1,false),(23,1,false),(29,1,false),(31,1,false)] 33 3 (10^21)`.

1. The first 13 divisors of `M0 = 3^3 * 13 * 17 * 23 * 29 * 31 = 123379659` cover `[20, 379]`,
   and greedy extension over the remaining 114 proper divisors yields `Covers M0 20 108863521`.
2. `mul_lift_iter` lifts `3^(e1-3), 13^(e2-1), 17^(e3-1), 23^(e4-1), 29^(e5-1), 31^(e6-1)` via tiny
   residue-covering divisor subsets (`R <= 93`).
3. Abundancy forces `37 <= p7 <= 85`, `41 <= p8 <= 274`, and `10 * sigma(n) < 21 * n`, so
   `lift_prime_pow` lifts `p7^e7`, `p8^e8`, and (using `n < 10^21`) `p9^e9`, covering all `E >= 20`.
4. For `E < 20`: `n < 10^21` forces `4 | sigma(n)`, hence `E % 4 = 2`, leaving only `E in {2, 6}`
   not already covered by the 13 smallest divisors of `M0`. Since `27 | n`, this forces `9 nmid sigma(n)`,
   and a certified bounded check over all deficient `M` with `9 nmid sigma(M)` rules out `E < 20`.
-/

namespace OMA.Erdos470M123379659

open ArithmeticFunction Finset

private abbrev M0 : ℕ := 123379659
private abbrev L0 : ℕ := 20
private abbrev SA0 : ℕ := 108863521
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
      rw [this, powSum, powSum]
      ring
    rw [heq]
    rcases ih with ⟨a, ha⟩
    rcases hp with ⟨m, rfl⟩
    exact ⟨a * ((2 * m + 1) * (2 * m + 1)) + (m + 1), by rw [ha]; ring⟩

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

/- ### Part 2: Bitmask DP + greedy extension for M0 = 123379659 -/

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

private def divs13 : List ℕ :=
  [1, 3, 9, 13, 17, 23, 27, 29, 31, 39, 51, 69, 87]

private def divs114 : List ℕ :=
  [93, 117, 153, 207, 221, 261, 279, 299, 351, 377, 391, 403, 459, 493, 527, 621, 663, 667,
   713, 783, 837, 897, 899, 1131, 1173, 1209, 1479, 1581, 1989, 2001, 2139, 2691, 2697, 3393,
   3519, 3627, 4437, 4743, 5083, 5967, 6003, 6409, 6417, 6851, 8073, 8091, 8671, 9269, 10179,
   10557, 10881, 11339, 11687, 12121, 13311, 14229, 15249, 15283, 18009, 19227, 19251, 20553,
   20677, 24273, 26013, 27807, 34017, 35061, 36363, 45747, 45849, 57681, 61659, 62031, 78039,
   83421, 102051, 105183, 109089, 137241, 137547, 147407, 157573, 173043, 184977, 186093,
   198679, 234117, 250263, 268801, 306153, 315549, 327267, 351509, 412641, 442221, 472719,
   558279, 596037, 806403, 1054527, 1326663, 1418157, 1788111, 2419209, 3163581, 3979989,
   4254471, 4569617, 5364333, 7257627, 9490743, 13708851, 41126553]

private def checkDivs13 : Bool :=
  let b := ssBits divs13
  (List.range 380).all fun t =>
    if 20 ≤ t then b.testBit t else true

private lemma checkDivs13_ok : checkDivs13 = true := by decide +kernel
private lemma divs13_nodup : divs13.Nodup := by decide +kernel
private lemma divs114_nodup : divs114.Nodup := by decide +kernel
private lemma divs114_disj : ∀ d ∈ divs114, d ∉ divs13 := by decide +kernel
private lemma all_divs_dvd_M0 : ∀ d ∈ divs13 ++ divs114, d ∣ M0 := by decide +kernel
private lemma greedy114_ok : greedyCheck 20 379 divs114 SA0 = true := by decide +kernel

private lemma base_covers_M0 : Covers M0 L0 SA0 := by
  have hcov13 : CoversList divs13 20 379 := by
    intro t hL hU
    have h1 := List.all_eq_true.mp checkDivs13_ok t (List.mem_range.mpr (by omega))
    simp only [hL, ↓reduceIte] at h1
    exact ssBits_sound divs13 divs13_nodup t h1
  have hcovAll := greedyCheck_sound divs114 divs13 379 SA0 (by decide) divs114_disj divs114_nodup hcov13 greedy114_ok
  intro t hL hU
  rcases hcovAll t hL hU with ⟨T, hTsub, hTsum⟩
  refine ⟨T, ?_, hTsum⟩
  intro d hd
  exact Nat.mem_divisors.mpr ⟨all_divs_dvd_M0 d (List.mem_toFinset.mp (hTsub hd)), by decide⟩

private def checkSmallGood : Bool :=
  let b := ssBits divs13
  (List.range 20).all fun t =>
    if t % 4 == 2 && (t == 2 || t == 6) then true
    else if t % 4 == 2 then b.testBit t
    else true

private lemma checkSmallGood_ok : checkSmallGood = true := by decide +kernel

private lemma small_mod4_subset_sum {t : ℕ} (ht : t < 20) (hmod : t % 4 = 2)
    (hne2 : t ≠ 2) (hne6 : t ≠ 6) :
    ∃ T ⊆ M0.divisors, T.sum id = t := by
  have h1 := List.all_eq_true.mp checkSmallGood_ok t (List.mem_range.mpr ht)
  have hcond1 : (t % 4 == 2 && (t == 2 || t == 6)) = false := by
    simp only [Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact Or.inr ⟨hne2, hne6⟩
  have hcond2 : (t % 4 == 2) = true := by simp [hmod]
  rw [hcond1, hcond2] at h1
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
  rcases ssBits_sound divs13 divs13_nodup t h1 with ⟨T, hTsub, hTsum⟩
  refine ⟨T, ?_, hTsum⟩
  intro d hd
  exact Nat.mem_divisors.mpr ⟨all_divs_dvd_M0 d (List.mem_append_left divs114 (List.mem_toFinset.mp (hTsub hd))), by decide⟩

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

private lemma rc_3 : ResCovers (13 * 17 * 23 * 29 * 31) 3 100 :=
  resCovers_of_check (ds := [1, 13]) (by decide) (by decide) (by decide) (by decide +kernel)

private lemma rc_13 : ResCovers (27 * 17 * 23 * 29 * 31) 13 100 :=
  resCovers_of_check (ds := [1, 3, 9, 17, 23]) (by decide) (by decide) (by decide) (by decide +kernel)

private lemma rc_17 : ResCovers (27 * 13 * 23 * 29 * 31) 17 100 :=
  resCovers_of_check (ds := [1, 3, 9, 13, 23]) (by decide) (by decide) (by decide) (by decide +kernel)

private lemma rc_23 : ResCovers (27 * 13 * 17 * 29 * 31) 23 100 :=
  resCovers_of_check (ds := [1, 3, 9, 13, 17, 27]) (by decide) (by decide) (by decide) (by decide +kernel)

private lemma rc_29 : ResCovers (27 * 13 * 17 * 23 * 31) 29 100 :=
  resCovers_of_check (ds := [1, 3, 9, 13, 17, 23]) (by decide) (by decide) (by decide) (by decide +kernel)

private lemma rc_31 : ResCovers (27 * 13 * 17 * 23 * 29) 31 100 :=
  resCovers_of_check (ds := [1, 3, 9, 13, 17, 23, 27]) (by decide) (by decide) (by decide) (by decide +kernel)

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

/- ### Part 4: Abundancy bounds and certified v_3 <= 1 checker for E < 20 -/

private lemma aux_bounds {e1 e2 e3 e4 e5 e6 p7 e7 p8 e8 p9 e9 : ℕ}
    (hp7 : p7.Prime) (hp8 : p8.Prime) (hp9 : p9.Prime)
    (hp7_ge : 37 ≤ p7) (hp8_ge : 41 ≤ p8) (hp9_ge : 43 ≤ p9)
    (h78 : p7 + 2 ≤ p8) (h89 : p8 + 2 ≤ p9)
    (hab : 2 * (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) <
           powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 * powSum 29 e5 * powSum 31 e6 *
           powSum p7 e7 * powSum p8 e8 * powSum p9 e9) :
    p7 ≤ 85 ∧ p8 ≤ 274 ∧
      10 * (powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 * powSum 29 e5 * powSum 31 e6 *
            powSum p7 e7 * powSum p8 e8 * powSum p9 e9) <
      21 * (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) := by
  have r1 := powSum_ratio_le (e := e1) (by decide : Nat.Prime 3) (by decide) (le_refl 3)
  have r2 := powSum_ratio_le (e := e2) (by decide : Nat.Prime 13) (by decide) (le_refl 13)
  have r3 := powSum_ratio_le (e := e3) (by decide : Nat.Prime 17) (by decide) (le_refl 17)
  have r4 := powSum_ratio_le (e := e4) (by decide : Nat.Prime 23) (by decide) (le_refl 23)
  have r5 := powSum_ratio_le (e := e5) (by decide : Nat.Prime 29) (by decide) (le_refl 29)
  have r6 := powSum_ratio_le (e := e6) (by decide : Nat.Prime 31) (by decide) (le_refl 31)
  have hc16 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul r1 r2) (Nat.mul_le_mul r3 r4))
    (Nat.mul_le_mul r5 r6)
  set P := 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9
  set S := powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 * powSum 29 e5 * powSum 31 e6 *
    powSum p7 e7 * powSum p8 e8 * powSum p9 e9
  have hmul_gen : ∀ q7 q8 q9, 2 ≤ q7 → q7 ≤ p7 → 2 ≤ q8 → q8 ≤ p8 → 2 ≤ q9 → q9 ≤ p9 →
      S * (7096320 * (q7 - 1) * (q8 - 1) * (q9 - 1)) ≤ P * (13708851 * q7 * q8 * q9) := by
    intro q7 q8 q9 hq7_2 hq7 hq8_2 hq8 hq9_2 hq9
    have r7 := powSum_ratio_le (e := e7) hp7 hq7_2 hq7
    have r8 := powSum_ratio_le (e := e8) hp8 hq8_2 hq8
    have r9 := powSum_ratio_le (e := e9) hp9 hq9_2 hq9
    have hc := Nat.mul_le_mul hc16 (Nat.mul_le_mul (Nat.mul_le_mul r7 r8) r9)
    calc S * (7096320 * (q7 - 1) * (q8 - 1) * (q9 - 1))
        = ((((powSum 3 e1 * (3 - 1)) * (powSum 13 e2 * (13 - 1))) *
            ((powSum 17 e3 * (17 - 1)) * (powSum 23 e4 * (23 - 1)))) *
           ((powSum 29 e5 * (29 - 1)) * (powSum 31 e6 * (31 - 1)))) *
          (((powSum p7 e7 * (q7 - 1)) * (powSum p8 e8 * (q8 - 1))) * (powSum p9 e9 * (q9 - 1))) := by
          dsimp [S]; ring
      _ ≤ ((((3 ^ e1 * 3) * (13 ^ e2 * 13)) *
            ((17 ^ e3 * 17) * (23 ^ e4 * 23))) *
           ((29 ^ e5 * 29) * (31 ^ e6 * 31))) *
          (((p7 ^ e7 * q7) * (p8 ^ e8 * q8)) * (p9 ^ e9 * q9)) := hc
      _ = P * (13708851 * q7 * q8 * q9) := by dsimp [P]; ring
  have hp7_le : p7 ≤ 85 := by
    by_contra! hgt
    have hle := hmul_gen 86 88 90 (by decide) (by omega) (by decide) (by omega) (by decide) (by omega)
    have hnum : 13708851 * 86 * 88 * 90 ≤ 2 * (7096320 * (86 - 1) * (88 - 1) * (90 - 1)) := by decide
    have hcontra : S * (7096320 * (86 - 1) * (88 - 1) * (90 - 1)) ≤
        (2 * P) * (7096320 * (86 - 1) * (88 - 1) * (90 - 1)) := by
      calc _ ≤ P * (13708851 * 86 * 88 * 90) := hle
        _ ≤ P * (2 * (7096320 * (86 - 1) * (88 - 1) * (90 - 1))) := Nat.mul_le_mul_left P hnum
        _ = (2 * P) * (7096320 * (86 - 1) * (88 - 1) * (90 - 1)) := by ring
    have := Nat.le_of_mul_le_mul_right hcontra (by decide)
    omega
  have hp8_le : p8 ≤ 274 := by
    by_contra! hgt
    have hle := hmul_gen 37 275 277 (by decide) hp7_ge (by decide) (by omega) (by decide) (by omega)
    have hnum : 13708851 * 37 * 275 * 277 ≤ 2 * (7096320 * (37 - 1) * (275 - 1) * (277 - 1)) := by decide
    have hcontra : S * (7096320 * (37 - 1) * (275 - 1) * (277 - 1)) ≤
        (2 * P) * (7096320 * (37 - 1) * (275 - 1) * (277 - 1)) := by
      calc _ ≤ P * (13708851 * 37 * 275 * 277) := hle
        _ ≤ P * (2 * (7096320 * (37 - 1) * (275 - 1) * (277 - 1))) := Nat.mul_le_mul_left P hnum
        _ = (2 * P) * (7096320 * (37 - 1) * (275 - 1) * (277 - 1)) := by ring
    have := Nat.le_of_mul_le_mul_right hcontra (by decide)
    omega
  have h10 : 10 * S < 21 * P := by
    have hle := hmul_gen 37 41 43 (by decide) hp7_ge (by decide) hp8_ge (by decide) hp9_ge
    have hnum : 10 * (13708851 * 37 * 41 * 43) < 21 * (7096320 * (37 - 1) * (41 - 1) * (43 - 1)) := by decide
    have hPpos : 0 < P := by
      dsimp [P]
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
        (Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) e1) (pow_pos (by decide) e2))
        (pow_pos (by decide) e3)) (pow_pos (by decide) e4)) (pow_pos (by decide) e5))
        (pow_pos (by decide) e6)) (pow_pos hp7.pos e7)) (pow_pos hp8.pos e8)) (pow_pos hp9.pos e9)
    have hlt : 10 * S * (7096320 * (37 - 1) * (41 - 1) * (43 - 1)) <
        21 * P * (7096320 * (37 - 1) * (41 - 1) * (43 - 1)) := by
      calc 10 * S * (7096320 * (37 - 1) * (41 - 1) * (43 - 1))
          = 10 * (S * (7096320 * (37 - 1) * (41 - 1) * (43 - 1))) := by ring
        _ ≤ 10 * (P * (13708851 * 37 * 41 * 43)) := Nat.mul_le_mul_left 10 hle
        _ = P * (10 * (13708851 * 37 * 41 * 43)) := by ring
        _ < P * (21 * (7096320 * (37 - 1) * (41 - 1) * (43 - 1))) := Nat.mul_lt_mul_of_pos_left hnum hPpos
        _ = 21 * P * (7096320 * (37 - 1) * (41 - 1) * (43 - 1)) := by ring
    exact Nat.lt_of_mul_lt_mul_right hlt
  exact ⟨hp7_le, hp8_le, h10⟩

private def primes37_85 : List ℕ :=
  [37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83]

private def primes41_274 : List ℕ :=
  [41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113,
   127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199,
   211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271]

private def checkPrimeList (ps : List ℕ) (lo hi : ℕ) : Bool :=
  (List.range (hi + 1)).all fun p =>
    if lo ≤ p then
      ps.contains p || (List.range p).any (fun d => 2 ≤ d && p % d == 0)
    else true

private lemma mem_of_checkPrimeList {ps : List ℕ} {lo hi p : ℕ}
    (hchk : checkPrimeList ps lo hi = true)
    (hp : p.Prime) (hlo : lo ≤ p) (hhi : p ≤ hi) : p ∈ ps := by
  have h1 := List.all_eq_true.mp hchk p (List.mem_range.mpr (Nat.lt_succ_of_le hhi))
  simp only [hlo, ↓reduceIte, Bool.or_eq_true] at h1
  rcases h1 with hmem | hcomp
  · exact List.mem_of_elem_eq_true hmem
  · rcases List.any_eq_true.mp hcomp with ⟨d, hd_lt, hd_ok⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd_ok
    have hd_lt' : d < p := List.mem_range.mp hd_lt
    have hd_dvd : d ∣ p := Nat.dvd_of_mod_eq_zero hd_ok.2
    rcases hp.eq_one_or_self_of_dvd d hd_dvd with h | h <;> omega

private lemma checkP37_85_ok : checkPrimeList primes37_85 37 85 = true := by decide +kernel
private lemma checkP41_274_ok : checkPrimeList primes41_274 41 274 = true := by decide +kernel

private def checkE9 (M sM p9 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | k + 1, p9e, s9 =>
    if LIM ≤ M * p9e then true
    else
      let n := M * p9e
      let sn := sM * s9
      (sn ≤ 2 * n || 20 ≤ sn - 2 * n) &&
      checkE9 M sM p9 k (p9e * p9) (s9 * p9 + 1)

private def checkP9Loop (M sM delta : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, p9 =>
    if LIM ≤ M * (p9 * p9) || sM ≤ delta * (p9 - 1) then true
    else checkE9 M sM p9 8 (p9 * p9) (p9 * p9 + p9 + 1) && checkP9Loop M sM delta k (p9 + 2)

private def checkM (M sM p8 : ℕ) : Bool :=
  if 2 * M ≤ sM then true
  else
    let delta := 2 * M - sM
    if sM ≤ delta * (p8 + 1) then true
    else (20 ≤ delta && 20 ≤ sM % delta) && checkP9Loop M sM delta 400 (p8 + 2)

private def checkPrimePow (p remMin curM curS : ℕ) (f : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | k + 1, pe, se =>
    if LIM ≤ curM * pe * remMin then true
    else
      (if (curS * se) % 9 == 0 then true else f (curM * pe) (curS * se)) &&
      checkPrimePow p remMin curM curS f k (pe * p) (se * p + 1)

private def checkP8 (curM curS p7 : ℕ) : Bool :=
  primes41_274.all fun p8 =>
    if p8 < p7 + 2 then true
    else if curS * p8 * (p8 + 2) ≤ 2 * curM * (p8 - 1) * (p8 + 1) then true
    else checkPrimePow p8 (p8 + 2) curM curS (fun M sM => checkM M sM p8) 12 p8 (p8 + 1)

private def checkP7 (curM curS : ℕ) : Bool :=
  primes37_85.all fun p7 =>
    if curS * p7 * (p7 + 2) * (p7 + 4) ≤ 2 * curM * (p7 - 1) * (p7 + 1) * (p7 + 3) then true
    else checkPrimePow p7 ((p7 + 2) * (p7 + 4)) curM curS (fun m7 s7 => checkP8 m7 s7 p7) 12 p7 (p7 + 1)

private def checkAllV3Le1 : Bool :=
  checkPrimePow 3 (13 * 17 * 23 * 29 * 31 * 37 * 41 * 43) 1 1 (fun m1 s1 =>
    checkPrimePow 13 (17 * 23 * 29 * 31 * 37 * 41 * 43) m1 s1 (fun m2 s2 =>
      checkPrimePow 17 (23 * 29 * 31 * 37 * 41 * 43) m2 s2 (fun m3 s3 =>
        checkPrimePow 23 (29 * 31 * 37 * 41 * 43) m3 s3 (fun m4 s4 =>
          checkPrimePow 29 (31 * 37 * 41 * 43) m4 s4 (fun m5 s5 =>
            checkPrimePow 31 (37 * 41 * 43) m5 s5 checkP7 12 31 32)
          12 29 30)
        12 23 24)
      12 17 18)
    14 13 14)
  30 27 40

private lemma checkAllV3Le1_ok : checkAllV3Le1 = true := by decide +kernel

private lemma checkE9_sound {M sM p9 : ℕ} (hp9 : 1 ≤ p9) :
    ∀ k e0,
      checkE9 M sM p9 k (p9 ^ e0) (powSum p9 e0) = true →
      ∀ e, e0 ≤ e → M * p9 ^ e < LIM → 2 * (M * p9 ^ e) < sM * powSum p9 e →
        20 ≤ sM * powSum p9 e - 2 * (M * p9 ^ e)
  | 0, _, h => by simp [checkE9] at h
  | k + 1, e0, h => by
    intro e he hlt hab
    simp only [checkE9] at h
    split_ifs at h with hstop
    · have hpow : p9 ^ e0 ≤ p9 ^ e := Nat.pow_le_pow_right hp9 he
      have : M * p9 ^ e0 ≤ M * p9 ^ e := Nat.mul_le_mul_left M hpow
      omega
    · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      by_cases heq : e = e0
      · subst heq
        rcases h.1 with hle | h20
        · omega
        · exact h20
      · have h2 : checkE9 M sM p9 k (p9 ^ (e0 + 1)) (powSum p9 (e0 + 1)) = true := by
          simpa [pow_succ, powSum] using h.2
        exact checkE9_sound hp9 k (e0 + 1) h2 e (by omega) hlt hab

private lemma checkP9Loop_sound {M sM delta : ℕ} (hdef : sM < 2 * M) (hdelta : delta = 2 * M - sM) :
    ∀ k p0, Odd p0 → 2 ≤ p0 →
      checkP9Loop M sM delta k p0 = true →
      ∀ p9 e9, p9.Prime → Odd p9 → p0 ≤ p9 → 2 ≤ e9 →
        M * p9 ^ e9 < LIM → 2 * (M * p9 ^ e9) < sM * powSum p9 e9 →
        20 ≤ sM * powSum p9 e9 - 2 * (M * p9 ^ e9)
  | 0, _, _, _, h => by simp [checkP9Loop] at h
  | k + 1, p0, hp0_odd, hp0_2, h => by
    intro p9 e9 hp9 hp9_odd hp0_le he9 hlt hab
    simp only [checkP9Loop] at h
    split_ifs at h with hstop
    · simp only [Bool.or_eq_true, decide_eq_true_eq] at hstop
      rcases hstop with hbig | hsmall
      · have h1 : p0 * p0 ≤ p9 ^ e9 := by
          calc p0 * p0 = p0 ^ 2 := (sq p0).symm
            _ ≤ p9 ^ 2 := Nat.pow_le_pow_left hp0_le 2
            _ ≤ p9 ^ e9 := Nat.pow_le_pow_right hp9.pos he9
        have : M * (p0 * p0) ≤ M * p9 ^ e9 := Nat.mul_le_mul_left M h1
        omega
      · have hsp : sM * p0 ≤ 2 * M * (p0 - 1) := by
          have : sM * (p0 - 1) + delta * (p0 - 1) = 2 * M * (p0 - 1) := by
            rw [← add_mul, hdelta, Nat.add_sub_of_le (le_of_lt hdef)]
          have : sM * (p0 - 1) + sM = sM * p0 := by
            cases p0 with | zero => omega | succ m => simp [Nat.mul_succ]
          omega
        have hr9 := powSum_ratio_le (e := e9) hp9 hp0_2 hp0_le
        have hcontra : sM * powSum p9 e9 * (p0 - 1) ≤ 2 * (M * p9 ^ e9) * (p0 - 1) := by
          calc sM * powSum p9 e9 * (p0 - 1) = sM * (powSum p9 e9 * (p0 - 1)) := by ring
            _ ≤ sM * (p9 ^ e9 * p0) := Nat.mul_le_mul_left sM hr9
            _ = (sM * p0) * p9 ^ e9 := by ring
            _ ≤ (2 * M * (p0 - 1)) * p9 ^ e9 := Nat.mul_le_mul_right _ hsp
            _ = 2 * (M * p9 ^ e9) * (p0 - 1) := by ring
        have := Nat.le_of_mul_le_mul_right hcontra (by omega)
        omega
    · simp only [Bool.and_eq_true] at h
      by_cases heq : p9 = p0
      · subst heq
        have he9_chk : checkE9 M sM p9 8 (p9 ^ 2) (powSum p9 2) = true := by
          have hps2 : powSum p9 2 = p9 * p9 + p9 + 1 := by simp [powSum]; ring
          simpa [sq, hps2] using h.1
        exact checkE9_sound hp9.pos 8 2 he9_chk e9 he9 hlt hab
      · have hp02_le : p0 + 2 ≤ p9 := by
          rcases hp0_odd with ⟨a, rfl⟩
          rcases hp9_odd with ⟨b, rfl⟩
          omega
        have hp02_odd : Odd (p0 + 2) := by rcases hp0_odd with ⟨a, rfl⟩; exact ⟨a + 1, by ring⟩
        exact checkP9Loop_sound hdef hdelta k (p0 + 2) hp02_odd (by omega) h.2 p9 e9 hp9 hp9_odd hp02_le he9 hlt hab

private lemma checkM_sound {M sM p8 p9 e9 : ℕ}
    (hchk : checkM M sM p8 = true)
    (hdef : sM < 2 * M) (hp8_odd : Odd p8) (hp9 : p9.Prime) (hp9_odd : Odd p9)
    (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hlt : M * p9 ^ e9 < LIM) (hab : 2 * (M * p9 ^ e9) < sM * powSum p9 e9) :
    20 ≤ sM * powSum p9 e9 - 2 * (M * p9 ^ e9) := by
  simp only [checkM] at hchk
  have hnot1 : ¬ 2 * M ≤ sM := by omega
  rw [if_neg hnot1] at hchk
  set delta := 2 * M - sM
  split_ifs at hchk with hsmall
  · have hsp : sM * (p8 + 2) ≤ 2 * M * (p8 + 1) := by
      have : sM * (p8 + 1) + delta * (p8 + 1) = 2 * M * (p8 + 1) := by
        rw [← add_mul]; dsimp [delta]; rw [Nat.add_sub_of_le (le_of_lt hdef)]
      have : sM * (p8 + 1) + sM = sM * (p8 + 2) := by ring
      omega
    have hr9 := powSum_ratio_le (e := e9) hp9 (by omega : 2 ≤ p8 + 2) h89
    have hcontra : sM * powSum p9 e9 * (p8 + 1) ≤ 2 * (M * p9 ^ e9) * (p8 + 1) := by
      calc sM * powSum p9 e9 * (p8 + 1) = sM * (powSum p9 e9 * ((p8 + 2) - 1)) := by simp; ring
        _ ≤ sM * (p9 ^ e9 * (p8 + 2)) := Nat.mul_le_mul_left sM hr9
        _ = (sM * (p8 + 2)) * p9 ^ e9 := by ring
        _ ≤ (2 * M * (p8 + 1)) * p9 ^ e9 := Nat.mul_le_mul_right _ hsp
        _ = 2 * (M * p9 ^ e9) * (p8 + 1) := by ring
    have := Nat.le_of_mul_le_mul_right hcontra (by omega)
    omega
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    by_cases he1 : e9 = 1
    · subst he1
      have hps1 : powSum p9 1 = p9 + 1 := by simp [powSum]
      rw [hps1, pow_one] at hab ⊢
      set E := sM * (p9 + 1) - 2 * (M * p9)
      have hEq : sM = E + delta * p9 := by
        have h1 : delta * p9 + sM * p9 = 2 * (M * p9) := by
          have : (delta + sM) * p9 = (2 * M) * p9 := by dsimp [delta]; rw [Nat.sub_add_cancel (le_of_lt hdef)]
          linarith
        have h2 : sM * (p9 + 1) = sM * p9 + sM := by ring
        omega
      by_contra! hlt20
      have hmod : sM % delta = E := by
        rw [hEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      omega
    · have hp82_odd : Odd (p8 + 2) := by rcases hp8_odd with ⟨a, rfl⟩; exact ⟨a + 1, by ring⟩
      exact checkP9Loop_sound hdef rfl 400 (p8 + 2) hp82_odd (by omega) hchk.2 p9 e9 hp9 hp9_odd h89 (by omega) hlt hab

private lemma checkPrimePow_sound {p remMin curM curS : ℕ} {f : ℕ → ℕ → Bool}
    (hp : 1 ≤ p) :
    ∀ k e0,
      checkPrimePow p remMin curM curS f k (p ^ e0) (powSum p e0) = true →
      ∀ e, e0 ≤ e → curM * p ^ e * remMin < LIM → (curS * powSum p e) % 9 ≠ 0 →
        f (curM * p ^ e) (curS * powSum p e) = true
  | 0, _, h => by simp [checkPrimePow] at h
  | k + 1, e0, h => by
    intro e he hlt h9
    simp only [checkPrimePow] at h
    by_cases hstop : LIM ≤ curM * p ^ e0 * remMin
    · have hpow : p ^ e0 ≤ p ^ e := Nat.pow_le_pow_right hp he
      have : curM * p ^ e0 * remMin ≤ curM * p ^ e * remMin :=
        Nat.mul_le_mul_right remMin (Nat.mul_le_mul_left curM hpow)
      omega
    · rw [if_neg hstop] at h
      simp only [Bool.and_eq_true] at h
      by_cases heq : e = e0
      · subst heq
        have h9b : ((curS * powSum p e) % 9 == 0) = false := by
          simp [h9]
        have h1 := h.1
        rw [h9b] at h1
        simpa using h1
      · have h2 : checkPrimePow p remMin curM curS f k (p ^ (e0 + 1)) (powSum p (e0 + 1)) = true := by
          simpa [pow_succ, powSum] using h.2
        exact checkPrimePow_sound hp k (e0 + 1) h2 e (by omega) hlt h9

private lemma v3_le_1_implies_E_ge_20
    {e1 e2 e3 e4 e5 e6 p7 e7 p8 e8 p9 e9 : ℕ}
    (he1 : 3 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hp7 : p7.Prime) (hp7_lo : 37 ≤ p7) (hp7_hi : p7 ≤ 85) (he7 : 1 ≤ e7)
    (hp8 : p8.Prime) (hp8_odd : Odd p8) (h78 : p7 + 2 ≤ p8) (hp8_hi : p8 ≤ 274) (he8 : 1 ≤ e8)
    (hp9 : p9.Prime) (hp9_odd : Odd p9) (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hM_def : powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 * powSum 29 e5 * powSum 31 e6 *
              powSum p7 e7 * powSum p8 e8 <
              2 * (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 * p7 ^ e7 * p8 ^ e8))
    (hn_lt : 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 < LIM)
    (hab : 2 * (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) <
           powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 * powSum 29 e5 * powSum 31 e6 *
           powSum p7 e7 * powSum p8 e8 * powSum p9 e9)
    (hnot9 : ¬ 9 ∣ powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 * powSum 29 e5 * powSum 31 e6 *
                  powSum p7 e7 * powSum p8 e8 * powSum p9 e9) :
    20 ≤ powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 * powSum 29 e5 * powSum 31 e6 *
         powSum p7 e7 * powSum p8 e8 * powSum p9 e9 -
         2 * (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) := by
  have not9_of_dvd : ∀ a b, ¬ 9 ∣ a * b → a % 9 ≠ 0 := by
    intro a b h hmod
    exact h (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hmod) b)
  have hp7_ge : 37 ≤ p7 := hp7_lo
  have hp8_ge : 41 ≤ p8 := by
    have h39 : p8 ≠ 39 := fun h => by subst h; norm_num at hp8
    obtain ⟨k8, hk8⟩ := hp8_odd
    omega
  have hp9_ge : 43 ≤ p9 := by omega
  have hpow_ge : ∀ (q e a : ℕ), 1 ≤ a → a ≤ q → 1 ≤ e → a ≤ q ^ e := by
    intro q e a ha1 ha he
    calc a ≤ q := ha
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ e := Nat.pow_le_pow_right (by omega) he
  have h13_le : 13 ≤ 13 ^ e2 := hpow_ge 13 e2 13 (by decide) (le_refl 13) he2
  have h17_le : 17 ≤ 17 ^ e3 := hpow_ge 17 e3 17 (by decide) (le_refl 17) he3
  have h23_le : 23 ≤ 23 ^ e4 := hpow_ge 23 e4 23 (by decide) (le_refl 23) he4
  have h29_le : 29 ≤ 29 ^ e5 := hpow_ge 29 e5 29 (by decide) (le_refl 29) he5
  have h31_le : 31 ≤ 31 ^ e6 := hpow_ge 31 e6 31 (by decide) (le_refl 31) he6
  have hp7_le_p : 37 ≤ p7 ^ e7 := hpow_ge p7 e7 37 (by decide) hp7_ge he7
  have hp8_le_p : 41 ≤ p8 ^ e8 := hpow_ge p8 e8 41 (by decide) hp8_ge he8
  have hp9_le_p : 43 ≤ p9 ^ e9 := hpow_ge p9 e9 43 (by decide) hp9_ge he9
  have hp8_le_p72 : p7 + 2 ≤ p8 ^ e8 := hpow_ge p8 e8 (p7 + 2) (by omega) h78 he8
  have hp9_le_p74 : p7 + 4 ≤ p9 ^ e9 := hpow_ge p9 e9 (p7 + 4) (by omega) (by omega) he9
  have hp9_le_p82 : p8 + 2 ≤ p9 ^ e9 := hpow_ge p9 e9 (p8 + 2) (by omega) h89 he9
  have h27 : (27 : ℕ) = 3 ^ 3 := by decide
  have h40 : (40 : ℕ) = powSum 3 3 := by decide
  have hstep1 := checkPrimePow_sound (p := 3) (by decide) 30 3
    (by rw [← h27, ← h40]; exact checkAllV3Le1_ok) e1 he1
    (by
      have hmul : 13 * 17 * 23 * 29 * 31 * 37 * 41 * 43 ≤
          13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 := by gcongr
      calc 1 * 3 ^ e1 * (13 * 17 * 23 * 29 * 31 * 37 * 41 * 43)
          ≤ 3 ^ e1 * (13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) := by
            rw [one_mul]; exact Nat.mul_le_mul_left _ hmul
        _ = _ := by ring
        _ < LIM := hn_lt)
    (not9_of_dvd _ (powSum 13 e2 * powSum 17 e3 * powSum 23 e4 * powSum 29 e5 * powSum 31 e6 *
      powSum p7 e7 * powSum p8 e8 * powSum p9 e9) (by intro h; apply hnot9; convert h using 1; ring))
  simp only [one_mul] at hstep1
  have hstep2 := checkPrimePow_sound (p := 13) (by decide) 14 1 (by simpa [powSum] using hstep1) e2 he2
    (by
      have hmul : 17 * 23 * 29 * 31 * 37 * 41 * 43 ≤
          17 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 := by gcongr
      calc 3 ^ e1 * 13 ^ e2 * (17 * 23 * 29 * 31 * 37 * 41 * 43)
          ≤ 3 ^ e1 * 13 ^ e2 * (17 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) :=
            Nat.mul_le_mul_left _ hmul
        _ = _ := by ring
        _ < LIM := hn_lt)
    (not9_of_dvd _ (powSum 17 e3 * powSum 23 e4 * powSum 29 e5 * powSum 31 e6 *
      powSum p7 e7 * powSum p8 e8 * powSum p9 e9) (by intro h; apply hnot9; convert h using 1; ring))
  have hstep3 := checkPrimePow_sound (p := 17) (by decide) 12 1 (by simpa [powSum] using hstep2) e3 he3
    (by
      have hmul : 23 * 29 * 31 * 37 * 41 * 43 ≤
          23 ^ e4 * 29 ^ e5 * 31 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 := by gcongr
      calc 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * (23 * 29 * 31 * 37 * 41 * 43)
          ≤ 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * (23 ^ e4 * 29 ^ e5 * 31 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) :=
            Nat.mul_le_mul_left _ hmul
        _ = _ := by ring
        _ < LIM := hn_lt)
    (not9_of_dvd _ (powSum 23 e4 * powSum 29 e5 * powSum 31 e6 *
      powSum p7 e7 * powSum p8 e8 * powSum p9 e9) (by intro h; apply hnot9; convert h using 1; ring))
  have hstep4 := checkPrimePow_sound (p := 23) (by decide) 12 1 (by simpa [powSum] using hstep3) e4 he4
    (by
      have hmul : 29 * 31 * 37 * 41 * 43 ≤ 29 ^ e5 * 31 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 := by gcongr
      calc 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * (29 * 31 * 37 * 41 * 43)
          ≤ 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * (29 ^ e5 * 31 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) :=
            Nat.mul_le_mul_left _ hmul
        _ = _ := by ring
        _ < LIM := hn_lt)
    (not9_of_dvd _ (powSum 29 e5 * powSum 31 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9)
      (by intro h; apply hnot9; convert h using 1; ring))
  have hstep5 := checkPrimePow_sound (p := 29) (by decide) 12 1 (by simpa [powSum] using hstep4) e5 he5
    (by
      have hmul : 31 * 37 * 41 * 43 ≤ 31 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 := by gcongr
      calc 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 29 ^ e5 * (31 * 37 * 41 * 43)
          ≤ 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 29 ^ e5 * (31 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) :=
            Nat.mul_le_mul_left _ hmul
        _ = _ := by ring
        _ < LIM := hn_lt)
    (not9_of_dvd _ (powSum 31 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9)
      (by intro h; apply hnot9; convert h using 1; ring))
  set m6 := 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6
  set s6 := powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 * powSum 29 e5 * powSum 31 e6
  have hstep6 : checkP7 m6 s6 = true :=
    checkPrimePow_sound (p := 31) (by decide) 12 1 (by simpa [powSum] using hstep5) e6 he6
      (by
        have hmul : 37 * 41 * 43 ≤ p7 ^ e7 * p8 ^ e8 * p9 ^ e9 := by gcongr
        calc m6 * (37 * 41 * 43) ≤ m6 * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9) := Nat.mul_le_mul_left _ hmul
          _ = _ := by dsimp [m6]; ring
          _ < LIM := hn_lt)
      (not9_of_dvd _ (powSum p7 e7 * powSum p8 e8 * powSum p9 e9)
        (by intro h; apply hnot9; convert h using 1; dsimp [s6]; ring))
  have hp7_mem : p7 ∈ primes37_85 := mem_of_checkPrimeList checkP37_85_ok hp7 hp7_lo hp7_hi
  have hp7_chk := List.all_eq_true.mp hstep6 p7 hp7_mem
  have hnot_cut7 : ¬ s6 * p7 * (p7 + 2) * (p7 + 4) ≤ 2 * m6 * (p7 - 1) * (p7 + 1) * (p7 + 3) := by
    intro hle
    have r7 := powSum_ratio_le (e := e7) hp7 (by omega) (le_refl p7)
    have r8 := powSum_ratio_le (e := e8) hp8 (by omega) h78
    have r9 := powSum_ratio_le (e := e9) hp9 (by omega : 2 ≤ p7 + 4) (by omega)
    have hc := Nat.mul_le_mul (Nat.mul_le_mul r7 r8) r9
    have hcontra : (s6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9) * ((p7 - 1) * (p7 + 1) * (p7 + 3)) ≤
        (2 * (m6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9)) * ((p7 - 1) * (p7 + 1) * (p7 + 3)) := by
      calc (s6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9) * ((p7 - 1) * (p7 + 1) * (p7 + 3))
          = s6 * (((powSum p7 e7 * (p7 - 1)) * (powSum p8 e8 * ((p7 + 2) - 1))) *
                  (powSum p9 e9 * ((p7 + 4) - 1))) := by simp; ring
        _ ≤ s6 * (((p7 ^ e7 * p7) * (p8 ^ e8 * (p7 + 2))) * (p9 ^ e9 * (p7 + 4))) :=
            Nat.mul_le_mul_left s6 hc
        _ = (s6 * p7 * (p7 + 2) * (p7 + 4)) * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9) := by ring
        _ ≤ (2 * m6 * (p7 - 1) * (p7 + 1) * (p7 + 3)) * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9) :=
            Nat.mul_le_mul_right _ hle
        _ = (2 * (m6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9)) * ((p7 - 1) * (p7 + 1) * (p7 + 3)) := by ring
    have hpos7 : 0 < (p7 - 1) * (p7 + 1) * (p7 + 3) :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    have hle7 := Nat.le_of_mul_le_mul_right hcontra hpos7
    omega
  rw [if_neg hnot_cut7] at hp7_chk
  set m7 := m6 * p7 ^ e7
  set s7 := s6 * powSum p7 e7
  have hstep7 : checkP8 m7 s7 p7 = true :=
    checkPrimePow_sound hp7.pos 12 1 (by simpa [powSum] using hp7_chk) e7 he7
      (by
        have hmul : (p7 + 2) * (p7 + 4) ≤ p8 ^ e8 * p9 ^ e9 := Nat.mul_le_mul hp8_le_p72 hp9_le_p74
        calc m7 * ((p7 + 2) * (p7 + 4)) ≤ m7 * (p8 ^ e8 * p9 ^ e9) := Nat.mul_le_mul_left _ hmul
          _ = _ := by dsimp [m7, m6]; ring
          _ < LIM := hn_lt)
      (not9_of_dvd _ (powSum p8 e8 * powSum p9 e9)
        (by intro h; apply hnot9; convert h using 1; dsimp [s7, s6]; ring))
  have hp8_mem : p8 ∈ primes41_274 := mem_of_checkPrimeList checkP41_274_ok hp8 hp8_ge hp8_hi
  have hp8_chk := List.all_eq_true.mp hstep7 p8 hp8_mem
  have hnot_lt8 : ¬ p8 < p7 + 2 := by omega
  rw [if_neg hnot_lt8] at hp8_chk
  have hnot_cut8 : ¬ s7 * p8 * (p8 + 2) ≤ 2 * m7 * (p8 - 1) * (p8 + 1) := by
    intro hle
    have r8 := powSum_ratio_le (e := e8) hp8 (by omega) (le_refl p8)
    have r9 := powSum_ratio_le (e := e9) hp9 (by omega : 2 ≤ p8 + 2) h89
    have hc := Nat.mul_le_mul r8 r9
    have hcontra : (s7 * powSum p8 e8 * powSum p9 e9) * ((p8 - 1) * (p8 + 1)) ≤
        (2 * (m7 * p8 ^ e8 * p9 ^ e9)) * ((p8 - 1) * (p8 + 1)) := by
      calc (s7 * powSum p8 e8 * powSum p9 e9) * ((p8 - 1) * (p8 + 1))
          = s7 * ((powSum p8 e8 * (p8 - 1)) * (powSum p9 e9 * ((p8 + 2) - 1))) := by simp; ring
        _ ≤ s7 * ((p8 ^ e8 * p8) * (p9 ^ e9 * (p8 + 2))) := Nat.mul_le_mul_left s7 hc
        _ = (s7 * p8 * (p8 + 2)) * (p8 ^ e8 * p9 ^ e9) := by ring
        _ ≤ (2 * m7 * (p8 - 1) * (p8 + 1)) * (p8 ^ e8 * p9 ^ e9) := Nat.mul_le_mul_right _ hle
        _ = (2 * (m7 * p8 ^ e8 * p9 ^ e9)) * ((p8 - 1) * (p8 + 1)) := by ring
    have hpos8 : 0 < (p8 - 1) * (p8 + 1) := Nat.mul_pos (by omega) (by omega)
    have hle8 := Nat.le_of_mul_le_mul_right hcontra hpos8
    omega
  rw [if_neg hnot_cut8] at hp8_chk
  set M := m7 * p8 ^ e8
  set sM := s7 * powSum p8 e8
  have hstep8 : checkM M sM p8 = true :=
    checkPrimePow_sound hp8.pos 12 1 (by simpa [powSum] using hp8_chk) e8 he8
      (by
        calc M * (p8 + 2) ≤ M * p9 ^ e9 := Nat.mul_le_mul_left M hp9_le_p82
          _ < LIM := hn_lt)
      (not9_of_dvd sM (powSum p9 e9) hnot9)
  exact checkM_sound hstep8 hM_def hp8_odd hp9 hp9_odd h89 he9 hn_lt hab

/- ### Part 5: 4 | sigma(n) from n < 10^21 and main theorem -/

private lemma four_dvd_sigma
    {e1 e2 e3 e4 e5 e6 p7 e7 p8 e8 p9 e9 : ℕ}
    (he1 : 3 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hp7_odd : Odd p7) (hp7_ge : 37 ≤ p7) (he7 : 1 ≤ e7)
    (hp8_odd : Odd p8) (hp8_ge : 41 ≤ p8) (he8 : 1 ≤ e8)
    (hp9_odd : Odd p9) (hp9_ge : 43 ≤ p9) (he9 : 1 ≤ e9)
    (hn_lt : 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 < LIM) :
    4 ∣ powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 * powSum 29 e5 * powSum 31 e6 *
        powSum p7 e7 * powSum p8 e8 * powSum p9 e9 := by
  have heven_ge2 : ∀ e, 1 ≤ e → ¬ Odd e → 2 ≤ e := by
    intro e he hno
    rw [Nat.not_odd_iff_even] at hno
    rcases hno with ⟨k, rfl⟩; omega
  have h1 : ∀ a b, 2 ∣ a → 2 ∣ b → 4 ∣ a * b := fun a b ⟨x, hx⟩ ⟨y, hy⟩ => ⟨x * y, by rw [hx, hy]; ring⟩
  have h3_ge : 27 ≤ 3 ^ e1 := by
    calc 27 = 3 ^ 3 := by decide
      _ ≤ 3 ^ e1 := Nat.pow_le_pow_right (by decide) he1
  have hsq : ∀ (p q e : ℕ), 1 ≤ q → q ≤ p → 2 ≤ e → q * q ≤ p ^ e := by
    intro p q e hq1 hqp he
    calc q * q = q ^ 2 := (sq q).symm
      _ ≤ p ^ 2 := Nat.pow_le_pow_left hqp 2
      _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he
  have h1p : ∀ (p q e : ℕ), 1 ≤ q → q ≤ p → 1 ≤ e → q ≤ p ^ e := by
    intro p q e hq1 hqp he
    calc q ≤ p := hqp
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he
  by_contra hnot4
  set s1 := powSum 3 e1
  set s2 := powSum 13 e2
  set s3 := powSum 17 e3
  set s4 := powSum 23 e4
  set s5 := powSum 29 e5
  set s6 := powSum 31 e6
  set s7 := powSum p7 e7
  set s8 := powSum p8 e8
  set s9 := powSum p9 e9
  have hnot_prod : ∀ {a b c : ℕ}, s1 * s2 * s3 * s4 * s5 * s6 * s7 * s8 * s9 = c * a * b →
      2 ∣ a → ¬ 2 ∣ b := by
    intro a b c heq ha hb
    apply hnot4
    rw [heq]
    rcases ha with ⟨x, rfl⟩; rcases hb with ⟨y, rfl⟩
    exact ⟨c * x * y, by ring⟩
  have ndvd_mul_l : ∀ {a b : ℕ}, ¬ 2 ∣ a * b → ¬ 2 ∣ a := fun h ha => h (dvd_mul_of_dvd_left ha _)
  have ndvd_mul_r : ∀ {a b : ℕ}, ¬ 2 ∣ a * b → ¬ 2 ∣ b := fun h hb => h (dvd_mul_of_dvd_right hb _)
  have g_of : ∀ {p e : ℕ}, Odd p → 1 ≤ e → ¬ 2 ∣ powSum p e → 2 ≤ e := fun hp he h =>
    heven_ge2 _ he fun ho => h (even_powSum_of_odd hp ho)
  have kill7 : ∀ (a2 a3 a4 a5 a6 a7 a8 a9 : ℕ),
      a2 ≤ 13 ^ e2 → a3 ≤ 17 ^ e3 → a4 ≤ 23 ^ e4 → a5 ≤ 29 ^ e5 →
      a6 ≤ 31 ^ e6 → a7 ≤ p7 ^ e7 → a8 ≤ p8 ^ e8 → a9 ≤ p9 ^ e9 →
      LIM ≤ 27 * a2 * a3 * a4 * a5 * a6 * a7 * a8 * a9 → False := by
    intro a2 a3 a4 a5 a6 a7 a8 a9 h2 h3 h4 h5 h6 h7 h8 h9 hbig
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h3_ge h2) h3) h4) h5) h6) h7) h8) h9
    omega
  by_cases h2 : 2 ∣ s2
  · have hr := hnot_prod (a := s2) (b := s3 * s4 * s5 * s6 * s7 * s8 * s9) (c := s1) (by ring) h2
    have g3' : 2 ≤ e3 := g_of (by decide) he3 (ndvd_mul_l (ndvd_mul_l (ndvd_mul_l (ndvd_mul_l (ndvd_mul_l (ndvd_mul_l hr))))))
    have g4' : 2 ≤ e4 := g_of (by decide) he4 (ndvd_mul_r (ndvd_mul_l (ndvd_mul_l (ndvd_mul_l (ndvd_mul_l (ndvd_mul_l hr))))))
    have g5' : 2 ≤ e5 := g_of (by decide) he5 (ndvd_mul_r (ndvd_mul_l (ndvd_mul_l (ndvd_mul_l (ndvd_mul_l hr)))))
    have g6' : 2 ≤ e6 := g_of (by decide) he6 (ndvd_mul_r (ndvd_mul_l (ndvd_mul_l (ndvd_mul_l hr))))
    have g7' : 2 ≤ e7 := g_of hp7_odd he7 (ndvd_mul_r (ndvd_mul_l (ndvd_mul_l hr)))
    have g8' : 2 ≤ e8 := g_of hp8_odd he8 (ndvd_mul_r (ndvd_mul_l hr))
    have g9' : 2 ≤ e9 := g_of hp9_odd he9 (ndvd_mul_r hr)
    exact kill7 13 (17*17) (23*23) (29*29) (31*31) (37*37) (41*41) (43*43)
      (h1p 13 13 e2 (by decide) (le_refl _) he2) (hsq 17 17 e3 (by decide) (le_refl _) g3')
      (hsq 23 23 e4 (by decide) (le_refl _) g4') (hsq 29 29 e5 (by decide) (le_refl _) g5')
      (hsq 31 31 e6 (by decide) (le_refl _) g6') (hsq p7 37 e7 (by decide) hp7_ge g7')
      (hsq p8 41 e8 (by decide) hp8_ge g8') (hsq p9 43 e9 (by decide) hp9_ge g9') (by decide)
  · have g2' : 2 ≤ e2 := g_of (by decide) he2 h2
    by_cases h3 : 2 ∣ s3
    · have hr := hnot_prod (a := s3) (b := s4 * s5 * s6 * s7 * s8 * s9) (c := s1 * s2) (by ring) h3
      have g4' : 2 ≤ e4 := g_of (by decide) he4 (ndvd_mul_l (ndvd_mul_l (ndvd_mul_l (ndvd_mul_l (ndvd_mul_l hr)))))
      have g5' : 2 ≤ e5 := g_of (by decide) he5 (ndvd_mul_r (ndvd_mul_l (ndvd_mul_l (ndvd_mul_l (ndvd_mul_l hr)))))
      have g6' : 2 ≤ e6 := g_of (by decide) he6 (ndvd_mul_r (ndvd_mul_l (ndvd_mul_l (ndvd_mul_l hr))))
      have g7' : 2 ≤ e7 := g_of hp7_odd he7 (ndvd_mul_r (ndvd_mul_l (ndvd_mul_l hr)))
      have g8' : 2 ≤ e8 := g_of hp8_odd he8 (ndvd_mul_r (ndvd_mul_l hr))
      have g9' : 2 ≤ e9 := g_of hp9_odd he9 (ndvd_mul_r hr)
      exact kill7 (13*13) 17 (23*23) (29*29) (31*31) (37*37) (41*41) (43*43)
        (hsq 13 13 e2 (by decide) (le_refl _) g2') (h1p 17 17 e3 (by decide) (le_refl _) he3)
        (hsq 23 23 e4 (by decide) (le_refl _) g4') (hsq 29 29 e5 (by decide) (le_refl _) g5')
        (hsq 31 31 e6 (by decide) (le_refl _) g6') (hsq p7 37 e7 (by decide) hp7_ge g7')
        (hsq p8 41 e8 (by decide) hp8_ge g8') (hsq p9 43 e9 (by decide) hp9_ge g9') (by decide)
    · have g3' : 2 ≤ e3 := g_of (by decide) he3 h3
      by_cases h4 : 2 ∣ s4
      · have hr := hnot_prod (a := s4) (b := s5 * s6 * s7 * s8 * s9) (c := s1 * s2 * s3) (by ring) h4
        have g5' : 2 ≤ e5 := g_of (by decide) he5 (ndvd_mul_l (ndvd_mul_l (ndvd_mul_l (ndvd_mul_l hr))))
        have g6' : 2 ≤ e6 := g_of (by decide) he6 (ndvd_mul_r (ndvd_mul_l (ndvd_mul_l (ndvd_mul_l hr))))
        have g7' : 2 ≤ e7 := g_of hp7_odd he7 (ndvd_mul_r (ndvd_mul_l (ndvd_mul_l hr)))
        have g8' : 2 ≤ e8 := g_of hp8_odd he8 (ndvd_mul_r (ndvd_mul_l hr))
        have g9' : 2 ≤ e9 := g_of hp9_odd he9 (ndvd_mul_r hr)
        exact kill7 (13*13) (17*17) 23 (29*29) (31*31) (37*37) (41*41) (43*43)
          (hsq 13 13 e2 (by decide) (le_refl _) g2') (hsq 17 17 e3 (by decide) (le_refl _) g3')
          (h1p 23 23 e4 (by decide) (le_refl _) he4) (hsq 29 29 e5 (by decide) (le_refl _) g5')
          (hsq 31 31 e6 (by decide) (le_refl _) g6') (hsq p7 37 e7 (by decide) hp7_ge g7')
          (hsq p8 41 e8 (by decide) hp8_ge g8') (hsq p9 43 e9 (by decide) hp9_ge g9') (by decide)
      · have g4' : 2 ≤ e4 := g_of (by decide) he4 h4
        by_cases h5 : 2 ∣ s5
        · have hr := hnot_prod (a := s5) (b := s6 * s7 * s8 * s9) (c := s1 * s2 * s3 * s4) (by ring) h5
          have g6' : 2 ≤ e6 := g_of (by decide) he6 (ndvd_mul_l (ndvd_mul_l (ndvd_mul_l hr)))
          have g7' : 2 ≤ e7 := g_of hp7_odd he7 (ndvd_mul_r (ndvd_mul_l (ndvd_mul_l hr)))
          have g8' : 2 ≤ e8 := g_of hp8_odd he8 (ndvd_mul_r (ndvd_mul_l hr))
          have g9' : 2 ≤ e9 := g_of hp9_odd he9 (ndvd_mul_r hr)
          exact kill7 (13*13) (17*17) (23*23) 29 (31*31) (37*37) (41*41) (43*43)
            (hsq 13 13 e2 (by decide) (le_refl _) g2') (hsq 17 17 e3 (by decide) (le_refl _) g3')
            (hsq 23 23 e4 (by decide) (le_refl _) g4') (h1p 29 29 e5 (by decide) (le_refl _) he5)
            (hsq 31 31 e6 (by decide) (le_refl _) g6') (hsq p7 37 e7 (by decide) hp7_ge g7')
            (hsq p8 41 e8 (by decide) hp8_ge g8') (hsq p9 43 e9 (by decide) hp9_ge g9') (by decide)
        · have g5' : 2 ≤ e5 := g_of (by decide) he5 h5
          by_cases h6 : 2 ∣ s6
          · have hr := hnot_prod (a := s6) (b := s7 * s8 * s9) (c := s1 * s2 * s3 * s4 * s5) (by ring) h6
            have g7' : 2 ≤ e7 := g_of hp7_odd he7 (ndvd_mul_l (ndvd_mul_l hr))
            have g8' : 2 ≤ e8 := g_of hp8_odd he8 (ndvd_mul_r (ndvd_mul_l hr))
            have g9' : 2 ≤ e9 := g_of hp9_odd he9 (ndvd_mul_r hr)
            exact kill7 (13*13) (17*17) (23*23) (29*29) 31 (37*37) (41*41) (43*43)
              (hsq 13 13 e2 (by decide) (le_refl _) g2') (hsq 17 17 e3 (by decide) (le_refl _) g3')
              (hsq 23 23 e4 (by decide) (le_refl _) g4') (hsq 29 29 e5 (by decide) (le_refl _) g5')
              (h1p 31 31 e6 (by decide) (le_refl _) he6) (hsq p7 37 e7 (by decide) hp7_ge g7')
              (hsq p8 41 e8 (by decide) hp8_ge g8') (hsq p9 43 e9 (by decide) hp9_ge g9') (by decide)
          · have g6' : 2 ≤ e6 := g_of (by decide) he6 h6
            by_cases h7 : 2 ∣ s7
            · have hr := hnot_prod (a := s7) (b := s8 * s9) (c := s1 * s2 * s3 * s4 * s5 * s6) (by ring) h7
              have g8' : 2 ≤ e8 := g_of hp8_odd he8 (ndvd_mul_l hr)
              have g9' : 2 ≤ e9 := g_of hp9_odd he9 (ndvd_mul_r hr)
              exact kill7 (13*13) (17*17) (23*23) (29*29) (31*31) 37 (41*41) (43*43)
                (hsq 13 13 e2 (by decide) (le_refl _) g2') (hsq 17 17 e3 (by decide) (le_refl _) g3')
                (hsq 23 23 e4 (by decide) (le_refl _) g4') (hsq 29 29 e5 (by decide) (le_refl _) g5')
                (hsq 31 31 e6 (by decide) (le_refl _) g6') (h1p p7 37 e7 (by decide) hp7_ge he7)
                (hsq p8 41 e8 (by decide) hp8_ge g8') (hsq p9 43 e9 (by decide) hp9_ge g9') (by decide)
            · have g7' : 2 ≤ e7 := g_of hp7_odd he7 h7
              by_cases h8 : 2 ∣ s8
              · have hr := hnot_prod (a := s8) (b := s9) (c := s1 * s2 * s3 * s4 * s5 * s6 * s7) (by ring) h8
                have g9' : 2 ≤ e9 := g_of hp9_odd he9 hr
                exact kill7 (13*13) (17*17) (23*23) (29*29) (31*31) (37*37) 41 (43*43)
                  (hsq 13 13 e2 (by decide) (le_refl _) g2') (hsq 17 17 e3 (by decide) (le_refl _) g3')
                  (hsq 23 23 e4 (by decide) (le_refl _) g4') (hsq 29 29 e5 (by decide) (le_refl _) g5')
                  (hsq 31 31 e6 (by decide) (le_refl _) g6') (hsq p7 37 e7 (by decide) hp7_ge g7')
                  (h1p p8 41 e8 (by decide) hp8_ge he8) (hsq p9 43 e9 (by decide) hp9_ge g9') (by decide)
              · have g8' : 2 ≤ e8 := g_of hp8_odd he8 h8
                exact kill7 (13*13) (17*17) (23*23) (29*29) (31*31) (37*37) (41*41) 43
                  (hsq 13 13 e2 (by decide) (le_refl _) g2') (hsq 17 17 e3 (by decide) (le_refl _) g3')
                  (hsq 23 23 e4 (by decide) (le_refl _) g4') (hsq 29 29 e5 (by decide) (le_refl _) g5')
                  (hsq 31 31 e6 (by decide) (le_refl _) g6') (hsq p7 37 e7 (by decide) hp7_ge g7')
                  (hsq p8 41 e8 (by decide) hp8_ge g8') (h1p p9 43 e9 (by decide) hp9_ge he9) (by decide)

private lemma p9_lift_cond {a8 SA8 p9 : ℕ}
    (ha8_lo : 187166942703 ≤ a8) (hSA8_ratio : 88 * a8 ≤ 100 * SA8) (ha8_p9 : a8 * p9 < LIM) :
    L0 * (p9 + 1) ≤ SA8 + 1 := by
  have h1 : 100 * a8 * (L0 * (p9 + 1)) = 2000 * (a8 * p9) + 2000 * a8 := by dsimp [L0]; ring
  have h2 : 88 * a8 * a8 ≤ 100 * a8 * SA8 := by
    calc 88 * a8 * a8 = a8 * (88 * a8) := by ring
      _ ≤ a8 * (100 * SA8) := Nat.mul_le_mul_left a8 hSA8_ratio
      _ = 100 * a8 * SA8 := by ring
  have hstep1 : 16470690957864 ≤ 88 * a8 := by omega
  have hstep2 : 2000 * LIM ≤ 16470690955864 * a8 := by
    calc 2000 * LIM ≤ 16470690955864 * 187166942703 := by decide
      _ ≤ 16470690955864 * a8 := Nat.mul_le_mul_left _ ha8_lo
  have h3 : 2000 * LIM + 2000 * a8 ≤ 88 * a8 * a8 := by
    calc 2000 * LIM + 2000 * a8 ≤ 16470690955864 * a8 + 2000 * a8 := Nat.add_le_add_right hstep2 _
      _ = 16470690957864 * a8 := by ring
      _ ≤ (88 * a8) * a8 := Nat.mul_le_mul_right a8 hstep1
  have hmul_le : 100 * a8 * (L0 * (p9 + 1)) ≤ 100 * a8 * SA8 := by
    calc 100 * a8 * (L0 * (p9 + 1)) = 2000 * (a8 * p9) + 2000 * a8 := h1
      _ ≤ 2000 * LIM + 2000 * a8 := Nat.add_le_add_right (Nat.mul_le_mul_left 2000 (le_of_lt ha8_p9)) _
      _ ≤ 88 * a8 * a8 := h3
      _ ≤ 100 * a8 * SA8 := h2
  have hle := Nat.le_of_mul_le_mul_left hmul_le (by omega : 0 < 100 * a8)
  omega

private lemma lift_base6 {e1 e2 e3 e4 e5 e6 : ℕ}
    (he1 : 3 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6) :
    let a6 := 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6
    let SA6 := 31 ^ (e6 - 1) * (29 ^ (e5 - 1) * (23 ^ (e4 - 1) * (17 ^ (e3 - 1) * (13 ^ (e2 - 1) * (3 ^ (e1 - 3) * SA0)))))
    Covers a6 L0 SA6 ∧ SA0 ≤ SA6 ∧ 88 * a6 ≤ 100 * SA6 := by
  have cop_p : ∀ q r : ℕ, q.Prime → r.Prime → q ≠ r → q.Coprime r :=
    fun q r hq hr hne => hq.coprime_iff_not_dvd.mpr fun hd => hne ((Nat.prime_dvd_prime_iff_eq hq hr).mp hd)
  have hp3 : Nat.Prime 3 := by decide
  have hp13 : Nat.Prime 13 := by decide
  have hp17 : Nat.Prime 17 := by decide
  have hp23 : Nat.Prime 23 := by decide
  have hp29 : Nat.Prime 29 := by decide
  have hp31 : Nat.Prime 31 := by decide
  have hM0_eq : M0 = (13 * 17 * 23 * 29 * 31) * 3 ^ 3 := by decide
  have hcov0 : Covers ((13 * 17 * 23 * 29 * 31) * 3 ^ 3) L0 SA0 := by
    rw [← hM0_eq]; exact base_covers_M0
  have hcov1 : Covers (3 ^ e1 * 13 * 17 * 23 * 29 * 31) L0 (3 ^ (e1 - 3) * SA0) := by
    have h := mul_lift_iter (by decide) hp3 (by decide) rc_3 (by decide) hcov0 (e1 - 3)
    have h3e : 3 + (e1 - 3) = e1 := by omega
    rw [h3e] at h
    have heq : (13 * 17 * 23 * 29 * 31) * 3 ^ e1 = 3 ^ e1 * 13 * 17 * 23 * 29 * 31 := by ring
    rwa [heq] at h
  set U1 := 3 ^ (e1 - 3) * SA0
  have hU1_ge : SA0 ≤ U1 := Nat.le_mul_of_pos_left SA0 (pow_pos (by decide) _)
  have h3_dvd : 27 ∣ 3 ^ e1 := ⟨3 ^ (e1 - 3), by
    calc 3 ^ e1 = 3 ^ (3 + (e1 - 3)) := by congr 1; omega
      _ = 27 * 3 ^ (e1 - 3) := by rw [pow_add]; norm_num⟩
  have hu2_ne : 3 ^ e1 * 17 * 23 * 29 * 31 ≠ 0 := by positivity
  have hcop_u2 : (3 ^ e1 * 17 * 23 * 29 * 31).Coprime 13 :=
    ((((cop_p 3 13 hp3 hp13 (by decide)).pow_left e1).mul_left (by decide)).mul_left (by decide)).mul_left
      (by decide) |>.mul_left (by decide)
  have hrc13' : ResCovers (3 ^ e1 * 17 * 23 * 29 * 31) 13 100 := by
    rcases h3_dvd with ⟨q, hq⟩
    exact resCovers_mono_dvd hu2_ne ⟨q, by rw [hq]; ring⟩ rc_13
  have hcov2 : Covers (3 ^ e1 * 13 ^ e2 * 17 * 23 * 29 * 31) L0 (13 ^ (e2 - 1) * U1) := by
    have hcov1' : Covers ((3 ^ e1 * 17 * 23 * 29 * 31) * 13 ^ 1) L0 U1 := by
      convert hcov1 using 1; ring
    have h := mul_lift_iter hu2_ne hp13 hcop_u2 hrc13' (by dsimp [L0, SA0] at hU1_ge ⊢; omega) hcov1' (e2 - 1)
    have h1e : 1 + (e2 - 1) = e2 := by omega
    rw [h1e] at h
    convert h using 1; ring
  set U2 := 13 ^ (e2 - 1) * U1
  have hU2_ge : SA0 ≤ U2 := le_trans hU1_ge (Nat.le_mul_of_pos_left U1 (pow_pos (by decide) _))
  have h13_dvd : 13 ∣ 13 ^ e2 := dvd_pow_self 13 (by omega)
  have hu3_ne : 3 ^ e1 * 13 ^ e2 * 23 * 29 * 31 ≠ 0 := by positivity
  have hcop_u3 : (3 ^ e1 * 13 ^ e2 * 23 * 29 * 31).Coprime 17 :=
    ((((cop_p 3 17 hp3 hp17 (by decide)).pow_left e1).mul_left
      ((cop_p 13 17 hp13 hp17 (by decide)).pow_left e2)).mul_left (by decide)).mul_left
      (by decide) |>.mul_left (by decide)
  have hrc17' : ResCovers (3 ^ e1 * 13 ^ e2 * 23 * 29 * 31) 17 100 := by
    rcases h3_dvd with ⟨q1, hq1⟩; rcases h13_dvd with ⟨q2, hq2⟩
    exact resCovers_mono_dvd hu3_ne ⟨q1 * q2, by rw [hq1, hq2]; ring⟩ rc_17
  have hcov3 : Covers (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 * 29 * 31) L0 (17 ^ (e3 - 1) * U2) := by
    have hcov2' : Covers ((3 ^ e1 * 13 ^ e2 * 23 * 29 * 31) * 17 ^ 1) L0 U2 := by
      convert hcov2 using 1; ring
    have h := mul_lift_iter hu3_ne hp17 hcop_u3 hrc17' (by dsimp [L0, SA0] at hU2_ge ⊢; omega) hcov2' (e3 - 1)
    have h1e : 1 + (e3 - 1) = e3 := by omega
    rw [h1e] at h
    convert h using 1; ring
  set U3 := 17 ^ (e3 - 1) * U2
  have hU3_ge : SA0 ≤ U3 := le_trans hU2_ge (Nat.le_mul_of_pos_left U2 (pow_pos (by decide) _))
  have h17_dvd : 17 ∣ 17 ^ e3 := dvd_pow_self 17 (by omega)
  have hu4_ne : 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 29 * 31 ≠ 0 := by positivity
  have hcop_u4 : (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 29 * 31).Coprime 23 :=
    ((((cop_p 3 23 hp3 hp23 (by decide)).pow_left e1).mul_left
      ((cop_p 13 23 hp13 hp23 (by decide)).pow_left e2)).mul_left
      ((cop_p 17 23 hp17 hp23 (by decide)).pow_left e3)).mul_left (by decide) |>.mul_left (by decide)
  have hrc23' : ResCovers (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 29 * 31) 23 100 := by
    rcases h3_dvd with ⟨q1, hq1⟩; rcases h13_dvd with ⟨q2, hq2⟩; rcases h17_dvd with ⟨q3, hq3⟩
    exact resCovers_mono_dvd hu4_ne ⟨q1 * q2 * q3, by rw [hq1, hq2, hq3]; ring⟩ rc_23
  have hcov4 : Covers (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 29 * 31) L0 (23 ^ (e4 - 1) * U3) := by
    have hcov3' : Covers ((3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 29 * 31) * 23 ^ 1) L0 U3 := by
      convert hcov3 using 1; ring
    have h := mul_lift_iter hu4_ne hp23 hcop_u4 hrc23' (by dsimp [L0, SA0] at hU3_ge ⊢; omega) hcov3' (e4 - 1)
    have h1e : 1 + (e4 - 1) = e4 := by omega
    rw [h1e] at h
    convert h using 1; ring
  set U4 := 23 ^ (e4 - 1) * U3
  have hU4_ge : SA0 ≤ U4 := le_trans hU3_ge (Nat.le_mul_of_pos_left U3 (pow_pos (by decide) _))
  have h23_dvd : 23 ∣ 23 ^ e4 := dvd_pow_self 23 (by omega)
  have hu5_ne : 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 31 ≠ 0 := by positivity
  have hcop_u5 : (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 31).Coprime 29 :=
    ((((cop_p 3 29 hp3 hp29 (by decide)).pow_left e1).mul_left
      ((cop_p 13 29 hp13 hp29 (by decide)).pow_left e2)).mul_left
      ((cop_p 17 29 hp17 hp29 (by decide)).pow_left e3)).mul_left
      ((cop_p 23 29 hp23 hp29 (by decide)).pow_left e4) |>.mul_left (by decide)
  have hrc29' : ResCovers (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 31) 29 100 := by
    rcases h3_dvd with ⟨q1, hq1⟩; rcases h13_dvd with ⟨q2, hq2⟩
    rcases h17_dvd with ⟨q3, hq3⟩; rcases h23_dvd with ⟨q4, hq4⟩
    exact resCovers_mono_dvd hu5_ne ⟨q1 * q2 * q3 * q4, by rw [hq1, hq2, hq3, hq4]; ring⟩ rc_29
  have hcov5 : Covers (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31) L0 (29 ^ (e5 - 1) * U4) := by
    have hcov4' : Covers ((3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 31) * 29 ^ 1) L0 U4 := by
      convert hcov4 using 1; ring
    have h := mul_lift_iter hu5_ne hp29 hcop_u5 hrc29' (by dsimp [L0, SA0] at hU4_ge ⊢; omega) hcov4' (e5 - 1)
    have h1e : 1 + (e5 - 1) = e5 := by omega
    rw [h1e] at h
    convert h using 1; ring
  set U5 := 29 ^ (e5 - 1) * U4
  have hU5_ge : SA0 ≤ U5 := le_trans hU4_ge (Nat.le_mul_of_pos_left U4 (pow_pos (by decide) _))
  have h29_dvd : 29 ∣ 29 ^ e5 := dvd_pow_self 29 (by omega)
  have hu6_ne : 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 29 ^ e5 ≠ 0 := by positivity
  have hcop_u6 : (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 29 ^ e5).Coprime 31 :=
    ((((cop_p 3 31 hp3 hp31 (by decide)).pow_left e1).mul_left
      ((cop_p 13 31 hp13 hp31 (by decide)).pow_left e2)).mul_left
      ((cop_p 17 31 hp17 hp31 (by decide)).pow_left e3)).mul_left
      ((cop_p 23 31 hp23 hp31 (by decide)).pow_left e4) |>.mul_left
      ((cop_p 29 31 hp29 hp31 (by decide)).pow_left e5)
  have hrc31' : ResCovers (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 29 ^ e5) 31 100 := by
    rcases h3_dvd with ⟨q1, hq1⟩; rcases h13_dvd with ⟨q2, hq2⟩
    rcases h17_dvd with ⟨q3, hq3⟩; rcases h23_dvd with ⟨q4, hq4⟩; rcases h29_dvd with ⟨q5, hq5⟩
    exact resCovers_mono_dvd hu6_ne ⟨q1 * q2 * q3 * q4 * q5, by rw [hq1, hq2, hq3, hq4, hq5]; ring⟩ rc_31
  set a6 := 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6
  set SA6 := 31 ^ (e6 - 1) * U5
  have hcov6 : Covers a6 L0 SA6 := by
    have hcov5' : Covers ((3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 29 ^ e5) * 31 ^ 1) L0 U5 := by
      convert hcov5 using 1; ring
    have h := mul_lift_iter hu6_ne hp31 hcop_u6 hrc31' (by dsimp [L0, SA0] at hU5_ge ⊢; omega) hcov5' (e6 - 1)
    have h1e : 1 + (e6 - 1) = e6 := by omega
    rw [h1e] at h
    exact h
  have hSA6_ge : SA0 ≤ SA6 := le_trans hU5_ge (Nat.le_mul_of_pos_left U5 (pow_pos (by decide) _))
  have hSA6_ratio : 88 * a6 ≤ 100 * SA6 := by
    have h3p : 3 ^ e1 = 27 * 3 ^ (e1 - 3) := by
      calc 3 ^ e1 = 3 ^ (3 + (e1 - 3)) := by congr 1; omega
        _ = 27 * 3 ^ (e1 - 3) := by rw [pow_add]; norm_num
    have h13p : 13 ^ e2 = 13 * 13 ^ (e2 - 1) := by
      calc 13 ^ e2 = 13 ^ (1 + (e2 - 1)) := by congr 1; omega
        _ = 13 * 13 ^ (e2 - 1) := by ring
    have h17p : 17 ^ e3 = 17 * 17 ^ (e3 - 1) := by
      calc 17 ^ e3 = 17 ^ (1 + (e3 - 1)) := by congr 1; omega
        _ = 17 * 17 ^ (e3 - 1) := by ring
    have h23p : 23 ^ e4 = 23 * 23 ^ (e4 - 1) := by
      calc 23 ^ e4 = 23 ^ (1 + (e4 - 1)) := by congr 1; omega
        _ = 23 * 23 ^ (e4 - 1) := by ring
    have h29p : 29 ^ e5 = 29 * 29 ^ (e5 - 1) := by
      calc 29 ^ e5 = 29 ^ (1 + (e5 - 1)) := by congr 1; omega
        _ = 29 * 29 ^ (e5 - 1) := by ring
    have h31p : 31 ^ e6 = 31 * 31 ^ (e6 - 1) := by
      calc 31 ^ e6 = 31 ^ (1 + (e6 - 1)) := by congr 1; omega
        _ = 31 * 31 ^ (e6 - 1) := by ring
    have hnum : 88 * M0 ≤ 100 * SA0 := by decide
    have ha6_eq : a6 = M0 * (3 ^ (e1 - 3) * 13 ^ (e2 - 1) * 17 ^ (e3 - 1) *
        23 ^ (e4 - 1) * 29 ^ (e5 - 1) * 31 ^ (e6 - 1)) := by
      dsimp [a6, M0]; rw [h3p, h13p, h17p, h23p, h29p, h31p]; ring
    have hSA6_eq : SA6 = SA0 * (3 ^ (e1 - 3) * 13 ^ (e2 - 1) * 17 ^ (e3 - 1) *
        23 ^ (e4 - 1) * 29 ^ (e5 - 1) * 31 ^ (e6 - 1)) := by
      dsimp [SA6, U5, U4, U3, U2, U1]; ring
    rw [ha6_eq, hSA6_eq]
    calc 88 * (M0 * (3 ^ (e1 - 3) * 13 ^ (e2 - 1) * 17 ^ (e3 - 1) * 23 ^ (e4 - 1) * 29 ^ (e5 - 1) * 31 ^ (e6 - 1)))
        = (88 * M0) * (3 ^ (e1 - 3) * 13 ^ (e2 - 1) * 17 ^ (e3 - 1) * 23 ^ (e4 - 1) * 29 ^ (e5 - 1) * 31 ^ (e6 - 1)) := by ring
      _ ≤ (100 * SA0) * (3 ^ (e1 - 3) * 13 ^ (e2 - 1) * 17 ^ (e3 - 1) * 23 ^ (e4 - 1) * 29 ^ (e5 - 1) * 31 ^ (e6 - 1)) :=
          Nat.mul_le_mul_right _ hnum
      _ = 100 * (SA0 * (3 ^ (e1 - 3) * 13 ^ (e2 - 1) * 17 ^ (e3 - 1) * 23 ^ (e4 - 1) * 29 ^ (e5 - 1) * 31 ^ (e6 - 1))) := by ring
  exact ⟨hcov6, hSA6_ge, hSA6_ratio⟩

private theorem solve_case {e1 e2 e3 e4 e5 e6 p7 e7 p8 e8 p9 e9 : ℕ}
    (he1 : 3 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hp7 : p7.Prime) (hp7_odd : Odd p7) (he7 : 0 < e7) (hp7_raw : 33 ≤ p7)
    (hp8 : p8.Prime) (hp8_odd : Odd p8) (he8 : 0 < e8) (h78 : p7 + 2 ≤ p8)
    (hp9 : p9.Prime) (hp9_odd : Odd p9) (he9 : 0 < e9) (h89 : p8 + 2 ≤ p9)
    (hn_lt : 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 < 10 ^ 21)
    (hweird : (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9).Weird)
    (hdef : ∀ d ∈ (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9).properDivisors, d.Deficient) :
    False := by
  have hp7_ge : 37 ≤ p7 := by
    have h33 : p7 ≠ 33 := fun h => by subst h; norm_num at hp7
    have h35 : p7 ≠ 35 := fun h => by subst h; norm_num at hp7
    obtain ⟨k, hk⟩ := hp7_odd
    omega
  have hp8_ge : 41 ≤ p8 := by
    have h39 : p8 ≠ 39 := fun h => by subst h; norm_num at hp8
    obtain ⟨k, hk⟩ := hp8_odd
    omega
  have hp9_ge : 43 ≤ p9 := by omega
  set n := 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9
  have hn_lt' : n < LIM := hn_lt
  rcases hweird with ⟨hab_n, hnot_pp⟩
  have cop_p : ∀ q r : ℕ, q.Prime → r.Prime → q ≠ r → q.Coprime r :=
    fun q r hq hr hne => hq.coprime_iff_not_dvd.mpr fun hd => hne ((Nat.prime_dvd_prime_iff_eq hq hr).mp hd)
  have hcop_pow : ∀ q r eq er : ℕ, q.Prime → r.Prime → q ≠ r → (q ^ eq).Coprime (r ^ er) :=
    fun q r eq er hq hr hne => ((cop_p q r hq hr hne).pow_left eq).pow_right er
  have hp3 : Nat.Prime 3 := by decide
  have hp13 : Nat.Prime 13 := by decide
  have hp17 : Nat.Prime 17 := by decide
  have hp23 : Nat.Prime 23 := by decide
  have hp29 : Nat.Prime 29 := by decide
  have hp31 : Nat.Prime 31 := by decide
  have hcop12 : (3 ^ e1).Coprime (13 ^ e2) := hcop_pow 3 13 e1 e2 hp3 hp13 (by decide)
  have hcop123 : (3 ^ e1 * 13 ^ e2).Coprime (17 ^ e3) :=
    (hcop_pow 3 17 e1 e3 hp3 hp17 (by decide)).mul_left (hcop_pow 13 17 e2 e3 hp13 hp17 (by decide))
  have hcop1234 : (3 ^ e1 * 13 ^ e2 * 17 ^ e3).Coprime (23 ^ e4) :=
    ((hcop_pow 3 23 e1 e4 hp3 hp23 (by decide)).mul_left (hcop_pow 13 23 e2 e4 hp13 hp23 (by decide))).mul_left
      (hcop_pow 17 23 e3 e4 hp17 hp23 (by decide))
  have hcop12345 : (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4).Coprime (29 ^ e5) :=
    (((hcop_pow 3 29 e1 e5 hp3 hp29 (by decide)).mul_left (hcop_pow 13 29 e2 e5 hp13 hp29 (by decide))).mul_left
      (hcop_pow 17 29 e3 e5 hp17 hp29 (by decide))).mul_left (hcop_pow 23 29 e4 e5 hp23 hp29 (by decide))
  have hcop123456 : (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 29 ^ e5).Coprime (31 ^ e6) :=
    ((((hcop_pow 3 31 e1 e6 hp3 hp31 (by decide)).mul_left (hcop_pow 13 31 e2 e6 hp13 hp31 (by decide))).mul_left
      (hcop_pow 17 31 e3 e6 hp17 hp31 (by decide))).mul_left (hcop_pow 23 31 e4 e6 hp23 hp31 (by decide))).mul_left
      (hcop_pow 29 31 e5 e6 hp29 hp31 (by decide))
  have hcop6_p : ∀ p : ℕ, p.Prime → 32 < p →
      (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6).Coprime p := fun p hp h32 =>
    (((((cop_p 3 p hp3 hp (by omega)).pow_left e1).mul_left
      ((cop_p 13 p hp13 hp (by omega)).pow_left e2)).mul_left
      ((cop_p 17 p hp17 hp (by omega)).pow_left e3)).mul_left
      ((cop_p 23 p hp23 hp (by omega)).pow_left e4)).mul_left
      ((cop_p 29 p hp29 hp (by omega)).pow_left e5) |>.mul_left
      ((cop_p 31 p hp31 hp (by omega)).pow_left e6)
  have hcop7 : (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6).Coprime (p7 ^ e7) :=
    (hcop6_p p7 hp7 (by omega)).pow_right e7
  have hcop8 : (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 * p7 ^ e7).Coprime (p8 ^ e8) :=
    ((hcop6_p p8 hp8 (by omega)).mul_left ((cop_p p7 p8 hp7 hp8 (by omega)).pow_left e7)).pow_right e8
  have hcop9 : (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 * p7 ^ e7 * p8 ^ e8).Coprime (p9 ^ e9) :=
    (((hcop6_p p9 hp9 (by omega)).mul_left ((cop_p p7 p9 hp7 hp9 (by omega)).pow_left e7)).mul_left
      ((cop_p p8 p9 hp8 hp9 (by omega)).pow_left e8)).pow_right e9
  have hsig_M : sigma 1 (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 * p7 ^ e7 * p8 ^ e8) =
      powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 * powSum 29 e5 * powSum 31 e6 *
      powSum p7 e7 * powSum p8 e8 := by
    rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop8,
      (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop7,
      (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop123456,
      (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop12345,
      (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop1234,
      (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop123,
      (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop12,
      sigma_one_apply_prime_pow hp3, sigma_one_apply_prime_pow hp13,
      sigma_one_apply_prime_pow hp17, sigma_one_apply_prime_pow hp23,
      sigma_one_apply_prime_pow hp29, sigma_one_apply_prime_pow hp31,
      sigma_one_apply_prime_pow hp7, sigma_one_apply_prime_pow hp8]
  have hsig_n : sigma 1 n =
      powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 * powSum 29 e5 * powSum 31 e6 *
      powSum p7 e7 * powSum p8 e8 * powSum p9 e9 := by
    dsimp [n]
    rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop9, hsig_M,
      sigma_one_apply_prime_pow hp9]
  have hab_s : 2 * n < sigma 1 n := abundant_sigma hab_n
  have hab_exp : 2 * (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) <
      powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 * powSum 29 e5 * powSum 31 e6 *
      powSum p7 e7 * powSum p8 e8 * powSum p9 e9 := by
    rwa [hsig_n] at hab_s
  have ⟨hp7_hi, hp8_hi, h10⟩ := aux_bounds hp7 hp8 hp9 hp7_ge hp8_ge hp9_ge h78 h89 hab_exp
  set E := sigma 1 n - 2 * n
  have hE_lt_n : E < n := by
    have : 10 * sigma 1 n < 21 * n := by rw [hsig_n]; exact h10
    dsimp [E]; omega
  have hE_10 : 10 * E < n := by
    have : 10 * sigma 1 n < 21 * n := by rw [hsig_n]; exact h10
    dsimp [E]; omega
  have hpp : n.Pseudoperfect := by
    by_cases hE_big : L0 ≤ E
    · set a6 := 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6
      set SA6 := 31 ^ (e6 - 1) * (29 ^ (e5 - 1) * (23 ^ (e4 - 1) * (17 ^ (e3 - 1) * (13 ^ (e2 - 1) * (3 ^ (e1 - 3) * SA0)))))
      have ⟨hcov6, hSA6_ge, hSA6_ratio⟩ := lift_base6 he1 he2 he3 he4 he5 he6
      have ha6_ne : a6 ≠ 0 := by dsimp [a6]; positivity
      have hcov7 := lift_prime_pow ha6_ne hp7 (hcop6_p p7 hp7 (by omega)) (by decide)
        (by dsimp [L0, SA0] at hSA6_ge ⊢; omega)
        (by dsimp [L0, SA0] at hSA6_ge ⊢; omega) hcov6 e7
      set a7 := a6 * p7 ^ e7
      set SA7 := SA6 * powSum p7 e7
      have hSA7_ge : SA0 ≤ SA7 := le_trans hSA6_ge (Nat.le_mul_of_pos_right SA6 (powSum_pos p7 e7))
      have ha7_ne : a7 ≠ 0 := Nat.mul_ne_zero ha6_ne (pow_ne_zero e7 hp7.ne_zero)
      have hcop8_1 : a7.Coprime p8 :=
        (hcop6_p p8 hp8 (by omega)).mul_left ((cop_p p7 p8 hp7 hp8 (by omega)).pow_left e7)
      have hcov8 := lift_prime_pow ha7_ne hp8 hcop8_1 (by decide)
        (by dsimp [L0, SA0] at hSA7_ge ⊢; omega)
        (by dsimp [L0, SA0] at hSA7_ge ⊢; omega) hcov7 e8
      set a8 := a7 * p8 ^ e8
      set SA8 := SA7 * powSum p8 e8
      have hSA8_ge : SA0 ≤ SA8 := le_trans hSA7_ge (Nat.le_mul_of_pos_right SA7 (powSum_pos p8 e8))
      have ha8_ne : a8 ≠ 0 := Nat.mul_ne_zero ha7_ne (pow_ne_zero e8 hp8.ne_zero)
      have hcop9_1 : a8.Coprime p9 :=
        ((hcop6_p p9 hp9 (by omega)).mul_left ((cop_p p7 p9 hp7 hp9 (by omega)).pow_left e7)).mul_left
          ((cop_p p8 p9 hp8 hp9 (by omega)).pow_left e8)
      have hSA8_ratio : 88 * a8 ≤ 100 * SA8 := by
        calc 88 * a8 = (88 * a6) * (p7 ^ e7 * p8 ^ e8) := by dsimp [a8, a7]; ring
          _ ≤ (100 * SA6) * (powSum p7 e7 * powSum p8 e8) :=
              Nat.mul_le_mul hSA6_ratio (Nat.mul_le_mul (pow_le_powSum p7 e7) (pow_le_powSum p8 e8))
          _ = 100 * SA8 := by dsimp [SA8, SA7]; ring
      have ha8_lo : 187166942703 ≤ a8 := by
        have h3_ge : 27 ≤ 3 ^ e1 := le_trans (by decide : 27 ≤ 3 ^ 3) (Nat.pow_le_pow_right (by decide) he1)
        have h13_ge : 13 ≤ 13 ^ e2 := le_trans (by decide : 13 ≤ 13 ^ 1) (Nat.pow_le_pow_right (by decide) he2)
        have h17_ge : 17 ≤ 17 ^ e3 := le_trans (by decide : 17 ≤ 17 ^ 1) (Nat.pow_le_pow_right (by decide) he3)
        have h23_ge : 23 ≤ 23 ^ e4 := le_trans (by decide : 23 ≤ 23 ^ 1) (Nat.pow_le_pow_right (by decide) he4)
        have h29_ge : 29 ≤ 29 ^ e5 := le_trans (by decide : 29 ≤ 29 ^ 1) (Nat.pow_le_pow_right (by decide) he5)
        have h31_ge : 31 ≤ 31 ^ e6 := le_trans (by decide : 31 ≤ 31 ^ 1) (Nat.pow_le_pow_right (by decide) he6)
        have hp7_p : 37 ≤ p7 ^ e7 := le_trans hp7_ge (by simpa using Nat.pow_le_pow_right hp7.pos he7)
        have hp8_p : 41 ≤ p8 ^ e8 := le_trans hp8_ge (by simpa using Nat.pow_le_pow_right hp8.pos he8)
        have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul h3_ge h13_ge) h17_ge) h23_ge) h29_ge) h31_ge) hp7_p) hp8_p
        exact le_trans (by decide : 187166942703 ≤ 27 * 13 * 17 * 23 * 29 * 31 * 37 * 41) hmul
      have ha8_p9 : a8 * p9 < LIM := by
        have hp9_le : p9 ≤ p9 ^ e9 := by simpa using Nat.pow_le_pow_right hp9.pos he9
        calc a8 * p9 ≤ a8 * p9 ^ e9 := Nat.mul_le_mul_left a8 hp9_le
          _ = n := by dsimp [n, a8, a7, a6]
          _ < LIM := hn_lt'
      have hcond9 : L0 * (p9 + 1) ≤ SA8 + 1 := p9_lift_cond ha8_lo hSA8_ratio ha8_p9
      have hcov9 : Covers n L0 (SA8 * powSum p9 e9) :=
        lift_prime_pow ha8_ne hp9 hcop9_1 (by decide)
          (by dsimp [L0, SA0] at hSA8_ge ⊢; omega) hcond9 hcov8 e9
      have hSA9_ratio : 88 * n ≤ 100 * (SA8 * powSum p9 e9) := by
        calc 88 * n = (88 * a8) * p9 ^ e9 := by dsimp [n, a8, a7, a6]; ring
          _ ≤ (100 * SA8) * powSum p9 e9 := Nat.mul_le_mul hSA8_ratio (pow_le_powSum p9 e9)
          _ = 100 * (SA8 * powSum p9 e9) := by ring
      have hE_le_SA : E ≤ SA8 * powSum p9 e9 := by omega
      rcases hcov9 E hE_big hE_le_SA with ⟨T, hTsub, hTsum⟩
      exact pseudoperfect_of_divisor_sum hab_n hE_lt_n T hTsub hTsum
    · have hE_lt : E < 20 := Nat.lt_of_not_ge hE_big
      have h4_sig : 4 ∣ sigma 1 n := by
        rw [hsig_n]
        exact four_dvd_sigma he1 he2 he3 he4 he5 he6 hp7_odd hp7_ge he7 hp8_odd hp8_ge he8 hp9_odd hp9_ge he9 hn_lt'
      have hn_odd : Odd n := by
        have h1 : Odd (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6) :=
          (((((by decide : Odd 3).pow.mul (by decide : Odd 13).pow).mul
            (by decide : Odd 17).pow).mul (by decide : Odd 23).pow).mul
            (by decide : Odd 29).pow).mul (by decide : Odd 31).pow
        exact ((h1.mul hp7_odd.pow).mul hp8_odd.pow).mul hp9_odd.pow
      have hE_mod4 : E % 4 = 2 := by
        rcases hn_odd with ⟨k, hk⟩
        rcases h4_sig with ⟨q, hq⟩
        dsimp [E]; omega
      by_cases h26 : E = 2 ∨ E = 6
      · have h9_n : 9 ∣ n := by
          have h3_9 : 9 ∣ 3 ^ e1 := ⟨3 ^ (e1 - 2), by
            calc 3 ^ e1 = 3 ^ (2 + (e1 - 2)) := by congr 1; omega
              _ = 9 * 3 ^ (e1 - 2) := by rw [pow_add]; norm_num⟩
          rcases h3_9 with ⟨q, hq⟩
          exact ⟨q * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9, by
            dsimp [n]; rw [hq]; ring⟩
        have hnot9 : ¬ 9 ∣ sigma 1 n := by
          intro h9_s
          have h9_E : 9 ∣ E := Nat.dvd_sub h9_s (dvd_mul_of_dvd_right h9_n 2)
          rcases h9_E with ⟨k, hk⟩
          rcases h26 with h2 | h6 <;> omega
        set M := 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 * p7 ^ e7 * p8 ^ e8
        have hM_ne : M ≠ 0 := by
          dsimp [M]
          exact Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.mul_ne_zero
            (Nat.mul_ne_zero (Nat.mul_ne_zero (pow_ne_zero e1 hp3.ne_zero) (pow_ne_zero e2 hp13.ne_zero))
            (pow_ne_zero e3 hp17.ne_zero)) (pow_ne_zero e4 hp23.ne_zero)) (pow_ne_zero e5 hp29.ne_zero))
            (pow_ne_zero e6 hp31.ne_zero)) (pow_ne_zero e7 hp7.ne_zero)) (pow_ne_zero e8 hp8.ne_zero)
        have hM_pd : M ∈ n.properDivisors := by
          rw [Nat.mem_properDivisors]
          refine ⟨⟨p9 ^ e9, by dsimp [n, M]⟩, ?_⟩
          have hp9_gt1 : 1 < p9 ^ e9 := by
            calc 1 < 43 := by decide
              _ ≤ p9 := hp9_ge
              _ = p9 ^ 1 := (pow_one p9).symm
              _ ≤ p9 ^ e9 := Nat.pow_le_pow_right hp9.pos he9
          exact lt_mul_of_one_lt_right (Nat.pos_of_ne_zero hM_ne) hp9_gt1
        have hM_def_s : sigma 1 M < 2 * M := deficient_sigma hM_ne (hdef M hM_pd)
        rw [hsig_M] at hM_def_s
        rw [hsig_n] at hnot9
        have hE_ge20 := v3_le_1_implies_E_ge_20 he1 he2 he3 he4 he5 he6
          hp7 hp7_ge hp7_hi he7 hp8 hp8_odd h78 hp8_hi he8 hp9 hp9_odd h89 he9
          hM_def_s hn_lt' hab_exp hnot9
        have : E ≥ 20 := by dsimp [E]; rw [hsig_n]; exact hE_ge20
        omega
      · push Not at h26
        have hn0 : n ≠ 0 := by
          dsimp [n]
          exact Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.mul_ne_zero
            (Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.mul_ne_zero (pow_ne_zero e1 hp3.ne_zero)
            (pow_ne_zero e2 hp13.ne_zero)) (pow_ne_zero e3 hp17.ne_zero)) (pow_ne_zero e4 hp23.ne_zero))
            (pow_ne_zero e5 hp29.ne_zero)) (pow_ne_zero e6 hp31.ne_zero)) (pow_ne_zero e7 hp7.ne_zero))
            (pow_ne_zero e8 hp8.ne_zero)) (pow_ne_zero e9 hp9.ne_zero)
        have hM0_dvd : M0 ∣ n := by
          have h3_dvd : 27 ∣ 3 ^ e1 := ⟨3 ^ (e1 - 3), by
            calc 3 ^ e1 = 3 ^ (3 + (e1 - 3)) := by congr 1; omega
              _ = 27 * 3 ^ (e1 - 3) := by rw [pow_add]; norm_num⟩
          have h13_dvd : 13 ∣ 13 ^ e2 := dvd_pow_self 13 (by omega)
          have h17_dvd : 17 ∣ 17 ^ e3 := dvd_pow_self 17 (by omega)
          have h23_dvd : 23 ∣ 23 ^ e4 := dvd_pow_self 23 (by omega)
          have h29_dvd : 29 ∣ 29 ^ e5 := dvd_pow_self 29 (by omega)
          have h31_dvd : 31 ∣ 31 ^ e6 := dvd_pow_self 31 (by omega)
          rcases h3_dvd with ⟨q1, hq1⟩; rcases h13_dvd with ⟨q2, hq2⟩
          rcases h17_dvd with ⟨q3, hq3⟩; rcases h23_dvd with ⟨q4, hq4⟩
          rcases h29_dvd with ⟨q5, hq5⟩; rcases h31_dvd with ⟨q6, hq6⟩
          exact ⟨q1 * q2 * q3 * q4 * q5 * q6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9, by
            dsimp [n, M0]; rw [hq1, hq2, hq3, hq4, hq5, hq6]; ring⟩
        rcases small_mod4_subset_sum hE_lt hE_mod4 h26.1 h26.2 with ⟨T, hT, hTs⟩
        exact pseudoperfect_of_divisor_sum hab_n hE_lt_n T
          (hT.trans (Nat.divisors_subset_of_dvd hn0 hM0_dvd)) hTs
  exact hnot_pp hpp

private theorem main_solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro xs ys ⟨hxs, hys_fold, hys_len⟩ _ n0 hn_lt hweird hdef
  rcases ys with _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | _⟩⟩⟩ <;> simp at hys_len
  simp only [List.foldr_cons, List.foldr_nil] at hys_fold
  rcases hys_fold with ⟨hp7_lo, _, hp7, hp7_odd, he7_pos,
    h78, _, hp8, hp8_odd, he8_pos,
    h89, _, hp9, hp9_odd, he9_pos, _⟩
  rcases xs with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at hxs
  rcases hxs with ⟨h1, h2, h3, h4, h5, h6⟩
  rcases h1 with ⟨_, hx1_p, he1⟩
  rcases h2 with ⟨_, hx2_p, he2⟩
  rcases h3 with ⟨_, hx3_p, he3⟩
  rcases h4 with ⟨_, hx4_p, he4⟩
  rcases h5 with ⟨_, hx5_p, he5⟩
  rcases h6 with ⟨_, hx6_p, he6⟩
  have hn_eq : n0 = 3 ^ x1.2 * 13 ^ x2.2 * 17 ^ x3.2 * 23 ^ x4.2 * 29 ^ x5.2 * 31 ^ x6.2 *
      y1.1 ^ y1.2 * y2.1 ^ y2.2 * y3.1 ^ y3.2 := by
    dsimp only [n0]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, ← hx1_p, ← hx2_p, ← hx3_p, ← hx4_p, ← hx5_p, ← hx6_p]
    ring
  rw [hn_eq] at hn_lt hweird hdef
  exact solve_case he1 he2 he3 he4 he5 he6
    hp7 hp7_odd he7_pos hp7_lo hp8 hp8_odd he8_pos h78 hp9 hp9_odd he9_pos h89 hn_lt hweird hdef

end OMA.Erdos470M123379659

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 :=
  OMA.Erdos470M123379659.main_solution
