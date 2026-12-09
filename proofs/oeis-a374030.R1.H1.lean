import OMAReductions.R_oeis_a374030_R1
import Mathlib

/-!
# Finite verification for oeis-a374030.R1.H1 (2 ≤ n ≤ 10000)

This file proves `OMA.R_oeis_a374030_R1.H1`: for every `2 ≤ n ≤ 10000`, there exists a
primitive practical number `q < 2 * n - 1` such that `2 * n - 1 - q` is prime.
Only 31 primitive practical numbers (`≤ 496`) suffice to cover the entire range `2 ≤ n ≤ 10000`.
We certify each of these 31 numbers via a prefix-sum divisor covering lemma (for practicality)
and an explicit divisor-sum gap lemma (for primitivity), and certify primality of `2 * n - 1 - q`
for all `2 ≤ n ≤ 10000` via trial division by primes below `149` (`149^2 = 22201 > 19999`).
-/

namespace OMA.P_oeis_a374030_R1_H1

open OMA.S_oeis_a374030

-- ============================================================================
-- PART 1: Soundness of prefix-sum practicality and gap-based non-practicality
-- ============================================================================

private def checkPrefixCover (acc : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => decide (d ≤ acc + 1) && checkPrefixCover (acc + d) ds

private lemma subset_sum_of_prefix_cover :
    ∀ (ds : List ℕ) (S : Finset ℕ) (acc : ℕ),
      (∀ d ∈ ds, d ∉ S) →
      ds.Nodup →
      (∀ m ≤ acc, ∃ t ⊆ S, ∑ x ∈ t, x = m) →
      checkPrefixCover acc ds = true →
      ∀ m ≤ acc + ds.sum, ∃ t ⊆ S ∪ ds.toFinset, ∑ x ∈ t, x = m
  | [], S, acc, _, _, hcov, _, m, hm => by
    simp only [List.sum_nil, Nat.add_zero, List.toFinset_nil, Finset.union_empty] at hm ⊢
    exact hcov m hm
  | d :: ds, S, acc, hdisj, hnodup, hcov, hchk, m, hm => by
    simp only [checkPrefixCover, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨hd_le, hchk_rest⟩
    have hnd := List.nodup_cons.mp hnodup
    have hcov' : ∀ k ≤ acc + d, ∃ t ⊆ insert d S, ∑ x ∈ t, x = k := by
      intro k hk
      by_cases hkd : d ≤ k
      · obtain ⟨t, htS, htsum⟩ := hcov (k - d) (by omega)
        refine ⟨insert d t, Finset.insert_subset_insert d htS, ?_⟩
        have hd_not_t : d ∉ t := fun h => hdisj d List.mem_cons_self (htS h)
        rw [Finset.sum_insert hd_not_t, htsum]
        omega
      · obtain ⟨t, htS, htsum⟩ := hcov k (by omega)
        exact ⟨t, htS.trans (Finset.subset_insert d S), htsum⟩
    have hdisj' : ∀ x ∈ ds, x ∉ insert d S := by
      intro x hx hmem
      rcases Finset.mem_insert.mp hmem with rfl | hxS
      · exact hnd.1 hx
      · exact hdisj x (List.mem_cons_of_mem d hx) hxS
    have hm' : m ≤ (acc + d) + ds.sum := by
      simp only [List.sum_cons] at hm; omega
    obtain ⟨t, htSub, htsum⟩ :=
      subset_sum_of_prefix_cover ds (insert d S) (acc + d) hdisj' hnd.2 hcov' hchk_rest m hm'
    refine ⟨t, htSub.trans ?_, htsum⟩
    intro x hx
    simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons] at hx ⊢
    tauto

private def isStrictAsc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isStrictAsc (b :: rest)

private lemma nodup_of_isStrictAsc : ∀ (ds : List ℕ), isStrictAsc ds = true → ds.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_singleton _
  | a :: b :: rest, h => by
    simp only [isStrictAsc, Bool.and_eq_true, decide_eq_true_eq] at h
    have hnd := nodup_of_isStrictAsc (b :: rest) h.2
    have hlt : ∀ x ∈ b :: rest, a < x := by
      clear hnd
      induction rest generalizing a b with
      | nil =>
        intro x hx
        simp at hx; subst hx; exact h.1
      | cons c cs ih =>
        intro x hx
        simp only [isStrictAsc, Bool.and_eq_true, decide_eq_true_eq] at h
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact h.1
        · exact lt_trans h.1 (ih b c ⟨h.2.1, h.2.2⟩ x hx')
    exact List.nodup_cons.mpr ⟨fun ha => lt_irrefl a (hlt a ha), hnd⟩

private lemma isPractical_of_witness {n : ℕ} {ds : List ℕ} (hn : 0 < n)
    (hasc : isStrictAsc ds = true)
    (hdvd : ds.all (fun d => decide (n % d = 0)) = true)
    (hcov : checkPrefixCover 0 ds = true)
    (hsum : n ≤ ds.sum) : IsPractical n := by
  refine ⟨hn, fun m hm => ?_⟩
  have hm_le : m ≤ 0 + ds.sum := by
    have := Finset.mem_range.mp hm; omega
  obtain ⟨t, htSub, htsum⟩ := subset_sum_of_prefix_cover ds ∅ 0
    (by simp) (nodup_of_isStrictAsc ds hasc)
    (fun k hk => ⟨∅, Finset.empty_subset _, by simp; omega⟩)
    hcov m hm_le
  refine ⟨t, Finset.mem_powerset.mpr (htSub.trans ?_), htsum⟩
  intro d hd
  simp only [Finset.empty_union, List.mem_toFinset] at hd
  have hmod := List.all_eq_true.mp hdvd d hd
  rw [decide_eq_true_eq] at hmod
  exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero hmod, Nat.ne_of_gt hn⟩

private def sumDivsLe (n m : ℕ) : ℕ :=
  ((List.range (m + 1)).filter (fun d => decide (0 < d ∧ n % d = 0))).sum

private lemma sumDivsLe_eq_finset_sum (n m : ℕ) (hmn : m ≤ n) :
    sumDivsLe n m = ∑ d ∈ n.divisors.filter (· ≤ m), d := by
  unfold sumDivsLe
  have hnd : ((List.range (m + 1)).filter (fun d => decide (0 < d ∧ n % d = 0))).Nodup :=
    List.nodup_range.filter _
  have hsum_eq := List.sum_toFinset id hnd
  simp only [List.map_id, id_eq] at hsum_eq
  rw [← hsum_eq]
  congr 1
  ext d
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
    Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨hd_lt, hd_pos, hmod⟩
    exact ⟨⟨Nat.dvd_of_mod_eq_zero hmod, by omega⟩, by omega⟩
  · rintro ⟨⟨hdvd, hn0⟩, hd_le⟩
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hn0)
    exact ⟨by omega, hd_pos, Nat.mod_eq_zero_of_dvd hdvd⟩

private lemma not_isPractical_of_gap {n m : ℕ} (hmn : m ≤ n) (hgap : sumDivsLe n m < m) :
    ¬ IsPractical n := by
  intro ⟨_, hprac⟩
  obtain ⟨s, hsPow, hsum⟩ := hprac m (Finset.mem_range.mpr (by omega))
  have hsSub : s ⊆ n.divisors.filter (· ≤ m) := by
    intro d hd
    have hdiv : d ∈ n.divisors := Finset.mem_powerset.mp hsPow hd
    have hd_le : d ≤ m := by
      rw [← hsum]
      exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hd
    exact Finset.mem_filter.mpr ⟨hdiv, hd_le⟩
  have hle : ∑ d ∈ s, d ≤ ∑ d ∈ n.divisors.filter (· ≤ m), d :=
    Finset.sum_le_sum_of_subset hsSub
  rw [hsum, ← sumDivsLe_eq_finset_sum n m hmn] at hle
  omega

private def checkWitness (w : ℕ × List ℕ × List (ℕ × ℕ)) : Bool :=
  let n := w.1
  let ds := w.2.1
  let gaps := w.2.2
  decide (0 < n) &&
  decide (n < 529) &&
  isStrictAsc ds &&
  ds.all (fun d => decide (n % d = 0)) &&
  checkPrefixCover 0 ds &&
  decide (n ≤ ds.sum) &&
  ([2, 3, 5, 7, 11, 13, 17, 19] : List ℕ).all (fun p =>
    if n % (p * p) == 0 then
      gaps.any (fun pm => pm.1 == p && decide (pm.2 ≤ n / p) && decide (sumDivsLe (n / p) pm.2 < pm.2))
    else true)

private lemma prime_lt_23_mem (p : ℕ) (hp : p < 23) (hpr : p.Prime) :
    p ∈ ([2, 3, 5, 7, 11, 13, 17, 19] : List ℕ) := by
  have h2 := hpr.two_le
  interval_cases p <;> first | decide | exact absurd hpr (by decide)

private lemma isPrimPractical_of_witness {w : ℕ × List ℕ × List (ℕ × ℕ)} (h : checkWitness w = true) :
    IsPrimPractical w.1 := by
  rcases w with ⟨n, ds, gaps⟩
  unfold checkWitness at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hn, hn529⟩, hasc⟩, hdvd⟩, hcov⟩, hsum⟩, hprim⟩
  refine ⟨isPractical_of_witness hn hasc hdvd hcov hsum, fun p hp hp2 => ?_⟩
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_sq_le : p * p ≤ n := by
    rw [← sq]; exact Nat.le_of_dvd hn hp2
  have hp_lt23 : p < 23 := by nlinarith
  have hp_mem := prime_lt_23_mem p hp_lt23 hp_prime
  have hall := List.all_eq_true.mp hprim p hp_mem
  have hp2_mod : (n % (p * p) == 0) = true := by
    simp [← sq, Nat.mod_eq_zero_of_dvd hp2]
  rw [if_pos hp2_mod, List.any_eq_true] at hall
  obtain ⟨⟨p', m⟩, _, hok⟩ := hall
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
  exact not_isPractical_of_gap hok.1.2 hok.2

-- ============================================================================
-- PART 2: The 31 primitive practical witnesses (all ≤ 496)
-- ============================================================================

private def ppWitnesses : List (ℕ × List ℕ × List (ℕ × ℕ)) :=
  [(2, [1, 2], []),
   (6, [1, 2, 3, 6], []),
   (20, [1, 2, 4, 5, 10, 20], [(2, 4)]),
   (28, [1, 2, 4, 7, 14, 28], [(2, 4)]),
   (30, [1, 2, 3, 5, 6, 10, 15, 30], []),
   (42, [1, 2, 3, 6, 7, 14, 21, 42], []),
   (66, [1, 2, 3, 6, 11, 22, 33, 66], []),
   (78, [1, 2, 3, 6, 13, 26, 39, 78], []),
   (88, [1, 2, 4, 8, 11, 22, 44, 88], [(2, 8)]),
   (104, [1, 2, 4, 8, 13, 26, 52, 104], [(2, 8)]),
   (140, [1, 2, 4, 5, 7, 10, 14, 20, 28, 35, 70, 140], [(2, 4)]),
   (204, [1, 2, 3, 4, 6, 12, 17, 34, 51, 68, 102, 204], [(2, 13)]),
   (210, [1, 2, 3, 5, 6, 7, 10, 14, 15, 21, 30, 35, 42, 70, 105, 210], []),
   (220, [1, 2, 4, 5, 10, 11, 20, 22, 44, 55, 110, 220], [(2, 4)]),
   (228, [1, 2, 3, 4, 6, 12, 19, 38, 57, 76, 114, 228], [(2, 13)]),
   (260, [1, 2, 4, 5, 10, 13, 20, 26, 52, 65, 130, 260], [(2, 4)]),
   (272, [1, 2, 4, 8, 16, 17, 34, 68, 136, 272], [(2, 16)]),
   (276, [1, 2, 3, 4, 6, 12, 23, 46, 69, 92, 138, 276], [(2, 13)]),
   (304, [1, 2, 4, 8, 16, 19, 38, 76, 152, 304], [(2, 16)]),
   (306, [1, 2, 3, 6, 9, 17, 18, 34, 51, 102, 153, 306], [(3, 13)]),
   (308, [1, 2, 4, 7, 11, 14, 22, 28, 44, 77, 154, 308], [(2, 4)]),
   (330, [1, 2, 3, 5, 6, 10, 11, 15, 22, 30, 33, 55, 66, 110, 165, 330], []),
   (340, [1, 2, 4, 5, 10, 17, 20, 34, 68, 85, 170, 340], [(2, 4)]),
   (342, [1, 2, 3, 6, 9, 18, 19, 38, 57, 114, 171, 342], [(3, 13)]),
   (364, [1, 2, 4, 7, 13, 14, 26, 28, 52, 91, 182, 364], [(2, 4)]),
   (368, [1, 2, 4, 8, 16, 23, 46, 92, 184, 368], [(2, 16)]),
   (380, [1, 2, 4, 5, 10, 19, 20, 38, 76, 95, 190, 380], [(2, 4)]),
   (460, [1, 2, 4, 5, 10, 20, 23, 46, 92, 115, 230, 460], [(2, 4)]),
   (476, [1, 2, 4, 7, 14, 17, 28, 34, 68, 119, 238, 476], [(2, 4)]),
   (496, [1, 2, 4, 8, 16, 31, 62, 124, 248, 496], [(2, 16)]),
   (1, [1], [])]

private def ppList : List ℕ :=
  [2, 6, 20, 28, 30, 42, 66, 78, 88, 104, 140, 204, 210, 220, 228, 260,
   272, 276, 304, 306, 308, 330, 340, 342, 364, 368, 380, 460, 476, 496, 1]

private lemma ppWitnesses_all_ok : ppWitnesses.all checkWitness = true := by
  decide

private lemma ppList_eq_map : ppList = ppWitnesses.map Prod.fst := by
  decide

private lemma mem_ppList_primPractical {q : ℕ} (hq : q ∈ ppList) : IsPrimPractical q := by
  rw [ppList_eq_map, List.mem_map] at hq
  obtain ⟨w, hw, rfl⟩ := hq
  exact isPrimPractical_of_witness (List.all_eq_true.mp ppWitnesses_all_ok w hw)

-- ============================================================================
-- PART 3: Fast kernel-verified primality for p < 149^2 = 22201
-- ============================================================================

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67,
   71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139]

private def checkSmallPrimeCovered (d : ℕ) : Bool :=
  decide (d < 2) || decide (149 ≤ d) || decide (d ∈ smallPrimes) ||
    ([2, 3, 5, 7, 11] : List ℕ).any (fun k => decide (k < d) && decide (d % k = 0))

private def allPow2 (f : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => f lo
  | k + 1 => allPow2 f lo k && allPow2 f (lo + 2 ^ k) k

private lemma allPow2_sound (f : ℕ → Bool) :
    ∀ (k lo n : ℕ), allPow2 f lo k = true → lo ≤ n → n < lo + 2 ^ k → f n = true
  | 0, lo, n, h, h1, h2 => by
    have heq : n = lo := by omega
    subst heq
    exact h
  | k + 1, lo, n, h, h1, h2 => by
    simp only [allPow2, Bool.and_eq_true] at h
    by_cases hlt : n < lo + 2 ^ k
    · exact allPow2_sound f k lo n h.1 h1 hlt
    · exact allPow2_sound f k (lo + 2 ^ k) n h.2 (by omega) (by rw [pow_succ] at h2; omega)

private lemma prime_lt_149_mem :
    ∀ d : ℕ, d < 149 → d.Prime → d ∈ smallPrimes := by
  have hall : allPow2 checkSmallPrimeCovered 0 8 = true := by decide
  intro d hd hp
  have h1 := allPow2_sound checkSmallPrimeCovered 8 0 d hall (Nat.zero_le d) (by omega)
  unfold checkSmallPrimeCovered at h1
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true] at h1
  have hd2 : 2 ≤ d := hp.two_le
  rcases h1 with ((hlt2 | hge) | hmem) | ⟨k, hk_mem, hkd, hmod⟩
  · omega
  · omega
  · exact hmem
  · have hk2 : 2 ≤ k := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk_mem
      omega
    have hdvd : k ∣ d := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd k hdvd with rfl | rfl <;> omega

private def isPrimeFast (p : ℕ) : Bool :=
  decide (2 ≤ p) && smallPrimes.all (fun d => decide (p ≤ d) || decide (p % d ≠ 0))

private lemma isPrimeFast_sound {p : ℕ} (hlt : p < 22201) (h : isPrimeFast p = true) :
    p.Prime := by
  unfold isPrimeFast at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hp2, hall⟩
  by_contra hnp
  let d := p.minFac
  have hd_prime : d.Prime := Nat.minFac_prime (by omega)
  have hd_dvd : d ∣ p := Nat.minFac_dvd p
  have hd_sq : d * d ≤ p := by
    have := Nat.minFac_sq_le_self (by omega) hnp
    simpa [sq] using this
  have hd_lt_p : d < p := by
    have hle : d ≤ p := Nat.le_of_dvd (by omega) hd_dvd
    rcases eq_or_lt_of_le hle with heq | hlt'
    · exact absurd (heq ▸ hd_prime) hnp
    · exact hlt'
  have hd_lt_149 : d < 149 := by nlinarith
  have hd_mem : d ∈ smallPrimes := prime_lt_149_mem d hd_lt_149 hd_prime
  have hchk := List.all_eq_true.mp hall d hd_mem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with hle | hmod
  · omega
  · exact hmod (Nat.mod_eq_zero_of_dvd hd_dvd)

-- ============================================================================
-- PART 4: Covering every n in [2, 10000] in 20 fast chunks of 500
-- ============================================================================

private def checkOne (n : ℕ) : Bool :=
  let m := 2 * n - 1
  ppList.any (fun q => decide (q < m) && isPrimeFast (m - q))

private def checkPow2 (lo : ℕ) : ℕ → Bool
  | 0 => checkOne lo
  | k + 1 => checkPow2 lo k && checkPow2 (lo + 2 ^ k) k

private lemma checkPow2_sound :
    ∀ (k lo n : ℕ), checkPow2 lo k = true → lo ≤ n → n < lo + 2 ^ k → checkOne n = true
  | 0, lo, n, h, h1, h2 => by
    have : n = lo := by omega
    subst this
    exact h
  | k + 1, lo, n, h, h1, h2 => by
    simp only [checkPow2, Bool.and_eq_true] at h
    by_cases hlt : n < lo + 2 ^ k
    · exact checkPow2_sound k lo n h.1 h1 hlt
    · exact checkPow2_sound k (lo + 2 ^ k) n h.2 (by omega) (by rw [pow_succ] at h2; omega)

private lemma chk_01 : checkPow2 2 9 = true := by decide
private lemma chk_02 : checkPow2 514 9 = true := by decide
private lemma chk_03 : checkPow2 1026 9 = true := by decide
private lemma chk_04 : checkPow2 1538 9 = true := by decide
private lemma chk_05 : checkPow2 2050 9 = true := by decide
private lemma chk_06 : checkPow2 2562 9 = true := by decide
private lemma chk_07 : checkPow2 3074 9 = true := by decide
private lemma chk_08 : checkPow2 3586 9 = true := by decide
private lemma chk_09 : checkPow2 4098 9 = true := by decide
private lemma chk_10 : checkPow2 4610 9 = true := by decide
private lemma chk_11 : checkPow2 5122 9 = true := by decide
private lemma chk_12 : checkPow2 5634 9 = true := by decide
private lemma chk_13 : checkPow2 6146 9 = true := by decide
private lemma chk_14 : checkPow2 6658 9 = true := by decide
private lemma chk_15 : checkPow2 7170 9 = true := by decide
private lemma chk_16 : checkPow2 7682 9 = true := by decide
private lemma chk_17 : checkPow2 8194 9 = true := by decide
private lemma chk_18 : checkPow2 8706 9 = true := by decide
private lemma chk_19 : checkPow2 9218 9 = true := by decide
private lemma chk_20 : checkPow2 9489 9 = true := by decide

private lemma checkOne_all (n : ℕ) (h1 : 2 ≤ n) (h2 : n ≤ 10000) : checkOne n = true := by
  by_cases c1 : n < 514
  · exact checkPow2_sound 9 2 n chk_01 h1 c1
  by_cases c2 : n < 1026
  · exact checkPow2_sound 9 514 n chk_02 (by omega) c2
  by_cases c3 : n < 1538
  · exact checkPow2_sound 9 1026 n chk_03 (by omega) c3
  by_cases c4 : n < 2050
  · exact checkPow2_sound 9 1538 n chk_04 (by omega) c4
  by_cases c5 : n < 2562
  · exact checkPow2_sound 9 2050 n chk_05 (by omega) c5
  by_cases c6 : n < 3074
  · exact checkPow2_sound 9 2562 n chk_06 (by omega) c6
  by_cases c7 : n < 3586
  · exact checkPow2_sound 9 3074 n chk_07 (by omega) c7
  by_cases c8 : n < 4098
  · exact checkPow2_sound 9 3586 n chk_08 (by omega) c8
  by_cases c9 : n < 4610
  · exact checkPow2_sound 9 4098 n chk_09 (by omega) c9
  by_cases c10 : n < 5122
  · exact checkPow2_sound 9 4610 n chk_10 (by omega) c10
  by_cases c11 : n < 5634
  · exact checkPow2_sound 9 5122 n chk_11 (by omega) c11
  by_cases c12 : n < 6146
  · exact checkPow2_sound 9 5634 n chk_12 (by omega) c12
  by_cases c13 : n < 6658
  · exact checkPow2_sound 9 6146 n chk_13 (by omega) c13
  by_cases c14 : n < 7170
  · exact checkPow2_sound 9 6658 n chk_14 (by omega) c14
  by_cases c15 : n < 7682
  · exact checkPow2_sound 9 7170 n chk_15 (by omega) c15
  by_cases c16 : n < 8194
  · exact checkPow2_sound 9 7682 n chk_16 (by omega) c16
  by_cases c17 : n < 8706
  · exact checkPow2_sound 9 8194 n chk_17 (by omega) c17
  by_cases c18 : n < 9218
  · exact checkPow2_sound 9 8706 n chk_18 (by omega) c18
  by_cases c19 : n < 9489
  · exact checkPow2_sound 9 9218 n chk_19 (by omega) (by omega)
  exact checkPow2_sound 9 9489 n chk_20 (by omega) (by omega)

private theorem H1_proof : OMA.R_oeis_a374030_R1.H1 := by
  intro n h1 h2
  have hchk := checkOne_all n h1 h2
  unfold checkOne at hchk
  rw [List.any_eq_true] at hchk
  obtain ⟨q, hq_mem, hq_ok⟩ := hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hq_ok
  rcases hq_ok with ⟨hq_lt, hprime_chk⟩
  have hpp : IsPrimPractical q := mem_ppList_primPractical hq_mem
  have hpr : (2 * n - 1 - q).Prime := isPrimeFast_sound (by omega) hprime_chk
  unfold a
  exact Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq_lt, hpp, hpr⟩⟩

end OMA.P_oeis_a374030_R1_H1

theorem OMA.solution : OMA.R_oeis_a374030_R1.H1 :=
  OMA.P_oeis_a374030_R1_H1.H1_proof
