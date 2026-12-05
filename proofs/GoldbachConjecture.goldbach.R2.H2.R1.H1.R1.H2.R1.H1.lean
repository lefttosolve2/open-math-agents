import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
# Integer-Scaled Certificate for the Fixed-Cutoff `57` Singular-Series Shell (`25000 < m ≤ 31687`)

Proves `OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R1.H1` across all `6,687` values of `m`
(`13,374` consecutive even numbers `50002 ≤ 2m ≤ 63374`) by bounding `Real.log d / φ(d)` from below
on the `15` odd primes `p ≤ 53` and from above on the `8` odd semiprimes `s ≤ 57` via integer weights
at common denominator `denomL = 663062400`.
-/

namespace OMA.GoldbachDesertCert

open Finset Real

def denomL : ℕ := 663062400

def oddList : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]

def evenList : List ℕ := [15, 21, 33, 35, 39, 51, 55, 57]

def oddWeight : ℕ → ℕ
  | 3 => 348107760
  | 5 => 265224960
  | 7 => 209969760
  | 11 => 155819664
  | 13 => 140900760
  | 17 => 116035920
  | 19 => 106826720
  | 23 => 93431520
  | 29 => 79330680
  | 31 => 75147072
  | 37 => 66306240
  | 41 => 61333272
  | 43 => 59202000
  | 47 => 55495440
  | 53 => 50367240
  | _ => 0

def evenWeight : ℕ → ℕ
  | 15 => 227927700
  | 21 => 168528360
  | 33 => 116035920
  | 35 => 99459360
  | 39 => 102222120
  | 51 => 81846765
  | 55 => 67135068
  | 57 => 74594520
  | _ => 0

def okM (m : ℕ) : Bool :=
  let ow := (oddList.filter (fun d => Nat.Coprime d (2 * m))).foldl (fun acc d => acc + oddWeight d) 0
  let ew := (evenList.filter (fun d => Nat.Coprime d (2 * m))).foldl (fun acc d => acc + evenWeight d) 0
  decide (denomL + ew < ow)

private lemma foldl_add_eq_sum (w : ℕ → ℕ) :
    ∀ (l : List ℕ) (acc : ℕ), l.foldl (fun a d => a + w d) acc = acc + (l.map w).sum
  | [], acc => by simp
  | d :: ds, acc => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, foldl_add_eq_sum w ds (acc + w d)]
    omega

private lemma log_ge_rat20 {k d : ℕ} (hd : (0 : ℝ) < d)
    (htest : (2.7183 : ℝ) ^ k ≤ (d : ℝ) ^ 20) : (k : ℝ) / 20 ≤ Real.log (d : ℝ) := by
  rw [Real.le_log_iff_exp_le hd]
  by_contra! hlt
  have hpow : (d : ℝ) ^ 20 < (Real.exp ((k : ℝ) / 20)) ^ 20 :=
    pow_lt_pow_left₀ hlt hd.le (by decide)
  rw [← Real.exp_nat_mul] at hpow
  have hid : ((20 : ℕ) : ℝ) * ((k : ℝ) / 20) = (k : ℝ) := by push_cast; ring
  rw [hid, show Real.exp (k : ℝ) = (Real.exp 1) ^ k by simp] at hpow
  have he : (Real.exp 1) ^ k ≤ (2.7183 : ℝ) ^ k :=
    pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) k
  linarith

private lemma log_le_rat20 {k d : ℕ} (hd : (0 : ℝ) < d)
    (htest : (d : ℝ) ^ 20 ≤ (2.71828 : ℝ) ^ k) : Real.log (d : ℝ) ≤ (k : ℝ) / 20 := by
  rw [Real.log_le_iff_le_exp hd]
  by_contra! hlt
  have hpow : (Real.exp ((k : ℝ) / 20)) ^ 20 < (d : ℝ) ^ 20 :=
    pow_lt_pow_left₀ hlt (Real.exp_pos _).le (by decide)
  rw [← Real.exp_nat_mul] at hpow
  have hid : ((20 : ℕ) : ℝ) * ((k : ℝ) / 20) = (k : ℝ) := by push_cast; ring
  rw [hid, show Real.exp (k : ℝ) = (Real.exp 1) ^ k by simp] at hpow
  have he : (2.71828 : ℝ) ^ k ≤ (Real.exp 1) ^ k :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) k
  linarith

private lemma oddWeight_le {d : ℕ} (hd : d ∈ oddList.toFinset) :
    (oddWeight d : ℝ) / (denomL : ℝ) ≤ Real.log (d : ℝ) / (Nat.totient d : ℝ) := by
  simp only [oddList, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
    Finset.notMem_empty, or_false, denomL] at hd ⊢
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hlog : (21 : ℝ) / 20 ≤ Real.log (3 : ℝ) :=
      log_ge_rat20 (k := 21) (d := 3) (by norm_num) (by norm_num)
    have htot : Nat.totient 3 = 2 := Nat.totient_prime (by decide)
    rw [htot]
    simp only [oddWeight]
    push_cast
    linarith
  · have hlog : (32 : ℝ) / 20 ≤ Real.log (5 : ℝ) :=
      log_ge_rat20 (k := 32) (d := 5) (by norm_num) (by norm_num)
    have htot : Nat.totient 5 = 4 := Nat.totient_prime (by decide)
    rw [htot]
    simp only [oddWeight]
    push_cast
    linarith
  · have hlog : (38 : ℝ) / 20 ≤ Real.log (7 : ℝ) :=
      log_ge_rat20 (k := 38) (d := 7) (by norm_num) (by norm_num)
    have htot : Nat.totient 7 = 6 := Nat.totient_prime (by decide)
    rw [htot]
    simp only [oddWeight]
    push_cast
    linarith
  · have hlog : (47 : ℝ) / 20 ≤ Real.log (11 : ℝ) :=
      log_ge_rat20 (k := 47) (d := 11) (by norm_num) (by norm_num)
    have htot : Nat.totient 11 = 10 := Nat.totient_prime (by decide)
    rw [htot]
    simp only [oddWeight]
    push_cast
    linarith
  · have hlog : (51 : ℝ) / 20 ≤ Real.log (13 : ℝ) :=
      log_ge_rat20 (k := 51) (d := 13) (by norm_num) (by norm_num)
    have htot : Nat.totient 13 = 12 := Nat.totient_prime (by decide)
    rw [htot]
    simp only [oddWeight]
    push_cast
    linarith
  · have hlog : (56 : ℝ) / 20 ≤ Real.log (17 : ℝ) :=
      log_ge_rat20 (k := 56) (d := 17) (by norm_num) (by norm_num)
    have htot : Nat.totient 17 = 16 := Nat.totient_prime (by decide)
    rw [htot]
    simp only [oddWeight]
    push_cast
    linarith
  · have hlog : (58 : ℝ) / 20 ≤ Real.log (19 : ℝ) :=
      log_ge_rat20 (k := 58) (d := 19) (by norm_num) (by norm_num)
    have htot : Nat.totient 19 = 18 := Nat.totient_prime (by decide)
    rw [htot]
    simp only [oddWeight]
    push_cast
    linarith
  · have hlog : (62 : ℝ) / 20 ≤ Real.log (23 : ℝ) :=
      log_ge_rat20 (k := 62) (d := 23) (by norm_num) (by norm_num)
    have htot : Nat.totient 23 = 22 := Nat.totient_prime (by decide)
    rw [htot]
    simp only [oddWeight]
    push_cast
    linarith
  · have hlog : (67 : ℝ) / 20 ≤ Real.log (29 : ℝ) :=
      log_ge_rat20 (k := 67) (d := 29) (by norm_num) (by norm_num)
    have htot : Nat.totient 29 = 28 := Nat.totient_prime (by decide)
    rw [htot]
    simp only [oddWeight]
    push_cast
    linarith
  · have hlog : (68 : ℝ) / 20 ≤ Real.log (31 : ℝ) :=
      log_ge_rat20 (k := 68) (d := 31) (by norm_num) (by norm_num)
    have htot : Nat.totient 31 = 30 := Nat.totient_prime (by decide)
    rw [htot]
    simp only [oddWeight]
    push_cast
    linarith
  · have hlog : (72 : ℝ) / 20 ≤ Real.log (37 : ℝ) :=
      log_ge_rat20 (k := 72) (d := 37) (by norm_num) (by norm_num)
    have htot : Nat.totient 37 = 36 := Nat.totient_prime (by decide)
    rw [htot]
    simp only [oddWeight]
    push_cast
    linarith
  · have hlog : (74 : ℝ) / 20 ≤ Real.log (41 : ℝ) :=
      log_ge_rat20 (k := 74) (d := 41) (by norm_num) (by norm_num)
    have htot : Nat.totient 41 = 40 := Nat.totient_prime (by decide)
    rw [htot]
    simp only [oddWeight]
    push_cast
    linarith
  · have hlog : (75 : ℝ) / 20 ≤ Real.log (43 : ℝ) :=
      log_ge_rat20 (k := 75) (d := 43) (by norm_num) (by norm_num)
    have htot : Nat.totient 43 = 42 := Nat.totient_prime (by decide)
    rw [htot]
    simp only [oddWeight]
    push_cast
    linarith
  · have hlog : (77 : ℝ) / 20 ≤ Real.log (47 : ℝ) :=
      log_ge_rat20 (k := 77) (d := 47) (by norm_num) (by norm_num)
    have htot : Nat.totient 47 = 46 := Nat.totient_prime (by decide)
    rw [htot]
    simp only [oddWeight]
    push_cast
    linarith
  · have hlog : (79 : ℝ) / 20 ≤ Real.log (53 : ℝ) :=
      log_ge_rat20 (k := 79) (d := 53) (by norm_num) (by norm_num)
    have htot : Nat.totient 53 = 52 := Nat.totient_prime (by decide)
    rw [htot]
    simp only [oddWeight]
    push_cast
    linarith

private lemma evenWeight_ge {d : ℕ} (hd : d ∈ evenList.toFinset) :
    Real.log (d : ℝ) / (Nat.totient d : ℝ) ≤ (evenWeight d : ℝ) / (denomL : ℝ) := by
  simp only [evenList, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
    Finset.notMem_empty, or_false, denomL] at hd ⊢
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hlog : Real.log (15 : ℝ) ≤ (55 : ℝ) / 20 :=
      log_le_rat20 (k := 55) (d := 15) (by norm_num) (by norm_num)
    have htot : Nat.totient 15 = 8 := by
      rw [show (15 : ℕ) = 3 * 5 by norm_num, Nat.totient_mul (by decide),
        Nat.totient_prime (by decide : Nat.Prime 3),
        Nat.totient_prime (by decide : Nat.Prime 5)]
    rw [htot]
    simp only [evenWeight]
    push_cast
    linarith
  · have hlog : Real.log (21 : ℝ) ≤ (61 : ℝ) / 20 :=
      log_le_rat20 (k := 61) (d := 21) (by norm_num) (by norm_num)
    have htot : Nat.totient 21 = 12 := by
      rw [show (21 : ℕ) = 3 * 7 by norm_num, Nat.totient_mul (by decide),
        Nat.totient_prime (by decide : Nat.Prime 3),
        Nat.totient_prime (by decide : Nat.Prime 7)]
    rw [htot]
    simp only [evenWeight]
    push_cast
    linarith
  · have hlog : Real.log (33 : ℝ) ≤ (70 : ℝ) / 20 :=
      log_le_rat20 (k := 70) (d := 33) (by norm_num) (by norm_num)
    have htot : Nat.totient 33 = 20 := by
      rw [show (33 : ℕ) = 3 * 11 by norm_num, Nat.totient_mul (by decide),
        Nat.totient_prime (by decide : Nat.Prime 3),
        Nat.totient_prime (by decide : Nat.Prime 11)]
    rw [htot]
    simp only [evenWeight]
    push_cast
    linarith
  · have hlog : Real.log (35 : ℝ) ≤ (72 : ℝ) / 20 :=
      log_le_rat20 (k := 72) (d := 35) (by norm_num) (by norm_num)
    have htot : Nat.totient 35 = 24 := by
      rw [show (35 : ℕ) = 5 * 7 by norm_num, Nat.totient_mul (by decide),
        Nat.totient_prime (by decide : Nat.Prime 5),
        Nat.totient_prime (by decide : Nat.Prime 7)]
    rw [htot]
    simp only [evenWeight]
    push_cast
    linarith
  · have hlog : Real.log (39 : ℝ) ≤ (74 : ℝ) / 20 :=
      log_le_rat20 (k := 74) (d := 39) (by norm_num) (by norm_num)
    have htot : Nat.totient 39 = 24 := by
      rw [show (39 : ℕ) = 3 * 13 by norm_num, Nat.totient_mul (by decide),
        Nat.totient_prime (by decide : Nat.Prime 3),
        Nat.totient_prime (by decide : Nat.Prime 13)]
    rw [htot]
    simp only [evenWeight]
    push_cast
    linarith
  · have hlog : Real.log (51 : ℝ) ≤ (79 : ℝ) / 20 :=
      log_le_rat20 (k := 79) (d := 51) (by norm_num) (by norm_num)
    have htot : Nat.totient 51 = 32 := by
      rw [show (51 : ℕ) = 3 * 17 by norm_num, Nat.totient_mul (by decide),
        Nat.totient_prime (by decide : Nat.Prime 3),
        Nat.totient_prime (by decide : Nat.Prime 17)]
    rw [htot]
    simp only [evenWeight]
    push_cast
    linarith
  · have hlog : Real.log (55 : ℝ) ≤ (81 : ℝ) / 20 :=
      log_le_rat20 (k := 81) (d := 55) (by norm_num) (by norm_num)
    have htot : Nat.totient 55 = 40 := by
      rw [show (55 : ℕ) = 5 * 11 by norm_num, Nat.totient_mul (by decide),
        Nat.totient_prime (by decide : Nat.Prime 5),
        Nat.totient_prime (by decide : Nat.Prime 11)]
    rw [htot]
    simp only [evenWeight]
    push_cast
    linarith
  · have hlog : Real.log (57 : ℝ) ≤ (81 : ℝ) / 20 :=
      log_le_rat20 (k := 81) (d := 57) (by norm_num) (by norm_num)
    have htot : Nat.totient 57 = 36 := by
      rw [show (57 : ℕ) = 3 * 19 by norm_num, Nat.totient_mul (by decide),
        Nat.totient_prime (by decide : Nat.Prime 3),
        Nat.totient_prime (by decide : Nat.Prime 19)]
    rw [htot]
    simp only [evenWeight]
    push_cast
    linarith

private lemma odd_nonprime_classify :
    ∀ x : Fin 58, 2 ≤ x.val → x.val % 2 = 1 → ¬ x.val.Prime →
      ¬ 9 ∣ x.val → ¬ 25 ∣ x.val → ¬ 49 ∣ x.val → x.val ∈ evenList := by
  decide +kernel

private lemma oddList_nodup : oddList.Nodup := by decide
private lemma evenList_nodup : evenList.Nodup := by decide
private lemma oddList_primes : ∀ p ∈ oddList, Nat.Prime p ∧ 2 ≤ p ∧ p ≤ 57 := by decide +kernel

private lemma odd_subset (m : ℕ) :
    oddList.toFinset.filter (fun d => Nat.Coprime d (2 * m)) ⊆
      (Finset.Icc 2 57).filter
        (fun d => Nat.Coprime d (2 * m) ∧ Squarefree d ∧ ArithmeticFunction.cardFactors d % 2 = 1) := by
  intro d hd
  simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_Icc] at hd ⊢
  obtain ⟨hp, h2, h57⟩ := oddList_primes d hd.1
  refine ⟨⟨h2, h57⟩, hd.2, hp.squarefree, ?_⟩
  rw [ArithmeticFunction.cardFactors_apply_prime hp]

private lemma even_subset (m : ℕ) :
    (Finset.Icc 2 57).filter
      (fun d => Nat.Coprime d (2 * m) ∧ Squarefree d ∧ ArithmeticFunction.cardFactors d % 2 = 0) ⊆
    evenList.toFinset.filter (fun d => Nat.Coprime d (2 * m)) := by
  intro d hd
  simp only [Finset.mem_filter, Finset.mem_Icc, List.mem_toFinset] at hd ⊢
  obtain ⟨⟨h2, h57⟩, hcop, hsf, hpar⟩ := hd
  refine ⟨?_, hcop⟩
  have hodd : d % 2 = 1 := by
    by_contra hev
    have h2dvd : 2 ∣ d := by omega
    have hg : 2 ∣ Nat.gcd d (2 * m) := Nat.dvd_gcd h2dvd (dvd_mul_right 2 m)
    rw [Nat.coprime_iff_gcd_eq_one.mp hcop] at hg
    omega
  have hnprime : ¬ d.Prime := by
    intro hp
    have hc := ArithmeticFunction.cardFactors_apply_prime hp
    omega
  have hn9 : ¬ 9 ∣ d := fun h9 => absurd (Nat.isUnit_iff.mp (hsf 3 h9)) (by decide)
  have hn25 : ¬ 25 ∣ d := fun h25 => absurd (Nat.isUnit_iff.mp (hsf 5 h25)) (by decide)
  have hn49 : ¬ 49 ∣ d := fun h49 => absurd (Nat.isUnit_iff.mp (hsf 7 h49)) (by decide)
  exact odd_nonprime_classify ⟨d, by omega⟩ h2 hodd hnprime hn9 hn25 hn49

private lemma filter_sum_eq_finset_sum (l : List ℕ) (hl : l.Nodup) (m : ℕ) (w : ℕ → ℕ) :
    ((l.filter (fun d => Nat.Coprime d (2 * m))).map w).sum =
      ∑ d ∈ l.toFinset.filter (fun d => Nat.Coprime d (2 * m)), w d := by
  have hnd : (l.filter (fun d => Nat.Coprime d (2 * m))).Nodup := hl.filter _
  have htf : (l.filter (fun d => Nat.Coprime d (2 * m))).toFinset =
      l.toFinset.filter (fun d => Nat.Coprime d (2 * m)) := by
    ext x
    simp
  rw [← htf, List.sum_toFinset w hnd]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem cert_chunk1 : (List.range' 25001 3344).all okM = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem cert_chunk2 : (List.range' 28345 3343).all okM = true := by decide +kernel

private lemma all_okM {m : ℕ} (hlo : 25000 < m) (hhi : m ≤ 31687) : okM m = true := by
  by_cases hmid : m < 28345
  · exact List.all_eq_true.mp cert_chunk1 m (List.mem_range'.mpr ⟨m - 25001, by omega, by omega⟩)
  · exact List.all_eq_true.mp cert_chunk2 m (List.mem_range'.mpr ⟨m - 28345, by omega, by omega⟩)

end OMA.GoldbachDesertCert

theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro m hlo hhi
  open OMA.GoldbachDesertCert in
  have hok := all_okM hlo hhi
  simp only [okM, decide_eq_true_eq, foldl_add_eq_sum, zero_add] at hok
  rw [filter_sum_eq_finset_sum oddList oddList_nodup m oddWeight,
      filter_sum_eq_finset_sum evenList evenList_nodup m evenWeight] at hok
  set g : ℕ → ℝ := fun d => Real.log (d : ℝ) / (Nat.totient d : ℝ)
  set Feven := (Finset.Icc 2 57).filter
    (fun d => Nat.Coprime d (2 * m) ∧ Squarefree d ∧ ArithmeticFunction.cardFactors d % 2 = 0)
  set Fodd := (Finset.Icc 2 57).filter
    (fun d => Nat.Coprime d (2 * m) ∧ Squarefree d ∧ ArithmeticFunction.cardFactors d % 2 = 1)
  set Aeven := evenList.toFinset.filter (fun d => Nat.Coprime d (2 * m))
  set Aodd := oddList.toFinset.filter (fun d => Nat.Coprime d (2 * m))
  have heven_le : ∑ d ∈ Feven, g d ≤ ∑ d ∈ Aeven, (evenWeight d : ℝ) / (denomL : ℝ) := by
    calc ∑ d ∈ Feven, g d
        ≤ ∑ d ∈ Aeven, g d := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (even_subset m) ?_
          intro d hd _
          have hd_mem : d ∈ evenList := List.mem_toFinset.mp (Finset.mem_filter.mp hd).1
          have hd1 : (1 : ℝ) ≤ d := by
            simp only [evenList, List.mem_cons, List.not_mem_nil, or_false] at hd_mem
            rcases hd_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
          exact div_nonneg (Real.log_nonneg hd1) (Nat.cast_nonneg _)
      _ ≤ ∑ d ∈ Aeven, (evenWeight d : ℝ) / (denomL : ℝ) :=
          Finset.sum_le_sum fun d hd => evenWeight_ge (Finset.mem_filter.mp hd).1
  have hodd_ge : ∑ d ∈ Aodd, (oddWeight d : ℝ) / (denomL : ℝ) ≤ ∑ d ∈ Fodd, g d := by
    calc ∑ d ∈ Aodd, (oddWeight d : ℝ) / (denomL : ℝ)
        ≤ ∑ d ∈ Aodd, g d :=
          Finset.sum_le_sum fun d hd => oddWeight_le (Finset.mem_filter.mp hd).1
      _ ≤ ∑ d ∈ Fodd, g d := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (odd_subset m) ?_
          intro d hd _
          simp only [Fodd, Finset.mem_filter, Finset.mem_Icc] at hd
          exact div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))) (Nat.cast_nonneg _)
  have hLpos : (0 : ℝ) < (denomL : ℝ) := by norm_num [denomL]
  have hstrict : (1 : ℝ) + (∑ d ∈ Aeven, (evenWeight d : ℝ) / (denomL : ℝ)) <
      ∑ d ∈ Aodd, (oddWeight d : ℝ) / (denomL : ℝ) := by
    simp only [← Finset.sum_div]
    rw [← div_self hLpos.ne', ← add_div, div_lt_div_iff_of_pos_right hLpos]
    exact_mod_cast hok
  change 1 + ∑ d ∈ Feven, g d < ∑ d ∈ Fodd, g d
  linarith
