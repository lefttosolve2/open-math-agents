import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R2
import Mathlib





def collatz (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1


lemma collatz_even (n : Nat) (h : n % 2 = 0) : collatz n = n / 2 := by
  simp [collatz, h]


lemma collatz_odd (n : Nat) (h : n % 2 = 1) : collatz n = 3 * n + 1 := by
  simp [collatz, h]


lemma collatz_double (n : Nat) : collatz (2 * n) = n := by
  have h : (2 * n) % 2 = 0 := by
    simp
  simp [collatz, h]


def collatzSeq (n : Nat) (k : Nat) : Nat :=
  Nat.rec n (fun _ acc => collatz acc) k

lemma collatzSeq_succ (n k : Nat) : collatzSeq n (k + 1) = collatz (collatzSeq n k) := by
  rfl



theorem collatzSeq_succ' (n k : Nat) : collatzSeq n (k + 1) = collatz (collatzSeq n k) :=
  collatzSeq_succ n k


theorem collatz_even' (n : Nat) (h : n % 2 = 0) : collatz n = n / 2 :=
  collatz_even n h


theorem collatz_odd' (n : Nat) (h : n % 2 = 1) : collatz n = 3 * n + 1 :=
  collatz_odd n h


lemma collatzSeq_add (n a b : Nat) :
    collatzSeq n (a + b) = collatzSeq (collatzSeq n a) b := by
  induction b with
  | zero =>
      rw [Nat.add_zero]
      rfl
  | succ b ih =>
      rw [Nat.add_succ]
      rw [collatzSeq_succ n (a + b)]
      rw [ih]
      rw [collatzSeq_succ (collatzSeq n a) b]


def reachesOne (n : Nat) : Prop :=
  ∃ k : Nat, collatzSeq n k = 1


lemma reachesOne_of_collatzSeq (n k : Nat) (h : reachesOne (collatzSeq n k)) : reachesOne n := by
  obtain ⟨j, hj⟩ := h
  refine ⟨k + j, ?_⟩
  simpa [collatzSeq_add] using hj


lemma collatzSeq_pow_two_eq_one (k : Nat) : collatzSeq (2^k) k = 1 := by
  induction k with
  | zero => simp [collatzSeq]
  | succ k ih =>
      have hstep : collatzSeq (2^(k + 1)) 1 = 2^k := by
        simp [collatzSeq, Nat.pow_succ, Nat.mul_comm, collatz_double]
      calc
        collatzSeq (2^(k + 1)) (k + 1)
            = collatzSeq (collatzSeq (2^(k + 1)) 1) k := by
                simpa [Nat.add_comm] using (collatzSeq_add (2^(k + 1)) 1 k)
        _ = collatzSeq (2^k) k := by rw [hstep]
        _ = 1 := ih


lemma reachesOne_pow_two (k : Nat) : reachesOne (2^k) := by
  exact ⟨k, collatzSeq_pow_two_eq_one k⟩


lemma collatzSeq_shift_one (n k : Nat) : collatzSeq n (k + 1) = collatzSeq (collatz n) k := by
  conv_lhs => rw [show k + 1 = 1 + k from by omega]
  rw [collatzSeq_add]
  rw [collatzSeq_succ n 0]
  rw [show collatzSeq n 0 = n from rfl]


lemma reachesOne_step_back (n : Nat) (h : reachesOne (collatz n)) : reachesOne n := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k + 1, ?_⟩
  have hcomp : collatzSeq n (1 + k) = collatzSeq (collatz n) k := by
    rw [collatzSeq_add n 1 k]
    rw [collatzSeq_succ n 0]
    rw [show collatzSeq n 0 = n from rfl]
  simpa [Nat.add_comm] using hcomp.trans hk


lemma reachesOne_base_1 : reachesOne 1 := by
  exact reachesOne_pow_two 0


lemma reachesOne_base_2 : reachesOne 2 := by
  exact reachesOne_pow_two 1


set_option maxHeartbeats 1000000 in
lemma reachesOne_base_3 : reachesOne 3 := by
  exact ⟨7, by decide⟩


lemma reachesOne_base_4 : reachesOne 4 := by
  exact reachesOne_pow_two 2


def IsNonTrivialCycle (n : ℕ) : Prop :=
  1 < n ∧ n ≠ 2 ∧ n ≠ 4 ∧ ∃ k : ℕ, 0 < k ∧ collatzSeq n k = n


def collatzConjecture : Prop :=
  ∀ n : Nat, n > 0 → reachesOne n








def descentCriterion (V k : ℕ) : Prop := 2^V > 3^k


lemma two_pow_8_gt_three_pow_5 : (2 : ℕ)^8 > 3^5 := by decide

  
lemma three_pow_5_gt_two_pow_7 : (3 : ℕ)^5 > 2^7 := by decide


lemma two_pow_63_gt_three_pow_39 : (2 : ℕ)^63 > 3^39 := by decide


lemma three_pow_63_gt_two_pow_99 : (3 : ℕ)^63 > 2^99 := by decide




lemma collatz_pos (n : ℕ) (hn : n > 0) : collatz n > 0 := by
  unfold collatz
  split_ifs with h
  · 
    have : n ≥ 2 := by omega
    omega
  · 
    omega


lemma collatzSeq_pos (n : ℕ) (k : ℕ) (hn : n > 0) : collatzSeq n k > 0 := by
  induction k with
  | zero => exact hn
  | succ k ih =>
      rw [collatzSeq_succ]
      exact collatz_pos (collatzSeq n k) ih


lemma three_mul_add_one_even (n : ℕ) (hn : n % 2 = 1) : (3 * n + 1) % 2 = 0 := by
  omega


lemma div_two_lt (n : ℕ) (hn : n > 0) (heven : n % 2 = 0) : n / 2 < n := by
  have : n ≥ 2 := by omega
  omega




theorem even_two_pow_of_pos {V : ℕ} (hV : 0 < V) : Even (2 ^ V) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hV.ne'
  exact (Nat.even_pow (m := 2) (n := k + 1)).2 ⟨by decide, Nat.succ_ne_zero k⟩




theorem pow2_dvd_pow2 {a b : ℕ} (h2 : a ≤ b) : 2 ^ a ∣ 2 ^ b := by
  induction h2 with
  | refl => exact dvd_refl _
  | @step b h1 ih => rw [pow_succ]; exact dvd_trans ih (dvd_mul_right (2 ^ b) 2)


theorem two_pow_mod8_eq_two (V : ℕ) (h : 2 ^ V % 8 = 2) : V = 1 := by
  cases V with
  | zero => rw [pow_zero] at h; omega
  | succ V =>
    cases V with
    | zero => rfl
    | succ V =>
      have hd : 2 ^ 3 ∣ 2 ^ V := pow2_dvd_pow2 (by omega)
      rw [show (2 : ℕ) ^ 3 = 8 by decide] at hd
      rw [Nat.dvd_iff_mod_eq_zero] at hd
      omega


theorem two_pow_mod8_eq_four (V : ℕ) (h : 2 ^ V % 8 = 4) : V = 2 := by
  cases V with
  | zero => rw [pow_zero] at h; omega
  | succ V =>
    cases V with
    | zero => omega
    | succ V =>
      cases V with
      | zero => rfl
      | succ V =>
        have hd : 2 ^ 3 ∣ 2 ^ V := pow2_dvd_pow2 (by omega)
        rw [show (2 : ℕ) ^ 3 = 8 by decide] at hd
        rw [Nat.dvd_iff_mod_eq_zero] at hd
        omega







def v2 (n : ℕ) : ℕ :=
  if n = 0 then 0
  else if n % 2 = 0 then 1 + v2 (n / 2)
  else 0
termination_by n

lemma int_two_pow_pos (n : ℕ) : (0 : ℤ) < (2 : ℤ) ^ n := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ]; exact Int.mul_pos ih (by decide)

lemma int_two_pow_nonneg (n : ℕ) : (0 : ℤ) ≤ (2 : ℤ) ^ n := by
  change 0 ≤ (↑(2 ^ n) : ℤ)
  exact Int.natCast_nonneg (2 ^ n)

lemma int_three_pow_pos (n : ℕ) : (0 : ℤ) < (3 : ℤ) ^ n := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ]; exact Int.mul_pos ih (by decide)

lemma int_three_pow_nonneg (n : ℕ) : (0 : ℤ) ≤ (3 : ℤ) ^ n := by
  change 0 ≤ (↑(3 ^ n) : ℤ)
  exact Int.natCast_nonneg (3 ^ n)


lemma v2_zero : v2 0 = 0 := by simp [v2]

lemma v2_even {n : ℕ} (hn : 0 < n) (he : n % 2 = 0) :
    v2 n = 1 + v2 (n / 2) := by
  cases n with
  | zero => omega
  | succ m =>
    conv_lhs => unfold v2
    rw [if_neg (by omega : (m + 1) ≠ 0)]
    rw [if_pos he]

lemma v2_odd {n : ℕ} (ho : n % 2 = 1) : v2 n = 0 := by
  cases n with
  | zero => omega
  | succ m =>
    conv_lhs => unfold v2
    rw [if_neg (by omega : (m + 1) ≠ 0)]
    rw [if_neg (by omega : (m + 1) % 2 ≠ 0)]

lemma pow_v2_dvd (n : ℕ) : 2 ^ v2 n ∣ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [v2]
    | succ m =>
      by_cases he : (m + 1) % 2 = 0
      · have hdiv2 : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by omega)
        have hdvd : 2 ^ v2 ((m + 1) / 2) ∣ (m + 1) / 2 := ih _ hdiv2
        have heq : v2 (m + 1) = 1 + v2 ((m + 1) / 2) := by
          conv_lhs => unfold v2
          rw [if_neg (by omega : (m + 1) ≠ 0)]
          rw [if_pos he]
        rw [heq]
        have hdvd2 : 2 * 2 ^ v2 ((m + 1) / 2) ∣ 2 * ((m + 1) / 2) := Nat.mul_dvd_mul_left 2 hdvd
        have hmul : m + 1 = 2 * ((m + 1) / 2) := by rw [Nat.mul_comm]; exact (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero he)).symm
        rw [← hmul] at hdvd2
        have hpow : 2 * 2 ^ v2 ((m + 1) / 2) = 2 ^ (1 + v2 ((m + 1) / 2)) := by
          rw [Nat.pow_add, Nat.pow_one]
        rwa [hpow] at hdvd2
      · have ho : (m + 1) % 2 = 1 := by omega
        have heq : v2 (m + 1) = 0 := by
          conv_lhs => unfold v2
          rw [if_neg (by omega : (m + 1) ≠ 0)]
          rw [if_neg (by omega : (m + 1) % 2 ≠ 0)]
        rw [heq]
        simp

lemma v2_dvd_iff_le (n : ℕ) (hn : n ≠ 0) (k : ℕ) :
    2 ^ k ∣ n ↔ k ≤ v2 n := by
  induction k generalizing n with
  | zero =>
    constructor
    · intro _; omega
    · intro _; exact one_dvd n
  | succ k ih =>
    constructor
    · intro hd
      have he : 2 ∣ n := by
        exact dvd_trans (dvd_pow_self 2 (Nat.succ_ne_zero k)) hd
      have hdiv : 2 ^ k ∣ n / 2 := by
        rcases hd with ⟨t, ht⟩
        have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, Nat.mul_comm]
        rw [h2] at ht
        have ht2 : n = 2 * (2 ^ k * t) := by
          simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using ht
        have hdivn : n / 2 = 2 ^ k * t := by
          rw [ht2, Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
        exact ⟨t, hdivn⟩
      have hn2 : n / 2 ≠ 0 := by omega
      have hle : k ≤ v2 (n / 2) := (ih (n / 2) hn2).mp hdiv
      have heq : v2 n = 1 + v2 (n / 2) := v2_even (by omega) (Nat.mod_eq_zero_of_dvd he)
      omega
    · intro hle
      have he : 2 ∣ n := by
        by_contra hodd
        have hv0 : v2 n = 0 := v2_odd (by omega : n % 2 = 1)
        omega
      have heq : v2 n = 1 + v2 (n / 2) := v2_even (by omega) (Nat.mod_eq_zero_of_dvd he)
      have hle2 : k ≤ v2 (n / 2) := by omega
      have hn2 : n / 2 ≠ 0 := by omega
      have hd2 : 2 ^ k ∣ n / 2 := (ih (n / 2) hn2).mpr hle2
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, Nat.mul_comm]
      rw [h2]
      rcases hd2 with ⟨t, ht⟩
      have hmul : n = 2 * (n / 2) := by
        rw [Nat.mul_comm]
        exact (Nat.div_mul_cancel he).symm
      rw [hmul, ht]
      exact ⟨t, by ring⟩

lemma v2_div_of_dvd {m : ℕ} (h : 2 ∣ m) : v2 (m / 2) = v2 m - 1 := by
  by_cases hm : m = 0
  · simp [hm, v2]
  · have hmpos : 0 < m := by omega
    have heq : v2 m = 1 + v2 (m / 2) := v2_even hmpos (Nat.mod_eq_zero_of_dvd h)
    rw [heq]
    rw [Nat.add_sub_cancel_left]

lemma v2_eq_zero_of_not_dvd {m : ℕ} (h : ¬ 2 ∣ m) : v2 m = 0 := by
  cases m with
  | zero => omega
  | succ m =>
    conv_lhs => unfold v2
    rw [if_neg (by omega : (m + 1) ≠ 0)]
    rw [if_neg (by omega : (m + 1) % 2 ≠ 0)]

lemma v2_eq_zero_iff {n : ℕ} (hn : n ≠ 0) : v2 n = 0 ↔ ¬ 2 ∣ n := by
  constructor
  · intro h
    by_contra hd
    have hv : 1 ≤ v2 n := (v2_dvd_iff_le n hn 1).mp (by
      simpa [pow_one] using hd)
    omega
  · exact v2_eq_zero_of_not_dvd

lemma v2_two_pow (n : ℕ) : v2 (2 ^ n) = n := by
  induction n with
  | zero => simp [pow_zero]; exact (by simp [v2] : v2 1 = 0)
  | succ k ih =>
    have heven : (2 ^ (k + 1)) % 2 = 0 := by
      rw [pow_succ]
      omega
    have hdiv : (2 ^ (k + 1)) / 2 = 2 ^ k := by
      rw [pow_succ, Nat.mul_comm]
      exact Nat.mul_div_cancel_left (2 ^ k) (by omega)
    rw [v2_even (@Nat.pow_pos 2 (k + 1) (by decide : 0 < 2)) heven, hdiv, ih]
    omega

lemma v2_mul_pow_two (m k : ℕ) (hm : m ≠ 0) : v2 (2 ^ k * m) = k + v2 m := by
  induction k with
  | zero => simp
  | succ k ih =>
    have heven : (2 ^ (k + 1) * m) % 2 = 0 := by
      have hdvd : 2 ∣ 2 ^ (k + 1) * m := by rw [pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]; exact Nat.dvd_mul_right 2 (2 ^ k * m)
      exact Nat.mod_eq_zero_of_dvd hdvd
    have hdiv : (2 ^ (k + 1) * m) / 2 = 2 ^ k * m := by
      rw [pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
      exact Nat.mul_div_cancel_left (2 ^ k * m) (by omega)
    rw [v2_even (Nat.mul_pos (@Nat.pow_pos 2 (k + 1) (by decide : 0 < 2)) (by omega : 0 < m)) heven, hdiv, ih]
    omega

def oddPart (n : ℕ) : ℕ := if n = 0 then 0 else n / 2 ^ v2 n


def oddUnit (n : ℕ) : ℕ := 2 * n + 1


@[simp] lemma oddPart_zero : oddPart 0 = 0 := rfl


lemma oddPart_pos (n : ℕ) (hn : n > 0) : oddPart n = n / 2 ^ v2 n := by
  simp [oddPart, Nat.pos_iff_ne_zero.mp hn]


lemma oddPart_odd (n : ℕ) (hn : n > 0) : oddPart n % 2 = 1 := by
  have hop := oddPart_pos n hn
  have hdvd : 2 ^ v2 n ∣ n := pow_v2_dvd n
  have hmul : n = 2 ^ v2 n * oddPart n := by
    rw [hop, Nat.mul_comm]
    exact (Nat.div_mul_cancel hdvd).symm
  have hopos : 0 < oddPart n := by
    rw [hop]
    have hle : 2 ^ v2 n ≤ n := Nat.le_of_dvd hn hdvd
    exact Nat.div_pos hle (Nat.pow_pos (by decide : 0 < 2))
  have hv : v2 (oddPart n) = 0 := by
    have hmulv : v2 (2 ^ v2 n * oddPart n) = v2 n + v2 (oddPart n) :=
      v2_mul_pow_two (oddPart n) (v2 n) (by omega : oddPart n ≠ 0)
    conv at hmulv => lhs; rw [hmul.symm]
    have hcancel : v2 n + 0 = v2 n + v2 (oddPart n) := by
      rw [Nat.add_zero]
      exact hmulv
    have hzero : 0 = v2 (oddPart n) := Nat.add_left_cancel hcancel
    exact hzero.symm
  have hnot : ¬ 2 ∣ oddPart n := (v2_eq_zero_iff (by omega : oddPart n ≠ 0)).mp hv
  omega

def stepsToClass1 (n : ℕ) : ℕ :=
  if n % 4 = 3 then
    v2 (n + 1) - 1
  else
    0


def syracuse (n : ℕ) : ℕ :=
  if n % 2 = 1 ∧ n > 0 then
    (3 * n + 1) / 2 ^ v2 (3 * n + 1)
  else n


def syracuseFunc (n : ℕ) : ℕ :=
  (3 * n + 1) / 2 ^ v2 (3 * n + 1)




abbrev syracuseIter' (n k : ℕ) : ℕ := Nat.iterate syracuse k n


def cumulativeValuation (n : ℕ) (k : ℕ) : ℕ :=
  (Finset.range k).sum fun i => v2 (3 * Nat.iterate syracuseFunc i n + 1)


lemma syracuse_odd (n : ℕ) (hn : n % 2 = 1) (hn_pos : n > 0) :
    syracuse n % 2 = 1 := by
  unfold syracuse
  simp [hn, hn_pos]
  set m := 3 * n + 1 with hm_def
  set v := v2 m with hv_def
  have hm_ne : m ≠ 0 := by omega
  have h2v_dvd : 2^v ∣ m := by
    exact (pow_v2_dvd m)
  by_contra h_even
  have h_mod0 : m / 2^v % 2 = 0 := by omega
  have h_div2 : 2 ∣ m / 2^v := Nat.dvd_of_mod_eq_zero h_mod0
  have h2v1_dvd : 2^(v+1) ∣ m := by
    rw [pow_succ]
    exact Nat.mul_dvd_of_dvd_div h2v_dvd h_div2
  have hcontra : v + 1 ≤ v := by
    exact (v2_dvd_iff_le m hm_ne (v + 1)).mp h2v1_dvd
  omega



lemma syracuse_pos (n : ℕ) (hn : n % 2 = 1) (hn_pos : n > 0) : syracuse n > 0 := by
  have hsyr : syracuse n = (3 * n + 1) / 2 ^ v2 (3 * n + 1) := by
    simp [syracuse, hn, hn_pos]
  rw [hsyr]
  have hm_pos : 3 * n + 1 > 0 := by omega
  have hpow_pos : 0 < 2 ^ v2 (3 * n + 1) := by
    exact pow_pos (by omega) _
  exact Nat.div_pos (Nat.le_of_dvd hm_pos (pow_v2_dvd (3 * n + 1))) hpow_pos


lemma syracuse_eq_syracuseFunc (n : ℕ) (hn : Odd n) (hn_pos : n > 0) :
    syracuse n = (3 * n + 1) / 2 ^ v2 (3 * n + 1) := by
  have h_mod : n % 2 = 1 := by
    simpa [Nat.odd_iff] using hn
  simp [syracuse, h_mod, hn_pos]


theorem oddUnit_syracuseFunc_relation (n : ℕ) :
    2 ^ v2 (3 * n + 1) * oddUnit (syracuseFunc n) =
      3 * oddUnit n + (2 ^ v2 (3 * n + 1) - 1) := by
  have hne : 3 * n + 1 ≠ 0 := by omega
  have hdiv : 2 ^ v2 (3 * n + 1) ∣ (3 * n + 1) := by
    exact (pow_v2_dvd (3 * n + 1))
  have hmul : 3 * n + 1 = 2 ^ v2 (3 * n + 1) * ((3 * n + 1) / 2 ^ v2 (3 * n + 1)) := by
    exact Nat.eq_mul_of_div_eq_right hdiv rfl
  unfold oddUnit syracuseFunc
  calc
    2 ^ v2 (3 * n + 1) * (2 * ((3 * n + 1) / 2 ^ v2 (3 * n + 1)) + 1)
        = 2 * (2 ^ v2 (3 * n + 1) * ((3 * n + 1) / 2 ^ v2 (3 * n + 1))) +
            2 ^ v2 (3 * n + 1) := by
          ring
    _ = 2 * (3 * n + 1) + 2 ^ v2 (3 * n + 1) := by rw [← hmul]
    _ = 3 * (2 * n + 1) + (2 ^ v2 (3 * n + 1) - 1) := by
      have hpow_pos : 0 < 2 ^ v2 (3 * n + 1) := by omega
      omega


theorem oddUnit_syracuse_relation (n : ℕ) (hn : Odd n) (hn_pos : n > 0) :
    2 ^ v2 (3 * n + 1) * oddUnit (syracuse n) =
      3 * oddUnit n + (2 ^ v2 (3 * n + 1) - 1) := by
  rw [syracuse_eq_syracuseFunc n hn hn_pos]
  exact oddUnit_syracuseFunc_relation n


def valuationLinearCoord (v n : ℕ) : Int :=
  (((3 : ℤ) - (2 : ℤ) ^ v) * (n : ℤ)) + 1


theorem valuationLinearCoord_syracuseFunc_relation (n : ℕ) :
    ((2 : ℤ) ^ v2 (3 * n + 1)) *
        valuationLinearCoord (v2 (3 * n + 1)) (syracuseFunc n) =
      (3 : ℤ) * valuationLinearCoord (v2 (3 * n + 1)) n := by
  set v : ℕ := v2 (3 * n + 1)
  have hdiv : 2 ^ v ∣ (3 * n + 1) := by
    exact (pow_v2_dvd (3 * n + 1))
  have hmul_nat : (2 ^ v : ℕ) * syracuseFunc n = 3 * n + 1 := by
    unfold syracuseFunc
    exact (Nat.eq_mul_of_div_eq_right hdiv rfl).symm
  have hmul_int : ((2 : ℤ) ^ v) * (syracuseFunc n : ℤ) = ((3 * n + 1 : ℕ) : ℤ) := by
    exact_mod_cast hmul_nat
  unfold valuationLinearCoord
  calc
    ((2 : ℤ) ^ v) * ((((3 : ℤ) - (2 : ℤ) ^ v) * (syracuseFunc n : ℤ)) + 1)
        = (((3 : ℤ) - (2 : ℤ) ^ v) * (((2 : ℤ) ^ v) * (syracuseFunc n : ℤ))) + ((2 : ℤ) ^ v) := by
          ring
    _ = (((3 : ℤ) - (2 : ℤ) ^ v) * ((3 * n + 1 : ℕ) : ℤ)) + ((2 : ℤ) ^ v) := by
            rw [hmul_int]
    _ = (3 : ℤ) * ((((3 : ℤ) - (2 : ℤ) ^ v) * (n : ℤ)) + 1) := by
          simp [Int.subNatNat]
          ring


theorem valuationLinearCoord_iterate_syracuseFunc_const (n v k : ℕ)
    (hconst : ∀ j < k, v2 (3 * Nat.iterate syracuseFunc j n + 1) = v) :
    (((2 : ℤ) ^ v) ^ k) * valuationLinearCoord v (Nat.iterate syracuseFunc k n) =
      (3 : ℤ) ^ k * valuationLinearCoord v n := by
  induction k with
  | zero =>
      simp [valuationLinearCoord]
  | succ k ih =>
      have hkconst : ∀ j < k, v2 (3 * Nat.iterate syracuseFunc j n + 1) = v := by
        intro j hj
        exact hconst j (Nat.lt_trans hj (Nat.lt_succ_self k))
      have hstepv : v2 (3 * Nat.iterate syracuseFunc k n + 1) = v := by
        exact hconst k (Nat.lt_succ_self k)
      have hstep := valuationLinearCoord_syracuseFunc_relation (Nat.iterate syracuseFunc k n)
      have hstep' :
          ((2 : ℤ) ^ v) * valuationLinearCoord v (syracuseFunc (Nat.iterate syracuseFunc k n)) =
            (3 : ℤ) * valuationLinearCoord v (Nat.iterate syracuseFunc k n) := by
        simpa [hstepv] using hstep
      calc
        (((2 : ℤ) ^ v) ^ (k + 1)) * valuationLinearCoord v (Nat.iterate syracuseFunc (k + 1) n)
            = (((2 : ℤ) ^ v) ^ k) *
                (((2 : ℤ) ^ v) * valuationLinearCoord v (Nat.iterate syracuseFunc (k + 1) n)) := by
                  rw [pow_succ]
                  rw [Function.iterate_succ_apply']
                  ring
        _ = (((2 : ℤ) ^ v) ^ k) * ((3 : ℤ) * valuationLinearCoord v (Nat.iterate syracuseFunc k n)) := by
              rw [Function.iterate_succ_apply', hstep']
        _ = (3 : ℤ) * ((((2 : ℤ) ^ v) ^ k) * valuationLinearCoord v (Nat.iterate syracuseFunc k n)) := by
              ring
        _ = (3 : ℤ) * ((3 : ℤ) ^ k * valuationLinearCoord v n) := by
              rw [ih hkconst]
        _ = (3 : ℤ) ^ (k + 1) * valuationLinearCoord v n := by
              rw [pow_succ]
              ring


lemma pow_factorization_two_dvd (m : ℕ) (hm : m ≠ 0) : 2 ^ m.factorization 2 ∣ m := by
  have hp : Nat.Prime 2 := Nat.prime_two
  rw [Nat.Prime.pow_dvd_iff_le_factorization hp hm]


theorem three_n_plus_one_odd_part_odd (n : ℕ) (hn_odd : n % 2 = 1) (hn_pos : n > 0) :
    let m := 3 * n + 1
    let v := v2 m
    (m / 2 ^ v) % 2 = 1 := by
  intro m v
  have hm_even : m % 2 = 0 := by simp only [m]; omega
  have hm_pos : m > 0 := by simp only [m]; omega
  have hm_ne : m ≠ 0 := by omega
  have h_div : 2 ^ v ∣ m := by simp only [v]; exact pow_v2_dvd m
  have h_div_exact : m = 2 ^ v * (m / 2 ^ v) := Nat.eq_mul_of_div_eq_right h_div rfl
  by_contra h_even
  push_neg at h_even
  have h_not_odd : (m / 2 ^ v) % 2 = 0 := by
    have hxlt : (m / 2 ^ v) % 2 < 2 := Nat.mod_lt _ (by decide)
    omega
  have h2_div : 2 ∣ (m / 2 ^ v) := by omega
  have h2v1_div : 2 ^ (v + 1) ∣ m := by
    rw [pow_succ, h_div_exact]
    exact Nat.mul_dvd_mul_left (2 ^ v) h2_div
  have h_le : v + 1 ≤ v := by
    simp only [v]
    exact (v2_dvd_iff_le m hm_ne (v + 1)).mp h2v1_div
  omega


theorem syracuse_iterate_odd_pos (n : ℕ) (hn_odd : n % 2 = 1) (hn_pos : n > 0) (k : ℕ) :
    (Nat.iterate syracuseFunc k n) % 2 = 1 ∧ Nat.iterate syracuseFunc k n > 0 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero =>
      simp only [Nat.iterate]
      exact ⟨hn_odd, hn_pos⟩
    | succ k' =>
      have h_unfold : Nat.iterate syracuseFunc (k' + 1) n = 
                      syracuseFunc (Nat.iterate syracuseFunc k' n) := by
        rw [Function.iterate_succ_apply']
      rw [h_unfold]
      have h_prev := ih k' (Nat.lt_succ_self k')
      obtain ⟨h_odd_prev, h_pos_prev⟩ := h_prev
      simp only [syracuseFunc]
      constructor
      · exact three_n_plus_one_odd_part_odd (Nat.iterate syracuseFunc k' n) h_odd_prev h_pos_prev
      · have hm_ne : 3 * Nat.iterate syracuseFunc k' n + 1 ≠ 0 := by omega
        have h_div : 2 ^ v2 (3 * Nat.iterate syracuseFunc k' n + 1) ∣ 
                     3 * Nat.iterate syracuseFunc k' n + 1 := 
          pow_v2_dvd (3 * Nat.iterate syracuseFunc k' n + 1)
        apply Nat.div_pos
        · exact Nat.le_of_dvd (by omega) h_div
        · exact Nat.one_le_pow _ 2 (by omega)


lemma iterate_syracuse_odd_pos (n : ℕ) (hn : Odd n) (hn_pos : n > 0) (k : ℕ) :
    Odd (Nat.iterate syracuse k n) ∧ Nat.iterate syracuse k n > 0 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero =>
      simp only [Nat.iterate]
      exact ⟨hn, hn_pos⟩
    | succ k' =>
      have h_unfold : Nat.iterate syracuse (k' + 1) n = 
                      syracuse (Nat.iterate syracuse k' n) := by
        rw [Function.iterate_succ_apply']
      rw [h_unfold]
      have h_prev := ih k' (Nat.lt_succ_self k')
      obtain ⟨h_odd_prev, h_pos_prev⟩ := h_prev
      have h_mod : (Nat.iterate syracuse k' n) % 2 = 1 := Nat.odd_iff.mp h_odd_prev
      constructor
      · exact Nat.odd_iff.mpr (syracuse_odd (Nat.iterate syracuse k' n) h_mod h_pos_prev)
      · exact syracuse_pos (Nat.iterate syracuse k' n) h_mod h_pos_prev


lemma iterate_syracuse_eq_iterate_syracuseFunc (n : ℕ) (hn : Odd n) (hn_pos : n > 0) (k : ℕ) :
    Nat.iterate syracuse k n = Nat.iterate syracuseFunc k n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have h_iter_odd : Odd (Nat.iterate syracuse k n) := (iterate_syracuse_odd_pos n hn hn_pos k).1
    have h_iter_pos : Nat.iterate syracuse k n > 0 := (iterate_syracuse_odd_pos n hn hn_pos k).2
    rw [ih]
    
    have h_mod : (Nat.iterate syracuseFunc k n) % 2 = 1 := by rw [← ih]; exact Nat.odd_iff.mp h_iter_odd
    have h_pos : Nat.iterate syracuseFunc k n > 0 := by rw [← ih]; exact h_iter_pos
    rw [syracuse_eq_syracuseFunc (Nat.iterate syracuseFunc k n) (Nat.odd_iff.mpr h_mod) h_pos]
    rfl


theorem valuationLinearCoord_iterate_syracuse_const (n v k : ℕ)
    (hn : Odd n) (hn_pos : n > 0)
    (hconst : ∀ j < k, v2 (3 * Nat.iterate syracuse j n + 1) = v) :
    (((2 : ℤ) ^ v) ^ k) * valuationLinearCoord v (Nat.iterate syracuse k n) =
      (3 : ℤ) ^ k * valuationLinearCoord v n := by
  rw [iterate_syracuse_eq_iterate_syracuseFunc n hn hn_pos k]
  have hconst' : ∀ j < k, v2 (3 * Nat.iterate syracuseFunc j n + 1) = v := by
    intro j hj
    rw [← iterate_syracuse_eq_iterate_syracuseFunc n hn hn_pos j]
    exact hconst j hj
  exact valuationLinearCoord_iterate_syracuseFunc_const n v k hconst'


lemma v2_3m_plus_1_eq_1 (m : ℕ) (hmod : m % 4 = 3) :
    v2 (3 * m + 1) = 1 := by
  have h2div : 2 ∣ 3 * m + 1 := by omega
  have h4ndiv : ¬(4 ∣ 3 * m + 1) := by omega
  have hne : 3 * m + 1 ≠ 0 := by omega
  have hge1 : v2 (3 * m + 1) ≥ 1 := (v2_dvd_iff_le (3 * m + 1) hne 1).mp h2div
  have hle1 : v2 (3 * m + 1) ≤ 1 := by
    by_contra h
    push_neg at h
    have hge2 : v2 (3 * m + 1) ≥ 2 := by omega
    have h4dvd : 4 ∣ 3 * m + 1 := by
      have : 2^2 ∣ 3 * m + 1 := (v2_dvd_iff_le (3 * m + 1) hne 2).mpr hge2
      simp only [pow_two] at this
      exact this
    exact h4ndiv h4dvd
  omega


lemma v2_3m_plus_1_ge_2 (n : ℕ) (hmod : n % 4 = 1) (hn : n > 1) :
    v2 (3 * n + 1) ≥ 2 := by
  have h4div : 4 ∣ 3 * n + 1 := by omega
  have hne : 3 * n + 1 ≠ 0 := by omega
  have hge : v2 (3 * n + 1) ≥ 2 :=
    (v2_dvd_iff_le (3 * n + 1) hne 2).mp h4div
  exact hge


lemma v2_eq_one_of_mod4_eq_two (n : ℕ) (hmod : n % 4 = 2) :
    v2 n = 1 := by
  have h2div : 2 ∣ n := by omega
  have h4ndiv : ¬ 4 ∣ n := by omega
  have hne : n ≠ 0 := by omega
  have hge1 : v2 n ≥ 1 := (v2_dvd_iff_le n hne 1).mp h2div
  have hle1 : v2 n ≤ 1 := by
    by_contra h
    push_neg at h
    have hge2 : v2 n ≥ 2 := by omega
    have h4dvd : 4 ∣ n := by
      have : 2 ^ 2 ∣ n := (v2_dvd_iff_le n hne 2).mpr hge2
      simpa [pow_two] using this
    exact h4ndiv h4dvd
  omega




lemma v2_eq_zero_of_odd (n : ℕ) (hn : n % 2 = 1) : v2 n = 0 := by
  exact v2_odd hn


lemma v2_pow_two (n : ℕ) : v2 (2^n) = n := by
  exact v2_two_pow n


lemma v2_mul_pow_eq_add (m k : ℕ) (hm : m ≠ 0 := by omega) : v2 (2^k * m) = k + v2 m := by
  exact v2_mul_pow_two m k hm


lemma class1_split_identity (k : ℕ) : 3 * (4 * k + 1) + 1 = 4 * (3 * k + 1) := by
  ring


lemma v2_class1_split_recursion (k : ℕ) :
    v2 (3 * (4 * k + 1) + 1) = 2 + v2 (3 * k + 1) := by
  rw [class1_split_identity k, show 4 * (3 * k + 1) = 2 ^ 2 * (3 * k + 1) by ring]
  simpa using v2_mul_pow_eq_add (3 * k + 1) 2 (by omega : 3 * k + 1 ≠ 0)


lemma syracuse_eq_div_pow_v2 (n : ℕ) (hn : n % 2 = 1) (hn_pos : n > 0) :
    syracuse n = (3 * n + 1) / 2 ^ v2 (3 * n + 1) := by
  simp [syracuse, hn, hn_pos]


lemma syracuse_eq_syracuseFunc_mod (n : ℕ) (hn : n % 2 = 1) (hn_pos : n > 0) :
    syracuse n = syracuseFunc n := by
  simp [syracuse, syracuseFunc, hn, hn_pos]


lemma syracuse_eq_half_of_mod4_eq_3 (n : ℕ) (hmod : n % 4 = 3) (hn_pos : n > 0) :
    syracuse n = (3 * n + 1) / 2 := by
  have hodd : n % 2 = 1 := by omega
  have hv2 : v2 (3 * n + 1) = 1 := v2_3m_plus_1_eq_1 n hmod
  rw [syracuse_eq_div_pow_v2 n hodd hn_pos, hv2, pow_one]


lemma syracuse_class1_eq_oddPart (t : ℕ) :
    syracuse (4 * t + 1) = oddPart (3 * t + 1) := by
  have hodd : (4 * t + 1) % 2 = 1 := by omega
  have hpos : 4 * t + 1 > 0 := by omega
  have hsyr : syracuse (4 * t + 1) = (3 * (4 * t + 1) + 1) / 2 ^ v2 (3 * (4 * t + 1) + 1) := by
    exact syracuse_eq_div_pow_v2 _ hodd hpos
  have h3n1 : 3 * (4 * t + 1) + 1 = 4 * (3 * t + 1) := by ring
  have hv2 : v2 (3 * (4 * t + 1) + 1) = 2 + v2 (3 * t + 1) := by
    rw [h3n1, show 4 * (3 * t + 1) = 2 ^ 2 * (3 * t + 1) by ring]
    simpa using v2_mul_pow_eq_add (3 * t + 1) 2 (by omega : 3 * t + 1 ≠ 0)
  have hoddPart : oddPart (3 * t + 1) = (3 * t + 1) / 2 ^ v2 (3 * t + 1) := by
    rw [oddPart_pos (3 * t + 1)]
    omega
  rw [hsyr, hv2, h3n1, hoddPart]
  rw [pow_add]
  rw [show 2 ^ 2 = 4 by decide]
  rw [Nat.mul_div_mul_left _ _ (by decide : (4 : ℕ) > 0)]






namespace DescentCriterion

theorem syracuse_affine_threshold_transfer (n a p q j : ℕ)
    (ha : v2 (3 * n + 1) = a) :
    (2 ^ a * syracuseFunc n) % 3 = 1 ∧
    (p * n ≤ q * Nat.iterate syracuseFunc (j + 1) n ↔
      p * (2 ^ a * syracuseFunc n) ≤
        3 * q * Nat.iterate syracuseFunc j (syracuseFunc n) + p) := by
  have hdvd : 2 ^ a ∣ 3 * n + 1 := by
    rw [← ha]
    exact pow_v2_dvd (3 * n + 1)
  have hmul : 2 ^ a * syracuseFunc n = 3 * n + 1 := by
    simp only [syracuseFunc, ha]
    exact Nat.mul_div_cancel' hdvd
  constructor
  · rw [hmul]
    omega
  · rw [Function.iterate_succ_apply, hmul]
    constructor <;> intro h <;> nlinarith

theorem first_digit_one_window_iff (X m : ℕ) :
    (∃ n : ℕ, 3 ≤ n ∧ n < X ∧ n % 4 = 3 ∧ 2 * m = 3 * n + 1) ↔
      5 ≤ m ∧ 2 * m < 3 * X + 1 ∧ m % 6 = 5 := by
  constructor
  · rintro ⟨n, hn, hnX, hn4, hm⟩
    omega
  · rintro ⟨hm, hmX, hm6⟩
    refine ⟨4 * (m / 6) + 3, ?_⟩
    omega


lemma collatzSeq_mul_two_pow (m a : ℕ) : collatzSeq (2^a * m) a = m := by
  induction a with
  | zero => simp [collatzSeq]
  | succ a ih =>
      have h1 : collatzSeq (2^(a+1) * m) 1 = 2^a * m := by
        rw [collatzSeq_succ]
        have hh : 2^(a+1) * m = 2 * (2^a * m) := by
          rw [pow_succ']; ring
        simp [collatzSeq, hh, collatz_double]
      calc
        collatzSeq (2^(a+1) * m) (a + 1)
            = collatzSeq (collatzSeq (2^(a+1) * m) 1) a := by
                simpa [Nat.add_comm] using (collatzSeq_add (2^(a+1) * m) 1 a)
        _ = collatzSeq (2^a * m) a := by rw [h1]
        _ = m := ih


lemma collatzSeq_collapse_odd (n : ℕ) (hn : Odd n) :
    collatzSeq n (1 + v2 (3 * n + 1)) = syracuseFunc n := by
  have h1 : collatzSeq n 1 = 3 * n + 1 := by
    simp [collatzSeq, collatz_odd n (Nat.odd_iff.mp hn)]
  have hdiv : 2^(v2 (3 * n + 1)) ∣ 3 * n + 1 := by
    exact (pow_v2_dvd (3 * n + 1))
  have h2 : collatzSeq (3 * n + 1) (v2 (3 * n + 1)) = (3 * n + 1) / 2^(v2 (3 * n + 1)) := by
    have h3 : collatzSeq (2^(v2 (3*n+1)) * ((3*n+1) / 2^(v2 (3*n+1)))) (v2 (3*n+1))
        = (3*n+1) / 2^(v2 (3*n+1)) :=
      collatzSeq_mul_two_pow ((3*n+1) / 2^(v2 (3*n+1))) (v2 (3*n+1))
    have h5 : 2^(v2 (3*n+1)) * ((3*n+1) / 2^(v2 (3*n+1))) = 3*n+1 :=
      Nat.mul_div_cancel' hdiv
    simpa [h5] using h3
  calc
    collatzSeq n (1 + v2 (3 * n + 1))
        = collatzSeq (collatzSeq n 1) (v2 (3 * n + 1)) := by
            simpa [Nat.add_comm] using (collatzSeq_add n 1 (v2 (3 * n + 1)))
    _ = collatzSeq (3 * n + 1) (v2 (3 * n + 1)) := by rw [h1]
    _ = syracuseFunc n := by
      simpa [syracuseFunc] using h2


def syracuseTotalSteps (n k : ℕ) : ℕ :=
  match k with
  | 0 => 0
  | k+1 => syracuseTotalSteps n k + (1 + v2 (3 * Nat.iterate syracuseFunc k n + 1))


lemma collatzSeq_eq_iterate_total (n : ℕ) (hn : Odd n) (k : ℕ) :
    collatzSeq n (syracuseTotalSteps n k) = Nat.iterate syracuseFunc k n := by
  induction k with
  | zero => simp [syracuseTotalSteps, collatzSeq]
  | succ k ih =>
      simp [syracuseTotalSteps]
      rw [collatzSeq_add]
      have hnpos : 0 < n := by
        rcases hn with ⟨t, ht⟩
        omega
      have hxoddpos := syracuse_iterate_odd_pos n (Nat.odd_iff.mp hn) hnpos k
      have hx : Odd (Nat.iterate syracuseFunc k n) := Nat.odd_iff.mpr hxoddpos.1
      have hcoll := collatzSeq_collapse_odd (Nat.iterate syracuseFunc k n) hx
      rw [ih, hcoll]
      calc
        syracuseFunc (Nat.iterate syracuseFunc k n)
            = Nat.iterate syracuseFunc (k + 1) n := by
                rw [Function.iterate_succ_apply']
        _ = Nat.iterate syracuseFunc k (syracuseFunc n) := by
                rw [Function.iterate_succ_apply]


lemma reachesOne_of_syracuseFunc_iterate (n : ℕ) (hn : Odd n)
    (h : ∃ k, Nat.iterate syracuseFunc k n = 1) : reachesOne n := by
  rcases h with ⟨k, hk⟩
  refine ⟨syracuseTotalSteps n k, ?_⟩
  rw [collatzSeq_eq_iterate_total n hn k]
  exact hk




def DescentPrefix (n J M C : ℕ) : Prop :=
  J ≥ 1 ∧ M ≥ J ∧ 2^M > 3^J ∧ n * (2^M - 3^J) > C ∧
    Nat.iterate syracuseFunc J n = (3^J * n + C) / 2^M


lemma descent_lt_of_margin (n J M C : ℕ) (h : 2^M > 3^J) (hm : n * (2^M - 3^J) > C) :
    (3^J * n + C) / 2^M < n := by
  rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 2))]
  have h2 : 3^J * n + n * (2^M - 3^J) = n * 2^M := by
    rw [mul_comm (3^J) n, Nat.mul_sub]
    have hle : n * 3^J ≤ n * 2^M := Nat.mul_le_mul_left n (le_of_lt h)
    omega
  omega




theorem descent_prefix_criterion
    (h : ∀ n : ℕ, 3 ≤ n → Odd n → ∃ J M C, DescentPrefix n J M C) :
    collatzConjecture := by
  
  have hodd : ∀ n : ℕ, Odd n → ∃ k, Nat.iterate syracuseFunc k n = 1 := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro m ih hm_odd
    by_cases hm1 : m = 1
    · subst m
      exact ⟨0, rfl⟩
    have hm3 : 3 ≤ m := by
      have hge1 : 1 ≤ m := by
        rcases hm_odd with ⟨t, ht⟩
        omega
      have hm2 : m ≠ 2 := by
        intro h2
        subst h2
        rcases hm_odd with ⟨k, hk⟩
        omega
      omega
    obtain ⟨J, M, C, hpre⟩ := h m hm3 hm_odd
    rcases hpre with ⟨hJ1, hMJ, hpow, hmargin, hclosed⟩
    have hxlt : Nat.iterate syracuseFunc J m < m := by
      rw [hclosed]
      exact descent_lt_of_margin m J M C hpow hmargin
    have hxodd : Odd (Nat.iterate syracuseFunc J m) :=
      Nat.odd_iff.mpr (syracuse_iterate_odd_pos m (Nat.odd_iff.mp hm_odd) (by omega) J).1
    have hr : ∃ k, Nat.iterate syracuseFunc k (Nat.iterate syracuseFunc J m) = 1 :=
      ih (Nat.iterate syracuseFunc J m) hxlt hxodd
    rcases hr with ⟨k, hk⟩
    refine ⟨k + J, ?_⟩
    rw [Function.iterate_add]
    exact hk
  
  intro n hn
  let m := n / 2^(v2 n)
  have hdvd : 2^(v2 n) ∣ n := pow_v2_dvd n
  have hm : n = 2^(v2 n) * m := by
    dsimp [m]
    exact (Nat.mul_div_cancel' hdvd).symm
  have hm_odd : Odd m := by
    have hne : m ≠ 0 := by
      intro h0
      have h1 : n = 0 := by
        rw [h0] at hm
        rw [Nat.mul_zero] at hm
        exact hm
      exact (ne_of_gt hn) h1
    have hv2m : v2 m = 0 := by
      have h1 : v2 n = v2 n + v2 m := by
        have h1' : v2 (2^(v2 n) * m) = v2 n + v2 m := v2_mul_pow_eq_add m (v2 n) hne
        conv_lhs => rw [hm]
        exact h1'
      omega
    apply Nat.odd_iff.mpr
    by_contra hnot1
    have h0 : m % 2 = 0 := by omega
    have h2dvd : 2 ∣ m := Nat.dvd_of_mod_eq_zero h0
    have hv : 1 ≤ v2 m := (v2_dvd_iff_le m hne 1).mp h2dvd
    omega
  have hseq : collatzSeq n (v2 n) = m := by
    have hh : collatzSeq (2^(v2 n) * m) (v2 n) = m := collatzSeq_mul_two_pow m (v2 n)
    conv_lhs => arg 1; rw [hm]
    exact hh
  have hm1 : ∃ k, Nat.iterate syracuseFunc k m = 1 := hodd m hm_odd
  have hr : reachesOne m := reachesOne_of_syracuseFunc_iterate m hm_odd hm1
  exact reachesOne_of_collatzSeq n (v2 n) (by simpa [hseq] using hr)




lemma oddPart_of_odd (n : ℕ) (hn : n % 2 = 1) : oddPart n = n := by
  have hne : n ≠ 0 := by omega
  rw [oddPart, if_neg hne, v2_eq_zero_of_odd n hn]
  simp


lemma oddPart_mul_two (y : ℕ) : oddPart (2 * y) = oddPart y := by
  by_cases hy : y = 0
  · subst y
    simp [oddPart]
  ·
    have hv : v2 (2 * y) = 1 + v2 y := by
      exact v2_mul_pow_eq_add y 1 hy
    rw [oddPart, oddPart, hv]
    rw [if_neg (by omega : 2 * y ≠ 0), if_neg hy]
    rw [show 1 + v2 y = v2 y + 1 from by omega]
    rw [pow_succ]
    rw [Nat.mul_comm (2^(v2 y)) 2]
    exact Nat.mul_div_mul_left y (2^(v2 y)) (by decide : 0 < 2)


lemma oddPart_div_two (x : ℕ) (h : 2 ∣ x) : oddPart (x / 2) = oddPart x := by
  obtain ⟨y, hy⟩ := h
  have hy2 : x / 2 = y := by
    rw [hy]
    exact Nat.mul_div_right y (by decide : 0 < 2)
  rw [hy2, hy]
  exact (oddPart_mul_two y).symm


def oddStepCount (n : ℕ) (k : ℕ) : ℕ :=
  Nat.rec 0 (fun k' acc => acc + if (collatzSeq n k') % 2 = 1 then 1 else 0) k


lemma iterate_oddpart_collatzSeq (n : ℕ) (k : ℕ) :
    Nat.iterate syracuseFunc (oddStepCount n k) (oddPart n) = oddPart (collatzSeq n k) := by
  induction k with
  | zero => simp [oddStepCount, collatzSeq]
  | succ k ih =>
      by_cases hodd : (collatzSeq n k) % 2 = 1
      · have hxodd : (collatzSeq n k) % 2 = 1 := hodd
        have h1 : oddPart (collatz (collatzSeq n k)) = syracuseFunc (collatzSeq n k) := by
          rw [collatz_odd (collatzSeq n k) hxodd]
          rfl
        have h2 : syracuseFunc (collatzSeq n k) = syracuseFunc (oddPart (collatzSeq n k)) := by
          rw [oddPart_of_odd (collatzSeq n k) hodd]
        have hoddsucc : oddStepCount n (k + 1) = oddStepCount n k + 1 := by
          simp [oddStepCount, hodd]
        rw [hoddsucc, Function.iterate_succ_apply', ih, collatzSeq_succ, h1, h2]
      · have hxeven : (collatzSeq n k) % 2 = 0 := by omega
        have h1 : oddPart (collatz (collatzSeq n k)) = oddPart (collatzSeq n k) := by
          rw [collatz_even (collatzSeq n k) hxeven]
          exact oddPart_div_two (collatzSeq n k) (Nat.dvd_of_mod_eq_zero hxeven)
        have hevensucc : oddStepCount n (k + 1) = oddStepCount n k := by
          simp [oddStepCount, hodd]
        rw [hevensucc, ih, collatzSeq_succ, h1]


lemma collatzSeq_reaches_one_accelerated (n : ℕ) (h : ∃ k, collatzSeq n k = 1) :
    ∃ j, Nat.iterate syracuseFunc j (oddPart n) = 1 := by
  rcases h with ⟨k, hk⟩
  refine ⟨oddStepCount n k, ?_⟩
  have h1 : oddPart 1 = 1 := by
    rw [oddPart, if_neg (by decide : 1 ≠ 0), v2_eq_zero_of_odd 1 (by decide : 1 % 2 = 1)]
    simp
  rw [iterate_oddpart_collatzSeq n k, hk, h1]


def descentCorrection (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | J+1 => 3 * descentCorrection n J + 2^(cumulativeValuation n J)


lemma cumulativeValuation_succ (n J : ℕ) :
    cumulativeValuation n (J + 1) = cumulativeValuation n J + v2 (3 * Nat.iterate syracuseFunc J n + 1) := by
  rw [cumulativeValuation, cumulativeValuation]
  have hsplit : Finset.range (J + 1) = insert J (Finset.range J) := by
    ext x
    simp
    constructor
    · intro hx
      omega
    · intro hx
      omega
  rw [hsplit, Finset.sum_insert]
  · rw [v2, Nat.add_comm]
  · simp


lemma closed_form_cumulative (n J : ℕ) :
    2^(cumulativeValuation n J) * Nat.iterate syracuseFunc J n =
      3^J * n + descentCorrection n J := by
  induction J with
  | zero => simp [cumulativeValuation, descentCorrection]
  | succ J ih =>
      have hxform : 2^(v2 (3 * Nat.iterate syracuseFunc J n + 1)) * Nat.iterate syracuseFunc (J+1) n
          = 3 * Nat.iterate syracuseFunc J n + 1 := by
        have hx : Nat.iterate syracuseFunc (J+1) n = syracuseFunc (Nat.iterate syracuseFunc J n) := by
          rw [Function.iterate_succ_apply']
        rw [hx, syracuseFunc]
        exact Nat.mul_div_cancel' (pow_v2_dvd (3 * Nat.iterate syracuseFunc J n + 1))
      calc
        2^(cumulativeValuation n (J+1)) * Nat.iterate syracuseFunc (J+1) n
            = 2^(cumulativeValuation n J) * (2^(v2 (3 * Nat.iterate syracuseFunc J n + 1)) * Nat.iterate syracuseFunc (J+1) n) := by
                rw [cumulativeValuation_succ, pow_add, ← mul_assoc]
        _ = 2^(cumulativeValuation n J) * (3 * Nat.iterate syracuseFunc J n + 1) := by rw [hxform]
        _ = 3 * (2^(cumulativeValuation n J) * Nat.iterate syracuseFunc J n) + 2^(cumulativeValuation n J) := by
                ring
        _ = 3 * (3^J * n + descentCorrection n J) + 2^(cumulativeValuation n J) := by rw [ih]
        _ = 3^(J+1) * n + (3 * descentCorrection n J + 2^(cumulativeValuation n J)) := by
                rw [pow_succ']
                ring


lemma descentCorrection_pos (n J : ℕ) (hJ : 1 ≤ J) : 1 ≤ descentCorrection n J := by
  induction J with
  | zero => omega
  | succ J ih =>
      rw [descentCorrection]
      have h1 : 1 ≤ 2^(cumulativeValuation n J) := by
        have h0 : 0 < 2^(cumulativeValuation n J) := Nat.pow_pos (by decide : 0 < 2)
        omega
      omega


lemma cumulativeValuation_ge_self (n J : ℕ) (hn : Odd n) : J ≤ cumulativeValuation n J := by
  induction J with
  | zero => simp [cumulativeValuation]
  | succ J ih =>
      change J + 1 ≤ cumulativeValuation n (J + 1)
      rw [cumulativeValuation_succ]
      have hv : 1 ≤ v2 (3 * Nat.iterate syracuseFunc J n + 1) := by
        have hnpos : 0 < n := by
          rcases hn with ⟨t, ht⟩
          omega
        have hxodd : Odd (Nat.iterate syracuseFunc J n) :=
          Nat.odd_iff.mpr (syracuse_iterate_odd_pos n (Nat.odd_iff.mp hn) hnpos J).1
        have heven : (3 * Nat.iterate syracuseFunc J n + 1) % 2 = 0 := by
          rcases hxodd with ⟨t, ht⟩
          rw [ht]
          have h2 : 3 * (2 * t + 1) + 1 = 2 * (3 * t + 2) := by ring
          rw [h2]
          simp
        have h2dvd : 2 ∣ 3 * Nat.iterate syracuseFunc J n + 1 := Nat.dvd_of_mod_eq_zero heven
        have hne0 : 3 * Nat.iterate syracuseFunc J n + 1 ≠ 0 := by omega
        exact ((v2_dvd_iff_le (3 * Nat.iterate syracuseFunc J n + 1) hne0 1).mp h2dvd)
      have h1 : cumulativeValuation n J + 1 ≤ cumulativeValuation n J + v2 (3 * Nat.iterate syracuseFunc J n + 1) :=
        Nat.add_le_add_left hv (cumulativeValuation n J)
      have h2 : J + 1 ≤ cumulativeValuation n J + 1 := Nat.add_le_add_right ih 1
      exact le_trans h2 h1


theorem descentPrefix_of_iterate_lt (n J : ℕ) (hodd : Odd n) (hJge1 : 1 ≤ J)
    (hJ1 : Nat.iterate syracuseFunc J n < n) :
    DescentPrefix n J (cumulativeValuation n J) (descentCorrection n J) := by
  let M := cumulativeValuation n J
  let C := descentCorrection n J
  have hMJ : M ≥ J := by
    dsimp [M]
    exact cumulativeValuation_ge_self n J hodd
  have hCpos : 1 ≤ C := by
    dsimp [C]
    exact descentCorrection_pos n J hJge1
  have hclosed_form : 2^M * Nat.iterate syracuseFunc J n = 3^J * n + C := by
    dsimp [M, C]
    exact closed_form_cumulative n J
  have hpow : 2^M > 3^J := by
    have hpowpos : 0 < 2^M := Nat.pow_pos (by decide : 0 < 2)
    have hlt : 3^J * n + C < 2^M * n := by
      rw [← hclosed_form]
      exact Nat.mul_lt_mul_of_pos_left hJ1 hpowpos
    have h3 : 3^J * n < 2^M * n := by omega
    have h3' : 3^J < 2^M := by
      by_contra hnot
      have hle : 2^M ≤ 3^J := by omega
      have hle' : 2^M * n ≤ 3^J * n := Nat.mul_le_mul_right n hle
      omega
    exact h3'
  have hmargin : n * (2^M - 3^J) > C := by
    have hpowpos : 0 < 2^M := Nat.pow_pos (by decide : 0 < 2)
    have hCeq : C = 2^M * Nat.iterate syracuseFunc J n - 3^J * n := by omega
    have hlt : C < 2^M * n - 3^J * n := by
      have h1 : 2^M * Nat.iterate syracuseFunc J n < 2^M * n :=
        Nat.mul_lt_mul_of_pos_left hJ1 hpowpos
      have h2 : 2^M * Nat.iterate syracuseFunc J n - 3^J * n < 2^M * n - 3^J * n := by
        omega
      omega
    rw [Nat.mul_sub]
    rw [mul_comm n (2^M), mul_comm n (3^J)]
    exact hlt
  have hclosed : Nat.iterate syracuseFunc J n = (3^J * n + C) / 2^M := by
    have h2 : 3^J * n + C = Nat.iterate syracuseFunc J n * 2^M := by
      rw [← hclosed_form]
      rw [mul_comm]
    exact (Nat.div_eq_of_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) h2).symm
  refine ⟨hJge1, hMJ, hpow, hmargin, ?_⟩
  exact hclosed


theorem collatz_implies_descent_prefix
    (h : collatzConjecture) :
    ∀ n : ℕ, 3 ≤ n → Odd n → ∃ J M C, DescentPrefix n J M C := by
  intro n hn3 hnodd
  have hpos : 0 < n := by omega
  obtain ⟨k, hk⟩ := h n hpos
  have hacc : ∃ j, Nat.iterate syracuseFunc j n = 1 := by
    have h1 := collatzSeq_reaches_one_accelerated n ⟨k, hk⟩
    simpa [oddPart_of_odd n (by rcases hnodd with ⟨t, ht⟩; omega)] using h1
  rcases hacc with ⟨j, hj⟩
  have hex : ∃ i, Nat.iterate syracuseFunc i n < n := ⟨j, by rw [hj]; omega⟩
  let J := Nat.find hex
  have hJ1 : Nat.iterate syracuseFunc J n < n := Nat.find_spec hex
  have hJge1 : 1 ≤ J := by
    by_contra h0
    have hJ0 : J = 0 := by omega
    simp [hJ0] at hJ1
  let M := cumulativeValuation n J
  let C := descentCorrection n J
  have hMJ : M ≥ J := by
    dsimp [M]
    exact cumulativeValuation_ge_self n J hnodd
  have hCpos : 1 ≤ C := by
    dsimp [C]
    exact descentCorrection_pos n J hJge1
  have hclosed_form : 2^M * Nat.iterate syracuseFunc J n = 3^J * n + C := by
    dsimp [M, C]
    exact closed_form_cumulative n J
  have hpow : 2^M > 3^J := by
    have hpowpos : 0 < 2^M := Nat.pow_pos (by decide : 0 < 2)
    have hlt : 3^J * n + C < 2^M * n := by
      rw [← hclosed_form]
      exact Nat.mul_lt_mul_of_pos_left hJ1 hpowpos
    have h3 : 3^J * n < 2^M * n := by omega
    have h3' : 3^J < 2^M := by
      by_contra hnot
      have hle : 2^M ≤ 3^J := by omega
      have hle' : 2^M * n ≤ 3^J * n := Nat.mul_le_mul_right n hle
      omega
    exact h3'
  have hmargin : n * (2^M - 3^J) > C := by
    have hpowpos : 0 < 2^M := Nat.pow_pos (by decide : 0 < 2)
    have hCeq : C = 2^M * Nat.iterate syracuseFunc J n - 3^J * n := by omega
    have hlt : C < 2^M * n - 3^J * n := by
      have h1 : 2^M * Nat.iterate syracuseFunc J n < 2^M * n :=
        Nat.mul_lt_mul_of_pos_left hJ1 hpowpos
      have h2 : 2^M * Nat.iterate syracuseFunc J n - 3^J * n < 2^M * n - 3^J * n := by
        omega
      omega
    rw [Nat.mul_sub]
    rw [mul_comm n (2^M), mul_comm n (3^J)]
    exact hlt
  have hclosed : Nat.iterate syracuseFunc J n = (3^J * n + C) / 2^M := by
    have h2 : 3^J * n + C = Nat.iterate syracuseFunc J n * 2^M := by
      rw [← hclosed_form]
      rw [mul_comm]
    exact (Nat.div_eq_of_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) h2).symm
  refine ⟨J, M, C, ?_⟩
  dsimp [DescentPrefix]
  exact ⟨hJge1, hMJ, hpow, hmargin, hclosed⟩


theorem descent_prefix_iff_collatz :
    collatzConjecture ↔ ∀ n : ℕ, 3 ≤ n → Odd n → ∃ J M C, DescentPrefix n J M C := by
  constructor
  · intro h
    exact collatz_implies_descent_prefix h
  · intro h
    exact descent_prefix_criterion h


theorem descent_prefix_bounded_criterion
    (C0 : ℕ) (h : ∀ n : ℕ, 3 ≤ n → Odd n → ∃ J M C, DescentPrefix n J M C ∧ J ≤ C0 * Nat.log2 n) :
    collatzConjecture := by
  apply descent_prefix_criterion
  intro n hn3 hnodd
  obtain ⟨J, M, C, hpre⟩ := h n hn3 hnodd
  exact ⟨J, M, C, hpre.1⟩

end DescentCriterion





namespace Collatz


def wordC : List ℕ → ℤ
  | [] => 0
  | b :: bs => 3 ^ bs.length + 2 ^ b * wordC bs


def wordTarget (bs : List ℕ) : ℤ :=
  wordC bs + 2 ^ bs.sum - 3 ^ bs.length


def psi2 : List ℕ → ℤ
  | [] => 0
  | b :: bs => 3 ^ bs.length * (2 ^ b - 2) + 2 ^ b * psi2 bs

@[simp] theorem wordC_cons (b : ℕ) (bs : List ℕ) :
    wordC (b :: bs) = 3 ^ bs.length + 2 ^ b * wordC bs := rfl

@[simp] theorem wordC_nil : wordC [] = 0 := rfl

@[simp] theorem psi2_cons (b : ℕ) (bs : List ℕ) :
    psi2 (b :: bs) = 3 ^ bs.length * (2 ^ b - 2) + 2 ^ b * psi2 bs := rfl

@[simp] theorem psi2_nil : psi2 [] = 0 := rfl

@[simp] theorem wordTarget_nil : wordTarget [] = 0 := by
  simp [wordTarget]

theorem wordTarget_cons (b : ℕ) (bs : List ℕ) :
    wordTarget (b :: bs)
      = 3 ^ bs.length + 2 ^ b * wordC bs + 2 ^ (b + bs.sum) - 3 ^ (bs.length + 1) := rfl


theorem geom_sum (n : ℕ) :
    (Finset.range (n + 1)).sum (fun k : ℕ => (2:ℤ) ^ k * 3 ^ (n - k))
      = 3 ^ (n + 1) - 2 ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hsplit : (Finset.range (m + 2)).sum (fun k : ℕ => (2:ℤ) ^ k * 3 ^ (m + 1 - k))
        = 3 * (Finset.range (m + 1)).sum (fun k : ℕ => (2:ℤ) ^ k * 3 ^ (m - k))
          + 2 ^ (m + 1) := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero]
      have hfun : ∀ k ∈ Finset.range (m + 1),
          (2:ℤ) ^ k * 3 ^ (m + 1 - k) = 3 * (2 ^ k * 3 ^ (m - k)) := by
        intro k hk
        have hkle : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have he : m + 1 - k = (m - k) + 1 := by omega
        rw [he, pow_succ]
        ring
      rw [Finset.sum_congr rfl (fun k hk => hfun k hk), Finset.mul_sum]
      ring
    rw [hsplit, ih]
    ring


theorem psi2_eq_target : ∀ bs : List ℕ, psi2 bs = wordTarget bs := by
  intro bs
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [psi2_cons, wordTarget_cons, ih, wordTarget]
    have hp3 : (3:ℤ) ^ (bs.length + 1) = 3 ^ bs.length * 3 := by rw [pow_succ]
    have hp2 : (2:ℤ) ^ (b + bs.sum) = 2 ^ b * 2 ^ bs.sum := by rw [pow_add]
    rw [hp3, hp2]
    ring

end Collatz





namespace Collatz


theorem length_le_sum (bs : List ℕ) (hge : ∀ d ∈ bs, 1 ≤ d) :
    bs.length ≤ bs.sum := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have h1 : 1 ≤ b := hge b (by simp)
    have h2 := ih (fun d hd => hge d (by simp [hd]))
    simp only [List.length_cons, List.sum_cons]
    omega


theorem wordC_le (bs : List ℕ) (hge : ∀ d ∈ bs, 1 ≤ d) :
    wordC bs ≤ 2 ^ (bs.sum - bs.length) * (3 ^ bs.length - 2 ^ bs.length) := by
  induction bs with
  | nil => simp [wordC]
  | cons b bs ih =>
    have hb : 1 ≤ b := hge b (by simp)
    have hge' : ∀ d ∈ bs, 1 ≤ d := fun d hd => hge d (by simp [hd])
    have hL : bs.length ≤ bs.sum := length_le_sum bs hge'
    have hw : b + bs.sum
        = bs.length + 1 + (b + bs.sum - (bs.length + 1)) := by omega
    obtain ⟨c, hc⟩ : ∃ c, b + bs.sum = bs.length + 1 + c :=
      ⟨b + bs.sum - (bs.length + 1), hw⟩
    have hexp1 : (b :: bs).sum - (b :: bs).length = c := by
      simp only [List.sum_cons, List.length_cons]
      omega
    have h2b : (2:ℤ) ^ b * wordC bs
        ≤ (2:ℤ) ^ (c + 1) * ((3:ℤ) ^ bs.length - (2:ℤ) ^ bs.length) := by
      have h1 := ih hge'
      have hexp : (2:ℤ) ^ (bs.sum - bs.length) * (2:ℤ) ^ b = (2:ℤ) ^ (c + 1) := by
        rw [← pow_add]; congr 1; omega
      have h2b0 : (0:ℤ) ≤ (2:ℤ) ^ b := int_two_pow_nonneg b
      have hSL : (0:ℤ) ≤ (2:ℤ) ^ (bs.sum - bs.length) := int_two_pow_nonneg _
      have h3L : (0:ℤ) ≤ (3:ℤ) ^ bs.length := int_three_pow_nonneg bs.length
      have h2L : (0:ℤ) ≤ (2:ℤ) ^ bs.length := int_two_pow_nonneg _
      nlinarith [h1, h2b0, hSL, h3L, h2L, hexp]
    have hfin : (3:ℤ) ^ bs.length
        + (2:ℤ) ^ (c + 1) * ((3:ℤ) ^ bs.length - (2:ℤ) ^ bs.length)
        ≤ (2:ℤ) ^ c * ((3:ℤ) ^ (bs.length + 1) - (2:ℤ) ^ (bs.length + 1)) := by
      have hp2c : (2:ℤ) ^ (c + 1) = 2 ^ c * 2 := by rw [pow_succ]
      have hp3L1 : (3:ℤ) ^ (bs.length + 1) = 3 ^ bs.length * 3 := by rw [pow_succ]
      have hp2L1 : (2:ℤ) ^ (bs.length + 1) = 2 ^ bs.length * 2 := by rw [pow_succ]
      have hpos0 : (0:ℤ) < 2 ^ c := by exact_mod_cast Nat.pow_pos (by decide : 0 < 2)
      have hpos : (1:ℤ) ≤ 2 ^ c := by linarith [hpos0]
      have h3L : (0:ℤ) ≤ 3 ^ bs.length := int_three_pow_nonneg bs.length
      have h2L : (0:ℤ) ≤ 2 ^ bs.length := int_two_pow_nonneg _
      rw [hp2c, hp3L1, hp2L1]
      nlinarith [hpos, h3L, h2L]
    calc wordC (b :: bs)
        = (3:ℤ) ^ bs.length + (2:ℤ) ^ b * wordC bs := rfl
      _ ≤ (3:ℤ) ^ bs.length
            + (2:ℤ) ^ (c + 1) * ((3:ℤ) ^ bs.length - (2:ℤ) ^ bs.length) := by
          linarith [h2b]
      _ ≤ (2:ℤ) ^ c * ((3:ℤ) ^ (bs.length + 1) - (2:ℤ) ^ (bs.length + 1)) := hfin
      _ = (2:ℤ) ^ ((b :: bs).sum - (b :: bs).length)
            * ((3:ℤ) ^ (b :: bs).length - (2:ℤ) ^ (b :: bs).length) := by
          simp only [List.sum_cons, List.length_cons, hc, Nat.add_sub_cancel_left]


theorem psi2_shift (b : ℕ) (bs : List ℕ) :
    psi2 (b :: bs)
      = (2:ℤ) ^ (b + bs.sum) - 2 * (3:ℤ) ^ bs.length + (2:ℤ) ^ b * wordC bs := by
  have h := psi2_eq_target (b :: bs)
  rw [wordTarget_cons] at h
  have hp3 : (3:ℤ) ^ (bs.length + 1) = 3 ^ bs.length * 3 := by rw [pow_succ]
  have hp2 : (2:ℤ) ^ (b + bs.sum) = 2 ^ b * 2 ^ bs.sum := by rw [pow_add]
  rw [h, hp3, hp2]
  ring


theorem psi2_le_smax (b : ℕ) (bs : List ℕ) (hge : ∀ d ∈ (b :: bs), 1 ≤ d) :
    psi2 (b :: bs)
      ≤ ((2:ℤ) ^ (b + bs.sum - bs.length) - 2) * (3:ℤ) ^ bs.length := by
  have hb : 1 ≤ b := hge b (by simp)
  have hge' : ∀ d ∈ bs, 1 ≤ d := fun d hd => hge d (by simp [hd])
  have hL : bs.length ≤ bs.sum := length_le_sum bs hge'
  have hw : b + bs.sum
      = bs.length + 1 + (b + bs.sum - (bs.length + 1)) := by omega
  obtain ⟨c, hc⟩ : ∃ c, b + bs.sum = bs.length + 1 + c :=
    ⟨b + bs.sum - (bs.length + 1), hw⟩
  have h2b : (2:ℤ) ^ b * wordC bs
      ≤ (2:ℤ) ^ (c + 1) * ((3:ℤ) ^ bs.length - (2:ℤ) ^ bs.length) := by
    have h1 := wordC_le bs hge'
    have hexp : (2:ℤ) ^ (bs.sum - bs.length) * (2:ℤ) ^ b = (2:ℤ) ^ (c + 1) := by
      rw [← pow_add]; congr 1; omega
    have h2b0 : (0:ℤ) ≤ (2:ℤ) ^ b := int_two_pow_nonneg b
    have hSL : (0:ℤ) ≤ (2:ℤ) ^ (bs.sum - bs.length) := int_two_pow_nonneg _
    have h3L : (0:ℤ) ≤ (3:ℤ) ^ bs.length := int_three_pow_nonneg bs.length
    have h2L : (0:ℤ) ≤ (2:ℤ) ^ bs.length := int_two_pow_nonneg _
    nlinarith [h1, h2b0, hSL, h3L, h2L, hexp]
  have hshift := psi2_shift b bs
  have hexpM : b + bs.sum = (c + 1) + bs.length := by omega
  have hp2 : (2:ℤ) ^ (b + bs.sum)
      = (2:ℤ) ^ (c + 1) * (2:ℤ) ^ bs.length := by
    rw [hexpM, pow_add]
  rw [hshift, hp2]
  rw [show b + bs.sum - bs.length = c + 1 from by omega]
  linarith [h2b]

end Collatz





namespace Collatz


def extDw (bs : List ℕ) (K : ℕ) : ℤ := 2 ^ (bs.sum + K) - 3 ^ (bs.length + K)


end Collatz





namespace Collatz


def orbitValuationWord (n : ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => orbitValuationWord n k ++ [v2 (3 * Nat.iterate syracuseFunc k n + 1)]


theorem syracuseFunc_mul_pow (n : ℕ) :
    syracuseFunc n * 2 ^ v2 (3 * n + 1) = 3 * n + 1 := by
  have hdvd : 2 ^ v2 (3 * n + 1) ∣ 3 * n + 1 :=
    pow_v2_dvd (3 * n + 1)
  unfold syracuseFunc
  exact Nat.div_mul_cancel hdvd


lemma iterate_shift (n : ℕ) (k : ℕ) :
    Nat.iterate syracuseFunc k (syracuseFunc n) = Nat.iterate syracuseFunc (k + 1) n := by
  have h := Function.iterate_add_apply syracuseFunc k 1 n
  
  simp [h]


theorem orbitValuationWord_cons (n : ℕ) (k : ℕ) :
    orbitValuationWord n (k + 1)
      = [v2 (3 * n + 1)] ++ orbitValuationWord (syracuseFunc n) k := by
  induction k generalizing n with
  | zero => simp [orbitValuationWord]
  | succ k ih =>
    have h1 : orbitValuationWord n (k + 2)
        = orbitValuationWord n (k + 1) ++ [v2 (3 * Nat.iterate syracuseFunc (k + 1) n + 1)] := rfl
    have h2 : orbitValuationWord (syracuseFunc n) (k + 1)
        = orbitValuationWord (syracuseFunc n) k
          ++ [v2 (3 * Nat.iterate syracuseFunc k (syracuseFunc n) + 1)] := rfl
    rw [h1, ih n]
    rw [h2, iterate_shift]
    simp


theorem orbitValuationWord_length (n : ℕ) (k : ℕ) :
    (orbitValuationWord n k).length = k := by
  induction k generalizing n with
  | zero => simp [orbitValuationWord]
  | succ k ih => simp [orbitValuationWord, ih]


theorem syracuse_word_closed (n : ℕ) (k : ℕ) :
    ↑(Nat.iterate syracuseFunc k n) * (2 : ℤ) ^ (orbitValuationWord n k).sum
    = (3 : ℤ) ^ k * (n : ℤ) + wordC (orbitValuationWord n k) := by
  induction k generalizing n with
  | zero => simp [orbitValuationWord]
  | succ k ih =>
    have hw := orbitValuationWord_cons n k
    have hlen := orbitValuationWord_length (syracuseFunc n) k
    have ih_tail : ↑(Nat.iterate syracuseFunc k (syracuseFunc n))
          * (2 : ℤ) ^ (orbitValuationWord (syracuseFunc n) k).sum
        = (3 : ℤ) ^ k * (syracuseFunc n : ℤ)
          + wordC (orbitValuationWord (syracuseFunc n) k) :=
      ih (syracuseFunc n)
    
    have hwc : wordC (orbitValuationWord n (k + 1))
        = (3:ℤ)^k + 2 ^ v2 (3 * n + 1) * wordC (orbitValuationWord (syracuseFunc n) k) := by
      rw [hw]
      simp [hlen]
    
    have hsum : (orbitValuationWord n (k + 1)).sum
        = v2 (3 * n + 1) + (orbitValuationWord (syracuseFunc n) k).sum := by
      rw [hw]
      simp
    
    have hx : Nat.iterate syracuseFunc (k + 1) n = Nat.iterate syracuseFunc k (syracuseFunc n) :=
      iterate_shift n k
    have hrecZ : (syracuseFunc n : ℤ) * (2 : ℤ) ^ v2 (3 * n + 1) = (3 * n + 1 : ℤ) := by
      exact_mod_cast syracuseFunc_mul_pow n
    rw [hx, hsum, hwc, pow_add]
    have hc1 : ↑(Nat.iterate syracuseFunc k (syracuseFunc n))
          * ((2 : ℤ)^(v2 (3 * n + 1)) * (2 : ℤ)^(orbitValuationWord (syracuseFunc n) k).sum)
        = (2 : ℤ)^(v2 (3 * n + 1))
          * (↑(Nat.iterate syracuseFunc k (syracuseFunc n)) * (2 : ℤ)^(orbitValuationWord (syracuseFunc n) k).sum) := by
      ring
    rw [hc1, ih_tail, mul_add]
    ring_nf
    have hv2 : v2 (1 + n * 3) = v2 (3 * n + 1) := by
      congr 1
      omega
    rw [hv2, hrecZ]
    ring


theorem syracuse_cycle_equation (n : ℕ) (k : ℕ) (hcyc : Nat.iterate syracuseFunc k n = n) :
    (n : ℤ) * ((2 : ℤ)^(orbitValuationWord n k).sum - (3:ℤ)^k)
    = wordC (orbitValuationWord n k) := by
  have hc := syracuse_word_closed n k
  rw [hcyc] at hc
  have h2 : (n : ℤ) * (2 : ℤ)^(orbitValuationWord n k).sum - (3 : ℤ)^k * (n : ℤ) = wordC (orbitValuationWord n k) := by omega
  have h3 : (n : ℤ) * ((2 : ℤ)^(orbitValuationWord n k).sum - (3 : ℤ)^k) = (n : ℤ) * (2 : ℤ)^(orbitValuationWord n k).sum - (n : ℤ) * (3 : ℤ)^k := by ring
  rw [h3]
  have h4 : (n : ℤ) * (3 : ℤ)^k = (3 : ℤ)^k * (n : ℤ) := by ring
  rw [h4]
  exact h2


theorem wordC_nonneg (bs : List ℕ) : (0 : ℤ) ≤ wordC bs := by
  induction bs with
  | nil => simp [wordC]
  | cons b bs' ih =>
    rw [wordC]
    have h3 : (0 : ℤ) ≤ (3 : ℤ)^bs'.length := int_three_pow_nonneg bs'.length
    have h5 : (0 : ℤ) ≤ (2 : ℤ)^b := int_two_pow_nonneg b
    have hprod : (0 : ℤ) ≤ (2 : ℤ)^b * wordC bs' := Int.mul_nonneg h5 ih
    omega

theorem wordC_pos (bs : List ℕ) (hne : bs ≠ []) (hge : ∀ d ∈ bs, 1 ≤ d) :
    0 < wordC bs := by
  cases bs with
  | nil => exact absurd rfl hne
  | cons b bs' =>
    rw [wordC]
    have h1 : (1 : ℤ) ≤ (3 : ℤ)^bs'.length := by
      have h : (0 : ℤ) < (3 : ℤ)^bs'.length := int_three_pow_pos bs'.length
      omega
    have h2 : (0 : ℤ) ≤ (2 : ℤ)^b * wordC bs' := by
      have h5 : (0 : ℤ) ≤ (2 : ℤ)^b := int_two_pow_nonneg b
      exact Int.mul_nonneg h5 (wordC_nonneg bs')
    omega


theorem orbitValuationWord_digits_ge_one (n : ℕ) (hn_odd : n % 2 = 1)
    (hn_pos : n > 0) (k : ℕ) :
    ∀ d ∈ orbitValuationWord n k, 1 ≤ d := by
  induction k generalizing n with
  | zero => simp [orbitValuationWord]
  | succ k ih =>
    rw [orbitValuationWord_cons]
    intro d hd
    rw [List.mem_append] at hd
    rcases hd with hd | hd
    · rw [List.mem_singleton] at hd
      subst d
      have hodd : 2 ∣ 3 * n + 1 := by
        have hmod : (3 * n + 1) % 2 = 0 := by omega
        exact Nat.dvd_of_mod_eq_zero hmod
      have hne0 : 3 * n + 1 ≠ 0 := by omega
      have hv : 1 ≤ v2 (3 * n + 1) := by
        exact (v2_dvd_iff_le (3 * n + 1) hne0 1).mp (by simpa [v2] using hodd)
      omega
    · have htail := syracuse_iterate_odd_pos n hn_odd hn_pos 1
      have htail_f : syracuseFunc n % 2 = 1 := by simpa [Nat.iterate] using htail.1
      have htail_p : 0 < syracuseFunc n := by simpa [Nat.iterate] using htail.2
      exact ih (syracuseFunc n) htail_f htail_p d hd


theorem syracuse_cycle_defect_pos (n : ℕ) (k : ℕ) (hcyc : Nat.iterate syracuseFunc k n = n)
    (hn_odd : n % 2 = 1) (hn_pos : n > 0) (hk : 0 < k) :
    (3 : ℤ)^k < (2 : ℤ)^(orbitValuationWord n k).sum := by
  have hce := syracuse_cycle_equation n k hcyc
  have hne : orbitValuationWord n k ≠ [] := by
    rcases k with _ | k'
    · exact absurd hk (by omega)
    · simp [orbitValuationWord]
  have hCpos : 0 < wordC (orbitValuationWord n k) :=
    wordC_pos (orbitValuationWord n k) hne (orbitValuationWord_digits_ge_one n hn_odd hn_pos k)
  have hnZ : (0 : ℤ) < n := by omega
  have hce' : (n : ℤ) * ((2 : ℤ)^(orbitValuationWord n k).sum - (3:ℤ)^k) = wordC (orbitValuationWord n k) := hce
  have hprod : 0 < (n : ℤ) * ((2 : ℤ)^(orbitValuationWord n k).sum - (3:ℤ)^k) := by
    rw [hce']; exact hCpos
  have hdpos : 0 < (2 : ℤ)^(orbitValuationWord n k).sum - (3:ℤ)^k := by
    by_cases hle : (2 : ℤ)^(orbitValuationWord n k).sum - (3:ℤ)^k ≤ 0
    · have hnle : 0 ≤ (n : ℤ) := by omega
      have hprod_le : (n : ℤ) * ((2 : ℤ)^(orbitValuationWord n k).sum - (3:ℤ)^k) ≤ 0 := by
        exact Int.mul_nonpos_of_nonneg_of_nonpos hnle hle
      omega
    · omega
  omega


theorem minimal_step_valuation (x : ℕ) (hx2 : 2 < x) (hx_odd : x % 2 = 1)
    (hmin : x ≤ syracuseFunc x) :
    v2 (3 * x + 1) = 1 := by
  let v := v2 (3 * x + 1)
  have hxmul : x * 2 ^ v ≤ 3 * x + 1 := by
    have hsyr : syracuseFunc x = (3 * x + 1) / 2 ^ v := by
      unfold syracuseFunc
      rfl
    have hdiv : 2 ^ v ∣ 3 * x + 1 := by
      exact (pow_v2_dvd (3 * x + 1))
    have hmul : (3 * x + 1) / 2 ^ v * 2 ^ v = 3 * x + 1 := Nat.div_mul_cancel hdiv
    have hxle : x ≤ (3 * x + 1) / 2 ^ v := by
      rw [← hsyr]
      exact hmin
    have h1 : x * 2 ^ v ≤ (3 * x + 1) / 2 ^ v * 2 ^ v := Nat.mul_le_mul_right _ hxle
    simpa [hmul] using h1
  have hv1 : 1 ≤ v := by
    have hodd : 2 ∣ 3 * x + 1 := by
      have hmod : (3 * x + 1) % 2 = 0 := by omega
      exact Nat.dvd_of_mod_eq_zero hmod
    have hne0 : 3 * x + 1 ≠ 0 := by omega
    have : 1 ≤ v := by
      exact (v2_dvd_iff_le (3 * x + 1) hne0 1).mp (by simpa [v2, v] using hodd)
    omega
  have hcase : (2 : ℕ)^v ≤ 3 ∨ 4 ≤ (2 : ℕ)^v := by omega
  have hv_le_1 : v ≤ 1 := by
    rcases hcase with hv3 | hv4
    · by_contra hnot
      have hvge : 2 ≤ v := by omega
      have hge4 : (2 : ℕ)^2 ≤ (2 : ℕ)^v := Nat.pow_le_pow_right (by decide) hvge
      have h4 : (2 : ℕ)^2 = 4 := by decide
      omega
    · have : x * 4 ≤ 3 * x + 1 := by
        calc x * 4 ≤ x * 2 ^ v := by exact Nat.mul_le_mul_left x hv4
          _ ≤ 3 * x + 1 := hxmul
      omega
  omega


theorem minimal_three_mod_four (x : ℕ) (hx2 : 2 < x) (hx_odd : x % 2 = 1)
    (hmin : x ≤ syracuseFunc x) :
    x % 4 = 3 := by
  have hv := minimal_step_valuation x hx2 hx_odd hmin
  have hmod : (3 * x + 1) % 4 = 2 := by
    have h2dvd : 2 ∣ 3 * x + 1 := by
      have hdvd := pow_v2_dvd (3 * x + 1)
      have hv' : v2 (3 * x + 1) = 1 := by exact hv
      have h2 : (2 : ℕ)^1 = 2 := by decide
      rw [hv', h2] at hdvd
      exact hdvd
    have h4not : ¬ 4 ∣ 3 * x + 1 := by
      intro h4
      have hne0 : 3 * x + 1 ≠ 0 := by omega
      have : 2 ≤ v2 (3 * x + 1) := by
        exact (v2_dvd_iff_le (3 * x + 1) hne0 2).mp (by simpa [v2] using h4)
      omega
    have hmod2 : (3 * x + 1) % 2 = 0 := Nat.mod_eq_zero_of_dvd h2dvd
    omega
  have hxmod : x % 4 = 3 := by
    have hdm := Nat.div_add_mod x 4
    have hlt : x % 4 < 4 := Nat.mod_lt x (by decide)
    omega
  exact hxmod


theorem minimal_two_pow_form (x : ℕ) (hx4 : x % 4 = 3) :
    ∃ K : ℕ, 2 ≤ K ∧ ∃ q : ℕ, x = 2 ^ K * q - 1 := by
  refine ⟨2, by decide, ?_⟩
  refine ⟨x / 4 + 1, ?_⟩
  have hx : x = 4 * (x / 4) + 3 := by omega
  omega


theorem minimal_cycle_word_head (x : ℕ) (k : ℕ) (hx2 : 2 < x) (hx_odd : x % 2 = 1)
    (hmin : x ≤ syracuseFunc x) :
    (orbitValuationWord x (k + 1)).head? = some 1 := by
  rw [orbitValuationWord_cons]
  simp [minimal_step_valuation x hx2 hx_odd hmin]


theorem syracuse_cycle_wordTarget (n : ℕ) (J : ℕ) (hcyc : Nat.iterate syracuseFunc J n = n)
    (hn_odd : n % 2 = 1) (hn_pos : n > 0) (hJ : 0 < J) :
    extDw (orbitValuationWord n J) 0 ∣ wordTarget (orbitValuationWord n J)
      ∧ 0 < wordTarget (orbitValuationWord n J) := by
  have hce := syracuse_cycle_equation n J hcyc
  have hlen : (orbitValuationWord n J).length = J := orbitValuationWord_length n J
  have hce' : (n : ℤ) * extDw (orbitValuationWord n J) 0 = wordC (orbitValuationWord n J) := by
    simpa [extDw, hlen] using hce
  have hDpos : 0 < extDw (orbitValuationWord n J) 0 := by
    have hdef := syracuse_cycle_defect_pos n J hcyc hn_odd hn_pos hJ
    simpa [extDw, hlen] using hdef
  have hwt : wordTarget (orbitValuationWord n J)
      = wordC (orbitValuationWord n J) + extDw (orbitValuationWord n J) 0 := by
    unfold wordTarget extDw
    ring
  constructor
  · refine ⟨(n : ℤ) + 1, ?_⟩
    rw [hwt, ← hce']
    ring
  · rw [hwt]
    have hCpos : 0 < wordC (orbitValuationWord n J) := by
      have hne : orbitValuationWord n J ≠ [] := by
        rcases J with _ | J'
        · exact absurd hJ (by omega)
        · simp [orbitValuationWord]
      exact wordC_pos (orbitValuationWord n J) hne
        (orbitValuationWord_digits_ge_one n hn_odd hn_pos J)
    omega


def cycleClosureData (n : ℕ) (J : ℕ) : Prop :=
  let bs := orbitValuationWord n J
  bs ≠ [] ∧ (∀ d ∈ bs, 1 ≤ d) ∧ 0 < extDw bs 0
    ∧ extDw bs 0 ∣ wordTarget bs ∧ 0 < wordTarget bs

theorem syracuse_cycle_closure (n : ℕ) (J : ℕ) (hcyc : Nat.iterate syracuseFunc J n = n)
    (hn_odd : n % 2 = 1) (hn_pos : n > 0) (hJ : 0 < J) :
    cycleClosureData n J := by
  unfold cycleClosureData
  have hne : orbitValuationWord n J ≠ [] := by
    rcases J with _ | J'
    · exact absurd hJ (by omega)
    · simp [orbitValuationWord]
  have hge : ∀ d ∈ orbitValuationWord n J, 1 ≤ d :=
    orbitValuationWord_digits_ge_one n hn_odd hn_pos J
  have hDpos : 0 < extDw (orbitValuationWord n J) 0 := by
    have hdef := syracuse_cycle_defect_pos n J hcyc hn_odd hn_pos hJ
    simpa [extDw, orbitValuationWord_length n J] using hdef
  have hwt := syracuse_cycle_wordTarget n J hcyc hn_odd hn_pos hJ
  exact ⟨hne, hge, hDpos, hwt.1, hwt.2⟩


end Collatz
namespace Collatz
def ClosureData' (bs : List ℕ) (K : ℕ) : Prop := bs ≠ [] ∧ 1 ≤ K ∧ (∀ d ∈ bs, 1 ≤ d) ∧ 0 < extDw bs K ∧ (extDw bs K ∣ wordTarget bs) ∧ 0 < wordTarget bs
end Collatz





namespace Collatz


lemma pow_mul_oddPart (n : ℕ) (hn : n > 0) : n = 2 ^ v2 n * oddPart n := by
  have hdvd : 2 ^ v2 n ∣ n := pow_v2_dvd n
  have hop := oddPart_pos n hn
  have h1 := (Nat.div_mul_cancel hdvd).symm
  rw [hop]
  calc
    n = (n / 2 ^ v2 n) * 2 ^ v2 n := h1
    _ = 2 ^ v2 n * (n / 2 ^ v2 n) := by ring


lemma collatzSeq_one_mem (t : ℕ) : collatzSeq 1 t = 1 ∨ collatzSeq 1 t = 2 ∨ collatzSeq 1 t = 4 := by
  induction t with
  | zero => simp [collatzSeq]
  | succ t ih =>
    rcases ih with h | h | h
    · rw [collatzSeq_succ, h]
      right; right
      exact collatz_odd 1 (by decide : 1 % 2 = 1)
    · rw [collatzSeq_succ, h]
      left
      exact collatz_even 2 (by decide : 2 % 2 = 0)
    · rw [collatzSeq_succ, h]
      right; left
      exact collatz_even 4 (by decide : 4 % 2 = 0)


lemma cycle_contains_one_trivial (n k : ℕ) (hk : 0 < k)
    (hcyc : collatzSeq n k = n) (h1 : ∃ i, collatzSeq n i = 1) :
    n = 1 ∨ n = 2 ∨ n = 4 := by
  rcases h1 with ⟨i, hi⟩
  have hper_mul : ∀ t, collatzSeq n (k * t) = n := by
    intro t
    induction t with
    | zero => simp [collatzSeq]
    | succ t ih =>
      have h1' : k * (t + 1) = k * t + k := by ring
      rw [h1']
      rw [collatzSeq_add]
      rw [ih]
      exact hcyc
  let k' := k * (i + 1)
  have hcyc' : collatzSeq n k' = n := hper_mul (i + 1)
  have hik : i ≤ k' := by
    dsimp [k']
    have hle : i + 1 ≤ k * (i + 1) := by
      have hm := Nat.mul_le_mul (by omega : 1 ≤ k) (Nat.le_refl (i + 1))
      conv_lhs => rw [← Nat.one_mul (i + 1)]
      exact hm
    omega
  have hn' : n = collatzSeq 1 (k' - i) := by
    calc
      n = collatzSeq n k' := hcyc'.symm
      _ = collatzSeq n (i + (k' - i)) := by congr 1; omega
      _ = collatzSeq (collatzSeq n i) (k' - i) := by
        simpa [Nat.add_comm] using (collatzSeq_add n i (k' - i))
      _ = collatzSeq 1 (k' - i) := by rw [hi]
  rcases (collatzSeq_one_mem (k' - i)) with h | h | h
  · rw [← hn'] at h
    left
    exact h
  · rw [← hn'] at h
    right; left
    exact h
  · rw [← hn'] at h
    right; right
    exact h


lemma oddStepCount_mono (n : ℕ) (a b : ℕ) (hab : a ≤ b) :
    DescentCriterion.oddStepCount n a ≤ DescentCriterion.oddStepCount n b := by
  have hmono1 : ∀ t, DescentCriterion.oddStepCount n t ≤ DescentCriterion.oddStepCount n (t + 1) := by
    intro t
    have hdef : DescentCriterion.oddStepCount n (t + 1)
        = DescentCriterion.oddStepCount n t + (if (collatzSeq n t) % 2 = 1 then 1 else 0) := rfl
    rw [hdef]
    omega
  have hchain : ∀ d, DescentCriterion.oddStepCount n a ≤ DescentCriterion.oddStepCount n (a + d) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih2 =>
      have h1 := ih2
      have h2 := hmono1 (a + d)
      have h3 : a + (d + 1) = (a + d) + 1 := by omega
      rw [h3]
      omega
  have hd : b = a + (b - a) := by omega
  rw [hd]
  exact hchain (b - a)



def listMin (l : List ℕ) : ℕ :=
  match l with
  | [] => 0
  | a :: as => as.foldl min a

lemma foldl_min_mem (x : ℕ) (l : List ℕ) : List.foldl min x l ∈ x :: l := by
  induction l generalizing x with
  | nil => simp
  | cons a as ih =>
    simp [List.foldl_cons]
    have h := ih (min x a)
    by_cases hmin : List.foldl min (min x a) as = min x a
    · have hmin' : min x a = x ∨ min x a = a := by
        rcases le_total x a with h | h
        · exact Or.inl (min_eq_left h)
        · exact Or.inr (min_eq_right h)
      rcases hmin' with hxa | hxa
      · left; rw [hmin, hxa]
      · right; left; rw [hmin, hxa]
    · have hmem : List.foldl min (min x a) as ∈ as := by
        simpa [hmin] using h
      right; right; exact hmem

lemma foldl_min_le_init (x : ℕ) (l : List ℕ) : List.foldl min x l ≤ x := by
  induction l generalizing x with
  | nil => simp
  | cons a as ih =>
    simp [List.foldl_cons]
    exact Nat.le_trans (ih (min x a)) (min_le_left x a)

lemma foldl_min_le (x : ℕ) (l : List ℕ) (y : ℕ) (hy : y ∈ x :: l) :
    List.foldl min x l ≤ y := by
  induction l generalizing x with
  | nil =>
    simp [List.foldl_nil]
    have hyx : y = x := by simpa using hy
    rw [hyx]
  | cons a as ih =>
    simp [List.foldl_cons]
    by_cases hyx : y = x
    · rw [hyx]
      exact Nat.le_trans (foldl_min_le_init (min x a) as) (min_le_left x a)
    · by_cases hya : y = a
      · rw [hya]
        exact Nat.le_trans (foldl_min_le_init (min x a) as) (min_le_right x a)
      · have hyas : y ∈ as := by simpa [hyx, hya] using hy
        exact ih (min x a) (by right; exact hyas)

lemma listMin_mem (l : List ℕ) (hl : l ≠ []) : listMin l ∈ l := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a as => simpa [listMin] using foldl_min_mem a as

lemma listMin_le (l : List ℕ) (hl : l ≠ []) (y : ℕ) (hy : y ∈ l) :
    listMin l ≤ y := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a as => simpa [listMin] using foldl_min_le a as y hy


def orbitMin (o : ℕ) : ℕ → ℕ
  | 0 => o
  | k + 1 => min (orbitMin o k) (Nat.iterate syracuseFunc (k + 1) o)

lemma orbitMin_mem (o : ℕ) (k : ℕ) :
    ∃ i ≤ k, Nat.iterate syracuseFunc i o = orbitMin o k := by
  induction k with
  | zero => exact ⟨0, by omega, rfl⟩
  | succ k ih =>
    rcases ih with ⟨i, hi, heq⟩
    by_cases h : orbitMin o k ≤ Nat.iterate syracuseFunc (k + 1) o
    · refine ⟨i, by omega, ?_⟩
      have : orbitMin o (k + 1) = orbitMin o k := by
        rw [orbitMin, min_eq_left h]
      rw [this, heq]
    · refine ⟨k + 1, by omega, ?_⟩
      have : orbitMin o (k + 1) = Nat.iterate syracuseFunc (k + 1) o := by
        have hlt : Nat.iterate syracuseFunc (k + 1) o < orbitMin o k := lt_of_not_ge h
        exact min_eq_right (Nat.le_of_lt hlt)
      exact this.symm

lemma orbitMin_le (o : ℕ) (k y : ℕ)
    (hy : ∃ i ≤ k, Nat.iterate syracuseFunc i o = y) :
    orbitMin o k ≤ y := by
  induction k with
  | zero =>
    rcases hy with ⟨i, hi, heq⟩
    have hi0 : i = 0 := by omega
    rw [hi0] at heq
    simp [Function.iterate_zero] at heq
    simp [orbitMin, heq]
  | succ k ih =>
    rcases hy with ⟨i, hi, heq⟩
    by_cases hi' : i ≤ k
    · have hih : orbitMin o k ≤ y := ih ⟨i, hi', heq⟩
      exact Nat.le_trans (min_le_left (orbitMin o k) (Nat.iterate syracuseFunc (k + 1) o)) hih
    · have hi'' : i = k + 1 := by omega
      rw [hi''] at heq
      simp [orbitMin, heq, min_le_right (orbitMin o k) (Nat.iterate syracuseFunc (k + 1) o)]

theorem collatz_cycle_to_syracuse (n : ℕ) (hn : IsNonTrivialCycle n) :
    ∃ m J, m % 2 = 1 ∧ 1 < m ∧ m ≤ syracuseFunc m ∧ 0 < J
      ∧ Nat.iterate syracuseFunc J m = m := by
  rcases hn with ⟨hgt, hne2, hne4, k, hk0, hcyc⟩
  let o := oddPart n
  let J := DescentCriterion.oddStepCount n k
  have ho_odd : o % 2 = 1 := by
    dsimp [o]
    exact oddPart_odd n (by omega : 0 < n)
  have ho_pos : 0 < o := by
    dsimp [o]
    have hop := oddPart_pos n (by omega : 0 < n)
    rw [hop]
    have hle : 2 ^ v2 n ≤ n := Nat.le_of_dvd (by omega : 0 < n) (pow_v2_dvd n)
    exact Nat.div_pos hle (Nat.pow_pos (by decide : 0 < 2))
  have hper : Nat.iterate syracuseFunc J o = o := by
    dsimp [J, o]
    have hio := DescentCriterion.iterate_oddpart_collatzSeq n k
    rw [hcyc] at hio
    exact hio
  have hJ : 0 < J := by
    by_cases hJ0 : J = 0
    · exfalso
      have hJ0 : J = 0 := by omega
      have hcnt0 : DescentCriterion.oddStepCount n k = 0 := by dsimp [J] at hJ0; exact hJ0
      have hall_even : ∀ i, i < k → (collatzSeq n i) % 2 = 0 := by
        intro i hi
        have hmono : DescentCriterion.oddStepCount n (i + 1) ≤ DescentCriterion.oddStepCount n k := oddStepCount_mono n (i + 1) k (by omega)
        have hcnt1 : DescentCriterion.oddStepCount n (i + 1) = 0 := by omega
        have hdef : DescentCriterion.oddStepCount n (i + 1)
            = DescentCriterion.oddStepCount n i + (if (collatzSeq n i) % 2 = 1 then 1 else 0) := rfl
        rw [hdef] at hcnt1
        have hnotodd : (collatzSeq n i) % 2 ≠ 1 := by
          intro hodd
          have : (if (collatzSeq n i) % 2 = 1 then 1 else 0) = 1 := by simp [hodd]
          omega
        have h1 : (collatzSeq n i) % 2 ≠ 1 := by
          intro h1'
          exact hnotodd h1'
        omega
      have hstep : ∀ i, i < k → collatzSeq n (i + 1) < collatzSeq n i := by
        intro i hi
        have he := hall_even i hi
        have hpos : 0 < collatzSeq n i := collatzSeq_pos n i (by omega : 0 < n)
        rw [collatzSeq_succ]
        rw [collatz_even (collatzSeq n i) he]
        exact div_two_lt (collatzSeq n i) hpos he
      have hle : ∀ i, i ≤ k → collatzSeq n i ≤ n := by
        intro i hi
        induction i with
        | zero => simp [collatzSeq]
        | succ i ih2 =>
          have hi_lt : i < k := by omega
          have hs2 := hstep i hi_lt
          have hprev := ih2 (by omega)
          omega
      have hlt_k : collatzSeq n k < n := by
        have hk1 : 1 ≤ k := by omega
        have hs := hstep (k - 1) (by omega)
        have hkidx : (k - 1) + 1 = k := by omega
        rw [hkidx] at hs
        have hprev_le := hle (k - 1) (by omega)
        omega
      omega
    · omega
  let m := orbitMin o (J - 1)
  have hm_mem : ∃ i < J, Nat.iterate syracuseFunc i o = m := by
    rcases orbitMin_mem o (J - 1) with ⟨i, hi, heq⟩
    exact ⟨i, by omega, heq⟩
  have hm_odd : m % 2 = 1 := by
    rcases hm_mem with ⟨i, hi, hm_eq⟩
    have hodd_i := (syracuse_iterate_odd_pos o ho_odd ho_pos i).1
    rw [← hm_eq]
    exact hodd_i
  have hm_pos : 0 < m := by
    rcases hm_mem with ⟨i, hi, hm_eq⟩
    have hpos_i := (syracuse_iterate_odd_pos o ho_odd ho_pos i).2
    rw [← hm_eq]
    exact hpos_i
  have hm_gt1 : 1 < m := by
    have hm_ne1 : m ≠ 1 := by
      intro hm1
      have h1_in_orbit : ∃ i, i < J ∧ Nat.iterate syracuseFunc i o = 1 := by
        rcases hm_mem with ⟨i, hi, hm_eq⟩
        exact ⟨i, hi, by rw [hm_eq, hm1]⟩
      have ho1 : o = 1 := by
        rcases h1_in_orbit with ⟨i, hiJ, hi1⟩
        have hs1 : syracuseFunc 1 = 1 := by
          unfold syracuseFunc
          have hv : v2 4 = 2 := by
            rw [show 4 = 2 ^ 2 from by decide]
            exact v2_pow_two 2
          rw [hv]
          decide
        have hfix : Nat.iterate syracuseFunc (J - i) 1 = 1 := by
          induction (J - i) with
          | zero => rfl
          | succ t ih2 =>
            rw [Function.iterate_succ_apply]
            rw [hs1]
            exact ih2
        have hsum : (J - i) + i = J := Nat.sub_add_cancel (Nat.le_of_lt hiJ)
        have hstep : Nat.iterate syracuseFunc (J - i) (Nat.iterate syracuseFunc i o) = o := by
          have h := Function.iterate_add_apply syracuseFunc (J - i) i o
          rw [hsum] at h
          rw [hper] at h
          exact h.symm
        rw [hi1] at hstep
        rw [hfix] at hstep
        exact hstep.symm
      have hn2 : n = 2 ^ v2 n := by
        have h := pow_mul_oddPart n (Nat.lt_trans (by decide : 0 < 1) hgt)
        have hodd : oddPart n = 1 := ho1
        rw [hodd, Nat.mul_one] at h
        exact h
      have hreach : collatzSeq n (v2 n) = 1 := by
        nth_rewrite 1 [hn2]
        exact collatzSeq_pow_two_eq_one (v2 n)
      have htriv := cycle_contains_one_trivial n k hk0 hcyc ⟨v2 n, hreach⟩
      rcases htriv with h1' | h2' | h4'
      · exact absurd h1' (Nat.ne_of_gt hgt)
      · exact absurd h2' hne2
      · exact absurd h4' hne4
    have h1 : 1 ≤ m := Nat.succ_le_of_lt hm_pos
    exact Nat.lt_of_le_of_ne h1 (Ne.symm hm_ne1)
  have hm_le : m ≤ syracuseFunc m := by
    rcases hm_mem with ⟨i, hi, hm_eq⟩
    have hnext : syracuseFunc m = Nat.iterate syracuseFunc (i + 1) o := by
      rw [← hm_eq]
      exact (Function.iterate_succ_apply' syracuseFunc i o).symm
    by_cases hlt : i + 1 < J
    · rw [hnext]
      exact orbitMin_le o (J - 1) (Nat.iterate syracuseFunc (i + 1) o) ⟨i + 1, by omega, rfl⟩
    · have hJeq : i + 1 = J := by omega
      rw [hnext, hJeq, hper]
      exact orbitMin_le o (J - 1) o ⟨0, by omega, rfl⟩
  have hper_m : Nat.iterate syracuseFunc J m = m := by
    rcases hm_mem with ⟨i, hi, hm_eq⟩
    rw [← hm_eq]
    have h1 : Nat.iterate syracuseFunc J (Nat.iterate syracuseFunc i o)
        = Nat.iterate syracuseFunc (J + i) o := by
      rw [← Function.iterate_add_apply]
    rw [h1]
    have h2 : Nat.iterate syracuseFunc (J + i) o = Nat.iterate syracuseFunc i o := by
      have h3 : Nat.iterate syracuseFunc (J + i) o = Nat.iterate syracuseFunc (i + J) o := by
        congr 1
        omega
      rw [h3]
      rw [Function.iterate_add_apply]
      rw [hper]
    exact h2
  exact ⟨m, J, hm_odd, hm_gt1, hm_le, hJ, hper_m⟩


end Collatz


open Collatz

namespace H1Direct

open CollatzConjecture

lemma collatz_eq_siteStep : collatz = CollatzConjecture.collatzStep := by
  funext n
  unfold collatz CollatzConjecture.collatzStep
  by_cases h : Even n
  · have h2 : n % 2 = 0 := Nat.even_iff.mp h
    simp [h, h2]
  · have h2 : n % 2 ≠ 0 := fun hh => h (Nat.even_iff.mpr hh)
    simp [h, h2]

lemma collatzSeq_eq_iterate (n k : ℕ) : collatzSeq n k = collatz^[k] n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [collatzSeq_succ n k]
    rw [ih n]
    rw [Function.iterate_succ_apply']

lemma orbitValuationWord_getLast (n J : ℕ) (hJ : 0 < J) :
    (orbitValuationWord n J).getLast? = some (v2 (3 * Nat.iterate syracuseFunc (J - 1) n + 1)) := by
  cases J with
  | zero => exact absurd hJ (by decide : ¬ (0 < 0))
  | succ J' =>
    rw [orbitValuationWord]
    rw [Nat.succ_sub_one J']
    rw [List.getLast?_append_of_ne_nil _ (by simp)]
    rw [List.getLast?_singleton]

lemma word_ends_in_one (m J : ℕ) (hm_odd : m % 2 = 1) (hm2 : 2 < m)
    (hm_min : m ≤ syracuseFunc m) (hm_cyc : Nat.iterate syracuseFunc J m = m) (hJ : 0 < J) :
    (orbitValuationWord (syracuseFunc m) J).getLast? = some 1 := by
  rw [orbitValuationWord_getLast _ _ hJ]
  have hiter : Nat.iterate syracuseFunc (J - 1) (syracuseFunc m) = m := by
    calc Nat.iterate syracuseFunc (J - 1) (syracuseFunc m)
        = Nat.iterate syracuseFunc ((J - 1) + 1) m :=
          (Function.iterate_succ_apply syracuseFunc (J - 1) m).symm
      _ = Nat.iterate syracuseFunc J m := by rw [show (J - 1) + 1 = J by omega]
      _ = m := hm_cyc
  rw [hiter]
  rw [minimal_step_valuation m hm2 hm_odd hm_min]

theorem H1_direct (n k : ℕ) (hn : 0 < n) (hk : 0 < k)
    (hcyc : collatzStep^[k] n = n) (hn1 : n ≠ 1) (hn2 : n ≠ 2) (hn4 : n ≠ 4) :
    ∃ bs : List ℕ, bs ≠ [] ∧ (∀ d ∈ bs, 1 ≤ d) ∧ 0 < extDw bs 1 ∧ extDw bs 1 ∣ wordC (bs ++ [1]) := by
  have hcyc' : collatzSeq n k = n := by
    rw [collatzSeq_eq_iterate, collatz_eq_siteStep]
    exact hcyc
  have hnt : IsNonTrivialCycle n := by
    refine ⟨?_, hn2, hn4, k, hk, hcyc'⟩
    exact Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hn) (Ne.symm hn1)
  obtain ⟨m, J, hm_odd, hm_gt, hm_min, hJ, hm_cyc⟩ := collatz_cycle_to_syracuse n hnt
  have hm2 : 2 < m := by
    have h2le : 2 ≤ m := Nat.succ_le_of_lt hm_gt
    have h2ne : m ≠ 2 := by
      intro h
      rw [h] at hm_odd
      exact (by decide : ¬ (2 % 2 = 1)) hm_odd
    exact Nat.lt_of_le_of_ne h2le (Ne.symm h2ne)
  let y := syracuseFunc m
  have hy_odd : y % 2 = 1 := by
    have := (syracuse_iterate_odd_pos m hm_odd (Nat.lt_trans (by decide : 0 < 1) hm_gt) 1).1
    simpa [y, Nat.iterate] using this
  have hy_pos : 0 < y := by
    have := (syracuse_iterate_odd_pos m hm_odd (Nat.lt_trans (by decide : 0 < 1) hm_gt) 1).2
    simpa [y, Nat.iterate] using this
  have hy_cyc : Nat.iterate syracuseFunc J y = y := by
    have h := congrArg syracuseFunc hm_cyc
    have h2 : syracuseFunc (Nat.iterate syracuseFunc J m) = Nat.iterate syracuseFunc J (syracuseFunc m) := by
      calc syracuseFunc (Nat.iterate syracuseFunc J m)
          = Nat.iterate syracuseFunc (J + 1) m :=
            (Function.iterate_succ_apply' syracuseFunc J m).symm
        _ = Nat.iterate syracuseFunc J (syracuseFunc m) :=
            Function.iterate_succ_apply syracuseFunc J m
    rw [h2] at h
    simpa [y] using h
  have hclos := syracuse_cycle_closure y J hy_cyc hy_odd hy_pos hJ
  dsimp [cycleClosureData] at hclos
  obtain ⟨hBne, hBge, hBDpos, hBdvd, _hBpos⟩ := hclos
  let B := orbitValuationWord y J
  have hBDpos' : 0 < extDw B 0 := by simpa [B] using hBDpos
  have hBdvd' : extDw B 0 ∣ wordTarget B := by simpa [B] using hBdvd
  have hBge' : ∀ d ∈ B, 1 ≤ d := by simpa [B] using hBge
  have hBne' : B ≠ [] := by simpa [B] using hBne
  have hlast : B.getLast? = some 1 := by
    dsimp [B]
    exact word_ends_in_one m J hm_odd hm2 hm_min hm_cyc hJ
  have hget : B.getLast hBne' = 1 := by
    have h := hlast
    rw [List.getLast?_eq_some_getLast hBne'] at h
    exact Option.some.inj h
  have hB_eq : B = B.dropLast ++ [1] := by
    have h := List.dropLast_append_getLast hBne'
    rw [hget] at h
    exact h.symm
  let bs := B.dropLast
  have hbs_eq : bs ++ [1] = B := by
    rw [← hB_eq]
  refine ⟨bs, ?_, ?_, ?_, ?_⟩
  · intro hbs
    have hB_one : B = [1] := by
      rw [← hbs_eq, hbs]
      rfl
    have hnot : ¬ (0 < extDw B 0) := by
      rw [hB_one]
      decide
    exact hnot hBDpos' 
  · intro d hd
    have hdB : d ∈ B := by
      rw [← hbs_eq]
      exact List.mem_append_left _ hd
    exact hBge' d hdB
  · have hD_eq : extDw bs 1 = extDw B 0 := by
      rw [← hbs_eq]
      simp [extDw, List.sum_append, List.length_append]
    rw [hD_eq]
    exact hBDpos'
  · have hD_eq : extDw bs 1 = extDw B 0 := by
      rw [← hbs_eq]
      simp [extDw, List.sum_append, List.length_append]
    have hC_eq : wordC (bs ++ [1]) = wordC B := by rw [hbs_eq]
    rw [hC_eq, hD_eq]
    have hwt : wordTarget B = wordC B + extDw B 0 := by
      unfold wordTarget extDw
      ring
    have hdvdC : extDw B 0 ∣ wordC B := by
      have h1 : extDw B 0 ∣ wordTarget B := hBdvd'
      have h2 : extDw B 0 ∣ wordTarget B - extDw B 0 := dvd_sub h1 dvd_rfl
      rw [hwt] at h2
      simpa using h2
    exact hdvdC


end H1Direct

open Collatz in
lemma foldC_eq_wordC (bs : List ℕ) :
    (List.foldr (fun b (p : ℕ × ℤ) => (p.1 + 1, (3 : ℤ) ^ p.1 + (2 : ℤ) ^ b * p.2))
      ((0 : ℕ), (0 : ℤ)) bs).2 = wordC bs := by
  have h : ∀ bs : List ℕ,
      (List.foldr (fun b (p : ℕ × ℤ) => (p.1 + 1, (3 : ℤ) ^ p.1 + (2 : ℤ) ^ b * p.2))
        ((0 : ℕ), (0 : ℤ)) bs) = (bs.length, wordC bs) := by
    intro bs
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      simp [List.foldr, ih, wordC_cons]
  exact congrArg Prod.snd (h bs)

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2.H1 := by
  intro n k hn hk hcyc hn1 hn2 hn4
  obtain ⟨bs, hne, hge, hD, hdvd⟩ := H1Direct.H1_direct n k hn hk hcyc hn1 hn2 hn4
  refine ⟨bs, hne, hge, ?_, ?_⟩
  · simpa [Collatz.extDw] using hD
  · show (2 ^ (bs.sum + 1) - 3 ^ (bs.length + 1) : ℤ) ∣
      (List.foldr (fun b (p : ℕ × ℤ) => (p.1 + 1, (3 : ℤ) ^ p.1 + (2 : ℤ) ^ b * p.2))
        ((0 : ℕ), (0 : ℤ)) (bs ++ [1])).2
    rw [foldC_eq_wordC (bs ++ [1])]
    exact hdvd




















































































































































