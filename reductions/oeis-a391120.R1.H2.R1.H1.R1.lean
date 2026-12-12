import OMAReductions.R_oeis_a391120_R1_H2_R1
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log

/-!
# The first nonzero block in powers of a base ending in 1

Reduction of oeis-a391120.R1.H2.R1.H1. Credit: @caolvchong218.
The parent reduction by @josephabickel provides the digit-position lemma.
For the 12 original nontrivial suffixes a fourth-digit test leaves only
49 of 120 lifts. In particular no lift of 121 survives.
For n = 1 + 10^t m with t ≥ 3, the entire next t-digit block is that
of k*m modulo 10^t. In addition, if 10^t > 126*m^4, then some power with
k ≤ 10 has a 9. Indeed a 117-interval certificate finds a 9 in
choose(k,i)*m^i for some i ≤ 4. No carry reaches that block.
A second cover of 103 intervals also gives k ≤ 11 as soon as
10^t > 165*m^3. Fourteen intervals use a leading digit of the full
power instead of a coefficient. The padded endpoint accounts for the
extra 1 in the base. The two hypotheses concern only the cases left by these tests.
-/

namespace OMA.R_oeis_a391120_R1_H2_R1_H1_R1

open OMA.R_oeis_a391120_R1_H2_R1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
lemma fourth_digit :
    ∀ r : Fin 1000,
      r.val ∈ ([21, 51, 121, 201, 241, 251, 401, 421, 441, 451, 461, 481] : List ℕ) →
      ∀ j : Fin 10,
      let s := r.val + 1000 * j.val
      s ∈ ([51, 201, 241, 401, 421, 451, 461, 481, 1241, 1251,
        1451, 1481, 2021, 2421, 2441, 2461, 3051, 3241, 3401, 3461, 3481,
        4021, 4051, 4421, 4441, 4451, 4461, 5051, 5201, 5241, 5421, 5461,
        6021, 6241, 6251, 6441, 6451, 6481, 7241, 7251, 7461, 8021, 8051,
        8241, 8401, 8421, 8441, 8461, 8481] : List ℕ) ∨
      ∃ k : Fin 12, (s ^ k.val % 10000 / 1000) % 10 = 9 := by
  decide +kernel

/-- Short initial strings of zeros after the units place. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < n →
    n % 10000 ∈ ([51, 201, 241, 401, 421, 451, 461, 481, 1241, 1251,
      1451, 1481, 2021, 2421, 2441, 2461, 3051, 3241, 3401, 3461, 3481,
      4021, 4051, 4421, 4441, 4451, 4461, 5051, 5201, 5241, 5421, 5461,
      6021, 6241, 6251, 6441, 6451, 6481, 7241, 7251, 7461, 8021, 8051,
      8241, 8401, 8421, 8441, 8461, 8481] : List ℕ) →
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k)

/-- Long initial strings, restricted by every digit of the linear block. -/
def H2 : Prop :=
  ∀ t m : ℕ, 3 ≤ t → 0 < m → ¬ 10 ∣ m → 10 ^ t ≤ 126 * m ^ 4 → 10 ^ t ≤ 165 * m ^ 3 →
    (∀ k : ℕ, k ≤ 11 → ∀ i : ℕ, i < t → k * m / 10 ^ i % 10 ≠ 9) →
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 ((1 + 10 ^ t * m) ^ k)

lemma short_case (short : H1) (n : ℕ) (hn : 2 < n)
    (hr : n % 1000 ∈ ([21, 51, 121, 201, 241, 251, 401, 421, 441, 451, 461, 481] : List ℕ)) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k) := by
  have hc := fourth_digit ⟨n % 1000, by omega⟩ hr ⟨n % 10000 / 1000, by omega⟩
  dsimp only at hc
  rw [show n % 1000 + 1000 * (n % 10000 / 1000) = n % 10000 by omega] at hc
  rcases hc with hl | ⟨k, hk⟩
  · exact short n hn hl
  · refine ⟨k.val, Nat.lt_succ_iff.mp k.isLt, digit_at _ 3 ?_⟩
    rw [← Nat.pow_mod] at hk
    change n ^ k.val / 1000 % 10 = 9
    omega

/-- Expansion with the quadratic remainder left as a natural multiple. -/
lemma trailing_expansion (a m k : ℕ) :
    ∃ q : ℕ, (1 + a * m) ^ k = 1 + a * (k * m + a * q) := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨q + k * m * m + a * q * m, ?_⟩
    rw [pow_succ, hq]
    ring

/-- Arbitrarily many low decimal digits of the first-order coefficient are exact. -/
lemma trailing_projection (m t k s : ℕ) (ht : 1 ≤ t) (hs : s ≤ t) :
    ((1 + 10 ^ t * m) ^ k / 10 ^ t) % 10 ^ s = (k * m) % 10 ^ s := by
  have ha : 1 < (10 : ℕ) ^ t :=
    by
      obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
      rw [pow_succ]
      have : 0 < 10 ^ s := Nat.pow_pos (by decide)
      omega
  have hd : (10 : ℕ) ^ s ∣ 10 ^ t := pow_dvd_pow _ hs
  obtain ⟨q, hq⟩ := trailing_expansion (10 ^ t) m k
  rw [hq, Nat.add_mul_div_left _ _ (by omega : 0 < (10 : ℕ) ^ t),
    Nat.div_eq_of_lt ha, zero_add]
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hd q),
    add_zero, Nat.mod_mod]

lemma trailing_transfer (m t k i : ℕ) (hi : i < t)
    (h : (k * m / 10 ^ i) % 10 = 9) :
    9 ∈ Nat.digits 10 ((1 + 10 ^ t * m) ^ k) := by
  apply digit_at _ (t + i)
  have hp := trailing_projection m t k (i + 1) (by omega) hi
  have hc := congrArg (fun z : ℕ => z / 10 ^ i) hp
  rw [pow_add, ← Nat.div_div_eq_div_mul]
  simpa only [pow_succ, Nat.mod_mul_right_div_self, h] using hc

/-- A decimal prefix ending in nine forces a nine in the unscaled integer. -/
lemma scaled_nine (a b p x : Nat) (hp : p % 10 = 9)
    (hl : p * 10 ^ a ≤ x * 10 ^ b) (hu : x * 10 ^ b < (p + 1) * 10 ^ a) :
    ∃ j : Nat, x / 10 ^ j % 10 = 9 := by
  have hx := Nat.div_eq_of_lt_le hl hu
  by_cases h : b ≤ a
  · have ha : 10 ^ a = 10 ^ (a - b) * 10 ^ b := by
      rw [← Nat.pow_add, Nat.sub_add_cancel h]
    rw [ha, Nat.mul_div_mul_right _ _ (Nat.pow_pos (by decide))] at hx
    exact ⟨a - b, by rw [hx, hp]⟩
  · have hb : 10 ^ b = (10 ^ (b - a - 1) * 10) * 10 ^ a := by
      rw [← Nat.pow_succ, ← Nat.pow_add, show (b - a - 1).succ + a = b by omega]
    rw [hb, ← Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.pow_pos (by decide)),
      ← Nat.mul_assoc] at hx
    rw [← hx, Nat.mul_mod_left] at hp
    exact Nat.noConfusion hp

/-- A nine inside the i-th block of t digits is a nine in the original integer. -/
lemma block_lift (x t i j : Nat)
    (h : x / 10 ^ (t * i) % 10 ^ t / 10 ^ j % 10 = 9) :
    x / 10 ^ (t * i + j) % 10 = 9 := by
  have hj : j < t := by
    by_cases hle : t ≤ j
    · have hlt : x / 10 ^ (t * i) % 10 ^ t < 10 ^ j :=
        Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide)))
          (Nat.pow_le_pow_right (by decide) hle)
      rw [Nat.div_eq_of_lt hlt] at h
      exact Nat.noConfusion h
    · exact Nat.lt_of_not_ge hle
  have hd : 10 ^ j * 10 ∣ 10 ^ t := by
    rw [← Nat.pow_succ]
    exact Nat.pow_dvd_pow 10 hj
  have he := congrArg (fun z : Nat => z / 10 ^ j)
    (Nat.mod_mod_of_dvd (x / 10 ^ (t * i)) hd)
  simp only [Nat.mod_mul_right_div_self] at he
  rw [Nat.pow_add, ← Nat.div_div_eq_div_mul]
  exact he.symm.trans h

/- A cover of [1,10) using only integer endpoint comparisons.
A row (b,k,i,p,q) extends coverage from a to b when C(k,i) y^i
has prefix p (ending in 9) throughout a ≤ y < b. The scale is 100000.
The induction keeps the left endpoint at or below a hypothetical exception. -/
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
lemma mantissa_table (x z : ℕ) (hx : z ≤ x) (hx' : x < 10 * z) :
    ∃ k i p q : ℕ, k ≤ 10 ∧ i ≤ k ∧ i ≤ 4 ∧ (i = 4 → k ≤ 9) ∧ p % 10 = 9 ∧
      p * 10 ^ q * z ^ i ≤ k.choose i * (x * 100000) ^ i ∧
      k.choose i * (x * 100000) ^ i < (p + 1) * 10 ^ q * z ^ i := by
  let advance (a : ℕ) (row : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
    let (b, k, i, p, q) := row
    if k ≤ 10 ∧ 0 < i ∧ i ≤ k ∧ i ≤ 4 ∧ (i = 4 → k ≤ 9) ∧ p % 10 = 9 ∧
        p * 10 ^ q ≤ k.choose i * a ^ i ∧ k.choose i * b ^ i ≤ (p+1) * 10 ^ q
    then b else a
  have full : ∃ rows : List (ℕ × ℕ × ℕ × ℕ × ℕ), rows.foldl advance 100000 = 1000000 := by
    refine ⟨[
      (111111, 9, 1, 9, 5),
      (112244, 9, 4, 19, 21),
      (112624, 7, 3, 49, 15),
      (125000, 8, 1, 9, 5),
      (129099, 4, 2, 9, 10),
      (142857, 7, 1, 9, 5),
      (149071, 10, 2, 9, 11),
      (150000, 1, 1, 149, 3),
      (166666, 6, 1, 9, 5),
      (170997, 6, 3, 9, 16),
      (173205, 2, 2, 29, 9),
      (175000, 4, 1, 69, 4),
      (182574, 3, 2, 9, 10),
      (200000, 5, 1, 9, 5),
      (202740, 10, 3, 9, 17),
      (204652, 7, 3, 29, 16),
      (205000, 2, 1, 409, 3),
      (205480, 10, 2, 189, 10),
      (205976, 5, 4, 89, 20),
      (210818, 10, 2, 19, 11),
      (218217, 7, 2, 9, 11),
      (222222, 9, 1, 19, 5),
      (228335, 9, 3, 9, 17),
      (250000, 4, 1, 9, 5),
      (258198, 6, 2, 9, 11),
      (261378, 8, 3, 9, 17),
      (267261, 8, 2, 19, 11),
      (271441, 3, 3, 19, 15),
      (285714, 7, 1, 19, 5),
      (292401, 4, 3, 9, 16),
      (300000, 1, 1, 29, 4),
      (333333, 3, 1, 9, 5),
      (333650, 7, 3, 129, 16),
      (333750, 8, 1, 2669, 3),
      (333809, 7, 2, 2339, 9),
      (334000, 5, 1, 1669, 3),
      (334716, 4, 3, 149, 15),
      (335000, 2, 1, 669, 3),
      (335036, 4, 4, 1259, 19),
      (335070, 9, 3, 3159, 15),
      (335479, 6, 4, 189, 21),
      (335689, 9, 4, 159, 22),
      (339808, 6, 4, 19, 22),
      (345720, 8, 4, 9, 23),
      (350000, 2, 1, 69, 4),
      (350425, 9, 4, 189, 22),
      (350436, 8, 3, 2409, 15),
      (354948, 9, 4, 19, 23),
      (355689, 6, 3, 89, 16),
      (355902, 3, 2, 379, 9),
      (368403, 6, 3, 9, 17),
      (376060, 5, 4, 9, 22),
      (377964, 7, 2, 29, 11),
      (378000, 1, 1, 3779, 2),
      (380000, 5, 1, 189, 4),
      (400000, 5, 1, 19, 5),
      (408248, 4, 2, 9, 11),
      (411133, 7, 4, 9, 23),
      (412310, 2, 2, 169, 9),
      (414913, 8, 3, 39, 17),
      (428571, 7, 1, 29, 5),
      (436790, 10, 3, 9, 18),
      (447213, 2, 2, 19, 10),
      (450000, 2, 1, 89, 4),
      (500000, 2, 1, 9, 5),
      (527046, 9, 2, 9, 12),
      (531329, 6, 3, 29, 17),
      (534522, 7, 2, 59, 11),
      (535000, 2, 1, 1069, 3),
      (535412, 6, 2, 429, 10),
      (535513, 8, 3, 859, 16),
      (537483, 10, 2, 129, 11),
      (541082, 7, 4, 29, 23),
      (550321, 10, 3, 19, 18),
      (577350, 3, 2, 9, 11),
      (597614, 8, 2, 9, 12),
      (604275, 6, 4, 19, 23),
      (614788, 8, 4, 9, 24),
      (629960, 4, 3, 9, 17),
      (632455, 2, 2, 39, 10),
      (633333, 3, 1, 189, 4),
      (633539, 7, 3, 889, 16),
      (666666, 3, 1, 19, 5),
      (690065, 7, 2, 9, 12),
      (700000, 1, 1, 69, 4),
      (714285, 7, 1, 49, 5),
      (731110, 7, 4, 9, 24),
      (750000, 4, 1, 29, 5),
      (750623, 9, 4, 39, 24),
      (752772, 3, 2, 169, 10),
      (753947, 7, 3, 149, 17),
      (755928, 7, 2, 119, 11),
      (757142, 7, 1, 529, 4),
      (759835, 6, 4, 49, 23),
      (760116, 10, 2, 259, 11),
      (760590, 3, 3, 439, 15),
      (760864, 9, 3, 369, 17),
      (760920, 2, 2, 5789, 8),
      (761000, 1, 1, 7609, 2),
      (761577, 2, 2, 579, 9),
      (762500, 8, 1, 609, 4),
      (763762, 9, 2, 209, 11),
      (766666, 3, 1, 229, 4),
      (793700, 6, 3, 9, 18),
      (816496, 6, 2, 9, 12),
      (829826, 7, 3, 19, 18),
      (845154, 8, 2, 19, 12),
      (857142, 7, 1, 59, 5),
      (857261, 3, 3, 629, 15),
      (858363, 7, 4, 189, 23),
      (860000, 5, 1, 429, 4),
      (869441, 7, 4, 19, 24),
      (875000, 8, 1, 69, 5),
      (880111, 5, 4, 29, 23),
      (888888, 9, 1, 79, 5),
      (903602, 6, 4, 9, 24),
      (1000000, 1, 1, 9, 5)], ?_⟩
    unfold advance
    decide +kernel
  by_contra hbad
  have step (a : ℕ) (row : ℕ × ℕ × ℕ × ℕ × ℕ) (ha : a * z ≤ x * 100000) :
      advance a row * z ≤ x * 100000 := by
    obtain ⟨b, k, i, p, q⟩ := row
    dsimp only [advance]
    split
    · rename_i h
      obtain ⟨hk, hi, hik, hi4, hk4, hp, hl, hu⟩ := h
      by_contra! hb
      apply hbad
      refine ⟨k, i, p, q, hk, hik, hi4, hk4, hp, ?_, ?_⟩
      · calc
          p * 10 ^ q * z ^ i ≤ k.choose i * a ^ i * z ^ i := Nat.mul_le_mul_right _ hl
          _ = k.choose i * (a * z) ^ i := by rw [mul_pow, Nat.mul_assoc]
          _ ≤ k.choose i * (x * 100000) ^ i :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _)
      · calc
          k.choose i * (x * 100000) ^ i < k.choose i * (b * z) ^ i :=
            Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hb hi.ne') (Nat.choose_pos hik)
          _ = k.choose i * b ^ i * z ^ i := by rw [mul_pow, Nat.mul_assoc]
          _ ≤ (p + 1) * 10 ^ q * z ^ i := Nat.mul_le_mul_right _ hu
    · exact ha
  have extend (rows : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (a : ℕ)
      (ha : a * z ≤ x * 100000) : rows.foldl advance a * z ≤ x * 100000 := by
    induction rows generalizing a with
    | nil => exact ha
    | cons row rows ih => exact ih (advance a row) (step a row ha)
  obtain ⟨rows, he⟩ := full
  have hend := extend rows 100000 (by omega)
  rw [he] at hend
  omega

lemma coefficient_nine (m : ℕ) (hm : 0 < m) :
    ∃ k i j : ℕ, k ≤ 10 ∧ i ≤ k ∧ i ≤ 4 ∧ (i = 4 → k ≤ 9) ∧
      k.choose i * m ^ i / 10 ^ j % 10 = 9 := by
  let e := Nat.log 10 m
  have hlo : 10 ^ e ≤ m := Nat.pow_log_le_self 10 hm.ne'
  have hhi : m < 10 * 10 ^ e := by
    rw [← pow_succ']
    exact Nat.lt_pow_succ_log_self (by decide) m
  obtain ⟨k, i, p, q, hk, hik, hi4, hk4, hp, hl, hu⟩ := mantissa_table m (10^e) hlo hhi
  rw [mul_pow m, ← Nat.mul_assoc (k.choose i), ← pow_mul, Nat.mul_assoc p,
      ← pow_add, show (100000 : ℕ) = 10 ^ 5 by decide, ← pow_mul] at hl
  rw [mul_pow m, ← Nat.mul_assoc (k.choose i), ← pow_mul, Nat.mul_assoc (p + 1),
      ← pow_add, show (100000 : ℕ) = 10 ^ 5 by decide, ← pow_mul] at hu
  obtain ⟨j, hj⟩ := scaled_nine _ _ _ _ hp hl hu
  exact ⟨k, i, j, hk, hik, hi4, hk4, hj⟩

open Finset

lemma block_sum_shift (B n : ℕ) (f : ℕ → ℕ) :
    (∑ j ∈ range (n + 1), B ^ j * f j) =
      f 0 + B * ∑ j ∈ range n, B ^ j * f (j + 1) := by
  rw [sum_range_succ', pow_zero, one_mul, add_comm, mul_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [pow_succ', mul_assoc]

lemma block_sum_extract (B i n : ℕ) (f : ℕ → ℕ)
    (hi : i < n) (hf : ∀ j ≤ i, f j < B) :
    ((∑ j ∈ range n, B ^ j * f j) / B ^ i) % B = f i := by
  induction i generalizing n f with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [block_sum_shift, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (hf 0 le_rfl)]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      have h0 := hf 0 (Nat.zero_le _)
      have hB : 0 < B := by omega
      rw [block_sum_shift, pow_succ', ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt h0, zero_add]
      exact ih n (fun j => f (j + 1)) (by omega) (fun j hj => hf (j+1) (by omega))

lemma block_extract (B m k i : ℕ) (hB : 126 * m ^ 4 < B) (hm : 0 < m)
    (hk : k ≤ 10) (hi : i ≤ k) (hi4 : i ≤ 4) (hk4 : i = 4 → k ≤ 9) :
    ((1 + B * m) ^ k / B ^ i) % B = k.choose i * m ^ i := by
  have hexp : (1 + B * m) ^ k =
      ∑ j ∈ range (k + 1), B ^ j * (k.choose j * m ^ j) := by
    rw [add_comm, add_pow]
    apply sum_congr rfl
    intro j _
    rw [one_pow, mul_one, Nat.cast_id, mul_pow]
    ac_rfl
  rw [hexp]
  apply block_sum_extract B i (k + 1) (fun j => k.choose j * m ^ j) (by omega)
  intro j hj
  have hc : k.choose j ≤ 126 := by
    by_cases h : k ≤ 9
    · exact (Nat.choose_le_choose j h).trans ((Nat.choose_le_middle j 9).trans (by decide))
    · have hjs : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      have hk' : k = 10 := by omega
      subst k
      rcases hjs with rfl | rfl | rfl | rfl <;> decide
  exact lt_of_le_of_lt (Nat.mul_le_mul hc (Nat.pow_le_pow_right hm (hj.trans hi4))) hB

/-- A uniform bound for every positive m, independent of its decimal digits. -/
lemma separated_blocks (t m : ℕ) (hm : 0 < m) (hB : 126 * m ^ 4 < 10 ^ t) :
    ∃ k : ℕ, k ≤ 10 ∧ 9 ∈ Nat.digits 10 ((1 + 10 ^ t * m) ^ k) := by
  obtain ⟨k, i, j, hk, hik, hi4, hk4, hj⟩ := coefficient_nine m hm
  have he := block_extract (10 ^ t) m k i hB hm hk hik hi4 hk4
  rw [← pow_mul] at he
  refine ⟨k, hk, digit_at _ (t * i + j) (block_lift _ t i j ?_)⟩
  rw [he]
  exact hj

/- For small i the witness comes from a low binomial coefficient.
For the remaining intervals the full power is used. The right endpoint
is padded by a unit to absorb the displacement of the normalized base. -/
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
lemma cubic_window (x z n w : ℕ) (hx : z ≤ x) (hx' : x < 10 * z)
    (hL : ∀ a : ℕ, a * z ≤ x * 100000 → a * w ≤ n * 100000)
    (hU : ∀ b : ℕ, x * 100000 < b * z → n * 100000 < (b + 1) * w) :
    (∃ k i p q : ℕ, k ≤ 11 ∧ i ≤ k ∧ i ≤ 3 ∧ p % 10 = 9 ∧
      p * 10 ^ q * z ^ i ≤ k.choose i * (x * 100000) ^ i ∧
      k.choose i * (x * 100000) ^ i < (p + 1) * 10 ^ q * z ^ i) ∨
    (∃ k p q : ℕ, k ≤ 11 ∧ p % 10 = 9 ∧
      p * 10 ^ q * w ^ k ≤ (n * 100000) ^ k ∧
      (n * 100000) ^ k < (p+1) * 10 ^ q * w ^ k) := by
  let advance (a : ℕ) (row : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
    let (b, k, i, p, q) := row
    if k ≤ 11 ∧ 0 < i ∧ i ≤ k ∧ p % 10 = 9 ∧
        ((i ≤ 3 ∧ p * 10 ^ q ≤ k.choose i * a ^ i ∧ k.choose i * b ^ i ≤ (p+1) * 10 ^ q) ∨
         (p * 10 ^ q ≤ a ^ k ∧ (b+1) ^ k ≤ (p+1) * 10 ^ q))
    then b else a
  have full : ∃ rows : List (ℕ × ℕ × ℕ × ℕ × ℕ), rows.foldl advance 100000 = 1000000 := by
    refine ⟨[
      (111111, 9, 1, 9, 5),
      (111269, 7, 2, 259, 9),
      (112500, 8, 1, 89, 4),
      (125000, 8, 1, 9, 5),
      (129099, 4, 2, 9, 10),
      (142857, 7, 1, 9, 5),
      (149071, 10, 2, 9, 11),
      (150000, 1, 1, 149, 3),
      (166666, 6, 1, 9, 5),
      (170997, 6, 3, 9, 16),
      (173205, 2, 2, 29, 9),
      (181818, 11, 1, 19, 5),
      (200000, 5, 1, 9, 5),
      (202740, 10, 3, 9, 17),
      (204652, 7, 3, 29, 16),
      (205000, 2, 1, 409, 3),
      (205480, 10, 2, 189, 10),
      (205555, 9, 1, 1849, 3),
      (210818, 10, 2, 19, 11),
      (218217, 7, 2, 9, 11),
      (222222, 9, 1, 19, 5),
      (228335, 9, 3, 9, 17),
      (250000, 4, 1, 9, 5),
      (258198, 6, 2, 9, 11),
      (261378, 8, 3, 9, 17),
      (267261, 8, 2, 19, 11),
      (272727, 11, 1, 29, 5),
      (285714, 7, 1, 19, 5),
      (292401, 4, 3, 9, 16),
      (300000, 1, 1, 29, 4),
      (333333, 3, 1, 9, 5),
      (333650, 7, 3, 129, 16),
      (333750, 8, 1, 2669, 3),
      (333809, 7, 2, 2339, 9),
      (334000, 5, 1, 1669, 3),
      (334716, 4, 3, 149, 15),
      (335185, 11, 11, 59, 59),
      (335361, 8, 8, 159, 42),
      (335410, 8, 2, 3149, 9),
      (335458, 4, 3, 1509, 14),
      (336363, 11, 1, 369, 4),
      (337500, 8, 1, 269, 4),
      (338923, 10, 10, 19, 54),
      (340000, 5, 1, 169, 4),
      (341995, 3, 3, 39, 15),
      (342857, 7, 1, 239, 4),
      (344847, 8, 8, 19, 43),
      (346680, 10, 3, 49, 17),
      (350000, 2, 1, 69, 4),
      (351118, 11, 11, 9, 60),
      (351242, 10, 3, 519, 16),
      (351865, 7, 2, 259, 10),
      (352948, 10, 10, 29, 54),
      (354952, 6, 6, 19, 32),
      (363636, 11, 1, 39, 5),
      (375000, 8, 1, 29, 5),
      (377964, 7, 2, 29, 11),
      (379768, 6, 6, 29, 32),
      (392800, 11, 3, 9, 18),
      (408248, 4, 2, 9, 11),
      (426401, 11, 2, 9, 12),
      (436790, 10, 3, 9, 18),
      (447213, 2, 2, 19, 10),
      (454545, 11, 1, 49, 5),
      (500000, 2, 1, 9, 5),
      (527046, 9, 2, 9, 12),
      (531329, 6, 3, 29, 17),
      (534522, 7, 2, 59, 11),
      (537158, 10, 10, 19, 56),
      (545454, 11, 1, 59, 5),
      (563123, 8, 3, 9, 18),
      (577350, 3, 2, 9, 11),
      (597614, 8, 2, 9, 12),
      (603022, 11, 2, 19, 12),
      (605530, 3, 2, 109, 10),
      (606961, 6, 6, 49, 33),
      (608220, 4, 3, 89, 16),
      (609090, 11, 1, 669, 4),
      (629960, 4, 3, 9, 17),
      (636363, 11, 1, 69, 5),
      (666666, 3, 1, 19, 5),
      (690065, 7, 2, 9, 12),
      (700000, 1, 1, 69, 4),
      (714285, 7, 1, 49, 5),
      (719684, 7, 7, 9, 40),
      (727272, 11, 1, 79, 5),
      (750000, 4, 1, 29, 5),
      (751400, 11, 3, 69, 18),
      (752772, 3, 2, 169, 10),
      (753947, 7, 3, 149, 17),
      (755928, 7, 2, 119, 11),
      (757142, 7, 1, 529, 4),
      (757283, 7, 3, 1519, 16),
      (757857, 5, 5, 249, 27),
      (758213, 6, 6, 189, 33),
      (760000, 5, 1, 379, 4),
      (764723, 6, 6, 19, 34),
      (766666, 3, 1, 229, 4),
      (793700, 6, 3, 9, 18),
      (816496, 6, 2, 9, 12),
      (829826, 7, 3, 19, 18),
      (909090, 11, 1, 9, 6),
      (1000000, 1, 1, 9, 5)], ?_⟩
    unfold advance
    decide +kernel
  by_contra hbad
  have step (a : ℕ) (row : ℕ × ℕ × ℕ × ℕ × ℕ) (ha : a * z ≤ x * 100000) :
      advance a row * z ≤ x * 100000 := by
    obtain ⟨b, k, i, p, q⟩ := row
    dsimp only [advance]
    split
    · rename_i h
      obtain ⟨hk, hi, hik, hp, hcase⟩ := h
      by_contra! hb
      apply hbad
      rcases hcase with ⟨hi3, hl, hu⟩ | ⟨hl, hu⟩
      · left
        refine ⟨k, i, p, q, hk, hik, hi3, hp, ?_, ?_⟩
        · calc
            p * 10 ^ q * z ^ i ≤ k.choose i * a ^ i * z ^ i := Nat.mul_le_mul_right _ hl
            _ = k.choose i * (a * z) ^ i := by rw [mul_pow, Nat.mul_assoc]
            _ ≤ k.choose i * (x * 100000) ^ i :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _)
        · calc
            k.choose i * (x * 100000) ^ i < k.choose i * (b * z) ^ i :=
              Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hb hi.ne') (Nat.choose_pos hik)
            _ = k.choose i * b ^ i * z ^ i := by rw [mul_pow, Nat.mul_assoc]
            _ ≤ (p + 1) * 10 ^ q * z ^ i := Nat.mul_le_mul_right _ hu
      · right
        refine ⟨k, p, q, hk, hp, ?_, ?_⟩
        · calc
            p * 10 ^ q * w ^ k ≤ a ^ k * w ^ k := Nat.mul_le_mul_right _ hl
            _ = (a * w) ^ k := (mul_pow _ _ _).symm
            _ ≤ (n * 100000) ^ k := Nat.pow_le_pow_left (hL a ha) k
        · calc
            (n * 100000) ^ k < ((b+1) * w) ^ k :=
              Nat.pow_lt_pow_left (hU b hb) (by omega)
            _ = (b+1) ^ k * w ^ k := mul_pow _ _ _
            _ ≤ (p+1) * 10 ^ q * w ^ k := Nat.mul_le_mul_right _ hu
    · exact ha
  have extend (rows : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (a : ℕ)
      (ha : a * z ≤ x * 100000) : rows.foldl advance a * z ≤ x * 100000 := by
    induction rows generalizing a with
    | nil => exact ha
    | cons row rows ih => exact ih (advance a row) (step a row ha)
  obtain ⟨rows, he⟩ := full
  have hend := extend rows 100000 (by omega)
  rw [he] at hend
  omega

lemma high_or_low (m t : ℕ) (hm : 10 ≤ m) (hB : 165 * m ^ 3 < 10 ^ t) :
    (∃ k i j : ℕ, k ≤ 11 ∧ i ≤ k ∧ i ≤ 3 ∧ k.choose i * m ^ i / 10 ^ j % 10 = 9) ∨
    (∃ k j : ℕ, k ≤ 11 ∧ (1 + 10^t * m) ^ k / 10 ^ j % 10 = 9) := by
  let e := Nat.log 10 m
  have hlo : 10 ^ e ≤ m := Nat.pow_log_le_self 10 (by omega)
  have hhi : m < 10 * 10 ^ e := by
    rw [← pow_succ']
    exact Nat.lt_pow_succ_log_self (by decide) m
  have hw : 100000 ≤ 10^(e+t) := by
    have h3 := Nat.pow_le_pow_left hm 3
    have hle : t ≤ e+t := by omega
    have hu := Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) hle
    omega
  have hL (a : ℕ) (ha : a * 10^e ≤ m * 100000) :
      a * 10^(e+t) ≤ (1 + 10^t * m) * 100000 := by
    calc
      a * 10^(e+t) = a * 10^e * 10^t := by rw [pow_add, Nat.mul_assoc]
      _ ≤ m * 100000 * 10^t := Nat.mul_le_mul_right _ ha
      _ ≤ (1 + 10^t * m) * 100000 := by
        rw [show m * 100000 * 10^t = (10^t * m) * 100000 by ring]
        exact Nat.mul_le_mul_right _ (by omega)
  have hU (b : ℕ) (hb : m * 100000 < b * 10^e) :
      (1 + 10^t * m) * 100000 < (b+1) * 10^(e+t) := by
    calc
      (1 + 10^t * m) * 100000 = m * 100000 * 10^t + 100000 := by ring
      _ < b * 10^e * 10^t + 10^(e+t) :=
        Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hb (Nat.pow_pos (by decide))) hw
      _ = (b+1) * 10^(e+t) := by rw [pow_add]; ring
  rcases cubic_window m (10^e) _ _ hlo hhi hL hU with
    ⟨k, i, p, q, hk, hik, hi3, hp, hl, hu⟩ | ⟨k, p, q, hk, hp, hl, hu⟩
  · rw [mul_pow m, ← Nat.mul_assoc (k.choose i), ← pow_mul, Nat.mul_assoc p,
        ← pow_add, show (100000 : ℕ) = 10 ^ 5 by decide, ← pow_mul] at hl
    rw [mul_pow m, ← Nat.mul_assoc (k.choose i), ← pow_mul, Nat.mul_assoc (p + 1),
        ← pow_add, show (100000 : ℕ) = 10 ^ 5 by decide, ← pow_mul] at hu
    obtain ⟨j, hj⟩ := scaled_nine _ _ _ _ hp hl hu
    exact Or.inl ⟨k, i, j, hk, hik, hi3, hj⟩
  · rw [mul_pow (1 + 10^t * m), ← pow_mul, Nat.mul_assoc p,
        ← pow_add, show (100000 : ℕ) = 10 ^ 5 by decide, ← pow_mul] at hl
    rw [mul_pow (1 + 10^t * m), ← pow_mul, Nat.mul_assoc (p+1),
        ← pow_add, show (100000 : ℕ) = 10 ^ 5 by decide, ← pow_mul] at hu
    obtain ⟨j, hj⟩ := scaled_nine _ _ _ _ hp hl hu
    exact Or.inr ⟨k, j, hk, hj⟩


/-- With no carries from coefficients of degree at most three, the i-th block
of the binomial power recovers the corresponding coefficient exactly. -/
lemma cubic_extract (B m k i : ℕ) (hB : 165 * m ^ 3 < B) (hm : 0 < m)
    (hk : k ≤ 11) (hi : i ≤ k) (hi3 : i ≤ 3) :
    ((1 + B * m) ^ k / B ^ i) % B = k.choose i * m ^ i := by
  have hexp : (1 + B * m) ^ k =
      ∑ j ∈ range (k + 1), B ^ j * (k.choose j * m ^ j) := by
    rw [add_comm, add_pow]
    apply sum_congr rfl
    intro j _
    rw [one_pow, mul_one, Nat.cast_id, mul_pow]
    ac_rfl
  rw [hexp]
  apply block_sum_extract B i (k + 1) (fun j => k.choose j * m ^ j) (by omega)
  intro j hj
  have hc : k.choose j ≤ 165 := by
    apply (Nat.choose_le_choose j hk).trans
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;>
      decide
  exact lt_of_le_of_lt (Nat.mul_le_mul hc (Nat.pow_le_pow_right hm (hj.trans hi3))) hB

/-- For each positive one-digit multiplier, exhibit a coefficient containing nine. -/
lemma small_coefficient (m : ℕ) (hm : 0 < m) (hsmall : m < 10) :
    ∃ k i j : ℕ, k ≤ 11 ∧ i ≤ k ∧ i ≤ 3 ∧ k.choose i * m ^ i / 10 ^ j % 10 = 9 := by
  have cases_m : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 := by
    omega
  rcases cases_m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨9, 1, 0, by decide⟩
  · exact ⟨10, 3, 2, by decide⟩
  · exact ⟨3, 1, 0, by decide⟩
  · exact ⟨4, 2, 1, by decide⟩
  · exact ⟨9, 2, 2, by decide⟩
  · exact ⟨9, 2, 1, by decide⟩
  · exact ⟨2, 2, 0, by decide⟩
  · exact ⟨3, 2, 1, by decide⟩
  · exact ⟨1, 1, 0, by decide⟩

/-- Cubic separation is enough if we allow one extra power. -/
lemma cubic_separation (t m : ℕ) (hm : 0 < m) (hB : 165 * m ^ 3 < 10 ^ t) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 ((1 + 10 ^ t * m) ^ k) := by
  have low (h : ∃ k i j : ℕ, k ≤ 11 ∧ i ≤ k ∧ i ≤ 3 ∧
      k.choose i * m ^ i / 10 ^ j % 10 = 9) :
      ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 ((1 + 10 ^ t * m) ^ k) := by
    obtain ⟨k, i, j, hk, hik, hi3, hj⟩ := h
    have he := cubic_extract (10 ^ t) m k i hB hm hk hik hi3
    rw [← pow_mul] at he
    refine ⟨k, hk, digit_at _ (t * i + j) (block_lift _ t i j ?_)⟩
    rw [he]
    exact hj
  by_cases hs : m < 10
  · exact low (small_coefficient m hm hs)
  rcases high_or_low m t (by omega) hB with h | ⟨k, j, hk, hj⟩
  · exact low h
  · exact ⟨k, hk, digit_at _ j hj⟩

lemma long_case (long : H2) (n : ℕ) (hn : 2 < n) (hr : n % 1000 = 1) :
    ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k) := by
  obtain ⟨e, m, hm, h⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (show n / 1000 ≠ 0 by omega) 10 (by decide)
  have hn' : n = 1 + 10 ^ (3 + e) * m := by
    rw [pow_add, Nat.mul_assoc, ← h]
    omega
  have hm' : 0 < m := by
    by_contra! hz
    have hm0 : m = 0 := by omega
    simp [hm0] at hn'
    omega
  rw [hn']
  by_cases hc : 165 * m ^ 3 < 10 ^ (3+e)
  · exact cubic_separation (3+e) m hm' hc
  by_cases hbound : 10 ^ (3 + e) ≤ 126 * m ^ 4
  · by_cases havoid : ∀ k : ℕ, k ≤ 11 → ∀ i : ℕ, i < 3 + e → k * m / 10 ^ i % 10 ≠ 9
    · exact long (3 + e) m (by omega) hm' hm hbound (by omega) havoid
    · push Not at havoid
      obtain ⟨k, hk, i, hi, hi'⟩ := havoid
      exact ⟨k, hk, trailing_transfer m (3 + e) k i hi hi'⟩
  · obtain ⟨k, hk, hd⟩ := separated_blocks (3 + e) m hm' (by omega)
    exact ⟨k, by omega, hd⟩

theorem main : H1 → H2 → OMA.R_oeis_a391120_R1_H2_R1.H1 := by
  intro short long n hn _ hr
  rcases List.mem_cons.mp hr with h | h
  · exact long_case long n hn h
  · exact short_case short n hn h

end OMA.R_oeis_a391120_R1_H2_R1_H1_R1

