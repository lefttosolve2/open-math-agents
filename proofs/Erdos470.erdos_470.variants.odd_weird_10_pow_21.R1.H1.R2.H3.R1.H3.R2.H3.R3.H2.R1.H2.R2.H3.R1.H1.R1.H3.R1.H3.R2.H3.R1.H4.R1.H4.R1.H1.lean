import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R2_H3_R1_H4_R1_H4_R1
import Mathlib

/-!
Source: https://github.com/lefttosolve2/open-math-agents/blob/3849366417bc504f1a5583ec3cbb36b30e8fc5bb/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H1.R1.H1.R1.H1.lean

The subset-bitset and interval-addition lemmas follow the cited merged proof.
The hypotheses close four branches. The remaining eight first primes use
checked proper-divisor intervals and a finite search for small excesses.
-/

open Finset

namespace OddWeird1321


private def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

private theorem covered_mono {D E : Finset ℕ} {a b : ℕ} (h : Covered D a b)
    (hsub : D ⊆ E) : Covered E a b := by
  intro x hx hxb
  obtain ⟨S, hS, hsum⟩ := h x hx hxb
  exact ⟨S, hS.trans hsub, hsum⟩

private theorem covered_insert {D : Finset ℕ} {a b d : ℕ} (hd : d ∉ D)
    (h : Covered D a b) (hgap : a + d ≤ b + 1) : Covered (insert d D) a (b + d) := by
  intro x hx hxb
  by_cases hx' : x ≤ b
  · exact covered_mono h (subset_insert _ _) x hx hx'
  · obtain ⟨S, hS, hsum⟩ := h (x - d) (by omega) (by omega)
    refine ⟨insert d S, insert_subset_insert _ hS, ?_⟩
    rw [sum_insert (fun hm => hd (hS hm)), hsum]
    omega

private def subsetBits : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
    let bits := subsetBits ds
    bits ||| (bits <<< d)

private theorem subsetBits_sound {ds : List ℕ} (hnd : ds.Nodup) {x : ℕ}
    (h : (subsetBits ds).testBit x = true) : ∃ t ⊆ ds.toFinset, ∑ d ∈ t, d = x := by
  induction ds generalizing x with
  | nil =>
    have hx : x = 0 := by
      cases x with
      | zero => rfl
      | succ x =>
        change (1 : ℕ).testBit (x + 1) = true at h
        simp [Nat.testBit_succ] at h
    exact ⟨∅, by simp, by simp [hx]⟩
  | cons d ds ih =>
    obtain ⟨hnot, hnd⟩ := List.nodup_cons.mp hnd
    simp only [subsetBits, Nat.testBit_or, Nat.testBit_shiftLeft,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with hl | ⟨hx, hr⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hl
      exact ⟨t, ht.trans (by simp), hs⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hr
      refine ⟨insert d t, by simpa using insert_subset_insert d ht, ?_⟩
      rw [sum_insert (fun hm => hnot (List.mem_toFinset.mp (ht hm))), hs]
      omega

private def extendInterval (a : ℕ) : ℕ → List ℕ → ℕ
  | b, [] => b
  | b, d :: ds => if a + d ≤ b + 1 then extendInterval a (b + d) ds else b

private theorem extendInterval_sound {ds rest : List ℕ} {a b : ℕ}
    (hn : (ds ++ rest).Nodup) (hc : Covered ds.toFinset a b) :
    Covered (ds ++ rest).toFinset a (extendInterval a b rest) := by
  induction rest generalizing ds b with
  | nil => simpa [extendInterval] using hc
  | cons d rest ih =>
    rw [extendInterval]
    split
    · rename_i hgap
      have hnd : (ds ++ [d] ++ rest).Nodup := by simpa using hn
      have hnot : d ∉ ds.toFinset := by
        intro hd
        exact (List.nodup_append.mp hn).2.2 d (List.mem_toFinset.mp hd) d (by simp) rfl
      have hci : Covered (ds ++ [d]).toFinset a (b + d) := by
        simpa [Finset.union_comm] using covered_insert hnot hc hgap
      simpa using ih hnd hci
    · exact covered_mono hc (fun d hd => List.mem_toFinset.mpr
        (List.mem_append_left _ (List.mem_toFinset.mp hd)))

private abbrev lower : ℕ := 3654

private def seed (q : ℕ) : List ℕ :=
  [1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1155,
    1217, q, 3651, 3 * q, 6085]

private def OtherPrime (q : ℕ) : Prop := q = 1367 ∨ q = 1373 ∨ q = 1381 ∨ q = 1399 ∨ q = 1409 ∨ q = 1423 ∨ q = 1427 ∨ q = 1429

set_option maxRecDepth 20000 in
private theorem other_prime {q : ℕ} (hq : OtherPrime q) : q.Prime := by
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem other_range {q : ℕ} (hq : OtherPrime q) : 1367 ≤ q ∧ q ≤ 1429 := by
  unfold OtherPrime at hq
  omega

private theorem seed_covered {q : ℕ} (hq : OtherPrime q) : Covered (seed q).toFinset lower 17000 := by
  have hmask : ((subsetBits (seed q) >>> lower) &&& (2 ^ 13347 - 1)) = 2 ^ 13347 - 1 := by
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have hnd : (seed q).Nodup := by rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  intro x hx hx'
  have ht := congrArg (fun b : ℕ => b.testBit (x - lower)) hmask
  have hl : x - lower < 13347 := by change 3654 ≤ x at hx; change x - 3654 < 13347; omega
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    decide_eq_true hl, Bool.and_true, show lower + (x - lower) = x by omega] at ht
  exact subsetBits_sound hnd ht

private theorem core_interval {q m b : ℕ} (hq : OtherPrime q) (rest : List ℕ)
    (hnd : (seed q ++ rest).Nodup)
    (hproper : (seed q ++ rest).all (fun d => decide (d ∣ m ∧ d < m)) = true)
    (hb : b ≤ extendInterval lower 17000 rest) : Covered m.properDivisors lower b := by
  apply covered_mono (fun x hx hu => extendInterval_sound hnd (seed_covered hq) x hx (hu.trans hb))
  intro d hd
  exact Nat.mem_properDivisors.mpr
    (of_decide_eq_true (List.all_eq_true.mp hproper d (List.mem_toFinset.mp hd)))

private theorem scaled_subset {D E : Finset ℕ} {a b c d v : ℕ} (hv : 0 < v)
    (hD : Covered D a b) (hE : Covered E c d) (hcd : c ≤ d)
    (hsep : ∀ i ∈ E, v * i ∉ D) (hstep : a + v ≤ b + 1) :
    Covered (D ∪ E.image (v * ·)) (a + v * c) (b + v * d) := by
  intro x hxa hxb
  let j := min d ((x - a) / v)
  have hjc : c ≤ j := le_min hcd ((Nat.le_div_iff_mul_le hv).mpr (by
    rwa [Nat.mul_comm, Nat.le_sub_iff_add_le (by omega), Nat.add_comm]))
  have hjd : j ≤ d := min_le_left _ _
  have hja : v * j ≤ x - a := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hv).mp (min_le_right _ _)
  have hlow : a ≤ x - v * j := by omega
  have hhigh : x - v * j ≤ b := by
    by_cases h : d ≤ (x - a) / v
    · have he : j = d := min_eq_left h
      rw [he]
      omega
    · have he : j = (x - a) / v := min_eq_right (by omega)
      have hmod := Nat.mod_lt (x - a) hv
      have hdiv := Nat.mod_add_div (x - a) v
      rw [he]
      omega
  obtain ⟨S, hS, hSsum⟩ := hD _ hlow hhigh
  obtain ⟨T, hT, hTsum⟩ := hE j hjc hjd
  have hdj : Disjoint S (T.image (v * ·)) := by
    refine disjoint_left.mpr ?_
    intro i hi hti
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hti
    exact hsep k (hT hk) (hS hi)
  refine ⟨S ∪ T.image (v * ·), union_subset_union hS (image_subset_image hT), ?_⟩
  rw [sum_union hdj, sum_image (mul_right_injective₀ hv.ne').injOn, ← mul_sum, hSsum, hTsum]
  omega

private theorem properDivisors_mono {u v : ℕ} (hv : 0 < v) (hd : u ∣ v) :
    u.properDivisors ⊆ v.properDivisors := by
  intro d h
  obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp h
  exact Nat.mem_properDivisors.mpr ⟨hdvd.trans hd, hlt.trans_le (Nat.le_of_dvd hv hd)⟩

set_option maxRecDepth 20000 in
private theorem cover_prime_power {m p b : ℕ} (hm : 0 < m) (hp : p.Prime) (hnp : ¬ p ∣ m)
    (hbudget : lower + p * lower ≤ b) (hc : Covered m.properDivisors lower b) (k : ℕ) :
    Covered (m * p ^ k).properDivisors lower (b * p ^ k) := by
  induction k with
  | zero => simpa using hc
  | succ k ih =>
    let v := p ^ (k + 1)
    have hv : 0 < v := pow_pos hp.pos _
    have hk : 0 < p ^ k := pow_pos hp.pos _
    have hpw : v = p ^ k * p := pow_succ _ _
    have hdiv : m * p ^ k ∣ m * v := by
      rw [hpw, ← mul_assoc]
      exact dvd_mul_right _ _
    have hsub := properDivisors_mono (Nat.mul_pos hm hv) hdiv
    have hscaled : m.properDivisors.image (v * ·) ⊆ (m * v).properDivisors := by
      intro d hd
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hd
      obtain ⟨hid, hilt⟩ := Nat.mem_properDivisors.mp hi
      rw [mul_comm m v]
      exact Nat.mem_properDivisors.mpr
        ⟨Nat.mul_dvd_mul_left v hid, Nat.mul_lt_mul_of_pos_left hilt hv⟩
    have hsep : ∀ i ∈ m.properDivisors, v * i ∉ (m * p ^ k).properDivisors := by
      intro i _ hi
      have hd := (Nat.mem_properDivisors.mp hi).1
      have hpd : v ∣ m * p ^ k := (dvd_mul_right v i).trans hd
      rw [hpw, mul_comm m (p ^ k)] at hpd
      exact hnp (Nat.dvd_of_mul_dvd_mul_left hk hpd)
    have hgap : lower + v * lower ≤ b * p ^ k := by
      calc
        lower + v * lower ≤ lower * p ^ k + v * lower := by
          exact Nat.add_le_add_right (by
            simpa only [mul_one] using
              Nat.mul_le_mul_left lower (Nat.one_le_iff_ne_zero.mpr hk.ne')) _
        _ = (lower + p * lower) * p ^ k := by rw [hpw]; ring
        _ ≤ b * p ^ k := Nat.mul_le_mul_right _ hbudget
    have hstep : lower + v ≤ b * p ^ k + 1 := by
      have h := Nat.mul_le_mul_left v (show 1 ≤ lower by decide)
      omega
    have his := covered_mono (scaled_subset hv ih hc (by omega) hsep hstep)
      (union_subset hsub hscaled)
    intro x hx hx'
    by_cases h : x ≤ b * p ^ k
    · exact covered_mono ih hsub x hx h
    · apply his x (hgap.trans (Nat.lt_of_not_ge h).le)
      exact hx'.trans (by rw [mul_comm v b]; exact Nat.le_add_left _ _)

private def sumDiv (m : ℕ) : ℕ := ∑ d ∈ m.divisors, d

private def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powerSum p e + p ^ (e + 1)

private theorem powerSum_eq (p e : ℕ) : powerSum p e = ∑ i ∈ range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih => rw [powerSum, sum_range_succ, ih]

private theorem sumDiv_mul_pow {m p : ℕ} (hp : p.Prime) (hnp : ¬ p ∣ m) (e : ℕ) :
    sumDiv (m * p ^ e) = sumDiv m * powerSum p e := by
  unfold sumDiv
  rw [((hp.coprime_iff_not_dvd.mpr hnp).symm.pow_right e).sum_divisors_mul,
    Nat.sum_divisors_prime_pow hp, powerSum_eq]

private theorem powerSum_bound {p b : ℕ} (hb : 2 ≤ b) (hbp : b ≤ p) (e : ℕ) :
    powerSum p e * (b - 1) ≤ p ^ e * b := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih =>
    have h : powerSum p e * (b - 1) ≤ p ^ (e + 1) := by
      exact ih.trans (by rw [pow_succ]; exact Nat.mul_le_mul_left _ hbp)
    calc
      _ = powerSum p e * (b - 1) + p ^ (e + 1) * (b - 1) := by
        rw [powerSum, add_mul]
      _ ≤ p ^ (e + 1) + p ^ (e + 1) * (b - 1) := Nat.add_le_add_right h _
      _ = p ^ (e + 1) * ((b - 1) + 1) := by ring
      _ = p ^ (e + 1) * b := by rw [Nat.sub_add_cancel (by omega)]

private theorem excess_pseudoperfect {n : ℕ} (hA : n.Abundant) {D : Finset ℕ}
    (hD : D ⊆ n.properDivisors) (hDsum : ∑ d ∈ D, d = sumDiv n - 2 * n) :
    n.Pseudoperfect := by
  refine ⟨hA.pos, n.properDivisors \ D, sdiff_subset, ?_⟩
  have hs := sum_sdiff (f := fun d : ℕ => d) hD
  have hab : 2 * n < sumDiv n := Nat.abundant_iff_sum_divisors.mp hA
  rw [sumDiv, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hab hDsum
  omega

private def coreNumber (q e f : ℕ) : ℕ := 1155 * 1217 ^ e * q ^ f

private def coreSigma (q e f : ℕ) : ℕ := 2304 * powerSum 1217 e * powerSum q f

private theorem core_pos {q : ℕ} (hq : q.Prime) (e f : ℕ) : 0 < coreNumber q e f := by
  have := hq.pos
  unfold coreNumber
  positivity

private theorem prime_not_dvd_core {q p : ℕ} (hq : OtherPrime q) (hp : p.Prime)
    (h : q + 2 ≤ p) (e f : ℕ) : ¬ p ∣ coreNumber q e f := by
  have hqlo := (other_range hq).1
  intro hd
  rcases hp.dvd_mul.mp hd with hd | hd
  · rcases hp.dvd_mul.mp hd with hd | hd
    · have := Nat.le_of_dvd (show 0 < 1155 by decide) hd; omega
    · have := Nat.le_of_dvd (show 0 < 1217 by decide) (hp.dvd_of_dvd_pow hd); omega
  · have := Nat.le_of_dvd (show 0 < q by omega) (hp.dvd_of_dvd_pow hd); omega

set_option maxRecDepth 20000 in
private theorem coreSigma_correct {q : ℕ} (hq : OtherPrime q) (e f : ℕ) :
    sumDiv (coreNumber q e f) = coreSigma q e f := by
  have hqlo := (other_range hq).1
  have hp := other_prime hq
  have hnd : ¬ q ∣ 1155 * 1217 ^ e := by
    intro hd
    rcases hp.dvd_mul.mp hd with hd | hd
    · have := Nat.le_of_dvd (show 0 < 1155 by decide) hd; omega
    · have := Nat.le_of_dvd (show 0 < 1217 by decide) (hp.dvd_of_dvd_pow hd); omega
  unfold coreNumber coreSigma
  rw [sumDiv_mul_pow hp hnd,
    sumDiv_mul_pow (by decide : Nat.Prime 1217) (by decide : ¬ 1217 ∣ 1155),
    show sumDiv 1155 = 2304 by decide +kernel]

private def divisorTail : ℕ → ℕ → ℕ → List ℕ
  | 1367, 1, 1 =>
      [6835, 8519, 9569, 13387, 15037, 18255, 20505, 25557, 28707, 40161, 42595, 45111,
        47845, 66935, 75185, 93709, 105259, 127785, 143535, 200805, 225555, 281127,
        315777, 468545, 526295, 1405635, 1578885, 1663639, 4990917, 8318195, 11645473,
        18300029, 24954585, 34936419, 54900087, 58227365, 91500145, 128100203, 174682095,
        274500435, 384300609, 640501015]
  | 1367, 2, 1 =>
      [6835, 8519, 9569, 13387, 15037, 18255, 20505, 25557, 28707, 40161, 42595, 45111,
        47845, 66935, 75185, 93709, 105259, 127785, 143535, 200805, 225555, 281127,
        315777, 468545, 526295, 1405635, 1481089, 1578885, 1663639, 4443267, 4990917,
        7405445, 8318195, 10367623, 11645473, 16291979, 18300029, 22216335, 24954585,
        31102869, 34936419, 48875937, 51838115, 54900087, 58227365, 81459895, 91500145,
        114043853, 128100203, 155514345, 174682095, 244379685, 274500435, 342131559,
        384300609, 570219265, 640501015, 1710657795, 1921503045, 2024648663, 6073945989,
        10123243315, 14172540641, 22271135293, 30369729945, 42517621923, 66813405879,
        70862703205, 111355676465, 155897947051, 212588109615, 334067029395,
        467693841153, 779489735255]
  | 1367, 1, 2 =>
      [6835, 8519, 9569, 13387, 15037, 18255, 20505, 25557, 28707, 40161, 42595, 45111,
        47845, 66935, 75185, 93709, 105259, 127785, 143535, 200805, 225555, 281127,
        315777, 468545, 526295, 1405635, 1578885, 1663639, 1868689, 4990917, 5606067,
        8318195, 9343445, 11645473, 13080823, 18300029, 20555579, 24954585, 28030335,
        34936419, 39242469, 54900087, 58227365, 61666737, 65404115, 91500145, 102777895,
        128100203, 143889053, 174682095, 196212345, 274500435, 308333685, 384300609,
        431667159, 640501015, 719445265, 1921503045, 2158335795, 2274194513, 6822583539,
        11370972565, 15919361591, 25016139643, 34112917695, 47758084773, 75048418929,
        79596807955, 125080698215, 175112977501, 238790423865, 375242094645,
        525338932503, 875564887505]
  | 1373, 1, 1 =>
      [6865, 8519, 9611, 13387, 15103, 18255, 20595, 25557, 28833, 40161, 42595, 45309,
        48055, 66935, 75515, 93709, 105721, 127785, 144165, 200805, 226545, 281127,
        317163, 468545, 528605, 1405635, 1585815, 1670941, 5012823, 8354705, 11696587,
        18380351, 25064115, 35089761, 55141053, 58482935, 91901755, 128662457, 175448805,
        275705265, 385987371, 643312285]
  | 1373, 2, 1 =>
      [6865, 8519, 9611, 13387, 15103, 18255, 20595, 25557, 28833, 40161, 42595, 45309,
        48055, 66935, 75515, 93709, 105721, 127785, 144165, 200805, 226545, 281127,
        317163, 468545, 528605, 1405635, 1481089, 1585815, 1670941, 4443267, 5012823,
        7405445, 8354705, 10367623, 11696587, 16291979, 18380351, 22216335, 25064115,
        31102869, 35089761, 48875937, 51838115, 55141053, 58482935, 81459895, 91901755,
        114043853, 128662457, 155514345, 175448805, 244379685, 275705265, 342131559,
        385987371, 570219265, 643312285, 1710657795, 1929936855, 2033535197, 6100605591,
        10167675985, 14234746379, 22368887167, 30503027955, 42704239137, 67106661501,
        71173731895, 111844435835, 156582210169, 213521195685, 335533307505,
        469746630507, 782911050845]
  | 1373, 1, 2 =>
      [6865, 8519, 9611, 13387, 15103, 18255, 20595, 25557, 28833, 40161, 42595, 45309,
        48055, 66935, 75515, 93709, 105721, 127785, 144165, 200805, 226545, 281127,
        317163, 468545, 528605, 1405635, 1585815, 1670941, 1885129, 5012823, 5655387,
        8354705, 9425645, 11696587, 13195903, 18380351, 20736419, 25064115, 28276935,
        35089761, 39587709, 55141053, 58482935, 62209257, 65979515, 91901755, 103682095,
        128662457, 145154933, 175448805, 197938545, 275705265, 311046285, 385987371,
        435464799, 643312285, 725774665, 1929936855, 2177323995, 2294201993, 6882605979,
        11471009965, 16059413951, 25236221923, 34413029895, 48178241853, 75708665769,
        80297069755, 126181109615, 176653553461, 240891209265, 378543328845,
        529960660383, 883267767305]
  | 1381, 1, 1 =>
      [6905, 8519, 9667, 13387, 15191, 18255, 20715, 25557, 29001, 40161, 42595, 45573,
        48335, 66935, 75955, 93709, 106337, 127785, 145005, 200805, 227865, 281127,
        319011, 468545, 531685, 1405635, 1595055, 1680677, 5042031, 8403385, 11764739,
        18487447, 25210155, 35294217, 55462341, 58823695, 92437235, 129412129, 176471085,
        277311705, 388236387, 647060645]
  | 1381, 2, 1 =>
      [6905, 8519, 9667, 13387, 15191, 18255, 20715, 25557, 29001, 40161, 42595, 45573,
        48335, 66935, 75955, 93709, 106337, 127785, 145005, 200805, 227865, 281127,
        319011, 468545, 531685, 1405635, 1481089, 1595055, 1680677, 4443267, 5042031,
        7405445, 8403385, 10367623, 11764739, 16291979, 18487447, 22216335, 25210155,
        31102869, 35294217, 48875937, 51838115, 55462341, 58823695, 81459895, 92437235,
        114043853, 129412129, 155514345, 176471085, 244379685, 277311705, 342131559,
        388236387, 570219265, 647060645, 1710657795, 1941181935, 2045383909, 6136151727,
        10226919545, 14317687363, 22499222999, 30680758635, 42953062089, 67497668997,
        71588436815, 112496114995, 157494560993, 214765310445, 337488344985,
        472483682979, 787472804965]
  | 1381, 1, 2 =>
      [6905, 8519, 9667, 13387, 15191, 18255, 20715, 25557, 29001, 40161, 42595, 45573,
        48335, 66935, 75955, 93709, 106337, 127785, 145005, 200805, 227865, 281127,
        319011, 468545, 531685, 1405635, 1595055, 1680677, 1907161, 5042031, 5721483,
        8403385, 9535805, 11764739, 13350127, 18487447, 20978771, 25210155, 28607415,
        35294217, 40050381, 55462341, 58823695, 62936313, 66750635, 92437235, 104893855,
        129412129, 146851397, 176471085, 200251905, 277311705, 314681565, 388236387,
        440554191, 647060645, 734256985, 1941181935, 2202770955, 2321014937, 6963044811,
        11605074685, 16247104559, 25531164307, 34815224055, 48741313677, 76593492921,
        81235522795, 127655821535, 178718150149, 243706568385, 382967464605,
        536154450447, 893590750745]
  | 1399, 1, 1 =>
      [6995, 8519, 9793, 13387, 15389, 18255, 20985, 25557, 29379, 40161, 42595, 46167,
        48965, 66935, 76945, 93709, 107723, 127785, 146895, 200805, 230835, 281127,
        323169, 468545, 538615, 1405635, 1615845, 1702583, 5107749, 8512915, 11918081,
        18728413, 25538745, 35754243, 56185239, 59590405, 93642065, 131098891, 178771215,
        280926195, 393296673, 655494455]
  | 1399, 2, 1 =>
      [6995, 8519, 9793, 13387, 15389, 18255, 20985, 25557, 29379, 40161, 42595, 46167,
        48965, 66935, 76945, 93709, 107723, 127785, 146895, 200805, 230835, 281127,
        323169, 468545, 538615, 1405635, 1481089, 1615845, 1702583, 4443267, 5107749,
        7405445, 8512915, 10367623, 11918081, 16291979, 18728413, 22216335, 25538745,
        31102869, 35754243, 48875937, 51838115, 56185239, 59590405, 81459895, 93642065,
        114043853, 131098891, 155514345, 178771215, 244379685, 280926195, 342131559,
        393296673, 570219265, 655494455, 1710657795, 1966483365, 2072043511, 6216130533,
        10360217555, 14504304577, 22792478621, 31080652665, 43512913731, 68377435863,
        72521522885, 113962393105, 159547350347, 217564568655, 341887179315,
        478642051041, 797736751735]
  | 1399, 1, 2 =>
      [6995, 8519, 9793, 13387, 15389, 18255, 20985, 25557, 29379, 40161, 42595, 46167,
        48965, 66935, 76945, 93709, 107723, 127785, 146895, 200805, 230835, 281127,
        323169, 468545, 538615, 1405635, 1615845, 1702583, 1957201, 5107749, 5871603,
        8512915, 9786005, 11918081, 13700407, 18728413, 21529211, 25538745, 29358015,
        35754243, 41101221, 56185239, 59590405, 64587633, 68502035, 93642065, 107646055,
        131098891, 150704477, 178771215, 205506105, 280926195, 322938165, 393296673,
        452113431, 655494455, 753522385, 1966483365, 2260567155, 2381913617, 7145740851,
        11909568085, 16673395319, 26201049787, 35728704255, 50020185957, 78603149361,
        83366976595, 131005248935, 183407348509, 250100929785, 393015746805,
        550222045527, 917036742545]
  | 1409, 1, 1 =>
      [7045, 8519, 9863, 13387, 15499, 18255, 21135, 25557, 29589, 40161, 42595, 46497,
        49315, 66935, 77495, 93709, 108493, 127785, 147945, 200805, 232485, 281127,
        325479, 468545, 542465, 1405635, 1627395, 1714753, 5144259, 8573765, 12003271,
        18862283, 25721295, 36009813, 56586849, 60016355, 94311415, 132035981, 180049065,
        282934245, 396107943, 660179905]
  | 1409, 2, 1 =>
      [7045, 8519, 9863, 13387, 15499, 18255, 21135, 25557, 29589, 40161, 42595, 46497,
        49315, 66935, 77495, 93709, 108493, 127785, 147945, 200805, 232485, 281127,
        325479, 468545, 542465, 1405635, 1481089, 1627395, 1714753, 4443267, 5144259,
        7405445, 8573765, 10367623, 12003271, 16291979, 18862283, 22216335, 25721295,
        31102869, 36009813, 48875937, 51838115, 56586849, 60016355, 81459895, 94311415,
        114043853, 132035981, 155514345, 180049065, 244379685, 282934245, 342131559,
        396107943, 570219265, 660179905, 1710657795, 1980539715, 2086854401, 6260563203,
        10434272005, 14607980807, 22955398411, 31302816015, 43823942421, 68866195233,
        73039904035, 114776992055, 160687788877, 219119712105, 344330976165,
        482063366631, 803438944385]
  | 1409, 1, 2 =>
      [7045, 8519, 9863, 13387, 15499, 18255, 21135, 25557, 29589, 40161, 42595, 46497,
        49315, 66935, 77495, 93709, 108493, 127785, 147945, 200805, 232485, 281127,
        325479, 468545, 542465, 1405635, 1627395, 1714753, 1985281, 5144259, 5955843,
        8573765, 9926405, 12003271, 13896967, 18862283, 21838091, 25721295, 29779215,
        36009813, 41690901, 56586849, 60016355, 65514273, 69484835, 94311415, 109190455,
        132035981, 152866637, 180049065, 208454505, 282934245, 327571365, 396107943,
        458599911, 660179905, 764333185, 1980539715, 2292999555, 2416086977, 7248260931,
        12080434885, 16912608839, 26576956747, 36241304655, 50737826517, 79730870241,
        84563044195, 132884783735, 186038697229, 253689132585, 398654351205,
        558116091687, 930193486145]
  | 1423, 1, 1 =>
      [7115, 8519, 9961, 13387, 15653, 18255, 21345, 25557, 29883, 40161, 42595, 46959,
        49805, 66935, 78265, 93709, 109571, 127785, 149415, 200805, 234795, 281127,
        328713, 468545, 547855, 1405635, 1643565, 1731791, 5195373, 8658955, 12122537,
        19049701, 25976865, 36367611, 57149103, 60612685, 95248505, 133347907, 181838055,
        285745515, 400043721, 666739535]
  | 1423, 2, 1 =>
      [7115, 8519, 9961, 13387, 15653, 18255, 21345, 25557, 29883, 40161, 42595, 46959,
        49805, 66935, 78265, 93709, 109571, 127785, 149415, 200805, 234795, 281127,
        328713, 468545, 547855, 1405635, 1481089, 1643565, 1731791, 4443267, 5195373,
        7405445, 8658955, 10367623, 12122537, 16291979, 19049701, 22216335, 25976865,
        31102869, 36367611, 48875937, 51838115, 57149103, 60612685, 81459895, 95248505,
        114043853, 133347907, 155514345, 181838055, 244379685, 285745515, 342131559,
        400043721, 570219265, 666739535, 1710657795, 2000218605, 2107589647, 6322768941,
        10537948235, 14753127529, 23183486117, 31613844705, 44259382587, 69550458351,
        73765637645, 115917430585, 162284402819, 221296912935, 347752291755,
        486853208457, 811422014095]
  | 1423, 1, 2 =>
      [7115, 8519, 9961, 13387, 15653, 18255, 21345, 25557, 29883, 40161, 42595, 46959,
        49805, 66935, 78265, 93709, 109571, 127785, 149415, 200805, 234795, 281127,
        328713, 468545, 547855, 1405635, 1643565, 1731791, 2024929, 5195373, 6074787,
        8658955, 10124645, 12122537, 14174503, 19049701, 22274219, 25976865, 30373935,
        36367611, 42523509, 57149103, 60612685, 66822657, 70872515, 95248505, 111371095,
        133347907, 155919533, 181838055, 212617545, 285745515, 334113285, 400043721,
        467758599, 666739535, 779597665, 2000218605, 2338792995, 2464338593, 7393015779,
        12321692965, 17250370151, 27107724523, 36965078895, 51751110453, 81323173569,
        86251850755, 135538622615, 189754071661, 258755552265, 406615867845,
        569262214983, 948770358305]
  | 1427, 1, 1 =>
      [7135, 8519, 9989, 13387, 15697, 18255, 21405, 25557, 29967, 40161, 42595, 47091,
        49945, 66935, 78485, 93709, 109879, 127785, 149835, 200805, 235455, 281127,
        329637, 468545, 549395, 1405635, 1648185, 1736659, 5209977, 8683295, 12156613,
        19103249, 26049885, 36469839, 57309747, 60783065, 95516245, 133722743, 182349195,
        286548735, 401168229, 668613715]
  | 1427, 2, 1 =>
      [7135, 8519, 9989, 13387, 15697, 18255, 21405, 25557, 29967, 40161, 42595, 47091,
        49945, 66935, 78485, 93709, 109879, 127785, 149835, 200805, 235455, 281127,
        329637, 468545, 549395, 1405635, 1481089, 1648185, 1736659, 4443267, 5209977,
        7405445, 8683295, 10367623, 12156613, 16291979, 19103249, 22216335, 26049885,
        31102869, 36469839, 48875937, 51838115, 57309747, 60783065, 81459895, 95516245,
        114043853, 133722743, 155514345, 182349195, 244379685, 286548735, 342131559,
        401168229, 570219265, 668613715, 1710657795, 2005841145, 2113514003, 6340542009,
        10567570015, 14794598021, 23248654033, 31702710045, 44383794063, 69745962099,
        73972990105, 116243270165, 162740578231, 221918970315, 348729810495,
        488221734693, 813702891155]
  | 1427, 1, 2 =>
      [7135, 8519, 9989, 13387, 15697, 18255, 21405, 25557, 29967, 40161, 42595, 47091,
        49945, 66935, 78485, 93709, 109879, 127785, 149835, 200805, 235455, 281127,
        329637, 468545, 549395, 1405635, 1648185, 1736659, 2036329, 5209977, 6108987,
        8683295, 10181645, 12156613, 14254303, 19103249, 22399619, 26049885, 30544935,
        36469839, 42762909, 57309747, 60783065, 67198857, 71271515, 95516245, 111998095,
        133722743, 156797333, 182349195, 213814545, 286548735, 335994285, 401168229,
        470391999, 668613715, 783986665, 2005841145, 2351959995, 2478212393, 7434637179,
        12391061965, 17347486751, 27260336323, 37173185895, 52042460253, 81781008969,
        86737433755, 136301681615, 190822354261, 260212301265, 408905044845,
        572467062783, 954111771305]
  | 1429, 1, 1 =>
      [7145, 8519, 10003, 13387, 15719, 18255, 21435, 25557, 30009, 40161, 42595, 47157,
        50015, 66935, 78595, 93709, 110033, 127785, 150045, 200805, 235785, 281127,
        330099, 468545, 550165, 1405635, 1650495, 1739093, 5217279, 8695465, 12173651,
        19130023, 26086395, 36520953, 57390069, 60868255, 95650115, 133910161, 182604765,
        286950345, 401730483, 669550805]
  | 1429, 2, 1 =>
      [7145, 8519, 10003, 13387, 15719, 18255, 21435, 25557, 30009, 40161, 42595, 47157,
        50015, 66935, 78595, 93709, 110033, 127785, 150045, 200805, 235785, 281127,
        330099, 468545, 550165, 1405635, 1481089, 1650495, 1739093, 4443267, 5217279,
        7405445, 8695465, 10367623, 12173651, 16291979, 19130023, 22216335, 26086395,
        31102869, 36520953, 48875937, 51838115, 57390069, 60868255, 81459895, 95650115,
        114043853, 133910161, 155514345, 182604765, 244379685, 286950345, 342131559,
        401730483, 570219265, 669550805, 1710657795, 2008652415, 2116476181, 6349428543,
        10582380905, 14815333267, 23281237991, 31747142715, 44445999801, 69843713973,
        74076666335, 116406189955, 162968665937, 222229999005, 349218569865,
        488905997811, 814843329685]
  | 1429, 1, 2 =>
      [7145, 8519, 10003, 13387, 15719, 18255, 21435, 25557, 30009, 40161, 42595, 47157,
        50015, 66935, 78595, 93709, 110033, 127785, 150045, 200805, 235785, 281127,
        330099, 468545, 550165, 1405635, 1650495, 1739093, 2042041, 5217279, 6126123,
        8695465, 10210205, 12173651, 14294287, 19130023, 22462451, 26086395, 30630615,
        36520953, 42882861, 57390069, 60868255, 67387353, 71471435, 95650115, 112312255,
        133910161, 157237157, 182604765, 214414305, 286950345, 336936765, 401730483,
        471711471, 669550805, 786185785, 2008652415, 2358557355, 2485163897, 7455491691,
        12425819485, 17396147279, 27336802867, 37277458455, 52188441837, 82010408601,
        86980736395, 136684014335, 191357620069, 260942209185, 410052043005,
        574072860207, 956788100345]
  | _, _, _ => []

set_option maxRecDepth 20000 in
private theorem core_covered {q e f : ℕ} (hq : OtherPrime q)
    (hef : e = 1 ∧ f = 1 ∨ e = 2 ∧ f = 1 ∨ e = 1 ∧ f = 2) :
    Covered (coreNumber q e f).properDivisors lower (coreNumber q e f / 2) := by
  apply core_interval hq (divisorTail q e f)
  all_goals
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hef with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide +kernel

private def boxNumber (q e f g h r s : ℕ) : ℕ := coreNumber q e f * r ^ g * s ^ h

private def boxSigma (q e f g h r s : ℕ) : ℕ := coreSigma q e f * powerSum r g * powerSum s h

private def ratioNum (q u v : ℕ) : ℕ := 2304 * 1217 * q * u * v

private def ratioDen (q u v : ℕ) : ℕ := 1155 * 1216 * (q - 1) * (u - 1) * (v - 1)

private theorem box_bound {q r s u v : ℕ} (hq : 2 ≤ q) (hu : 2 ≤ u) (hv : 2 ≤ v)
    (hur : u ≤ r) (hvs : v ≤ s) (e f g h : ℕ) :
    boxSigma q e f g h r s * ratioDen q u v ≤ boxNumber q e f g h r s * ratioNum q u v := by
  have h1 := powerSum_bound (p := 1217) (b := 1217) (by decide) le_rfl e
  have h2 := powerSum_bound (p := q) (b := q) hq le_rfl f
  have h3 := powerSum_bound hu hur g
  have h4 := powerSum_bound hv hvs h
  calc
    _ = (2304 * 1155) * ((powerSum 1217 e * (1217 - 1)) * (powerSum q f * (q - 1)) *
        (powerSum r g * (u - 1)) * (powerSum s h * (v - 1))) := by
      unfold boxSigma coreSigma ratioDen; ring
    _ ≤ (2304 * 1155) * ((1217 ^ e * 1217) * (q ^ f * q) *
        (r ^ g * u) * (s ^ h * v)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4)
    _ = _ := by unfold boxNumber coreNumber ratioNum; ring

private theorem exponent_bound {q r s e f g h : ℕ} (hq : 1367 ≤ q) (hr : q + 2 ≤ r) (hs : r + 2 ≤ s)
    (hn : boxNumber q e f g h r s < 10 ^ 21) : e + f + g + h ≤ 5 := by
  have hpow : 1155 * 1217 ^ (e + f + g + h) ≤ boxNumber q e f g h r s := by
    rw [pow_add, pow_add, pow_add]
    unfold boxNumber coreNumber
    simp only [mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : 1217 ≤ q) _)
        (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : 1217 ≤ r) _)
          (Nat.pow_le_pow_left (by omega : 1217 ≤ s) _))))
  by_contra hh
  have h6 : 1155 * 1217 ^ 6 ≤ 1155 * 1217 ^ (e + f + g + h) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  exact (by decide : ¬ (1155 * 1217 ^ 6 < (10 : ℕ) ^ 21)) (h6.trans_lt (hpow.trans_lt hn))

private theorem narrow_prime_range {q r s e f g h : ℕ} (hq : OtherPrime q) (hr : q + 2 ≤ r)
    (hs : r + 2 ≤ s) (hab : 2 * boxNumber q e f g h r s < boxSigma q e f g h r s) :
    r < 2000 ∧ s < 4500 := by
  have hqlo := (other_range hq).1
  have bounded {u v : ℕ} (hu : 2 ≤ u) (hv : 2 ≤ v) (hur : u ≤ r) (hvs : v ≤ s)
      (hnum : ratioNum q u v ≤ 2 * ratioDen q u v) : False := by
    have hb := box_bound (by omega : 2 ≤ q) hu hv hur hvs e f g h
    have hd : 0 < ratioDen q u v := by
      have hq' : 0 < q - 1 := by omega
      have hu' : 0 < u - 1 := by omega
      have hv' : 0 < v - 1 := by omega
      unfold ratioDen
      positivity
    have h' := Nat.mul_lt_mul_of_pos_right hab hd
    have hk : boxNumber q e f g h r s * ratioNum q u v ≤
        (2 * boxNumber q e f g h r s) * ratioDen q u v := by
      calc
        _ ≤ boxNumber q e f g h r s * (2 * ratioDen q u v) := Nat.mul_le_mul_left _ hnum
        _ = _ := by ring
    exact (not_lt_of_ge (hb.trans hk)) h'
  constructor
  · by_contra! hb
    apply bounded (u := 2000) (v := 2000) (by decide) (by decide) hb (by omega)
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · by_contra! hb
    apply bounded (u := q + 2) (v := 4500) (by omega) (by decide) hr hb
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private def noSmall (X Y k s : ℕ) : Bool :=
  let excess := X * powerSum s k - Y * s ^ k
  decide (excess = 0 ∨ lower ≤ excess)

private def checkGap (q e f g h r : ℕ) : Bool :=
  let X := coreSigma q e f * powerSum r g
  let Y := 2 * (coreNumber q e f * r ^ g)
  let D := Y - X
  let q := X / D
  decide (lower ≤ X) && decide (lower ≤ D) &&
    noSmall X Y h (if h = 1 then q else q + 1)

private def Patterns (e f g h : ℕ) : Prop :=
  (e = 1 ∧ f = 1 ∧ g = 1 ∧ h = 1) ∨ (e = 2 ∧ f = 1 ∧ g = 1 ∧ h = 1) ∨
  (e = 1 ∧ f = 2 ∧ g = 1 ∧ h = 1) ∨ (e = 1 ∧ f = 1 ∧ g = 2 ∧ h = 1) ∨
  (e = 1 ∧ f = 1 ∧ g = 1 ∧ h = 2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem gap_checked {q e f g h r : ℕ} (hq : OtherPrime q) (hp : Patterns e f g h)
    (hr : q + 2 ≤ r) (hr' : r < 2000) : checkGap q e f g h r = true := by
  have hm : r ∈ List.range' (q + 2) (2000 - (q + 2)) := List.mem_range'_1.mpr ⟨hr, by omega⟩
  rcases hp with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  all_goals rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine List.all_eq_true.mp ?_ _ hm
    decide +kernel

private theorem tiny_excess_index {X Y s h : ℕ} (hX : lower ≤ X) (hD : lower ≤ Y - X)
    (hh : h = 1 ∨ h = 2)
    (hE : 0 < X * powerSum s h - Y * s ^ h)
    (hsmall : X * powerSum s h - Y * s ^ h < lower) :
    s = if h = 1 then X / (Y - X) else X / (Y - X) + 1 := by
  let D := Y - X
  have hp : 0 < D := (by decide : 0 < lower).trans_le hD
  have hY : Y = X + D := by
    change 0 < Y - X at hp
    change Y = X + (Y - X)
    omega
  let q := X / D
  have hq : D * q ≤ X := by
    rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp).mp le_rfl
  have hq' : X < D * (q + 1) := by
    rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self q)
  rcases hh with rfl | rfl
  · change s = q
    have hId : X * powerSum s 1 + D * s = Y * s ^ 1 + X := by
      rw [hY]; simp [powerSum]; ring
    have hs1 : D * s ≤ X := by omega
    have hs2 : X < D * (s + 1) := by rw [mul_add, mul_one]; omega
    have hle := (Nat.le_div_iff_mul_le hp).mpr (by rwa [mul_comm] : s * D ≤ X)
    have hlt := (Nat.div_lt_iff_lt_mul hp).mpr (by rwa [mul_comm] : X < (s + 1) * D)
    change s ≤ q at hle
    change q < s + 1 at hlt
    omega
  · change s = q + 1
    have hId : X * powerSum s 2 + s * (D * s) = Y * s ^ 2 + (X + s * X) := by
      rw [hY]; simp [powerSum]; ring
    have hlo : q < s := by
      by_contra! hle
      have hz := Nat.mul_le_mul_left s ((Nat.mul_le_mul_left D hle).trans hq)
      omega
    have hhi : s < q + 2 := by
      by_contra! hle
      have h₁ : D * (q + 2) ≤ D * s := Nat.mul_le_mul_left _ hle
      have h₂ : X + D ≤ D * s := by rw [show q + 2 = (q + 1) + 1 by omega, mul_add, mul_one] at h₁; omega
      have h₃ := Nat.mul_le_mul_left s h₂
      rw [mul_add] at h₃
      rw [mul_comm s D] at h₃
      omega
    omega

private theorem box_excess_lower {q r s e f g h : ℕ} (hq : OtherPrime q) (hp : Patterns e f g h)
    (hr : q + 2 ≤ r) (hr' : r < 2000)
    (hab : 2 * boxNumber q e f g h r s < boxSigma q e f g h r s) :
    lower ≤ boxSigma q e f g h r s - 2 * boxNumber q e f g h r s := by
  have hg := gap_checked hq hp hr hr'
  let X := coreSigma q e f * powerSum r g
  let Y := 2 * (coreNumber q e f * r ^ g)
  have heq : boxSigma q e f g h r s - 2 * boxNumber q e f g h r s =
      X * powerSum s h - Y * s ^ h := by
    unfold boxNumber boxSigma X Y
    rw [mul_assoc 2]
  have hE : 0 < X * powerSum s h - Y * s ^ h := heq ▸ Nat.sub_pos_of_lt hab
  rw [heq]
  by_contra! hsmall
  change (decide (lower ≤ X) && decide (lower ≤ Y - X) &&
    noSmall X Y h (if h = 1 then X / (Y - X) else X / (Y - X) + 1)) = true at hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  have hh : h = 1 ∨ h = 2 := by rcases hp with a | a | a | a | a <;> tauto
  have hi := tiny_excess_index hg.1.1 hg.1.2 hh hE hsmall
  have hex := hg.2
  rw [← hi] at hex
  exact (of_decide_eq_true hex).elim (Nat.ne_of_gt hE) (Nat.not_le.mpr hsmall)

set_option maxRecDepth 20000 in
private theorem exclude_box {q r s e f g h : ℕ} (hq : OtherPrime q) (hr : q + 2 ≤ r) (hrs : r + 2 ≤ s)
    (hrp : r.Prime) (hsp : s.Prime) (he : 1 ≤ e) (hf : 1 ≤ f) (hg : 1 ≤ g) (hh : 1 ≤ h)
    (hn : boxNumber q e f g h r s < 10 ^ 21) (hw : (boxNumber q e f g h r s).Weird) : False := by
  let m := coreNumber q e f
  let n := boxNumber q e f g h r s
  let B := m / 2
  have hrnd := prime_not_dvd_core hq hrp hr e f
  have hsnd : ¬ s ∣ m * r ^ g := by
    intro hd
    rcases hsp.dvd_mul.mp hd with hd | hd
    · exact prime_not_dvd_core hq hsp (by omega) e f hd
    · have := Nat.le_of_dvd hrp.pos (hsp.dvd_of_dvd_pow hd); omega
  have hsig : sumDiv n = boxSigma q e f g h r s := by
    unfold n boxNumber boxSigma
    rw [sumDiv_mul_pow hsp hsnd, sumDiv_mul_pow hrp hrnd, coreSigma_correct hq]
  have hab : 2 * n < boxSigma q e f g h r s := by
    rw [← hsig]; exact Nat.abundant_iff_sum_divisors.mp hw.1
  have ⟨hrlt, hslt⟩ := narrow_prime_range hq hr hrs hab
  have hexp := exponent_bound (other_range hq).1 hr hrs hn
  have hpat : Patterns e f g h := by unfold Patterns; omega
  have hcore : e = 1 ∧ f = 1 ∨ e = 2 ∧ f = 1 ∨ e = 1 ∧ f = 2 := by omega
  have hsize : 3654 + 4500 * 3654 ≤ B := by
    rcases hcore with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hbudget (p : ℕ) (hp : p ≤ 4500) : lower + p * lower ≤ B :=
    (Nat.add_le_add_left (Nat.mul_le_mul_right lower hp) lower).trans hsize
  have hmp : 0 < m := core_pos (other_prime hq) _ _
  have hcovr := cover_prime_power hmp hrp hrnd (hbudget r (by omega)) (core_covered hq hcore) g
  have hpowr : 0 < r ^ g := pow_pos hrp.pos _
  have hB : B ≤ B * r ^ g := by simpa using Nat.mul_le_mul_left B (Nat.one_le_iff_ne_zero.mpr hpowr.ne')
  have hcov := cover_prime_power (Nat.mul_pos hmp hpowr) hsp hsnd
    ((hbudget s hslt.le).trans hB) hcovr h
  have hmul : n ≤ (2 * B + 1) * r ^ g * s ^ h :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by dsimp only [B]; omega))
  have hhalf : boxSigma q e f g h r s - 2 * n ≤ B * r ^ g * s ^ h := by
    let A := boxSigma q e f g h r s
    have hqlo := (other_range hq).1
    have hbn := box_bound (r := r) (s := s) (u := 1369) (v := 1369)
      (by omega : 2 ≤ q) (by decide) (by decide) (by omega) (by omega) e f g h
    have hratio : ratioNum q 1369 1369 * 100 ≤ ratioDen q 1369 1369 * 201 := by
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hNat : 100 * A ≤ 201 * n := by
      apply Nat.le_of_mul_le_mul_right (c := ratioDen q 1369 1369) _
        (show 0 < ratioDen q 1369 1369 by
          have : 0 < q - 1 := by omega
          unfold ratioDen
          positivity)
      calc
        _ = 100 * (A * ratioDen q 1369 1369) := by ring
        _ ≤ 100 * (n * ratioNum q 1369 1369) := Nat.mul_le_mul_left _ hbn
        _ = n * (ratioNum q 1369 1369 * 100) := by ring
        _ ≤ n * (ratioDen q 1369 1369 * 201) := Nat.mul_le_mul_left _ hratio
        _ = _ := by ring
    have hBr : (2 * B + 1) * r ^ g * s ^ h ≤ 100 * (B * r ^ g * s ^ h) := by
      calc
        _ ≤ (100 * B) * r ^ g * s ^ h := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
        _ = _ := by ring
    change A - 2 * n ≤ _
    omega
  have hlower := box_excess_lower hq hpat hr hrlt hab
  rw [← hsig] at hlower hhalf
  obtain ⟨D, hD, hsum⟩ := hcov _ hlower hhalf
  exact hw.2 (excess_pseudoperfect hw.1 hD hsum)

set_option maxRecDepth 20000 in
private theorem classify {q : ℕ} (hp : q.Prime) (hlo : 1321 ≤ q) (hhi : q < 1431) :
    q = 1321 ∨ q = 1327 ∨ q = 1361 ∨ OtherPrime q := by
  unfold OtherPrime
  interval_cases q <;> first | decide | (exfalso; revert hp; decide)

end OddWeird1321

open OddWeird1321 in
set_option maxRecDepth 20000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R2_H3_R1_H4_R1_H4_R1.H1 := by
  intro ⟨h1321, h1327, h1361, h1431⟩ xs ys ⟨hx, hy, hlen⟩ hpair n hn hw hdef
  rcases ys with _ | ⟨⟨q, f⟩, ys⟩
  · simp at hlen
  obtain ⟨hlo, hqgt, hq, hqodd, hf, htail⟩ := hy
  by_cases hqhi : 1431 ≤ q
  · exact h1431 xs ((q, f) :: ys) ⟨hx, ⟨hqhi, hqgt, hq, hqodd, hf, htail⟩, hlen⟩
      hpair hn hw hdef
  have hlen' : ys.length = 2 := by simpa using hlen
  let R := fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) =>
    x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)
  have hslots (p : ℕ) (hp : p = q) : List.Forall₂ R
      [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1217,1,false),(p,1,false)] (xs ++ [(q,f)]) := by
    exact List.rel_append hx (List.Forall₂.cons ⟨hq, hp, hf, by simp⟩ List.Forall₂.nil)
  have hpair' : (∀ x ∈ (xs ++ [(q,f)]) ++ ys, x.1.Prime) ∧
      ((xs ++ [(q,f)]) ++ ys).Pairwise (fun x y => x.1 < y.1) := by
    simpa only [List.append_assoc, List.singleton_append] using hpair
  have hn' : ((xs ++ [(q,f)] ++ ys).map fun (p, e) => p ^ e).prod = n := by
    simp only [n, List.append_assoc, List.singleton_append]
  rcases classify hq hlo (by omega) with rfl | rfl | rfl | hother
  · exact h1321 (xs ++ [(1321,f)]) ys ⟨hslots 1321 rfl, htail, hlen'⟩ hpair'
      (by rw [hn']; exact hn) (by rw [hn']; exact hw) (by rw [hn']; exact hdef)
  · exact h1327 (xs ++ [(1327,f)]) ys ⟨hslots 1327 rfl, htail, hlen'⟩ hpair'
      (by rw [hn']; exact hn) (by rw [hn']; exact hw) (by rw [hn']; exact hdef)
  · exact h1361 (xs ++ [(1361,f)]) ys ⟨hslots 1361 rfl, htail, hlen'⟩ hpair'
      (by rw [hn']; exact hn) (by rw [hn']; exact hw) (by rw [hn']; exact hdef)
  · obtain ⟨⟨p₁, a₁⟩, xs₁, ha₁, hx₁, rfl⟩ := List.forall₂_cons_left_iff.mp hx
    obtain ⟨⟨p₂, a₂⟩, xs₂, ha₂, hx₂, rfl⟩ := List.forall₂_cons_left_iff.mp hx₁
    obtain ⟨⟨p₃, a₃⟩, xs₃, ha₃, hx₃, rfl⟩ := List.forall₂_cons_left_iff.mp hx₂
    obtain ⟨⟨p₄, a₄⟩, xs₄, ha₄, hx₄, rfl⟩ := List.forall₂_cons_left_iff.mp hx₃
    obtain ⟨⟨p₅, e⟩, xs₅, he, hx₅, rfl⟩ := List.forall₂_cons_left_iff.mp hx₄
    have hnil : xs₅ = [] := List.forall₂_nil_left_iff.mp hx₅
    subst xs₅
    obtain ⟨_, hp₁, _, ha₁⟩ := ha₁
    obtain ⟨_, hp₂, _, ha₂⟩ := ha₂
    obtain ⟨_, hp₃, _, ha₃⟩ := ha₃
    obtain ⟨_, hp₄, _, ha₄⟩ := ha₄
    obtain ⟨_, hp₅, he, _⟩ := he
    have h₁ := ha₁ rfl
    have h₂ := ha₂ rfl
    have h₃ := ha₃ rfl
    have h₄ := ha₄ rfl
    dsimp at hp₁ hp₂ hp₃ hp₄ hp₅ h₁ h₂ h₃ h₄
    subst p₁ p₂ p₃ p₄ p₅ a₁ a₂ a₃ a₄
    rcases ys with _ | ⟨⟨r, g⟩, _ | ⟨⟨s, h⟩, ys⟩⟩
    · simp at hlen'
    · simp at hlen'
    · have hnil : ys = [] := List.length_eq_zero_iff.mp (by simpa using hlen')
      subst ys
      obtain ⟨hr, _, hrp, _, hg, hrs, _, hsp, _, hh, _⟩ := htail
      have heq : n = boxNumber q e f g h r s := by
        dsimp only [n, List.append, List.map, List.prod, Prod.fst, Prod.snd]
        unfold boxNumber coreNumber
        norm_num
        ring
      rw [heq] at hn hw
      exact exclude_box hother hr hrs hrp hsp he hf hg hh hn hw
