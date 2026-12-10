import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R2_H3_R1_H4_R1
import Mathlib

/-!
Source: https://github.com/lefttosolve2/open-math-agents/blob/3849366417bc504f1a5583ec3cbb36b30e8fc5bb/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H1.R1.H1.R1.H1.lean

The subset-bitset and interval-addition lemmas follow the cited merged proof.
The hypotheses close four branches. The remaining four first primes use
checked proper-divisor intervals and a finite search for small excesses.
-/

open Finset

namespace OddWeird1285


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

private def OtherPrime (q : ℕ) : Prop := q = 1297 ∨ q = 1301 ∨ q = 1303 ∨ q = 1307

set_option maxRecDepth 20000 in
private theorem other_prime {q : ℕ} (hq : OtherPrime q) : q.Prime := by
  rcases hq with rfl | rfl | rfl | rfl <;> decide

private theorem other_range {q : ℕ} (hq : OtherPrime q) : 1297 ≤ q ∧ q ≤ 1307 := by
  unfold OtherPrime at hq
  omega

private theorem seed_covered {q : ℕ} (hq : OtherPrime q) : Covered (seed q).toFinset lower 17000 := by
  have hmask : ((subsetBits (seed q) >>> lower) &&& (2 ^ 13347 - 1)) = 2 ^ 13347 - 1 := by
    rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel
  have hnd : (seed q).Nodup := by rcases hq with rfl | rfl | rfl | rfl <;> decide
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
  | 1297, 1, 1 =>
      [6485, 8519, 9079, 13387, 14267, 18255, 19455, 25557, 27237, 40161, 42595, 42801,
        45395, 66935, 71335, 93709, 99869, 127785, 136185, 200805, 214005, 281127,
        299607, 468545, 499345, 1405635, 1498035, 1578449, 4735347, 7892245, 11049143,
        17362939, 23676735, 33147429, 52088817, 55245715, 86814695, 121540573, 165737145,
        260444085, 364621719, 607702865]
  | 1297, 2, 1 =>
      [6485, 8519, 9079, 13387, 14267, 18255, 19455, 25557, 27237, 40161, 42595, 42801,
        45395, 66935, 71335, 93709, 99869, 127785, 136185, 200805, 214005, 281127,
        299607, 468545, 499345, 1405635, 1481089, 1498035, 1578449, 4443267, 4735347,
        7405445, 7892245, 10367623, 11049143, 16291979, 17362939, 22216335, 23676735,
        31102869, 33147429, 48875937, 51838115, 52088817, 55245715, 81459895, 86814695,
        114043853, 121540573, 155514345, 165737145, 244379685, 260444085, 342131559,
        364621719, 570219265, 607702865, 1710657795, 1823108595, 1920972433, 5762917299,
        9604862165, 13446807031, 21130696763, 28814586495, 40340421093, 63392090289,
        67234035155, 105653483815, 147914877341, 201702105465, 316960451445,
        443744632023, 739574386705]
  | 1297, 1, 2 =>
      [6485, 8519, 9079, 13387, 14267, 18255, 19455, 25557, 27237, 40161, 42595, 42801,
        45395, 66935, 71335, 93709, 99869, 127785, 136185, 200805, 214005, 281127,
        299607, 468545, 499345, 1405635, 1498035, 1578449, 1682209, 4735347, 5046627,
        7892245, 8411045, 11049143, 11775463, 17362939, 18504299, 23676735, 25233135,
        33147429, 35326389, 52088817, 55245715, 55512897, 58877315, 86814695, 92521495,
        121540573, 129530093, 165737145, 176631945, 260444085, 277564485, 364621719,
        388590279, 607702865, 647650465, 1823108595, 1942951395, 2047248353, 6141745059,
        10236241765, 14330738471, 22519731883, 30708725295, 42992215413, 67559195649,
        71653692355, 112598659415, 157638123181, 214961077065, 337795978245,
        472914369543, 788190615905]
  | 1301, 1, 1 =>
      [6505, 8519, 9107, 13387, 14311, 18255, 19515, 25557, 27321, 40161, 42595, 42933,
        45535, 66935, 71555, 93709, 100177, 127785, 136605, 200805, 214665, 281127,
        300531, 468545, 500885, 1405635, 1502655, 1583317, 4749951, 7916585, 11083219,
        17416487, 23749755, 33249657, 52249461, 55416095, 87082435, 121915409, 166248285,
        261247305, 365746227, 609577045]
  | 1301, 2, 1 =>
      [6505, 8519, 9107, 13387, 14311, 18255, 19515, 25557, 27321, 40161, 42595, 42933,
        45535, 66935, 71555, 93709, 100177, 127785, 136605, 200805, 214665, 281127,
        300531, 468545, 500885, 1405635, 1481089, 1502655, 1583317, 4443267, 4749951,
        7405445, 7916585, 10367623, 11083219, 16291979, 17416487, 22216335, 23749755,
        31102869, 33249657, 48875937, 51838115, 52249461, 55416095, 81459895, 87082435,
        114043853, 121915409, 155514345, 166248285, 244379685, 261247305, 342131559,
        365746227, 570219265, 609577045, 1710657795, 1828731135, 1926896789, 5780690367,
        9634483945, 13488277523, 21195864679, 28903451835, 40464832569, 63587594037,
        67441387615, 105979323395, 148371052753, 202324162845, 317937970185,
        445113158259, 741855263765]
  | 1301, 1, 2 =>
      [6505, 8519, 9107, 13387, 14311, 18255, 19515, 25557, 27321, 40161, 42595, 42933,
        45535, 66935, 71555, 93709, 100177, 127785, 136605, 200805, 214665, 281127,
        300531, 468545, 500885, 1405635, 1502655, 1583317, 1692601, 4749951, 5077803,
        7916585, 8463005, 11083219, 11848207, 17416487, 18618611, 23749755, 25389015,
        33249657, 35544621, 52249461, 55416095, 55855833, 59241035, 87082435, 93093055,
        121915409, 130330277, 166248285, 177723105, 261247305, 279279165, 365746227,
        390990831, 609577045, 651651385, 1828731135, 1954954155, 2059895417, 6179686251,
        10299477085, 14419267919, 22658849587, 30898431255, 43257803757, 67976548761,
        72096339595, 113294247935, 158611947109, 216289018785, 339882743805,
        475835841327, 793059735545]
  | 1303, 1, 1 =>
      [6515, 8519, 9121, 13387, 14333, 18255, 19545, 25557, 27363, 40161, 42595, 42999,
        45605, 66935, 71665, 93709, 100331, 127785, 136815, 200805, 214995, 281127,
        300993, 468545, 501655, 1405635, 1504965, 1585751, 4757253, 7928755, 11100257,
        17443261, 23786265, 33300771, 52329783, 55501285, 87216305, 122102827, 166503855,
        261648915, 366308481, 610514135]
  | 1303, 2, 1 =>
      [6515, 8519, 9121, 13387, 14333, 18255, 19545, 25557, 27363, 40161, 42595, 42999,
        45605, 66935, 71665, 93709, 100331, 127785, 136815, 200805, 214995, 281127,
        300993, 468545, 501655, 1405635, 1481089, 1504965, 1585751, 4443267, 4757253,
        7405445, 7928755, 10367623, 11100257, 16291979, 17443261, 22216335, 23786265,
        31102869, 33300771, 48875937, 51838115, 52329783, 55501285, 81459895, 87216305,
        114043853, 122102827, 155514345, 166503855, 244379685, 261648915, 342131559,
        366308481, 570219265, 610514135, 1710657795, 1831542405, 1929858967, 5789576901,
        9649294835, 13509012769, 21228448637, 28947884505, 40527038307, 63685345911,
        67545063845, 106142243185, 148599140459, 202635191535, 318426729555,
        445797421377, 742995702295]
  | 1303, 1, 2 =>
      [6515, 8519, 9121, 13387, 14333, 18255, 19545, 25557, 27363, 40161, 42595, 42999,
        45605, 66935, 71665, 93709, 100331, 127785, 136815, 200805, 214995, 281127,
        300993, 468545, 501655, 1405635, 1504965, 1585751, 1697809, 4757253, 5093427,
        7928755, 8489045, 11100257, 11884663, 17443261, 18675899, 23786265, 25467135,
        33300771, 35653989, 52329783, 55501285, 56027697, 59423315, 87216305, 93379495,
        122102827, 130731293, 166503855, 178269945, 261648915, 280138485, 366308481,
        392193879, 610514135, 653656465, 1831542405, 1960969395, 2066233553, 6198700659,
        10331167765, 14463634871, 22728569083, 30993503295, 43390904613, 68185707249,
        72318174355, 113642845415, 159099983581, 216954523065, 340928536245,
        477299950743, 795499917905]
  | 1307, 1, 1 =>
      [6535, 8519, 9149, 13387, 14377, 18255, 19605, 25557, 27447, 40161, 42595, 43131,
        45745, 66935, 71885, 93709, 100639, 127785, 137235, 200805, 215655, 281127,
        301917, 468545, 503195, 1405635, 1509585, 1590619, 4771857, 7953095, 11134333,
        17496809, 23859285, 33402999, 52490427, 55671665, 87484045, 122477663, 167014995,
        262452135, 367432989, 612388315]
  | 1307, 2, 1 =>
      [6535, 8519, 9149, 13387, 14377, 18255, 19605, 25557, 27447, 40161, 42595, 43131,
        45745, 66935, 71885, 93709, 100639, 127785, 137235, 200805, 215655, 281127,
        301917, 468545, 503195, 1405635, 1481089, 1509585, 1590619, 4443267, 4771857,
        7405445, 7953095, 10367623, 11134333, 16291979, 17496809, 22216335, 23859285,
        31102869, 33402999, 48875937, 51838115, 52490427, 55671665, 81459895, 87484045,
        114043853, 122477663, 155514345, 167014995, 244379685, 262452135, 342131559,
        367432989, 570219265, 612388315, 1710657795, 1837164945, 1935783323, 5807349969,
        9678916615, 13550483261, 21293616553, 29036749845, 40651449783, 63880849659,
        67752416305, 106468082765, 149055315871, 203257248915, 319404248295,
        447165947613, 745276579355]
  | 1307, 1, 2 =>
      [6535, 8519, 9149, 13387, 14377, 18255, 19605, 25557, 27447, 40161, 42595, 43131,
        45745, 66935, 71885, 93709, 100639, 127785, 137235, 200805, 215655, 281127,
        301917, 468545, 503195, 1405635, 1509585, 1590619, 1708249, 4771857, 5124747,
        7953095, 8541245, 11134333, 11957743, 17496809, 18790739, 23859285, 25623735,
        33402999, 35873229, 52490427, 55671665, 56372217, 59788715, 87484045, 93953695,
        122477663, 131535173, 167014995, 179366145, 262452135, 281861085, 367432989,
        394605519, 612388315, 657675865, 1837164945, 1973027595, 2078939033, 6236817099,
        10394695165, 14552573231, 22868329363, 31184085495, 43657719693, 68604988089,
        72762866155, 114341646815, 160078305541, 218288598465, 343024940445,
        480234916623, 800391527705]
  | _, _, _ => []

set_option maxRecDepth 20000 in
private theorem core_covered {q e f : ℕ} (hq : OtherPrime q)
    (hef : e = 1 ∧ f = 1 ∨ e = 2 ∧ f = 1 ∨ e = 1 ∧ f = 2) :
    Covered (coreNumber q e f).properDivisors lower (coreNumber q e f / 2) := by
  apply core_interval hq (divisorTail q e f)
  all_goals
    rcases hq with rfl | rfl | rfl | rfl <;>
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

private theorem exponent_bound {q r s e f g h : ℕ} (hq : 1297 ≤ q) (hr : q + 2 ≤ r) (hs : r + 2 ≤ s)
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
    rcases hq with rfl | rfl | rfl | rfl <;> decide
  · by_contra! hb
    apply bounded (u := q + 2) (v := 4500) (by omega) (by decide) hr hb
    rcases hq with rfl | rfl | rfl | rfl <;> decide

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
  all_goals rcases hq with rfl | rfl | rfl | rfl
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
    rcases hq with rfl | rfl | rfl | rfl <;> decide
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
    have hbn := box_bound (r := r) (s := s) (u := 1299) (v := 1299)
      (by omega : 2 ≤ q) (by decide) (by decide) (by omega) (by omega) e f g h
    have hratio : ratioNum q 1299 1299 * 100 ≤ ratioDen q 1299 1299 * 201 := by
      rcases hq with rfl | rfl | rfl | rfl <;> decide
    have hNat : 100 * A ≤ 201 * n := by
      apply Nat.le_of_mul_le_mul_right (c := ratioDen q 1299 1299) _
        (show 0 < ratioDen q 1299 1299 by
          have : 0 < q - 1 := by omega
          unfold ratioDen
          positivity)
      calc
        _ = 100 * (A * ratioDen q 1299 1299) := by ring
        _ ≤ 100 * (n * ratioNum q 1299 1299) := Nat.mul_le_mul_left _ hbn
        _ = n * (ratioNum q 1299 1299 * 100) := by ring
        _ ≤ n * (ratioDen q 1299 1299 * 201) := Nat.mul_le_mul_left _ hratio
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
private theorem classify {q : ℕ} (hp : q.Prime) (hlo : 1285 ≤ q) (hhi : q < 1321) :
    q = 1289 ∨ q = 1291 ∨ q = 1319 ∨ OtherPrime q := by
  unfold OtherPrime
  interval_cases q <;> first | decide | (exfalso; revert hp; decide)

end OddWeird1285

open OddWeird1285 in
set_option maxRecDepth 20000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R2_H3_R1_H4_R1.H1 := by
  intro ⟨h1289, h1291, h1319, h1321⟩ xs ys ⟨hx, hy, hlen⟩ hpair n hn hw hdef
  rcases ys with _ | ⟨⟨q, f⟩, ys⟩
  · simp at hlen
  obtain ⟨hlo, hqgt, hq, hqodd, hf, htail⟩ := hy
  by_cases hqhi : 1321 ≤ q
  · exact h1321 xs ((q, f) :: ys) ⟨hx, ⟨hqhi, hqgt, hq, hqodd, hf, htail⟩, hlen⟩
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
  · exact h1289 (xs ++ [(1289,f)]) ys ⟨hslots 1289 rfl, htail, hlen'⟩ hpair'
      (by rw [hn']; exact hn) (by rw [hn']; exact hw) (by rw [hn']; exact hdef)
  · exact h1291 (xs ++ [(1291,f)]) ys ⟨hslots 1291 rfl, htail, hlen'⟩ hpair'
      (by rw [hn']; exact hn) (by rw [hn']; exact hw) (by rw [hn']; exact hdef)
  · exact h1319 (xs ++ [(1319,f)]) ys ⟨hslots 1319 rfl, htail, hlen'⟩ hpair'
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
