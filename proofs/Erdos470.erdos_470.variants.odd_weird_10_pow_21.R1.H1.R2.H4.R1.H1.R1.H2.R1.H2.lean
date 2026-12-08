import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R1_H2_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Tauto

/-!
Proof of H2: ten odd prime factors, 3^2 || n, 5 not dividing n, 7 | n, n < 10^21.

Part A (large excess: 66 <= sigma(n) - 2*n):
Adaptive-C divisor coverage (DenseC C n with 1 <= C <= 66) verified by a 133-node
squarefree-core certificate tree combining checkBaseC, extendFixedC, Ratio.excludes,
primitivity lower bounds, and sizeCoveredC.

Part B (small excess: sigma(n) - 2*n < 66):
First, 4 | sigma(n) (otherwise at least 8 of the 9 primes >= 7 have exponent >= 2,
forcing n >= 9 * (7*11*13*17*19*23*29*31)^2 * 37 > 10^21), so E = sigma(n) - 2*n = 2 (mod 4).
Immediate subset sums handle 13 | n and (9 | sigma(n) with 11 | n or 17 | n).
The remaining cases (9 | sigma(n) with 11,13,17 not dividing n; 3 not dividing sigma(n);
and 3 || sigma(n)) are closed by one unified kernel-checked congruence branch-and-bound.
-/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R1_H2_R1.H2Proof

open Finset ArithmeticFunction
open scoped BigOperators

open private LIMIT sigma_prime_pow_succ sigma_prime_pow_mul_pred_lt
  pseudoperfect_of_excess_subset powSum powSum_eq_sigma sigma_deficient
  excess_lt_sigma_ordCompl3 Covered subsetSumIntervalInsert covered_mul_extend
  subsetMask subsetSum_of_testBit strictlyInc strictlyInc_nodup checkGreedy
  checkBitsRange testBit_of_checkBitsRange baseNumber baseDivs scale_sum
  sigma_list_prod pow_eq_one_mul oddNum oddDen oddAtLeast trial isPrimeB
  isPrimeB_of_prime oddAtLeast_ge oddAtLeast_le oddAtLeast_odd primeFloor
  primeFloor_ge primeFloor_le sorted_three sigma_nine squarefree_sigma
  from OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R1_H2_R1

private structure Problem (n : ℕ) : Prop where
  size : n < LIMIT
  abundant : n.Abundant
  primitive : ∀ d ∈ n.properDivisors, d.Deficient

private lemma Problem.abund {n : ℕ} (h : Problem n) : 2 * n < sigma 1 n := by
  rw [sigma_one_apply]
  exact Nat.abundant_iff_sum_divisors.mp h.abundant

private abbrev numProd (n : ℕ) (ps : List ℕ) : ℕ := (ps.map fun p => p ^ n.factorization p).prod
private abbrev sigProd (n : ℕ) (ps : List ℕ) : ℕ := (ps.map fun p => sigma 1 (p ^ n.factorization p)).prod

private structure Rest (n m : ℕ) (ps : List ℕ) : Prop where
  sorted : ps.Pairwise (· < ·)
  prime : ∀ p ∈ ps, p.Prime
  odd : ∀ p ∈ ps, Odd p
  exp : ∀ p ∈ ps, 1 ≤ n.factorization p
  free : ∀ p ∈ ps, ¬ p ∣ m
  eq_mul : n = m * numProd n ps

private lemma numProd_pos {n : ℕ} {ps : List ℕ} (hprime : ∀ p ∈ ps, Nat.Prime p) :
    0 < numProd n ps := by
  induction ps with
  | nil => simp [numProd]
  | cons p ps ih =>
    simp only [numProd, List.map_cons, List.prod_cons]
    exact Nat.mul_pos (pow_pos (hprime p (by simp)).pos _)
      (ih fun q hq => hprime q (by simp [hq]))

private lemma Rest.m_pos {n m : ℕ} {ps : List ℕ} (h : Rest n m ps) (P : Problem n) : 0 < m := by
  have hh := P.abundant.pos
  rw [h.eq_mul] at hh
  exact Nat.pos_of_mul_pos_right hh

private lemma Rest.m_dvd {n m : ℕ} {ps : List ℕ} (h : Rest n m ps) : m ∣ n :=
  h.eq_mul ▸ dvd_mul_right m (numProd n ps)

private lemma Rest.m_lt {n m : ℕ} {ps : List ℕ} (h : Rest n m ps) (P : Problem n)
    (hne : ps ≠ []) : m < n := by
  cases ps with
  | nil => exact (hne rfl).elim
  | cons p ps =>
    have hp := h.prime p (by simp)
    have he := h.exp p (by simp)
    have hpos : 0 < numProd n ps := numProd_pos (fun q hq => h.prime q (by simp [hq]))
    have htwo : 2 ≤ p ^ n.factorization p * numProd n ps :=
      (hp.two_le.trans (Nat.le_self_pow (by omega) p)).trans (Nat.le_mul_of_pos_right _ hpos)
    calc m < m * (p ^ n.factorization p * numProd n ps) := by
           simpa using Nat.mul_lt_mul_of_pos_left (show 1 < _ by omega) (h.m_pos P)
         _ = n := h.eq_mul.symm

private lemma Rest.deficient {n m : ℕ} {ps : List ℕ} (h : Rest n m ps) (P : Problem n)
    (hne : ps ≠ []) : sigma 1 m < 2 * m :=
  sigma_deficient P.primitive h.m_dvd (h.m_lt P hne)

private lemma Rest.sigma_mul_head {n m p : ℕ} {ps : List ℕ} (h : Rest n m (p :: ps)) (e : ℕ) :
    sigma 1 (m * p ^ e) = sigma 1 m * powSum p e := by
  have hp := h.prime p (by simp)
  have hcop := (hp.coprime_iff_not_dvd.mpr (h.free p (by simp))).symm.pow_right e
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop, powSum_eq_sigma hp]

private lemma Rest.push {n m p : ℕ} {ps : List ℕ} (h : Rest n m (p :: ps)) :
    Rest n (m * p ^ n.factorization p) ps := by
  have hpair := List.pairwise_cons.mp h.sorted
  refine ⟨hpair.2, fun q hq => h.prime q (by simp [hq]), fun q hq => h.odd q (by simp [hq]),
    fun q hq => h.exp q (by simp [hq]), ?_, ?_⟩
  · intro q hq hd
    have hqP := h.prime q (by simp [hq])
    rcases hqP.dvd_mul.mp hd with hqm | hqp
    · exact h.free q (by simp [hq]) hqm
    · have he := (Nat.prime_dvd_prime_iff_eq hqP (h.prime p (by simp))).mp
        (hqP.dvd_of_dvd_pow hqp)
      exact (hpair.1 q hq).ne he.symm
  · simpa only [numProd, List.map_cons, List.prod_cons, mul_assoc] using h.eq_mul

private lemma Rest.sigma_eq {n m : ℕ} {ps : List ℕ} (h : Rest n m ps) :
    sigma 1 n = sigma 1 m * sigProd n ps := by
  have hnd := h.sorted.imp Nat.ne_of_lt
  have hc : m.Coprime (numProd n ps) := by
    change m.Coprime ((ps.map fun p => p ^ n.factorization p).prod)
    rw [← List.prod_toFinset _ hnd]
    apply Nat.Coprime.prod_right
    intro p hp
    have hmem := List.mem_toFinset.mp hp
    exact (((h.prime p hmem).coprime_iff_not_dvd.mpr (h.free p hmem)).symm).pow_right _
  conv_lhs => rw [h.eq_mul]
  rw [isMultiplicative_sigma.map_mul_of_coprime hc]
  exact congrArg (sigma 1 m * ·) (sigma_list_prod hnd h.prime _)

private lemma oddGap {p q : ℕ} (hp : Odd p) (hq : Odd q) (hlt : p < q) : p + 2 ≤ q := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hq
  omega

private lemma Rest.lower_next {n m p lo : ℕ} {ps : List ℕ}
    (h : Rest n m (p :: ps)) (hlo : lo ≤ p) : ∀ q ∈ ps, lo + 2 ≤ q := by
  intro q hq
  have hpq := (List.pairwise_cons.mp h.sorted).1 q hq
  exact (Nat.add_le_add_right hlo _).trans (oddGap (h.odd p (by simp)) (h.odd q (by simp [hq])) hpq)

private lemma Rest.tailBounds {n m lo : ℕ} {ps : List ℕ} (h : Rest n m ps)
    (hlo0 : 1 ≤ lo) (hlo : ∀ p ∈ ps, lo ≤ p) :
    oddNum ps.length lo ≤ numProd n ps ∧
      sigProd n ps * oddDen ps.length lo ≤ numProd n ps * oddNum ps.length lo := by
  induction ps generalizing lo m with
  | nil => simp [oddNum, oddDen, numProd, sigProd]
  | cons p ps ih =>
    have hp := h.prime p (by simp)
    have hle : lo ≤ p := hlo p (by simp)
    obtain ⟨hN, hR⟩ := ih h.push (by omega : 1 ≤ lo + 2) (h.lower_next hle)
    have hpow := Nat.le_self_pow (show n.factorization p ≠ 0 by have := h.exp p (by simp); omega) p
    have hratio := (sigma_prime_pow_mul_pred_lt hp (n.factorization p)).le
    have hpos : 0 < p - 1 := by have := hp.two_le; omega
    have hcross : p * (lo - 1) ≤ lo * (p - 1) := by
      zify [hlo0, show 1 ≤ p by omega]
      nlinarith only [show (lo : ℤ) ≤ p by exact_mod_cast hle]
    have hs : sigma 1 (p ^ n.factorization p) * (lo - 1) ≤ p ^ n.factorization p * lo := by
      apply Nat.le_of_mul_le_mul_right _ hpos
      calc sigma 1 (p ^ n.factorization p) * (lo - 1) * (p - 1) =
          (sigma 1 (p ^ n.factorization p) * (p - 1)) * (lo - 1) := by ring
        _ ≤ (p ^ n.factorization p * p) * (lo - 1) := Nat.mul_le_mul_right _ hratio
        _ ≤ p ^ n.factorization p * lo * (p - 1) := by
          simpa only [mul_assoc] using Nat.mul_le_mul_left (p ^ n.factorization p) hcross
    refine ⟨Nat.mul_le_mul (hle.trans hpow) hN, ?_⟩
    simp only [List.length_cons, oddNum, oddDen]
    calc sigma 1 (p ^ n.factorization p) * sigProd n ps *
          ((lo - 1) * oddDen ps.length (lo + 2)) =
        (sigma 1 (p ^ n.factorization p) * (lo - 1)) * (sigProd n ps * oddDen ps.length (lo + 2)) := by ring
      _ ≤ (p ^ n.factorization p * lo) * (numProd n ps * oddNum ps.length (lo + 2)) :=
        Nat.mul_le_mul hs hR
      _ = p ^ n.factorization p * numProd n ps * (lo * oddNum ps.length (lo + 2)) := by ring


private lemma Rest.all_ge_head {n m p b : ℕ} {ps : List ℕ}
    (h : Rest n m (p :: ps)) (hb : b ≤ p) : ∀ q ∈ p :: ps, b ≤ q := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact hb
  · exact hb.trans ((List.pairwise_cons.mp h.sorted).1 q hq).le

private lemma Rest.floor_push {n m m₀ p lo : ℕ} {ps : List ℕ} (h : Rest n m (p :: ps))
    (hm : m₀ ≤ m) (hlo : lo ≤ p) : m₀ * lo ≤ m * p ^ n.factorization p := by
  have hpow := Nat.le_self_pow (show n.factorization p ≠ 0 by
    have := h.exp p (by simp); omega) p
  exact Nat.mul_le_mul hm (hlo.trans hpow)


private lemma initialRest {n : ℕ} {ps : List ℕ} (P : Problem n) (ho : Odd n)
    (hs : n.primeFactors.sort = 3 :: ps) :
    Rest n (3 ^ n.factorization 3) ps := by
  have hsort : (3 :: ps).Pairwise (· < ·) :=
    hs ▸ List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort n.primeFactors)
  have hpair := List.pairwise_cons.mp hsort
  have hmem (p : ℕ) (hp : p ∈ ps) : p ∈ n.primeFactors := by
    rw [← Finset.mem_sort (r := (· ≤ ·)), hs]
    exact List.mem_cons_of_mem _ hp
  refine ⟨hpair.2, fun p hp => Nat.prime_of_mem_primeFactors (hmem p hp),
    fun p hp => ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors (hmem p hp)), ?_, ?_, ?_⟩
  · intro p hp
    have hq := hmem p hp
    exact (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd
      P.abundant.pos.ne' (Nat.dvd_of_mem_primeFactors hq)
  · intro p hp hd
    have hpp := Nat.prime_of_mem_primeFactors (hmem p hp)
    have h' := (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_three).mp (hpp.dvd_of_dvd_pow hd)
    exact (hpair.1 p hp).ne h'.symm
  · have he := Nat.prod_primeFactors_pow_factorization P.abundant.pos.ne'
    rw [← Finset.sort_toFinset n.primeFactors (· ≤ ·),
      List.prod_toFinset _ (Finset.sort_nodup n.primeFactors (· ≤ ·)), hs] at he
    exact he


-- Passing a block of fixed prime powers leaves a sorted residual tail.
private lemma Rest.pushList {n m : ℕ} {xs ps : List ℕ} (h : Rest n m (xs ++ ps)) :
    Rest n (m * numProd n xs) ps := by
  induction xs generalizing m with
  | nil => simpa [numProd] using h
  | cons p xs ih =>
    change Rest n m (p :: (xs ++ ps)) at h
    simpa only [numProd, List.map_cons, List.prod_cons, mul_assoc] using ih h.push

private lemma prod_dvd_numProd (n : ℕ) {xs : List ℕ}
    (he : ∀ p ∈ xs, 1 ≤ n.factorization p) : xs.prod ∣ numProd n xs := by
  induction xs with
  | nil => simp [numProd]
  | cons p xs ih =>
    simp only [numProd, List.map_cons, List.prod_cons]
    exact Nat.mul_dvd_mul
      (by simpa only [pow_one] using pow_dvd_pow p (he p (by simp)))
      (ih fun q hq => he q (by simp [hq]))


private def sharpBounds : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (1, 1)
  | k + 1, lo =>
    let p := primeFloor lo
    let t := sharpBounds k (p + 2)
    (p * t.1, (p - 1) * t.2)

private lemma sharpDen_pos (k : ℕ) {lo : ℕ} (hlo : 2 ≤ lo) :
    0 < (sharpBounds k lo).2 := by
  induction k generalizing lo with
  | zero => simp [sharpBounds]
  | succ k ih =>
    have hh := hlo.trans (primeFloor_ge lo)
    exact Nat.mul_pos (by omega) (ih (by omega))

private def sharpDead (k lo m T : ℕ) : Bool :=
  let B := sharpBounds k lo
  decide (LIMIT ≤ m * B.1) || decide (T * B.1 ≤ 2 * m * B.2)

private lemma Rest.sharpBounds {n m lo : ℕ} {ps : List ℕ} (h : Rest n m ps)
    (hlo0 : 1 ≤ lo) (hlo : ∀ p ∈ ps, lo ≤ p) :
    (H2Proof.sharpBounds ps.length lo).1 ≤ numProd n ps ∧
      sigProd n ps * (H2Proof.sharpBounds ps.length lo).2 ≤ numProd n ps * (H2Proof.sharpBounds ps.length lo).1 := by
  induction ps generalizing lo m with
  | nil => simp [H2Proof.sharpBounds, numProd, sigProd]
  | cons p ps ih =>
    have hp := h.prime p (by simp)
    let b := primeFloor lo
    have hb₀ : 1 ≤ b := hlo0.trans (primeFloor_ge lo)
    have hle : b ≤ p := primeFloor_le hp (h.odd p (by simp)) (hlo p (by simp))
    obtain ⟨hN, hR⟩ := ih h.push (by omega : 1 ≤ b + 2) (h.lower_next hle)
    have hpow := Nat.le_self_pow (show n.factorization p ≠ 0 by have := h.exp p (by simp); omega) p
    have hratio := (sigma_prime_pow_mul_pred_lt hp (n.factorization p)).le
    have hpos : 0 < p - 1 := by have := hp.two_le; omega
    have hcross : p * (b - 1) ≤ b * (p - 1) := by
      zify [hb₀, show 1 ≤ p by omega]
      nlinarith only [show (b : ℤ) ≤ p by exact_mod_cast hle]
    have hs : sigma 1 (p ^ n.factorization p) * (b - 1) ≤ p ^ n.factorization p * b := by
      apply Nat.le_of_mul_le_mul_right _ hpos
      calc sigma 1 (p ^ n.factorization p) * (b - 1) * (p - 1) =
          (sigma 1 (p ^ n.factorization p) * (p - 1)) * (b - 1) := by ring
        _ ≤ (p ^ n.factorization p * p) * (b - 1) := Nat.mul_le_mul_right _ hratio
        _ ≤ p ^ n.factorization p * b * (p - 1) := by
          simpa only [mul_assoc] using Nat.mul_le_mul_left (p ^ n.factorization p) hcross
    refine ⟨Nat.mul_le_mul (hle.trans hpow) hN, ?_⟩
    simp only [List.length_cons, H2Proof.sharpBounds]
    calc sigma 1 (p ^ n.factorization p) * sigProd n ps *
          ((b - 1) * (H2Proof.sharpBounds ps.length (b + 2)).2) =
        (sigma 1 (p ^ n.factorization p) * (b - 1)) * (sigProd n ps * (H2Proof.sharpBounds ps.length (b + 2)).2) := by ring
      _ ≤ (p ^ n.factorization p * b) * (numProd n ps * (H2Proof.sharpBounds ps.length (b + 2)).1) :=
        Nat.mul_le_mul hs hR
      _ = p ^ n.factorization p * numProd n ps * (b * (H2Proof.sharpBounds ps.length (b + 2)).1) := by ring


private def small13Divs : List ℕ := [1, 3, 9, 13, 39]

private lemma small13Pseudo {n : ℕ} (P : Problem n) (hd : 117 ∣ n)
    (hσ : 13 ∣ sigma 1 n) (he : sigma 1 n - 2 * n < 66) : n.Pseudoperfect := by
  let e := sigma 1 n - 2 * n
  have hE : 13 ∣ e := Nat.dvd_sub hσ (dvd_mul_of_dvd_right
    ((show 13 ∣ 117 by decide).trans hd) 2)
  have he₀ : 1 ≤ e := by have := P.abund; omega
  have htab : (List.range' 1 65).all (fun x =>
      decide (x % 13 ≠ 0) || (subsetMask small13Divs).testBit x) = true := by decide +kernel
  have her : e ∈ List.range' 1 65 := List.mem_range'_1.mpr ⟨he₀, he⟩
  have hb := List.all_eq_true.mp htab e her
  simp only [Nat.mod_eq_zero_of_dvd hE, ne_eq, not_true_eq_false, decide_false,
    Bool.false_or] at hb
  have hnd : small13Divs.Nodup := by decide
  have hdivs : small13Divs.all (fun d => decide (d ∣ 117 ∧ d < 117)) = true := by decide +kernel
  obtain ⟨A, hA, hsum⟩ := subsetSum_of_testBit hnd hb
  refine pseudoperfect_of_excess_subset P.abundant (t := A) ?_ hsum
  intro d h
  have hy := of_decide_eq_true (List.all_eq_true.mp hdivs d (List.mem_toFinset.mp (hA h)))
  exact Nat.mem_properDivisors.mpr ⟨hy.1.trans hd, hy.2.trans_le (Nat.le_of_dvd P.abundant.pos hd)⟩


private def Ratio (m a b : ℕ) : Prop := sigma 1 m * b ≤ m * a

private lemma Ratio.push {n m p a b : ℕ} {ps : List ℕ} (h : Rest n m (p :: ps))
    (hr : Ratio m a b) : Ratio (m * p ^ n.factorization p) (a * p) (b * (p - 1)) := by
  unfold Ratio at hr ⊢
  rw [h.sigma_mul_head, powSum_eq_sigma (h.prime p (by simp))]
  have hh := Nat.mul_le_mul hr
    (sigma_prime_pow_mul_pred_lt (h.prime p (by simp)) (n.factorization p)).le
  convert hh using 1 <;> ring

private lemma Ratio.excludes {n m a b lo : ℕ} {ps : List ℕ} (P : Problem n) (h : Rest n m ps)
    (hr : Ratio m a b) (hb : 0 < b) (hlo₀ : 2 ≤ lo) (hlo : ∀ p ∈ ps, lo ≤ p)
    (hc : a * (H2Proof.sharpBounds ps.length lo).1 ≤ 2 * b * (H2Proof.sharpBounds ps.length lo).2) :
    False := by
  have hTail := (h.sharpBounds (by omega : 1 ≤ lo) hlo).2
  have h1 := Nat.mul_le_mul (show sigma 1 m * b ≤ m * a from hr) hTail
  have hw : sigma 1 n * (b * (H2Proof.sharpBounds ps.length lo).2) ≤
      n * (a * (H2Proof.sharpBounds ps.length lo).1) := by
    rw [h.sigma_eq]
    conv_rhs => rw [h.eq_mul]
    convert h1 using 1 <;> ring
  have h2 := Nat.mul_le_mul_left n hc
  have ht := Nat.mul_lt_mul_of_pos_right P.abund (Nat.mul_pos hb (sharpDen_pos ps.length hlo₀))
  have h2' : n * (2 * b * (H2Proof.sharpBounds ps.length lo).2) =
      2 * n * (b * (H2Proof.sharpBounds ps.length lo).2) := by ring
  rw [h2'] at h2
  exact (not_lt_of_ge (hw.trans h2)) ht


-- ============================================================================
-- Part A: Adaptive-C divisor coverage and squarefree-core certificate
-- ============================================================================

private inductive GrowC (C : ℕ) (P : Finset ℕ) : Finset ℕ → Prop
  | start : GrowC C P P
  | insert {D : Finset ℕ} {d : ℕ} : GrowC C P D → d ∉ D →
      2 * C + d ≤ (∑ x ∈ D, x) + 1 → GrowC C P (insert d D)

private lemma GrowC.covered {C : ℕ} {P D : Finset ℕ} (h : GrowC C P D)
    (hP : Covered P C ((∑ x ∈ P, x) - C)) :
    Covered D C ((∑ x ∈ D, x) - C) := by
  induction h with
  | start => exact hP
  | @insert D d hD hd hb ih =>
    rw [Finset.sum_insert hd, show d + (∑ x ∈ D, x) - C = (∑ x ∈ D, x) - C + d by omega]
    exact subsetSumIntervalInsert hd ih (by omega)

private lemma checkGreedy_growC {C : ℕ} {P : Finset ℕ} :
    ∀ {rest : List ℕ} {D : Finset ℕ},
      checkGreedy C (∑ x ∈ D, x) rest = true →
      rest.Nodup → (∀ d ∈ rest, d ∉ D) → GrowC C P D → GrowC C P (D ∪ rest.toFinset)
  | [], _, _, _, _, h => by simpa using h
  | d :: rest, D, hchk, hnd, hdisj, h => by
    simp only [checkGreedy, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hd : d ∉ D := hdisj d (by simp)
    have hnext : checkGreedy C (∑ x ∈ insert d D, x) rest = true := by
      simpa [Finset.sum_insert hd, Nat.add_comm] using hchk.2
    have hdisj' : ∀ x ∈ rest, x ∉ insert d D := by
      intro x hx hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact hnot hx
      · exact hdisj x (by simp [hx]) hm
    have hg := checkGreedy_growC hnext hnd' hdisj' (h.insert hd hchk.1)
    have heq : insert d D ∪ rest.toFinset = D ∪ (d :: rest).toFinset := by
      ext x
      simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
      tauto
    rwa [heq] at hg

private def listMax : List ℕ → ℕ
  | [] => 0
  | a :: as => max a (listMax as)

private lemma le_listMax : ∀ {xs : List ℕ} {x : ℕ}, x ∈ xs → x ≤ listMax xs
  | _ :: _, _, .head _ => le_max_left _ _
  | _ :: _, _, .tail _ h => (le_listMax h).trans (le_max_right _ _)

private def checkBaseC (C : ℕ) (xs : List ℕ) (k : ℕ) : Bool :=
  let ds := baseDivs 2 xs
  let pref := ds.take k
  let S := ds.sum
  let pmax := listMax xs
  decide (1 ≤ C) && decide (C ≤ 66) &&
  strictlyInc ds &&
  ds.all (fun d => baseNumber 2 xs % d == 0 && decide (d < baseNumber 2 xs)) &&
  pref.all (fun d => decide (2 * C + pmax * d ≤ S + 1)) &&
  decide (2 * baseNumber 2 xs + 3 * C ≤ 3 * S) &&
  decide (2 * C ≤ pref.sum) &&
  checkBitsRange (subsetMask pref) C (pref.sum - C) &&
  checkGreedy C pref.sum (ds.drop k)

private def ExtendableC (C pmax : ℕ) (P : Finset ℕ) (m : ℕ) : Prop :=
  ∃ D : Finset ℕ, D ⊆ m.properDivisors ∧ GrowC C P D ∧
    (∀ d ∈ P, 2 * C + pmax * d ≤ (∑ x ∈ D, x) + 1) ∧
    2 * m + 3 * C ≤ 3 * ∑ d ∈ D, d

private lemma baseSeedC {C k : ℕ} {xs : List ℕ} (hchk : checkBaseC C xs k = true) :
    1 ≤ C ∧ C ≤ 66 ∧
      ∃ P : Finset ℕ, Covered P C ((∑ d ∈ P, d) - C) ∧
        ExtendableC C (listMax xs) P (baseNumber 2 xs) := by
  set ds := baseDivs 2 xs with hds
  set pref := ds.take k with hpref
  set rest := ds.drop k with hrest
  simp only [checkBaseC, ← hds, ← hpref, ← hrest, Bool.and_eq_true, List.all_eq_true,
    beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hC1, hC66⟩, hinc⟩, hdvd⟩, hsmall⟩, hratio⟩, _⟩, hbits⟩, hgreedy⟩ := hchk
  have hnd : ds.Nodup := strictlyInc_nodup hinc
  have hsplit : pref ++ rest = ds := List.take_append_drop k ds
  have hnd_split : (pref ++ rest).Nodup := hsplit.symm ▸ hnd
  have hpnd := (List.nodup_append.mp hnd_split).1
  have hrnd := (List.nodup_append.mp hnd_split).2.1
  have hdisj : ∀ d ∈ rest, d ∉ pref.toFinset := by
    intro d hd hm
    exact (List.nodup_append.mp hnd_split).2.2 d (List.mem_toFinset.mp hm) d hd rfl
  have hsumP : ∑ d ∈ pref.toFinset, d = pref.sum := by simpa using List.sum_toFinset id hpnd
  have hsumD : ∑ d ∈ ds.toFinset, d = ds.sum := by simpa using List.sum_toFinset id hnd
  refine ⟨hC1, hC66, pref.toFinset, ?_, ds.toFinset, ?_, ?_, ?_, hsumD.symm ▸ hratio⟩
  · rw [hsumP]
    intro x hlo hhi
    exact subsetSum_of_testBit hpnd (testBit_of_checkBitsRange hbits hlo hhi)
  · intro d hd
    have h := hdvd d (List.mem_toFinset.mp hd)
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h.1, h.2⟩
  · rw [← hsplit, List.toFinset_append]
    exact checkGreedy_growC (by rwa [hsumP]) hrnd hdisj .start
  · intro d hd
    rw [hsumD]
    exact hsmall d (List.mem_toFinset.mp hd)

private lemma growC_union_of_small {C : ℕ} {P D E : Finset ℕ} (hD : GrowC C P D)
    (hsmall : ∀ d ∈ E, 2 * C + d ≤ (∑ x ∈ D, x) + 1) :
    GrowC C P (D ∪ E) := by
  induction E using Finset.induction_on with
  | empty => simpa using hD
  | @insert d E _ ih =>
    have hg := ih (fun x hx => hsmall x (Finset.mem_insert_of_mem hx))
    have hd := hsmall d (Finset.mem_insert_self d E)
    have hsum := Finset.sum_le_sum_of_subset (f := id)
      (Finset.subset_union_left (s₁ := D) (s₂ := E))
    change (∑ x ∈ D, x) ≤ ∑ x ∈ D ∪ E, x at hsum
    rw [Finset.union_insert]
    by_cases hm : d ∈ D ∪ E
    · simpa [Finset.insert_eq_of_mem hm] using hg
    · exact hg.insert hm (by omega)

private lemma growC_union_image {C : ℕ} {P D E : Finset ℕ} {p : ℕ} (hC : 1 ≤ C) (hp : 0 < p)
    (hD : GrowC C P D) (hE : GrowC C P E)
    (hsmall : ∀ d ∈ P, 2 * C + p * d ≤ (∑ x ∈ D, x) + 1) :
    GrowC C P (D ∪ E.image (p * ·)) := by
  induction hE with
  | start =>
    apply growC_union_of_small hD
    intro d hd
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
    exact hsmall x hx
  | @insert E d _ _ hstep ih =>
    rw [Finset.image_insert, Finset.union_insert]
    by_cases hd : p * d ∈ D ∪ E.image (p * ·)
    · simpa [Finset.insert_eq_of_mem hd] using ih
    · apply ih.insert hd
      have hsum := Finset.sum_le_sum_of_subset (f := id)
        (Finset.subset_union_right (s₁ := D) (s₂ := E.image (p * ·)))
      change (∑ x ∈ E.image (p * ·), x) ≤ ∑ x ∈ D ∪ E.image (p * ·), x at hsum
      rw [scale_sum hp] at hsum
      have hb := Nat.mul_le_mul_left p hstep
      nlinarith only [hb, hsum, hp, hC]

private lemma extend_onceC {C pmax : ℕ} {P : Finset ℕ} {m p : ℕ}
    (hC : 1 ≤ C) (hp : 0 < p) (hple : p ≤ pmax) (hm : ExtendableC C pmax P m) :
    ExtendableC C pmax P (m * p) := by
  obtain ⟨D, hD, hg, hP, hmass⟩ := hm
  have hs : ∀ d ∈ P, 2 * C + p * d ≤ (∑ x ∈ D, x) + 1 := by
    intro d hd
    have h1 := hP d hd
    have h2 := Nat.mul_le_mul_right d hple
    omega
  let E := D ∪ D.image (p * ·)
  have hSE0 := Finset.sum_le_sum_of_subset (f := id)
    (show D ⊆ E from Finset.subset_union_left)
  have hSE := Finset.sum_le_sum_of_subset (f := id)
    (show D.image (p * ·) ⊆ E from Finset.subset_union_right)
  change (∑ x ∈ D, x) ≤ ∑ x ∈ E, x at hSE0
  change (∑ x ∈ D.image (p * ·), x) ≤ ∑ x ∈ E, x at hSE
  rw [scale_sum hp] at hSE
  refine ⟨E, ?_, growC_union_image hC hp hg hg hs, ?_, ?_⟩
  · intro d hd
    rcases Finset.mem_union.mp hd with hd | hd
    · obtain ⟨h1, h2⟩ := Nat.mem_properDivisors.mp (hD hd)
      exact Nat.mem_properDivisors.mpr
        ⟨dvd_mul_of_dvd_left h1 _, h2.trans_le (Nat.le_mul_of_pos_right m hp)⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨h1, h2⟩ := Nat.mem_properDivisors.mp (hD hx)
      rw [mul_comm p x]
      exact Nat.mem_properDivisors.mpr
        ⟨mul_dvd_mul h1 dvd_rfl, Nat.mul_lt_mul_of_pos_right h2 hp⟩
  · intro d hd
    have := hP d hd
    omega
  · have hpm := Nat.mul_le_mul_left p hmass
    nlinarith only [hpm, hSE, hp]

private lemma extend_powC {C pmax : ℕ} {P : Finset ℕ} {m p : ℕ}
    (hC : 1 ≤ C) (hp : 0 < p) (hple : p ≤ pmax) (hm : ExtendableC C pmax P m) (k : ℕ) :
    ExtendableC C pmax P (m * p ^ k) := by
  induction k with
  | zero => simpa using hm
  | succ k ih =>
    rw [pow_succ, ← mul_assoc]
    exact extend_onceC hC hp hple ih

private lemma extendFixedC {C pmax n m : ℕ} {P : Finset ℕ} {xs ps : List ℕ}
    (hC : 1 ≤ C) (h : Rest n m (xs ++ ps)) (hbound : ∀ p ∈ xs, p ≤ pmax)
    (hm : ExtendableC C pmax P (m * xs.prod)) :
    ExtendableC C pmax P (m * numProd n xs) := by
  induction xs generalizing m with
  | nil => simpa [numProd] using hm
  | cons p xs ih =>
    change Rest n m (p :: (xs ++ ps)) at h
    have he := h.exp p (by simp)
    have hg := extend_powC hC (h.prime p (by simp)).pos (hbound p (by simp)) hm
      (n.factorization p - 1)
    have heq : m * (p :: xs).prod * p ^ (n.factorization p - 1) =
        (m * p ^ n.factorization p) * xs.prod := by
      rw [List.prod_cons, pow_eq_one_mul he]
      ac_rfl
    rw [heq] at hg
    simpa only [numProd, List.map_cons, List.prod_cons, mul_assoc] using
      ih h.push (fun q hq => hbound q (by simp [hq])) hg

private def DenseC (C m : ℕ) : Prop :=
  ∃ D : Finset ℕ, D ⊆ m.properDivisors ∧
    2 * m + 3 * C ≤ 3 * ∑ d ∈ D, d ∧
    Covered D C ((∑ d ∈ D, d) - C)

private lemma ExtendableC.denseC {C pmax : ℕ} {P : Finset ℕ} {m : ℕ}
    (h : ExtendableC C pmax P m) (hP : Covered P C ((∑ x ∈ P, x) - C)) : DenseC C m := by
  obtain ⟨D, hD, hGrow, _, hmass⟩ := h
  exact ⟨D, hD, hmass, hGrow.covered hP⟩

private lemma denseC_arith {C m p S : ℕ} (hstep : (p + 1) * (3 * C) ≤ 2 * m)
    (hmass : 2 * m + 3 * C ≤ 3 * S) :
    (p + 2) * C ≤ S + 1 ∧ 2 * C ≤ S := by
  have h : 3 * ((p + 2) * C) ≤ 3 * S := calc
    3 * ((p + 2) * C) = (p + 1) * (3 * C) + 3 * C := by ring
    _ ≤ 2 * m + 3 * C := Nat.add_le_add_right hstep _
    _ ≤ 3 * S := hmass
  have hS := Nat.le_of_mul_le_mul_left h (by decide : 0 < 3)
  exact ⟨hS.trans (Nat.le_succ _), (Nat.mul_le_mul_right C (Nat.le_add_left 2 p)).trans hS⟩

private lemma DenseC.liftPow {C m p e : ℕ} (hC : 1 ≤ C) (hm : DenseC C m) (hp : p.Prime)
    (hfree : ¬ p ∣ m) (hstep : (p + 1) * (3 * C) ≤ 2 * m) : DenseC C (m * p ^ e) := by
  obtain ⟨D, hD, hmass, hcov⟩ := hm
  let S := ∑ d ∈ D, d
  change 2 * m + 3 * C ≤ 3 * S at hmass
  obtain ⟨hstep', hS⟩ := denseC_arith hstep hmass
  have hdvd : ∀ d ∈ D, d ∣ m ∧ d < m := fun _ hd => Nat.mem_properDivisors.mp (hD hd)
  have haux : ∀ d ∈ D, d ∣ m ∧ d < m ∧ ¬ p ∣ d := by
    intro d hd
    obtain ⟨h1, h2⟩ := hdvd d hd
    exact ⟨h1, h2, fun hh => hfree (hh.trans h1)⟩
  obtain ⟨E, T, hE, hsum, hT, hcover⟩ := covered_mul_extend
    (D := D) (A := D) (S := S) (SA := S) hp hC
    hdvd rfl hcov hS haux rfl hcov hstep' e
  refine ⟨E, fun d hd => Nat.mem_properDivisors.mpr (hE d hd), ?_, by rwa [hsum]⟩
  rw [hsum]
  have hmul := Nat.mul_le_mul_left (p ^ e) (show 2 * m + 3 * C ≤ 3 * S from hmass)
  have hpos := Nat.one_le_pow e p hp.pos
  nlinarith only [hmul, hT, hpos]

private lemma DenseC.toPseudo {C n : ℕ} (hC66 : C ≤ 66) (hd : DenseC C n)
    (h : Problem n) (h3 : 1 ≤ n.factorization 3)
    (hex : 66 ≤ sigma 1 n - 2 * n) : n.Pseudoperfect := by
  obtain ⟨D, hD, hmass, hcov⟩ := hd
  let u := ordCompl[3] n
  have heq : n = 3 ^ n.factorization 3 * u := (Nat.ordProj_mul_ordCompl_eq_self n 3).symm
  have hu : 0 < u := by
    have hn := h.abundant.pos
    rw [heq] at hn
    exact Nat.pos_of_mul_pos_left hn
  have hup : 3 ≤ 3 ^ n.factorization 3 := Nat.le_self_pow (by omega) 3
  have hge : 3 * u ≤ n := heq ▸ Nat.mul_le_mul_right u hup
  have hdef := sigma_deficient h.primitive (heq ▸ dvd_mul_left u (3 ^ n.factorization 3))
    (show u < n by omega)
  have hlt := excess_lt_sigma_ordCompl3 h.abundant.pos.ne' h3 h.primitive
  change sigma 1 n - 2 * n < sigma 1 u at hlt
  obtain ⟨E, hE, hsum⟩ := hcov (sigma 1 n - 2 * n) (by omega) (by omega)
  exact pseudoperfect_of_excess_subset h.abundant (hE.trans hD) hsum

private def sizeCoveredC (C : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, lo, m =>
    let b := (2 * m) / (3 * C)
    decide (2 ≤ b) && decide (LIMIT ≤ m * oddNum (k + 1) b) &&
      sizeCoveredC C k (lo + 2) (m * lo)

private lemma cap_liftC {C b m p : ℕ} (hb : b = 2 * m / (3 * C)) (hp : p < b) :
    (p + 1) * (3 * C) ≤ 2 * m := by
  have hdiv : (3 * C) * (2 * m / (3 * C)) ≤ 2 * m := Nat.mul_div_le (2 * m) (3 * C)
  have h1 : (p + 1) * (3 * C) ≤ b * (3 * C) := Nat.mul_le_mul_right (3 * C) hp
  nlinarith only [hdiv, h1, hb]

private lemma sizeCoveredC_sound {C n m m₀ lo : ℕ} {ps : List ℕ} (hC : 1 ≤ C)
    (P : Problem n) (h : Rest n m ps) (hm : DenseC C m) (hm₀ : m₀ ≤ m)
    (hlo : ∀ p ∈ ps, lo ≤ p) (hc : sizeCoveredC C ps.length lo m₀ = true) : DenseC C n := by
  induction ps generalizing m m₀ lo with
  | nil =>
    have he : n = m := by simpa [numProd] using h.eq_mul
    rwa [he]
  | cons p ps ih =>
    simp only [List.length_cons, sizeCoveredC, Bool.and_eq_true, decide_eq_true_eq] at hc
    set b := 2 * m₀ / (3 * C) with hb
    have hplo := hlo p (by simp)
    have hpb : p < b := by
      by_contra! hle
      have hb0 : 1 ≤ b := by have := hc.1.1; omega
      obtain ⟨hN, _⟩ := h.tailBounds hb0 (h.all_ge_head hle)
      exact (not_le_of_gt P.size) (hc.1.2.trans (h.eq_mul ▸ Nat.mul_le_mul hm₀ hN))
    have hstep := (cap_liftC hb hpb).trans (Nat.mul_le_mul_left 2 hm₀)
    exact ih h.push (hm.liftPow hC (h.prime p (by simp)) (h.free p (by simp)) hstep)
      (h.floor_push hm₀ hplo) (h.lower_next hplo) hc.2

-- Primitivity and ratio helpers for a squarefree prefix `xs` after `3^2`.
private lemma core_sigma {n : ℕ} {xs ps : List ℕ} (h : Rest n 9 (xs ++ ps)) :
    sigma 1 (9 * xs.prod) = 13 * (xs.map (· + 1)).prod := by
  have hnd := (List.nodup_append.mp (h.sorted.imp Nat.ne_of_lt)).1
  have hpr : ∀ p ∈ xs, p.Prime := fun p hp => h.prime p (List.mem_append_left _ hp)
  have hcop : (9 : ℕ).Coprime xs.prod := by
    apply Nat.coprime_list_prod_right_iff.mpr
    intro p hp
    exact ((hpr p hp).coprime_iff_not_dvd.mpr (h.free p (List.mem_append_left _ hp))).symm
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_nine, squarefree_sigma hnd hpr]

private lemma core_dvd_m {n : ℕ} {xs ps : List ℕ} (h : Rest n 9 (xs ++ ps)) :
    9 * xs.prod ∣ 9 * numProd n xs :=
  Nat.mul_dvd_mul_left 9 (prod_dvd_numProd n fun p hp => h.exp p (List.mem_append_left _ hp))

private lemma core_le_m {n : ℕ} {xs ps : List ℕ} (P : Problem n) (h : Rest n 9 (xs ++ ps)) :
    9 * xs.prod ≤ 9 * numProd n xs :=
  Nat.le_of_dvd (h.pushList.m_pos P) (core_dvd_m h)

private lemma core_deficient {n : ℕ} {xs ps : List ℕ} (P : Problem n)
    (h : Rest n 9 (xs ++ ps)) (hne : ps ≠ []) :
    13 * (xs.map (· + 1)).prod < 2 * (9 * xs.prod) := by
  rw [← core_sigma h]
  have hdvd : 9 * xs.prod ∣ n := (core_dvd_m h).trans h.pushList.m_dvd
  have hlt : 9 * xs.prod < n := (core_le_m P h).trans_lt (h.pushList.m_lt P hne)
  exact sigma_deficient P.primitive hdvd hlt

private lemma prim_floor_of_dvd {n m p : ℕ} {qs : List ℕ} (P : Problem n)
    (h : Rest n m (p :: qs)) (hne : qs ≠ []) {m₀ : ℕ} (hdvd : m₀ ∣ m)
    (hdef : sigma 1 m₀ < 2 * m₀) :
    oddAtLeast (sigma 1 m₀ / (2 * m₀ - sigma 1 m₀) + 1) ≤ p := by
  have hp := h.prime p (by simp)
  have hpo := h.odd p (by simp)
  have he := h.exp p (by simp)
  have hp_dvd : p ∣ p ^ n.factorization p := by
    simpa only [pow_one] using pow_dvd_pow p he
  have hmp_dvd : m₀ * p ∣ m * p ^ n.factorization p := Nat.mul_dvd_mul hdvd hp_dvd
  have hmp_lt : m₀ * p < n :=
    (Nat.le_of_dvd (h.push.m_pos P) hmp_dvd).trans_lt (h.push.m_lt P hne)
  have hmp_def := sigma_deficient P.primitive (hmp_dvd.trans h.push.m_dvd) hmp_lt
  have hcop : m₀.Coprime p := (hp.coprime_iff_not_dvd.mpr fun h1 =>
    h.free p (by simp) (h1.trans hdvd)).symm
  have hsig_p : sigma 1 p = p + 1 := by
    simpa [powSum] using (powSum_eq_sigma hp 1).symm
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop, hsig_p] at hmp_def
  have hgap : sigma 1 m₀ < (2 * m₀ - sigma 1 m₀) * p := by
    have : 2 * (m₀ * p) = 2 * m₀ * p := by ring
    have : sigma 1 m₀ * (p + 1) = sigma 1 m₀ * p + sigma 1 m₀ := by ring
    zify [hdef.le] at hmp_def ⊢
    nlinarith
  have hdiv : sigma 1 m₀ / (2 * m₀ - sigma 1 m₀) < p :=
    (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [mul_comm]; exact hgap)
  exact oddAtLeast_le (by omega) hpo

private lemma core_ratio {n : ℕ} {xs ps : List ℕ} (h : Rest n 9 (xs ++ ps)) :
    Ratio (9 * numProd n xs) (13 * xs.prod) (9 * (xs.map (· - 1)).prod) := by
  have hR : ∀ (m a b : ℕ) (ys : List ℕ), Rest n m (ys ++ ps) → Ratio m a b →
      Ratio (m * numProd n ys) (a * ys.prod) (b * (ys.map (· - 1)).prod) := by
    intro m a b ys
    induction ys generalizing m a b with
    | nil => intro _ hr; simpa [numProd] using hr
    | cons p ys ih =>
      intro hr hrat
      change Rest n m (p :: (ys ++ ps)) at hr
      have h1 := ih (m * p ^ n.factorization p) (a * p) (b * (p - 1)) hr.push (hrat.push hr)
      simpa only [numProd, List.map_cons, List.prod_cons, mul_assoc] using h1
  exact hR 9 13 9 xs h (by simp [Ratio, sigma_nine])

private lemma prod_pred_pos {xs : List ℕ} (h : ∀ p ∈ xs, 2 ≤ p) :
    0 < (xs.map (· - 1)).prod := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    simp only [List.map_cons, List.prod_cons]
    have hp := h p (by simp)
    exact Nat.mul_pos (by omega) (ih fun q hq => h q (by simp [hq]))

private inductive CertA
  | dead
  | base0 (C k : ℕ)
  | base1 (C k bCap : ℕ)
  | base2 (C k : ℕ)
  | split (stop : ℕ) (branches : List (ℕ × CertA))

private def allPrimesCovered : ℕ → ℕ → ℕ → List (ℕ × CertA) → Bool
  | 0, cur, stop, _ => decide (stop ≤ cur)
  | fuel + 1, cur, stop, brs =>
    if stop ≤ cur then true
    else if isPrimeB cur then
      brs.any (fun y => y.1 == cur) && allPrimesCovered fuel (cur + 2) stop brs
    else allPrimesCovered fuel (cur + 2) stop brs

private lemma allPrimesCovered_sound : ∀ (fuel cur stop : ℕ) (brs : List (ℕ × CertA)),
    allPrimesCovered fuel cur stop brs = true →
    Odd cur → ∀ q, q.Prime → Odd q → cur ≤ q → q < stop →
    ∃ c, (q, c) ∈ brs
  | 0, cur, stop, _, h, _, q, _, _, hlo, hhi => by
    simp only [allPrimesCovered, decide_eq_true_eq] at h; omega
  | fuel + 1, cur, stop, brs, h, hcur, q, hqp, hqo, hlo, hhi => by
    simp only [allPrimesCovered] at h
    split at h
    · omega
    · by_cases hq : q = cur
      · subst hq
        rw [isPrimeB_of_prime hqp] at h
        simp only [↓reduceIte, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
        obtain ⟨⟨p, c⟩, hmem, hpq⟩ := h.1
        dsimp at hpq
        exact ⟨c, hpq ▸ hmem⟩
      · have hnext : cur + 2 ≤ q := oddGap hcur hqo (lt_of_le_of_ne hlo (Ne.symm hq))
        have hcur2 : Odd (cur + 2) := by obtain ⟨k, rfl⟩ := hcur; exact ⟨k + 1, by omega⟩
        split at h
        · simp only [Bool.and_eq_true] at h
          exact allPrimesCovered_sound fuel (cur + 2) stop brs h.2 hcur2 q hqp hqo hnext hhi
        · exact allPrimesCovered_sound fuel (cur + 2) stop brs h hcur2 q hqp hqo hnext hhi

private def certALo (rem m0 s0 lo : ℕ) : ℕ :=
  if 2 ≤ rem ∧ s0 < 2 * m0 then max lo (oddAtLeast (s0 / (2 * m0 - s0) + 1)) else lo

mutual
  private def certAOk (rem : ℕ) (xs : List ℕ) (m0 s0 a b lo : ℕ) : CertA → Bool
    | .dead =>
      let pLo := certALo rem m0 s0 lo
      let B := sharpBounds rem pLo
      decide (1 ≤ rem) && (decide (2 * m0 ≤ s0) || decide (a * B.1 ≤ 2 * b * B.2) || decide (LIMIT ≤ m0 * B.1))
    | .base0 C k =>
      checkBaseC C xs k && sizeCoveredC C rem lo m0
    | .base1 C k bCap =>
      let B := sharpBounds rem bCap
      decide (1 ≤ rem) && checkBaseC C xs k && decide (2 ≤ bCap) &&
        decide (bCap * (3 * C) ≤ 2 * m0) && decide (a * B.1 ≤ 2 * b * B.2) &&
        sizeCoveredC C (rem - 1) (lo + 2) (m0 * lo)
    | .base2 C k =>
      let pLo := certALo rem m0 s0 lo
      decide (2 ≤ rem) && decide (s0 < 2 * m0) && checkBaseC C xs k &&
        sizeCoveredC C rem pLo m0
    | .split stop brs =>
      let pLo := certALo rem m0 s0 lo
      let B := sharpBounds rem stop
      decide (1 ≤ rem) && decide (2 ≤ stop) &&
        (decide (a * B.1 ≤ 2 * b * B.2) || decide (LIMIT ≤ m0 * B.1)) &&
        allPrimesCovered stop pLo stop brs &&
        certAOkBrs (rem - 1) xs m0 s0 a b brs

  private def certAOkBrs (rem : ℕ) (xs : List ℕ) (m0 s0 a b : ℕ) : List (ℕ × CertA) → Bool
    | [] => true
    | (p, c) :: rest =>
      decide (2 ≤ p) &&
        certAOk rem (xs ++ [p]) (m0 * p) (s0 * (p + 1)) (a * p) (b * (p - 1)) (p + 2) c &&
        certAOkBrs rem xs m0 s0 a b rest
end

private lemma certAOkBrs_mem {rem : ℕ} {xs : List ℕ} {m0 s0 a b : ℕ}
    {brs : List (ℕ × CertA)} (h : certAOkBrs rem xs m0 s0 a b brs = true)
    {p : ℕ} {c : CertA} (hm : (p, c) ∈ brs) :
    certAOk rem (xs ++ [p]) (m0 * p) (s0 * (p + 1)) (a * p) (b * (p - 1)) (p + 2) c = true := by
  induction brs with
  | nil => simp at hm
  | cons x rest ih =>
    rcases x with ⟨q, cq⟩
    simp only [certAOkBrs, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with heq | hmem
    · cases heq; exact h.1.2
    · exact ih h.2 hmem

private lemma certALo_le {n : ℕ} {xs ps : List ℕ} {lo : ℕ} (P : Problem n)
    (h : Rest n 9 (xs ++ ps)) (hlo : ∀ q ∈ ps, lo ≤ q) :
    ∀ q ∈ ps, certALo ps.length (9 * xs.prod) (13 * (xs.map (· + 1)).prod) lo ≤ q := by
  unfold certALo
  split
  · rename_i hcond
    rcases ps with _ | ⟨p, _ | ⟨r, rs⟩⟩
    · simp at hcond
    · simp at hcond
    · have hfl : oddAtLeast (sigma 1 (9 * xs.prod) /
          (2 * (9 * xs.prod) - sigma 1 (9 * xs.prod)) + 1) ≤ p := by
        apply prim_floor_of_dvd P h.pushList (by simp) (core_dvd_m h)
        rw [core_sigma h]; exact hcond.2
      rw [core_sigma h] at hfl
      intro q hq
      have hmax : max lo (oddAtLeast (13 * (xs.map (· + 1)).prod /
          (2 * (9 * xs.prod) - 13 * (xs.map (· + 1)).prod) + 1)) ≤ p :=
        max_le (hlo p (by simp)) hfl
      exact h.pushList.all_ge_head hmax q hq
  · exact hlo

private lemma certALo_odd {rem m0 s0 lo : ℕ} (hlo : Odd lo) :
    Odd (certALo rem m0 s0 lo) := by
  unfold certALo
  split
  · rcases le_total lo (oddAtLeast (s0 / (2 * m0 - s0) + 1)) with hle | hle
    · rw [max_eq_right hle]; exact oddAtLeast_odd _
    · rw [max_eq_left hle]; exact hlo
  · exact hlo

mutual
private lemma certAOk_sound (c : CertA)
    {n lo : ℕ} {xs ps : List ℕ} (P : Problem n) (h : Rest n 9 (xs ++ ps))
    (hlo2 : 2 ≤ lo) (hloodd : Odd lo) (hlo : ∀ q ∈ ps, lo ≤ q)
    (hchk : certAOk ps.length xs (9 * xs.prod) (13 * (xs.map (· + 1)).prod)
      (13 * xs.prod) (9 * (xs.map (· - 1)).prod) lo c = true) :
    ∃ C, 1 ≤ C ∧ C ≤ 66 ∧ DenseC C n := by
  match c with
  | .dead =>
    simp only [certAOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hchk
    rcases ps with _ | ⟨p, qs⟩
    · simp at hchk
    · have hdef := core_deficient P h (by simp)
      rcases hchk.2 with (h1 | h2) | h3
      · omega
      · have hR := core_ratio h
        have hbpos : 0 < 9 * (xs.map (· - 1)).prod :=
          Nat.mul_pos (by decide) (prod_pred_pos fun q hq =>
            (h.prime q (List.mem_append_left _ hq)).two_le)
        have hpLo2 : 2 ≤ certALo (p :: qs).length (9 * xs.prod) (13 * (xs.map (· + 1)).prod) lo := by
          unfold certALo; split
          · exact hlo2.trans (le_max_left _ _)
          · exact hlo2
        exact (hR.excludes P h.pushList hbpos hpLo2 (certALo_le P h hlo) h2).elim
      · have hpLo1 : 1 ≤ certALo (p :: qs).length (9 * xs.prod) (13 * (xs.map (· + 1)).prod) lo := by
          unfold certALo; split
          · exact (by omega : 1 ≤ lo).trans (le_max_left _ _)
          · omega
        obtain ⟨hN, _⟩ := h.pushList.sharpBounds hpLo1 (certALo_le P h hlo)
        have hle := h3.trans (Nat.mul_le_mul (core_le_m P h) hN)
        exact ((not_le_of_gt P.size) (h.pushList.eq_mul ▸ hle)).elim
  | .base0 C k =>
    simp only [certAOk, Bool.and_eq_true] at hchk
    obtain ⟨hC1, hC66, A, hcov, hbase⟩ := baseSeedC hchk.1
    change ExtendableC C (listMax xs) A (9 * xs.prod) at hbase
    have hD := (extendFixedC hC1 h (fun p hp => le_listMax hp) hbase).denseC hcov
    exact ⟨C, hC1, hC66, sizeCoveredC_sound hC1 P h.pushList hD (core_le_m P h) hlo hchk.2⟩
  | .base1 C k bCap =>
    simp only [certAOk, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨⟨⟨hrem, hbaseC⟩, hbCap2⟩, hbStep⟩, hRat⟩, hSz⟩ := hchk
    rcases ps with _ | ⟨p, qs⟩
    · simp at hrem
    obtain ⟨hC1, hC66, A, hcov, hbase⟩ := baseSeedC hbaseC
    change ExtendableC C (listMax xs) A (9 * xs.prod) at hbase
    have hD := (extendFixedC hC1 h (fun q hq => le_listMax hq) hbase).denseC hcov
    have hR := core_ratio h
    have hbpos : 0 < 9 * (xs.map (· - 1)).prod :=
      Nat.mul_pos (by decide) (prod_pred_pos fun q hq =>
        (h.prime q (List.mem_append_left _ hq)).two_le)
    have hpb : p < bCap := by
      by_contra! hge
      exact hR.excludes P h.pushList hbpos hbCap2 (h.pushList.all_ge_head hge) hRat
    have hstep : (p + 1) * (3 * C) ≤ 2 * (9 * numProd n xs) := by
      have h1 : (p + 1) * (3 * C) ≤ bCap * (3 * C) := Nat.mul_le_mul_right (3 * C) hpb
      have h2 := Nat.mul_le_mul_left 2 (core_le_m P h)
      omega
    have hD' := hD.liftPow (e := n.factorization p) hC1 (h.pushList.prime p (by simp)) (h.pushList.free p (by simp)) hstep
    have hplo : lo ≤ p := hlo p (by simp)
    simp only [List.length_cons, Nat.add_sub_cancel] at hSz
    exact ⟨C, hC1, hC66, sizeCoveredC_sound hC1 P h.pushList.push hD'
      (h.pushList.floor_push (core_le_m P h) hplo) (h.pushList.lower_next hplo) hSz⟩
  | .base2 C k =>
    simp only [certAOk, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨_, _⟩, hbaseC⟩, hSz⟩ := hchk
    obtain ⟨hC1, hC66, A, hcov, hbase⟩ := baseSeedC hbaseC
    change ExtendableC C (listMax xs) A (9 * xs.prod) at hbase
    have hD := (extendFixedC hC1 h (fun q hq => le_listMax hq) hbase).denseC hcov
    exact ⟨C, hC1, hC66, sizeCoveredC_sound hC1 P h.pushList hD (core_le_m P h)
      (certALo_le P h hlo) hSz⟩
  | .split stop brs =>
    simp only [certAOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨⟨hrem, hstop2⟩, hDead⟩, hCov⟩, hBrs⟩ := hchk
    rcases ps with _ | ⟨p, qs⟩
    · simp at hrem
    have hp_lt : p < stop := by
      by_contra! hge
      rcases hDead with hRat | hSz
      · have hR := core_ratio h
        have hbpos : 0 < 9 * (xs.map (· - 1)).prod :=
          Nat.mul_pos (by decide) (prod_pred_pos fun q hq =>
            (h.prime q (List.mem_append_left _ hq)).two_le)
        exact hR.excludes P h.pushList hbpos hstop2 (h.pushList.all_ge_head hge) hRat
      · obtain ⟨hN, _⟩ := h.pushList.sharpBounds (by omega) (h.pushList.all_ge_head hge)
        have hle := hSz.trans (Nat.mul_le_mul (core_le_m P h) hN)
        exact (not_le_of_gt P.size) (h.pushList.eq_mul ▸ hle)
    have hp_ge := certALo_le P h hlo p (by simp)
    have hp_pr := h.pushList.prime p (by simp)
    have hp_odd := h.pushList.odd p (by simp)
    obtain ⟨c, hc_mem⟩ := allPrimesCovered_sound stop _ stop brs hCov (certALo_odd hloodd)
      p hp_pr hp_odd hp_ge hp_lt
    simp only [List.length_cons, Nat.add_sub_cancel] at hBrs
    exact certAOkBrs_sound brs P h hp_pr hp_odd hBrs hc_mem

private lemma certAOkBrs_sound (brs : List (ℕ × CertA))
    {n p : ℕ} {xs qs : List ℕ} (P : Problem n) (h : Rest n 9 (xs ++ (p :: qs)))
    (hp_pr : p.Prime) (hp_odd : Odd p)
    (hBrs : certAOkBrs qs.length xs (9 * xs.prod) (13 * (xs.map (· + 1)).prod)
      (13 * xs.prod) (9 * (xs.map (· - 1)).prod) brs = true)
    {c : CertA} (hc_mem : (p, c) ∈ brs) :
    ∃ C, 1 ≤ C ∧ C ≤ 66 ∧ DenseC C n := by
  match brs with
  | [] => simp at hc_mem
  | (q, cq) :: rest =>
    simp only [certAOkBrs, Bool.and_eq_true] at hBrs
    rcases List.mem_cons.mp hc_mem with heq | hmem
    · cases heq
      have hrest2 : Rest n 9 ((xs ++ [p]) ++ qs) := by simpa [List.append_assoc] using h
      have hp_low : ∀ r ∈ qs, p + 2 ≤ r := h.pushList.lower_next le_rfl
      have hprod : 9 * (xs ++ [p]).prod = (9 * xs.prod) * p := by simp [mul_assoc]
      have hsig : 13 * ((xs ++ [p]).map (· + 1)).prod =
          (13 * (xs.map (· + 1)).prod) * (p + 1) := by simp [mul_assoc]
      have ha : 13 * (xs ++ [p]).prod = (13 * xs.prod) * p := by simp [mul_assoc]
      have hb : 9 * ((xs ++ [p]).map (· - 1)).prod =
          (9 * (xs.map (· - 1)).prod) * (p - 1) := by simp [mul_assoc]
      have hp2odd : Odd (p + 2) := by obtain ⟨k, rfl⟩ := hp_odd; exact ⟨k + 1, by omega⟩
      have hc_ok := hBrs.1.2
      rw [← hprod, ← hsig, ← ha, ← hb] at hc_ok
      exact certAOk_sound c P hrest2 (by have := hp_pr.two_le; omega) hp2odd hp_low hc_ok
    · exact certAOkBrs_sound rest P h hp_pr hp_odd hBrs.2 hmem
end

private def certA : CertA :=
.split 33 [
    (11, .split 75 [
        (13, .base2 7 6),
        (17, .base2 7 6),
        (19, .base0 9 7),
        (23, .base1 50 9 212),
        (29, .base1 66 10 203),
        (31, .base1 66 10 217),
        (37, .base1 66 10 259),
        (41, .base1 66 10 287),
        (43, .base1 66 10 301),
        (47, .base1 66 10 329),
        (53, .base1 66 10 371),
        (59, .base1 66 10 413),
        (61, .base1 66 9 427),
        (67, .base1 66 9 469),
        (71, .base1 66 9 497),
        (73, .base1 66 9 511)
      ]),
    (13, .split 63 [
        (17, .split 183 [
            (19, .base2 66 11),
            (23, .base2 66 11),
            (29, .base0 66 11),
            (31, .base0 66 11),
            (37, .base0 66 10),
            (41, .base0 66 10),
            (43, .base0 66 10),
            (47, .base0 66 10),
            (53, .base0 66 10),
            (59, .base0 66 10),
            (61, .base0 66 10),
            (67, .base0 66 10),
            (71, .base0 66 10),
            (73, .base0 66 10),
            (79, .base0 66 10),
            (83, .base0 66 10),
            (89, .base0 66 10),
            (97, .base0 66 10),
            (101, .base0 66 10),
            (103, .base0 66 10),
            (107, .base0 66 10),
            (109, .base0 66 10),
            (113, .base0 66 10),
            (127, .base0 66 10),
            (131, .base0 66 10),
            (137, .base0 66 10),
            (139, .base0 66 10),
            (149, .base0 66 10),
            (151, .base0 66 10),
            (157, .base0 66 10),
            (163, .base0 66 10),
            (167, .base0 66 10),
            (173, .base0 66 10),
            (179, .base0 66 10),
            (181, .base0 66 10)
          ]),
        (19, .split 151 [
            (23, .base2 66 11),
            (29, .base0 66 10),
            (31, .base0 66 10),
            (37, .base0 66 10),
            (41, .base0 66 10),
            (43, .base0 66 10),
            (47, .base0 66 10),
            (53, .base0 66 10),
            (59, .base0 66 10),
            (61, .base0 66 10),
            (67, .base0 66 10),
            (71, .base0 66 10),
            (73, .base0 66 10),
            (79, .base0 66 10),
            (83, .base0 66 10),
            (89, .base0 66 10),
            (97, .base0 66 10),
            (101, .base0 66 10),
            (103, .base0 66 10),
            (107, .base0 66 10),
            (109, .base0 66 10),
            (113, .base0 66 10),
            (127, .base0 66 10),
            (131, .base0 66 10),
            (137, .base0 66 10),
            (139, .base0 66 10),
            (149, .base0 66 10)
          ]),
        (23, .base1 66 10 190),
        (29, .base1 66 10 239),
        (31, .base1 66 10 256),
        (37, .base1 66 10 306),
        (41, .base1 66 10 339),
        (43, .base1 66 10 355),
        (47, .base1 66 10 388),
        (53, .base1 66 10 438),
        (59, .base1 66 10 488),
        (61, .base1 66 10 504)
      ]),
    (17, .split 49 [
        (19, .base0 22 8),
        (23, .base1 66 10 248),
        (29, .base1 66 10 313),
        (31, .base1 66 10 335),
        (37, .base1 66 10 400),
        (41, .base1 66 10 443),
        (43, .split 61 [
            (47, .base0 66 9),
            (53, .base0 66 9),
            (59, .base0 66 9)
          ]),
        (47, .base1 66 10 508)
      ]),
    (19, .split 45 [
        (23, .base1 66 9 278),
        (29, .base1 66 10 350),
        (31, .base1 66 10 374),
        (37, .base1 66 10 447),
        (41, .base1 66 10 495),
        (43, .base0 66 10)
      ]),
    (23, .split 45 [
        (29, .base1 66 9 424),
        (31, .base1 66 9 453),
        (37, .base0 66 10),
        (41, .base0 66 10),
        (43, .base0 66 10)
      ]),
    (29, .split 43 [
        (31, .split 49 [
            (37, .base0 66 10),
            (41, .base0 66 10),
            (43, .base0 66 10),
            (47, .base0 66 10)
          ]),
        (37, .split 45 [
            (41, .base0 66 10),
            (43, .base0 66 10)
          ]),
        (41, .split 45 [
            (43, .base0 66 10)
          ])
      ]),
    (31, .split 39 [
        (37, .split 45 [
            (41, .base0 66 10),
            (43, .base0 66 10)
          ])
      ])
  ]

set_option maxHeartbeats 4000000 in
private theorem certA_valid :
    certAOk 8 [7] (9 * [7].prod) (13 * ([7].map (· + 1)).prod)
      (13 * [7].prod) (9 * ([7].map (· - 1)).prod) 9 certA = true := by
  decide +kernel

private lemma partA_large_excess {n : ℕ} {qs : List ℕ} (P : Problem n)
    (h3 : n.factorization 3 = 2) (h7 : Rest n 9 (7 :: qs)) (hlen : qs.length = 8)
    (hex : 66 ≤ sigma 1 n - 2 * n) : n.Pseudoperfect := by
  have hlo : ∀ q ∈ qs, 9 ≤ q := h7.lower_next le_rfl
  have hchk : certAOk qs.length [7] (9 * [7].prod) (13 * ([7].map (· + 1)).prod)
      (13 * [7].prod) (9 * ([7].map (· - 1)).prod) 9 certA = true := by
    rw [hlen]; exact certA_valid
  obtain ⟨C, _, hC66, hD⟩ := certAOk_sound certA P (xs := [7]) (ps := qs) h7
    (by decide) (by decide) hlo hchk
  exact hD.toPseudo hC66 P (by omega) hex

-- ============================================================================
-- Part B: Small excess (sigma(n) - 2*n < 66)
-- ============================================================================

-- Step B0: 4 | sigma(n)
private lemma two_dvd_sigma_prime_pow_odd {p e : ℕ} (hp : p.Prime) (hpo : Odd p)
    (he : Odd e) : 2 ∣ sigma 1 (p ^ e) := by
  obtain ⟨k, rfl⟩ := he
  obtain ⟨a, rfl⟩ := hpo
  induction k with
  | zero =>
    have h1 : sigma 1 ((2 * a + 1) ^ 1) = (2 * a + 1) + 1 := by
      simpa [powSum] using (powSum_eq_sigma hp 1).symm
    change 2 ∣ sigma 1 ((2 * a + 1) ^ 1)
    rw [h1]; exact ⟨a + 1, by ring⟩
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, sigma_prime_pow_succ hp,
      show 2 * k + 2 = (2 * k + 1) + 1 by omega, sigma_prime_pow_succ hp]
    obtain ⟨m, hm⟩ := ih
    rw [hm]
    exact ⟨m * (2 * a + 1) * (2 * a + 1) + a + 1, by ring⟩

private lemma four_dvd_sigProd_of_two_odd {n : ℕ} {ps : List ℕ} (hnd : ps.Nodup)
    (hpr : ∀ p ∈ ps, p.Prime) (hodd : ∀ p ∈ ps, Odd p)
    {p₁ p₂ : ℕ} (hp₁ : p₁ ∈ ps) (hp₂ : p₂ ∈ ps) (hne : p₁ ≠ p₂)
    (he₁ : Odd (n.factorization p₁)) (he₂ : Odd (n.factorization p₂)) :
    4 ∣ sigProd n ps := by
  have h1 : 2 ∣ sigma 1 (p₁ ^ n.factorization p₁) :=
    two_dvd_sigma_prime_pow_odd (hpr p₁ hp₁) (hodd p₁ hp₁) he₁
  have h2 : 2 ∣ sigma 1 (p₂ ^ n.factorization p₂) :=
    two_dvd_sigma_prime_pow_odd (hpr p₂ hp₂) (hodd p₂ hp₂) he₂
  have hprod : sigProd n ps = ∏ p ∈ ps.toFinset, sigma 1 (p ^ n.factorization p) :=
    (List.prod_toFinset _ hnd).symm
  rw [hprod]
  have hm₁ : p₁ ∈ ps.toFinset := List.mem_toFinset.mpr hp₁
  have hm₂ : p₂ ∈ ps.toFinset.erase p₁ :=
    Finset.mem_erase.mpr ⟨hne.symm, List.mem_toFinset.mpr hp₂⟩
  rw [← Finset.mul_prod_erase _ _ hm₁, ← Finset.mul_prod_erase _ _ hm₂, ← mul_assoc]
  exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul h1 h2) _

private lemma prod_sq_le_of_all_ge_two {n : ℕ} {as ps : List ℕ}
    (hfa : List.Forall₂ (· ≤ ·) as ps) (h2 : ∀ p ∈ ps, 2 ≤ n.factorization p) :
    as.prod ^ 2 ≤ numProd n ps := by
  induction hfa with
  | nil => simp [numProd]
  | @cons a p as ps hap _ ih =>
    simp only [List.prod_cons, numProd, List.map_cons, mul_pow]
    have hp2 : a ^ 2 ≤ p ^ n.factorization p := by
      have h1 : a ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hap 2
      have h2' : p ^ 2 ≤ p ^ n.factorization p := by
        rcases eq_or_ne p 0 with rfl | hp0
        · rw [Nat.zero_pow (by decide : 0 < 2)]; exact Nat.zero_le _
        · exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hp0) (h2 p (by simp))
      exact h1.trans h2'
    exact Nat.mul_le_mul hp2 (ih fun q hq => h2 q (by simp [hq]))

private lemma prod_sq_le_of_at_most_one_odd {n M : ℕ} (hM1 : 1 ≤ M) {as ps : List ℕ}
    (hfa : List.Forall₂ (· ≤ ·) as ps) (hnd : ps.Nodup)
    (haM : ∀ a ∈ as, a ≤ M) (he1 : ∀ p ∈ ps, 1 ≤ n.factorization p)
    (hat : ∀ p ∈ ps, ∀ q ∈ ps, Odd (n.factorization p) → Odd (n.factorization q) → p = q) :
    as.prod ^ 2 ≤ M * numProd n ps := by
  induction hfa with
  | nil => simpa [numProd] using hM1
  | @cons a p as ps hap htail ih =>
    obtain ⟨hp_not, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [List.prod_cons, numProd, List.map_cons, mul_pow]
    by_cases hodd_e : Odd (n.factorization p)
    · have hall2 : ∀ q ∈ ps, 2 ≤ n.factorization q := by
        intro q hq
        have hne : p ≠ q := fun h => hp_not (h ▸ hq)
        have hne_odd : ¬ Odd (n.factorization q) := fun hqo =>
          hne (hat p (by simp) q (by simp [hq]) hodd_e hqo)
        have hge1 := he1 q (by simp [hq])
        obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hne_odd
        omega
      have htail_le := prod_sq_le_of_all_ge_two htail hall2
      have ha_le : a ^ 2 ≤ M * p ^ n.factorization p := by
        have h1 : a ≤ M := haM a (by simp)
        have h2 : a ≤ p ^ n.factorization p :=
          hap.trans (Nat.le_self_pow (by have := he1 p (by simp); omega) p)
        calc a ^ 2 = a * a := sq a
          _ ≤ M * p ^ n.factorization p := Nat.mul_le_mul h1 h2
      calc a ^ 2 * as.prod ^ 2 ≤ (M * p ^ n.factorization p) * numProd n ps :=
            Nat.mul_le_mul ha_le htail_le
        _ = M * (p ^ n.factorization p * numProd n ps) := by ring
    · have hp_ge2 : 2 ≤ n.factorization p := by
        have hge1 := he1 p (by simp)
        obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hodd_e
        omega
      have hih := ih hnd' (fun x hx => haM x (by simp [hx]))
        (fun q hq => he1 q (by simp [hq]))
        (fun x hx y hy hxo hyo => hat x (by simp [hx]) y (by simp [hy]) hxo hyo)
      have hp2 : a ^ 2 ≤ p ^ n.factorization p := by
        have h1 : a ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hap 2
        have h2 : p ^ 2 ≤ p ^ n.factorization p := by
          rcases eq_or_ne p 0 with rfl | hp0
          · rw [Nat.zero_pow (by decide : 0 < 2)]; exact Nat.zero_le _
          · exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hp0) hp_ge2
        exact h1.trans h2
      calc a ^ 2 * as.prod ^ 2 ≤ p ^ n.factorization p * (M * numProd n ps) :=
            Nat.mul_le_mul hp2 hih
        _ = M * (p ^ n.factorization p * numProd n ps) := by ring

private lemma min9_forall₂ {n : ℕ} {qs : List ℕ} (h : Rest n 9 (7 :: qs)) (hlen : qs.length = 8) :
    List.Forall₂ (· ≤ ·) [7, 11, 13, 17, 19, 23, 29, 31, 37] (7 :: qs) := by
  match qs, h, hlen with
  | [p2, p3, p4, p5, p6, p7, p8, p9], h, _ =>
    have h2 : 11 ≤ p2 := primeFloor_le (h.prime p2 (by simp)) (h.odd p2 (by simp))
      (h.lower_next (lo := 7) le_rfl p2 (by simp))
    have h3 : 13 ≤ p3 := primeFloor_le (h.prime p3 (by simp)) (h.odd p3 (by simp))
      (h.push.lower_next h2 p3 (by simp))
    have h4 : 17 ≤ p4 := primeFloor_le (h.prime p4 (by simp)) (h.odd p4 (by simp))
      (h.push.push.lower_next h3 p4 (by simp))
    have h5 : 19 ≤ p5 := primeFloor_le (h.prime p5 (by simp)) (h.odd p5 (by simp))
      (h.push.push.push.lower_next h4 p5 (by simp))
    have h6 : 23 ≤ p6 := primeFloor_le (h.prime p6 (by simp)) (h.odd p6 (by simp))
      (h.push.push.push.push.lower_next h5 p6 (by simp))
    have h7' : 29 ≤ p7 := primeFloor_le (h.prime p7 (by simp)) (h.odd p7 (by simp))
      (h.push.push.push.push.push.lower_next h6 p7 (by simp))
    have h8 : 31 ≤ p8 := primeFloor_le (h.prime p8 (by simp)) (h.odd p8 (by simp))
      (h.push.push.push.push.push.push.lower_next h7' p8 (by simp))
    have h9 : 37 ≤ p9 := primeFloor_le (h.prime p9 (by simp)) (h.odd p9 (by simp))
      (h.push.push.push.push.push.push.push.lower_next h8 p9 (by simp))
    exact .cons le_rfl (.cons h2 (.cons h3 (.cons h4 (.cons h5 (.cons h6 (.cons h7' (.cons h8 (.cons h9 .nil))))))))

private lemma four_dvd_sigma {n : ℕ} {qs : List ℕ} (P : Problem n)
    (h : Rest n 9 (7 :: qs)) (hlen : qs.length = 8) : 4 ∣ sigma 1 n := by
  by_contra hnot4
  have hat : ∀ p ∈ 7 :: qs, ∀ q ∈ 7 :: qs,
      Odd (n.factorization p) → Odd (n.factorization q) → p = q := by
    intro p hp q hq hpo hqo
    by_contra hne
    have h4 : 4 ∣ sigProd n (7 :: qs) :=
      four_dvd_sigProd_of_two_odd (h.sorted.imp Nat.ne_of_lt) h.prime h.odd hp hq hne hpo hqo
    exact hnot4 (h.sigma_eq ▸ dvd_mul_of_dvd_right h4 _)
  have hfa := min9_forall₂ h hlen
  have hsq := prod_sq_le_of_at_most_one_odd (M := 37) (by decide) hfa
    (h.sorted.imp Nat.ne_of_lt) (by decide) h.exp hat
  have hn_le : 9 * [7, 11, 13, 17, 19, 23, 29, 31, 37].prod ^ 2 ≤ 37 * n := by
    rw [h.eq_mul]
    calc 9 * [7, 11, 13, 17, 19, 23, 29, 31, 37].prod ^ 2
        ≤ 9 * (37 * numProd n (7 :: qs)) := Nat.mul_le_mul_left 9 hsq
      _ = 37 * (9 * numProd n (7 :: qs)) := by ring
  have hbig : 37 * LIMIT ≤ 9 * [7, 11, 13, 17, 19, 23, 29, 31, 37].prod ^ 2 := by
    decide +kernel
  have hlt : 37 * n < 37 * LIMIT := Nat.mul_lt_mul_of_pos_left P.size (by decide)
  omega

-- Step B2: Immediate divisor sums for 9 | sigma(n) with 11 | n or 17 | n, and E = 30.
private lemma pseudo_of_pair {n a b : ℕ} (P : Problem n) (hne : a ≠ b)
    (ha : a ∣ n) (halt : a < n) (hb : b ∣ n) (hblt : b < n)
    (hsum : a + b = sigma 1 n - 2 * n) : n.Pseudoperfect := by
  refine pseudoperfect_of_excess_subset P.abundant (t := {a, b}) ?_ ?_
  · intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact Nat.mem_properDivisors.mpr ⟨ha, halt⟩
    · exact Nat.mem_properDivisors.mpr ⟨hb, hblt⟩
  · rw [Finset.sum_pair hne, hsum]

-- Dynamic divisor-sum filtering for E < 66
private def smallDivs (b : ℕ) : List ℕ :=
  (List.range' 1 65).filter (fun d => b % d == 0)

private def filterDivs (b : ℕ) (eList : List ℕ) : List ℕ :=
  let mask := subsetMask (smallDivs b)
  eList.filter (fun E => !mask.testBit E)

private lemma mem_filterDivs_of_not_pseudo {n b : ℕ} {eList : List ℕ} (P : Problem n)
    (hnp : ¬ n.Pseudoperfect) (hdvd : b ∣ n) (hlt : b < n)
    (hE : sigma 1 n - 2 * n ∈ eList) :
    sigma 1 n - 2 * n ∈ filterDivs b eList := by
  simp only [filterDivs, List.mem_filter, Bool.not_eq_true']
  refine ⟨hE, ?_⟩
  cases htb : (subsetMask (smallDivs b)).testBit (sigma 1 n - 2 * n) with
  | false => rfl
  | true =>
    exfalso
    have hnd : (smallDivs b).Nodup := (List.nodup_range').filter _
    obtain ⟨t, ht, hsum⟩ := subsetSum_of_testBit hnd htb
    have hbpos : 0 < b := Nat.pos_of_dvd_of_pos hdvd P.abundant.pos
    apply hnp
    refine pseudoperfect_of_excess_subset P.abundant (t := t) ?_ hsum
    intro d hd
    have hmem : d ∈ smallDivs b := List.mem_toFinset.mp (ht hd)
    simp only [smallDivs, List.mem_filter, beq_iff_eq] at hmem
    have hdb : d ∣ b := Nat.dvd_of_mod_eq_zero hmem.2
    exact Nat.mem_properDivisors.mpr ⟨hdb.trans hdvd, (Nat.le_of_dvd hbpos hdb).trans_lt hlt⟩

-- Precomputed prime tables up to 500
private def primesB3 : List ℕ :=
  [19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
   101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199,
   211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293,
   307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397,
   401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499]

private def primesB4 : List ℕ :=
  [11, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
   101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199,
   211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293,
   307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397,
   401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499]

private def PrimeTable (forbid lo : ℕ) (psTab : List ℕ) : Prop :=
  psTab.Pairwise (· < ·) ∧
  (∀ p ∈ psTab, lo ≤ p ∧ p ≤ 500 ∧ Odd p ∧ 2 ≤ p) ∧
  (∀ q, lo ≤ q → q.Prime → Odd q → q ≤ 500 → Nat.Coprime q forbid → q ∈ psTab)

private def checkGap (forbid : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, x => (!isPrimeB x || forbid % x == 0) && checkGap forbid fuel (x + 2)

private def checkPrimeTable (forbid : ℕ) : ℕ → List ℕ → Bool
  | cur, [] => decide (cur ≤ 501) && checkGap forbid ((501 - cur) / 2) cur
  | cur, p :: ps =>
    decide (cur ≤ p ∧ p ≤ 500 ∧ 2 ≤ p ∧ p % 2 = 1 ∧ cur % 2 = 1) &&
    checkGap forbid ((p - cur) / 2) cur &&
    checkPrimeTable forbid (p + 2) ps

private lemma checkGap_sound {forbid : ℕ} : ∀ (fuel cur : ℕ),
    checkGap forbid fuel cur = true → Odd cur →
    ∀ q, cur ≤ q → q < cur + 2 * fuel → q.Prime → Odd q → Nat.Coprime q forbid → False
  | 0, _, _, _, _, hlo, hhi, _, _, _ => by omega
  | fuel + 1, cur, hchk, hcur, q, hlo, hhi, hqp, hqo, hcop => by
    simp only [checkGap, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      beq_iff_eq] at hchk
    by_cases hq : q = cur
    · subst hq
      rcases hchk.1 with hnp | hdvd
      · rw [isPrimeB_of_prime hqp] at hnp; cases hnp
      · have h1 := Nat.dvd_of_mod_eq_zero hdvd
        have h2 : q ∣ Nat.gcd q forbid := Nat.dvd_gcd dvd_rfl h1
        rw [hcop.gcd_eq_one] at h2
        exact hqp.not_dvd_one h2
    · have hnext : cur + 2 ≤ q := oddGap hcur hqo (lt_of_le_of_ne hlo (Ne.symm hq))
      have hcur2 : Odd (cur + 2) := by obtain ⟨k, rfl⟩ := hcur; exact ⟨k + 1, by omega⟩
      exact checkGap_sound fuel (cur + 2) hchk.2 hcur2 q hnext (by omega) hqp hqo hcop

private lemma checkPrimeTable_sound {forbid : ℕ} : ∀ (cur : ℕ) (psTab : List ℕ),
    checkPrimeTable forbid cur psTab = true → Odd cur → PrimeTable forbid cur psTab
  | cur, [], hchk, hcur => by
    simp only [checkPrimeTable, Bool.and_eq_true, decide_eq_true_eq] at hchk
    refine ⟨.nil, by simp, ?_⟩
    intro q hlo hqp hqo h500 hcop
    obtain ⟨a, rfl⟩ := hcur
    exfalso
    exact checkGap_sound ((501 - (2 * a + 1)) / 2) (2 * a + 1) hchk.2 ⟨a, rfl⟩ q hlo
      (by omega) hqp hqo hcop
  | cur, p :: ps, hchk, hcur => by
    simp only [checkPrimeTable, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨hcurp, hp500, hp2, hpmod, hcurmod⟩, hgap⟩, hrest⟩ := hchk
    have hpodd : Odd p := ⟨p / 2, by omega⟩
    have hp2odd : Odd (p + 2) := ⟨p / 2 + 1, by omega⟩
    have hIH := checkPrimeTable_sound (p + 2) ps hrest hp2odd
    refine ⟨.cons (fun x hx => by have := (hIH.2.1 x hx).1; omega) hIH.1, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨hcurp, hp500, hpodd, hp2⟩
      · obtain ⟨h1, h2, h3, h4⟩ := hIH.2.1 x hx
        exact ⟨by omega, h2, h3, h4⟩
    · intro q hlo hqp hqo h500 hcop
      by_cases hqp_lt : q < p
      · exfalso
        exact checkGap_sound ((p - cur) / 2) cur hgap hcur q hlo (by omega) hqp hqo hcop
      · by_cases hqp_eq : q = p
        · simp [hqp_eq]
        · have hnext : p + 2 ≤ q := oddGap hpodd hqo (by omega)
          exact List.mem_cons_of_mem p (hIH.2.2 q hnext hqp hqo h500 hcop)

private theorem primesB3_table : PrimeTable (5 * 11 * 13 * 17) 19 primesB3 :=
  checkPrimeTable_sound 19 primesB3 (by decide +kernel) (by decide)

private theorem primesB4_table : PrimeTable (5 * 13) 11 primesB4 :=
  checkPrimeTable_sound 11 primesB4 (by decide +kernel) (by decide)

private def dropBelow : List ℕ → ℕ → List ℕ
  | [], _ => []
  | p :: ps, lo => if p < lo then dropBelow ps lo else p :: ps

private lemma PrimeTable.dropBelow_ok {forbid lo lo' : ℕ} {psTab : List ℕ}
    (htab : PrimeTable forbid lo psTab) (hle : lo ≤ lo') :
    PrimeTable forbid lo' (dropBelow psTab lo') := by
  induction psTab generalizing lo with
  | nil =>
    simp only [dropBelow]
    refine ⟨.nil, fun _ hm => (List.not_mem_nil hm).elim, fun q hq hqp hqo h500 hcop => htab.2.2 q (hle.trans hq) hqp hqo h500 hcop⟩
  | cons p ps ih =>
    simp only [dropBelow]
    split
    · rename_i hlt
      have hpw := List.pairwise_cons.mp htab.1
      have hp_info := htab.2.1 p (by simp)
      have htab' : PrimeTable forbid (p + 2) ps := by
        refine ⟨hpw.2, ?_, ?_⟩
        · intro x hx
          obtain ⟨_, h2, h3, h4⟩ := htab.2.1 x (by simp [hx])
          exact ⟨oddGap hp_info.2.2.1 h3 (hpw.1 x hx), h2, h3, h4⟩
        · intro q hq hqp hqo h500 hcop
          have hm := htab.2.2 q (by omega) hqp hqo h500 hcop
          rcases List.mem_cons.mp hm with rfl | hm
          · omega
          · exact hm
      by_cases h2 : p + 2 ≤ lo'
      · exact ih htab' h2
      · -- p < lo' < p + 2 so lo' = p + 1, even; any odd q >= lo' has p + 2 <= q
        have hlo'_eq : lo' = p + 1 := by omega
        have hdrop : dropBelow ps lo' = ps := by
          cases ps with
          | nil => rfl
          | cons r rs =>
            have hr : p + 2 ≤ r := (htab'.2.1 r (by simp)).1
            simp [dropBelow, show ¬ r < lo' by omega]
        rw [hdrop]
        refine ⟨htab'.1, fun x hx => ?_, fun q hq hqp hqo h500 hcop => ?_⟩
        · obtain ⟨h1, h2', h3, h4⟩ := htab'.2.1 x hx
          exact ⟨by omega, h2', h3, h4⟩
        · have hpq : p + 2 ≤ q := oddGap hp_info.2.2.1 hqo (by omega)
          exact htab'.2.2 q hpq hqp hqo h500 hcop
    · rename_i hge
      have hpw := List.pairwise_cons.mp htab.1
      refine ⟨htab.1, ?_, fun q hq hqp hqo h500 hcop => htab.2.2 q (hle.trans hq) hqp hqo h500 hcop⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · obtain ⟨_, h2, h3, h4⟩ := htab.2.1 x (by simp)
        exact ⟨by omega, h2, h3, h4⟩
      · obtain ⟨_, h2, h3, h4⟩ := htab.2.1 x (by simp [hx])
        have := hpw.1 x hx
        exact ⟨by omega, h2, h3, h4⟩

private lemma PrimeTable.tail {forbid lo p : ℕ} {ps : List ℕ}
    (htab : PrimeTable forbid lo (p :: ps)) : PrimeTable forbid (p + 2) ps := by
  have hpw := List.pairwise_cons.mp htab.1
  have hp_info := htab.2.1 p (by simp)
  refine ⟨hpw.2, ?_, ?_⟩
  · intro x hx
    obtain ⟨_, h2, h3, h4⟩ := htab.2.1 x (by simp [hx])
    exact ⟨oddGap hp_info.2.2.1 h3 (hpw.1 x hx), h2, h3, h4⟩
  · intro q hq hqp hqo h500 hcop
    have hm := htab.2.2 q (by omega) hqp hqo h500 hcop
    rcases List.mem_cons.mp hm with rfl | hm
    · omega
    · exact hm

private def tailOdd : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (1, 1)
  | k + 1, x =>
    let t := tailOdd k (x + 2)
    (x * t.1, (x - 1) * t.2)

private lemma tailOdd_eq (k x : ℕ) : tailOdd k x = (oddNum k x, oddDen k x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp [tailOdd, oddNum, oddDen, ih]

private lemma oddDen_pos (k : ℕ) {x : ℕ} (hx : 2 ≤ x) : 0 < oddDen k x := by
  induction k generalizing x with
  | zero => simp [oddDen]
  | succ k ih => exact Nat.mul_pos (by omega) (ih (by omega))

private def tailFromList : ℕ → List ℕ → ℕ → ℕ × ℕ
  | 0, _, _ => (1, 1)
  | k + 1, [], lo => tailOdd (k + 1) (oddAtLeast (max lo 501))
  | k + 1, p :: ps, _ =>
    let t := tailFromList k ps (p + 2)
    (p * t.1, (p - 1) * t.2)

private lemma coprime_head_tail {n p forbid : ℕ} {qs : List ℕ}
    (h : Rest n m (p :: qs)) (hcop : Nat.Coprime (numProd n (p :: qs)) forbid) :
    Nat.Coprime p forbid ∧ Nat.Coprime (numProd n qs) forbid := by
  simp only [numProd, List.map_cons, List.prod_cons] at hcop
  have h1 := (Nat.coprime_mul_iff_left.mp hcop).1
  have h2 := (Nat.coprime_mul_iff_left.mp hcop).2
  have he := h.exp p (by simp)
  have hpd : p ∣ p ^ n.factorization p := by
    simpa only [pow_one] using pow_dvd_pow p he
  exact ⟨h1.coprime_dvd_left hpd, h2⟩

private lemma tailFromList_bounds {n m forbid lo : ℕ} {ps psTab : List ℕ}
    (h : Rest n m ps) (hcop : Nat.Coprime (numProd n ps) forbid)
    (hlo : ∀ q ∈ ps, lo ≤ q) (htab : PrimeTable forbid lo psTab) :
    (tailFromList ps.length psTab lo).1 ≤ numProd n ps ∧
      sigProd n ps * (tailFromList ps.length psTab lo).2 ≤
        numProd n ps * (tailFromList ps.length psTab lo).1 ∧
      0 < (tailFromList ps.length psTab lo).2 := by
  induction ps generalizing m lo psTab with
  | nil => simp [tailFromList, numProd, sigProd]
  | cons q qs ih =>
    obtain ⟨hq_cop, hqs_cop⟩ := coprime_head_tail h hcop
    have hqp := h.prime q (by simp)
    have hqo := h.odd q (by simp)
    have hqlo := hlo q (by simp)
    cases psTab with
    | nil =>
      simp only [List.length_cons, tailFromList, tailOdd_eq]
      have hq501 : 501 ≤ q := by
        by_contra! hlt
        exact List.not_mem_nil (htab.2.2 q hqlo hqp hqo (by omega) hq_cop)
      have hqmax : oddAtLeast (max lo 501) ≤ q := oddAtLeast_le (max_le hqlo hq501) hqo
      have hlo2 : 2 ≤ oddAtLeast (max lo 501) :=
        (by decide : 2 ≤ 501).trans ((le_max_right lo 501).trans (oddAtLeast_ge _))
      obtain ⟨hN, hR⟩ := h.tailBounds (by omega) (h.all_ge_head hqmax)
      exact ⟨hN, hR, oddDen_pos (qs.length + 1) hlo2⟩
    | cons p rest =>
      simp only [List.length_cons, tailFromList]
      have hp_info := htab.2.1 p (by simp)
      have hpq : p ≤ q := by
        by_contra! hlt
        have hm := htab.2.2 q hqlo hqp hqo (by omega) hq_cop
        rcases List.mem_cons.mp hm with rfl | hm
        · omega
        · have := (List.pairwise_cons.mp htab.1).1 q hm
          omega
      obtain ⟨hN, hR, hdpos⟩ := ih h.push hqs_cop (h.lower_next hpq) htab.tail
      have hpow := Nat.le_self_pow (show n.factorization q ≠ 0 by
        have := h.exp q (by simp); omega) q
      have hratio := (sigma_prime_pow_mul_pred_lt hqp (n.factorization q)).le
      have hpos : 0 < q - 1 := by have := hqp.two_le; omega
      have hcross : q * (p - 1) ≤ p * (q - 1) := by
        zify [show 1 ≤ p by omega, show 1 ≤ q by omega]
        nlinarith only [show (p : ℤ) ≤ q by exact_mod_cast hpq]
      have hs : sigma 1 (q ^ n.factorization q) * (p - 1) ≤ q ^ n.factorization q * p := by
        apply Nat.le_of_mul_le_mul_right _ hpos
        calc sigma 1 (q ^ n.factorization q) * (p - 1) * (q - 1) =
            (sigma 1 (q ^ n.factorization q) * (q - 1)) * (p - 1) := by ring
          _ ≤ (q ^ n.factorization q * q) * (p - 1) := Nat.mul_le_mul_right _ hratio
          _ ≤ q ^ n.factorization q * p * (q - 1) := by
            simpa only [mul_assoc] using Nat.mul_le_mul_left (q ^ n.factorization q) hcross
      refine ⟨Nat.mul_le_mul (hpq.trans hpow) hN, ?_, Nat.mul_pos (by omega) hdpos⟩
      calc sigma 1 (q ^ n.factorization q) * sigProd n qs *
            ((p - 1) * (tailFromList qs.length rest (p + 2)).2) =
          (sigma 1 (q ^ n.factorization q) * (p - 1)) *
            (sigProd n qs * (tailFromList qs.length rest (p + 2)).2) := by ring
        _ ≤ (q ^ n.factorization q * p) *
            (numProd n qs * (tailFromList qs.length rest (p + 2)).1) :=
          Nat.mul_le_mul hs hR
        _ = q ^ n.factorization q * numProd n qs *
            (p * (tailFromList qs.length rest (p + 2)).1) := by ring

-- Pure-Nat modular inverse and congruence pruning
private def extGcdNat : ℕ → ℕ → ℕ → ℕ → ℕ → Bool → ℕ × Bool
  | 0, _, _, s0, _, neg => (s0, neg)
  | fuel + 1, r0, r1, s0, s1, neg =>
    if r1 == 0 then (s0, neg)
    else
      let q := r0 / r1
      extGcdNat fuel r1 (r0 - q * r1) s1 (s0 + q * s1) (!neg)

private def modInvNat (a m : ℕ) : ℕ :=
  let (s, neg) := extGcdNat 120 (a % m) m 1 0 false
  let s' := s % m
  if neg then (if s' == 0 then 0 else m - s') else s'

private def prepCongr (b sb reqDiv : ℕ) (eList : List ℕ) : Option (ℕ × ℕ × List (ℕ × ℕ)) :=
  let M := Nat.lcm sb reqDiv
  let g := Nat.gcd (2 * b) M
  let divs := eList.filter (fun E => E % g == 0)
  if divs.isEmpty then none
  else
    let mod := M / g
    if mod <= 1 then some (0, 0, [])
    else
      let b' := (2 * b) / g
      let inv := modInvNat b' mod
      if (b' * inv) % mod != 1 then some (0, 0, [])
      else
        let m0s := divs.filterMap fun E =>
          let e' := E / g
          let r := (inv * e') % mod
          let m0 := if r == 0 then 0 else mod - r
          if mod % 2 == 0 && m0 % 2 == 0 then none else some (E, m0)
        if m0s.isEmpty then none
        else
          let step := if mod % 2 == 0 then mod else 2 * mod
          some (mod, step, m0s)

private def candOk (b cop step forbidMod E : ℕ) : ℕ → ℕ → Bool
  | 0, m => b * m < LIMIT
  | fuel + 1, m =>
    if LIMIT ≤ b * m then false
    else if Nat.gcd m cop == 1 && (forbidMod == 0 || (2 * b * m + E) % forbidMod != 0) then true
    else candOk b cop step forbidMod E fuel (m + step)

private def checkCongr (b cop tprod mod step forbidMod : ℕ) (m0s : List (ℕ × ℕ)) : Bool :=
  if mod == 0 then b * tprod < LIMIT
  else
    m0s.any fun (E, m0) =>
      let mMin := if m0 >= tprod then m0 else m0 + ((tprod - m0 + mod - 1) / mod) * mod
      let mOdd := if mMin % 2 == 0 then mMin + mod else mMin
      candOk b cop step forbidMod E 16 mOdd

private lemma candOk_sound {b cop step forbidMod E m : ℕ}
    (hsize : b * m < LIMIT) (hcop : Nat.gcd m cop = 1)
    (hfm : forbidMod = 0 ∨ (2 * b * m + E) % forbidMod ≠ 0) :
    ∀ (fuel cur : ℕ), cur ≤ m → step ∣ (m - cur) →
      candOk b cop step forbidMod E fuel cur = true
  | 0, cur, hle, _ => by
    simp only [candOk, decide_eq_true_eq]
    exact (Nat.mul_le_mul_left b hle).trans_lt hsize
  | fuel + 1, cur, hle, hdvd => by
    simp only [candOk]
    have hlt : ¬ LIMIT ≤ b * cur := not_le_of_gt ((Nat.mul_le_mul_left b hle).trans_lt hsize)
    rw [if_neg hlt]
    by_cases hcur : cur = m
    · subst hcur
      have hcond : (Nat.gcd cur cop == 1 &&
          (forbidMod == 0 || (2 * b * cur + E) % forbidMod != 0)) = true := by
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
        exact ⟨hcop, hfm⟩
      rw [if_pos hcond]
    · split
      · rfl
      · obtain ⟨k, hk⟩ := hdvd
        have hk0 : 1 ≤ k := by
          by_contra! h0
          have hk0' : k = 0 := by omega
          rw [hk0', mul_zero] at hk
          omega
        have hle' : cur + step ≤ m := by
          have : step * 1 ≤ step * k := Nat.mul_le_mul_left step hk0
          omega
        have hdvd' : step ∣ (m - (cur + step)) := ⟨k - 1, by
          have h1 : step * (k - 1) + step = step * k := by
            have := Nat.mul_sub_left_distrib step k 1
            have : step ≤ step * k := by simpa using Nat.mul_le_mul_left step hk0
            omega
          omega⟩
        exact candOk_sound hsize hcop hfm fuel (cur + step) hle' hdvd'

private lemma odd_numProd {n : ℕ} {ps : List ℕ} (hodd : ∀ q ∈ ps, Odd q) :
    Odd (numProd n ps) := by
  induction ps with
  | nil => simp [numProd]
  | cons q qs ih =>
    simp only [numProd, List.map_cons, List.prod_cons]
    exact ((hodd q (by simp)).pow).mul (ih fun r hr => hodd r (by simp [hr]))

private lemma Rest.coprime_numProd {n b : ℕ} {ps : List ℕ} (h : Rest n b ps) :
    Nat.Coprime (numProd n ps) b := by
  change Nat.Coprime ((ps.map fun p => p ^ n.factorization p).prod) b
  rw [← List.prod_toFinset _ (h.sorted.imp Nat.ne_of_lt)]
  apply Nat.Coprime.prod_left
  intro p hp
  have hm := List.mem_toFinset.mp hp
  exact ((h.prime p hm).coprime_iff_not_dvd.mpr (h.free p hm)).pow_left _

private lemma congr_sound {n b sb reqDiv forbid forbidMod tprod : ℕ}
    {ps : List ℕ} {eList : List ℕ} (P : Problem n) (h : Rest n b ps)
    (hsb : sb = sigma 1 b) (hEmem : sigma 1 n - 2 * n ∈ eList)
    (hreq : reqDiv ∣ sigma 1 n) (hfm : forbidMod = 0 ∨ ¬ forbidMod ∣ sigma 1 n)
    (hcop : Nat.Coprime (numProd n ps) forbid) (htp : tprod ≤ numProd n ps) :
    ∃ mod step m0s, prepCongr b sb reqDiv eList = some (mod, step, m0s) ∧
      checkCongr b (b * forbid) tprod mod step forbidMod m0s = true := by
  set m := numProd n ps
  set E := sigma 1 n - 2 * n
  have hn : b * m = n := h.eq_mul.symm
  have hsig_eq : 2 * b * m + E = sigma 1 n := by
    have hab := P.abund
    have hbm : 2 * b * m = 2 * n := by rw [← hn]; ring
    omega
  have hsb_dvd : sb ∣ sigma 1 n := by rw [hsb, h.sigma_eq]; exact dvd_mul_right _ _
  have hM_dvd : Nat.lcm sb reqDiv ∣ sigma 1 n := Nat.lcm_dvd hsb_dvd hreq
  set M := Nat.lcm sb reqDiv
  set g := Nat.gcd (2 * b) M
  have hg_dvd_E : g ∣ E := by
    have hg1 : g ∣ 2 * b * m := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) m
    have hg2 : g ∣ 2 * b * m + E := (Nat.gcd_dvd_right _ _).trans (hsig_eq ▸ hM_dvd)
    exact (Nat.dvd_add_right hg1).mp hg2
  have hE_divs : E ∈ eList.filter (fun x => x % g == 0) :=
    List.mem_filter.mpr ⟨hEmem, beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hg_dvd_E)⟩
  have hdivs_ne : (eList.filter (fun x => x % g == 0)).isEmpty = false :=
    List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem hE_divs)
  unfold prepCongr
  dsimp only
  rw [show Nat.lcm sb reqDiv = M from rfl, show Nat.gcd (2 * b) M = g from rfl, hdivs_ne]
  simp only [Bool.false_eq_true, ↓reduceIte]
  set mod := M / g
  by_cases hmod1 : mod ≤ 1
  · rw [if_pos hmod1]
    refine ⟨0, 0, [], rfl, ?_⟩
    simp only [checkCongr, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq]
    exact (Nat.mul_le_mul_left b htp).trans_lt (hn ▸ P.size)
  · rw [if_neg hmod1]
    set b' := (2 * b) / g
    set inv := modInvNat b' mod
    by_cases hinv : (b' * inv) % mod != 1
    · rw [if_pos hinv]
      refine ⟨0, 0, [], rfl, ?_⟩
      simp only [checkCongr, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq]
      exact (Nat.mul_le_mul_left b htp).trans_lt (hn ▸ P.size)
    · rw [if_neg hinv]
      have hinv1 : (b' * inv) % mod = 1 := by simpa [bne_iff_ne] using hinv
      have hmod_pos : 0 < mod := by omega
      have hg_pos : 0 < g := by
        apply Nat.gcd_pos_of_pos_left
        have := h.m_pos P; omega
      have hM_eq : g * mod = M := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
      have hb_eq : g * b' = 2 * b := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
      have hE_eq : g * (E / g) = E := Nat.mul_div_cancel' hg_dvd_E
      set e' := E / g
      have hmod_dvd : mod ∣ b' * m + e' := by
        obtain ⟨k, hk⟩ := hsig_eq ▸ hM_dvd
        refine ⟨k, ?_⟩
        apply Nat.eq_of_mul_eq_mul_left hg_pos
        calc g * (b' * m + e') = (g * b') * m + g * e' := by ring
          _ = 2 * b * m + E := by rw [hb_eq, hE_eq]
          _ = M * k := hk
          _ = g * (mod * k) := by rw [← hM_eq]; ring
      set r := (inv * e') % mod
      set m0 := if r == 0 then 0 else mod - r
      have hm0_lt : m0 < mod := by
        have hr_lt : r < mod := Nat.mod_lt _ hmod_pos
        dsimp only [m0]
        split
        · exact hmod_pos
        · rename_i hrne; simp only [beq_iff_eq] at hrne; omega
      have hm_mod : m % mod = m0 := by
        have h1 : (inv * (b' * m + e')) % mod = 0 :=
          Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hmod_dvd inv)
        have h2 : (m + r) % mod = 0 := by
          calc (m + r) % mod = (m % mod + (inv * e') % mod) % mod := by
                rw [Nat.add_mod, Nat.mod_mod]
            _ = (((b' * inv) % mod) * (m % mod) % mod + (inv * e') % mod) % mod := by
                rw [hinv1, one_mul, Nat.mod_mod]
            _ = ((b' * inv * m) % mod + (inv * e') % mod) % mod := by
                rw [← Nat.mul_mod (b' * inv) m]
            _ = (inv * (b' * m + e')) % mod := by
                rw [← Nat.add_mod]; congr 1; ring
            _ = 0 := h1
        have hm_lt : m % mod < mod := Nat.mod_lt _ hmod_pos
        have hr_lt : r < mod := Nat.mod_lt _ hmod_pos
        have h3 : (m % mod + r) % mod = 0 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt hr_lt] at h2
          rw [Nat.add_mod, Nat.mod_mod, Nat.mod_eq_of_lt hr_lt]
          exact h2
        dsimp only [m0]
        split
        · rename_i hr0
          simp only [beq_iff_eq] at hr0
          rw [hr0, add_zero, Nat.mod_eq_of_lt hm_lt] at h3
          exact h3
        · rename_i hr0
          simp only [beq_iff_eq] at hr0
          have hsum_pos : 0 < m % mod + r := by omega
          have hsum_lt : m % mod + r < 2 * mod := by omega
          have hdiv := Nat.div_add_mod (m % mod + r) mod
          rw [h3, add_zero] at hdiv
          have hq1 : (m % mod + r) / mod = 1 := by
            have hq0 : (m % mod + r) / mod ≠ 0 := by
              intro h0; rw [h0, mul_zero] at hdiv; omega
            have hq2 : (m % mod + r) / mod < 2 :=
              (Nat.div_lt_iff_lt_mul hmod_pos).mpr (by linarith)
            exact Nat.le_antisymm (Nat.lt_succ_iff.mp hq2) (Nat.pos_of_ne_zero hq0)
          rw [hq1, mul_one] at hdiv
          omega
      have hm_odd : Odd m := odd_numProd h.odd
      have hpar : ¬ (mod % 2 = 0 ∧ m0 % 2 = 0) := by
        rintro ⟨hmod2, hm02⟩
        have hdiv := Nat.div_add_mod m mod
        rw [hm_mod] at hdiv
        have h2mul : (mod * (m / mod)) % 2 = 0 := by
          rw [Nat.mul_mod, hmod2, zero_mul, Nat.zero_mod]
        obtain ⟨k, hk⟩ := hm_odd
        omega
      have hpar_bool : (mod % 2 == 0 && m0 % 2 == 0) = false := by
        simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
        by_cases h1 : mod % 2 = 0
        · right; intro h2; exact hpar ⟨h1, h2⟩
        · left; exact h1
      set f : ℕ → Option (ℕ × ℕ) := fun x =>
        let e1 := x / g
        let r1 := (inv * e1) % mod
        let m1 := if r1 == 0 then 0 else mod - r1
        if mod % 2 == 0 && m1 % 2 == 0 then none else some (x, m1)
      have hEm0 : (E, m0) ∈ (eList.filter (fun x => x % g == 0)).filterMap f := by
        refine List.mem_filterMap.mpr ⟨E, hE_divs, ?_⟩
        dsimp only [f]
        change (if mod % 2 == 0 && m0 % 2 == 0 then none else some (E, m0)) = some (E, m0)
        rw [hpar_bool]; rfl
      have hm0s_ne : ((eList.filter (fun x => x % g == 0)).filterMap f).isEmpty = false :=
        List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem hEm0)
      rw [show (eList.filter (fun x => x % g == 0)).filterMap _ =
          (eList.filter (fun x => x % g == 0)).filterMap f from rfl, hm0s_ne]
      simp only [Bool.false_eq_true, ↓reduceIte]
      set step := if mod % 2 == 0 then mod else 2 * mod
      refine ⟨mod, step, (eList.filter (fun x => x % g == 0)).filterMap f, rfl, ?_⟩
      simp only [checkCongr, show (mod == 0) = false from beq_false_of_ne (by omega),
        Bool.false_eq_true, ↓reduceIte, List.any_eq_true]
      refine ⟨(E, m0), hEm0, ?_⟩
      dsimp only
      set mMin := if m0 ≥ tprod then m0 else m0 + ((tprod - m0 + mod - 1) / mod) * mod
      have hmMin_le : mMin ≤ m := by
        dsimp only [mMin]
        split
        · rw [← hm_mod]; exact Nat.mod_le m mod
        · rename_i hlt
          have hdiv := Nat.div_add_mod m mod
          rw [hm_mod] at hdiv
          have hq : (tprod - m0 + mod - 1) / mod ≤ m / mod := by
            apply (Nat.div_le_iff_le_mul_add_pred hmod_pos).mpr
            omega
          have hmul := Nat.mul_le_mul_right mod hq
          rw [mul_comm (m / mod) mod] at hmul
          omega
      have hmMin_mod : mMin % mod = m0 := by
        dsimp only [mMin]
        split
        · exact Nat.mod_eq_of_lt hm0_lt
        · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm0_lt]
      set mOdd := if mMin % 2 == 0 then mMin + mod else mMin
      have hmOdd_le : mOdd ≤ m := by
        dsimp only [mOdd]
        split
        · rename_i hev
          simp only [beq_iff_eq] at hev
          have hne : mMin ≠ m := by
            intro he; rw [he] at hev; obtain ⟨k, hk⟩ := hm_odd; omega
          have hdm : mod ∣ (m - mMin) := by
            have h1 := Nat.div_add_mod m mod
            have h2 := Nat.div_add_mod mMin mod
            rw [hm_mod] at h1; rw [hmMin_mod] at h2
            refine ⟨m / mod - mMin / mod, ?_⟩
            have hle_q : mMin / mod ≤ m / mod := by
              by_contra! hgt
              have hlt1 : m / mod + 1 ≤ mMin / mod := hgt
              have hmul := Nat.mul_le_mul_left mod hlt1
              rw [mul_add, mul_one] at hmul
              omega
            rw [Nat.mul_sub_left_distrib]; omega
          obtain ⟨k, hk⟩ := hdm
          have hk1 : 1 ≤ k := by
            by_contra! h0
            have hk0 : k = 0 := by omega
            rw [hk0, mul_zero] at hk
            omega
          have := Nat.mul_le_mul_left mod hk1
          omega
        · exact hmMin_le
      have hmOdd_mod : mOdd % mod = m0 := by
        dsimp only [mOdd]
        split
        · rw [Nat.add_mod_right, hmMin_mod]
        · exact hmMin_mod
      have hmOdd_odd : Odd mOdd := by
        dsimp only [mOdd]
        split
        · rename_i hev
          simp only [beq_iff_eq] at hev
          have hmod_odd : mod % 2 = 1 := by
            by_contra hne
            have hmod2 : mod % 2 = 0 := by omega
            have hdiv := Nat.div_add_mod mMin mod
            rw [hmMin_mod] at hdiv
            have h2mul : (mod * (mMin / mod)) % 2 = 0 := by
              rw [Nat.mul_mod, hmod2, zero_mul, Nat.zero_mod]
            exact hpar ⟨hmod2, by omega⟩
          exact ⟨(mMin + mod) / 2, by omega⟩
        · rename_i hne
          simp only [beq_iff_eq] at hne
          exact ⟨mMin / 2, by omega⟩
      have hstep_dvd : step ∣ (m - mOdd) := by
        have hdm : mod ∣ (m - mOdd) := by
          have h1 := Nat.div_add_mod m mod
          have h2 := Nat.div_add_mod mOdd mod
          rw [hm_mod] at h1; rw [hmOdd_mod] at h2
          refine ⟨m / mod - mOdd / mod, ?_⟩
          have hle_q : mOdd / mod ≤ m / mod := by
            by_contra! hgt
            have hlt1 : m / mod + 1 ≤ mOdd / mod := hgt
            have hmul := Nat.mul_le_mul_left mod hlt1
            rw [mul_add, mul_one] at hmul
            omega
          rw [Nat.mul_sub_left_distrib]; omega
        dsimp only [step]
        split
        · exact hdm
        · rename_i hne
          simp only [beq_iff_eq] at hne
          have h2 : 2 ∣ (m - mOdd) := by
            obtain ⟨a, ha⟩ := hm_odd
            obtain ⟨c, hc⟩ := hmOdd_odd
            exact ⟨a - c, by omega⟩
          have hcop2 : Nat.Coprime 2 mod := by
            rw [Nat.coprime_two_left]; exact ⟨mod / 2, by omega⟩
          exact hcop2.mul_dvd_of_dvd_of_dvd h2 hdm
      have hcop_all : Nat.gcd m (b * forbid) = 1 :=
        (h.coprime_numProd.mul_right hcop).gcd_eq_one
      have hfm' : forbidMod = 0 ∨ (2 * b * m + E) % forbidMod ≠ 0 := by
        rcases hfm with rfl | hndvd
        · exact Or.inl rfl
        · right; rw [hsig_eq]; intro hm0; exact hndvd (Nat.dvd_of_mod_eq_zero hm0)
      exact candOk_sound (hn ▸ P.size) hcop_all hfm' 16 mOdd hmOdd_le hstep_dvd

-- Unified branch-and-bound checker for Part B
private lemma ite_not_false_eq_true {a b : Bool} (h : (if (!a) = true then false else b) = true) :
    a = true ∧ b = true := by
  cases a <;> simp at h ⊢
  exact h

private def loopExpB (f : ℕ → ℕ → Bool) (b p ta : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe, sp =>
    if LIMIT ≤ b * pe * ta then true
    else if !f pe sp then false
    else loopExpB f b p ta fuel (pe * p) (sp * p + 1)

private lemma loopExpB_sound {f : ℕ → ℕ → Bool} {b p ta e₀ e : ℕ}
    (hp : p.Prime) (he : e₀ ≤ e) (hsz : b * p ^ e * ta < LIMIT) :
    ∀ (fuel : ℕ), loopExpB f b p ta fuel (p ^ e₀) (powSum p e₀) = true →
      f (p ^ e) (powSum p e) = true := by
  intro fuel
  induction fuel generalizing e₀ with
  | zero => intro h; simp [loopExpB] at h
  | succ fuel ih =>
    intro h
    simp only [loopExpB] at h
    have hpow_le : p ^ e₀ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
    have hnot : ¬ LIMIT ≤ b * p ^ e₀ * ta := by
      have : b * p ^ e₀ * ta ≤ b * p ^ e * ta :=
        Nat.mul_le_mul_right ta (Nat.mul_le_mul_left b hpow_le)
      omega
    rw [if_neg hnot] at h
    cases hf : f (p ^ e₀) (powSum p e₀) with
    | false => simp [hf] at h
    | true =>
      by_cases heq : e₀ = e
      · subst heq; exact hf
      · simp only [hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        have hstep : p ^ e₀ * p = p ^ (e₀ + 1) := (pow_succ p e₀).symm
        have hsp : powSum p e₀ * p + 1 = powSum p (e₀ + 1) := rfl
        rw [hstep, hsp] at h
        exact ih (by omega) h

private def loopOddTree (step : ℕ → ℕ → List ℕ → ℕ → List ℕ → Bool)
    (b sb rem cop mod cstep forbidMod : ℕ) (m0s : List (ℕ × ℕ)) (eList : List ℕ) :
    ℕ → ℕ → Option Bool
  | 0, p =>
    let (ta, da) := tailOdd rem (p + 2)
    let tp := p * ta
    let td := (p - 1) * da
    if LIMIT ≤ b * tp || sb * tp ≤ 2 * b * td then some true
    else if !checkCongr b cop tp mod cstep forbidMod m0s then some true
    else
      let ok := loopExpB (fun pe sp =>
        if forbidMod != 0 && (sb * sp) % forbidMod == 0 then true
        else step (b * pe) (sb * sp) [] (p + 2) eList) b p ta 30 p (1 + p)
      if !ok then none else some false
  | d + 1, p =>
    match loopOddTree step b sb rem cop mod cstep forbidMod m0s eList d p with
    | none => none
    | some true => some true
    | some false =>
      loopOddTree step b sb rem cop mod cstep forbidMod m0s eList d (p + 2 * 2 ^ d)

private def loopListP (step : ℕ → ℕ → List ℕ → ℕ → List ℕ → Bool)
    (b sb rem cop mod cstep forbidMod : ℕ) (m0s : List (ℕ × ℕ)) (eList : List ℕ) :
    List ℕ → ℕ → Bool
  | [], lo =>
    loopOddTree step b sb rem cop mod cstep forbidMod m0s eList 14 (oddAtLeast (max lo 501)) == some true
  | p :: ps, _ =>
    let (ta, da) := tailFromList rem ps (p + 2)
    let tp := p * ta
    let td := (p - 1) * da
    if LIMIT ≤ b * tp || sb * tp ≤ 2 * b * td then true
    else if !checkCongr b cop tp mod cstep forbidMod m0s then true
    else
      let ok := loopExpB (fun pe sp =>
        if forbidMod != 0 && (sb * sp) % forbidMod == 0 then true
        else
          let el2 := if p ≤ 65 then filterDivs (b * pe) eList else eList
          if el2.isEmpty then true
          else step (b * pe) (sb * sp) ps (p + 2) el2) b p ta 30 p (1 + p)
      if !ok then false
      else loopListP step b sb rem cop mod cstep forbidMod m0s eList ps (p + 2)

private def smallCheck (reqDiv forbid forbidMod : ℕ) :
    ℕ → ℕ → ℕ → List ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _ => false
  | rem + 1, b, sb, ps, lo, eList =>
    if eList.isEmpty || 2 * b ≤ sb then true
    else if forbidMod != 0 && sb % forbidMod == 0 then true
    else
      let defic := 2 * b - sb
      let lo' := if 1 ≤ rem then max lo (oddAtLeast (sb / defic + 1)) else lo
      let ps' := dropBelow ps lo'
      let (tp, td) := tailFromList (rem + 1) ps' lo'
      if LIMIT ≤ b * tp || sb * tp ≤ 2 * b * td then true
      else
        match prepCongr b sb reqDiv eList with
        | none => true
        | some (mod, cstep, m0s) =>
          let cop := b * forbid
          if !checkCongr b cop tp mod cstep forbidMod m0s then true
          else if rem == 0 then false
          else
            loopListP (fun b' sb' ps2 lo2 el2 =>
              smallCheck reqDiv forbid forbidMod rem b' sb' ps2 lo2 el2)
              b sb rem cop mod cstep forbidMod m0s eList ps' lo'

private lemma bound_contradiction {n b tp td : ℕ} {ps : List ℕ} (P : Problem n)
    (h : Rest n b ps) (hN : tp ≤ numProd n ps)
    (hR : sigProd n ps * td ≤ numProd n ps * tp) (htd : 0 < td)
    (hdead : LIMIT ≤ b * tp ∨ sigma 1 b * tp ≤ 2 * b * td) : False := by
  rcases hdead with hsz | hrat
  · exact (not_le_of_gt P.size) (hsz.trans (h.eq_mul ▸ Nat.mul_le_mul_left b hN))
  · have hab := P.abund
    rw [h.sigma_eq] at hab
    nth_rw 1 [h.eq_mul] at hab
    have hx := Nat.mul_lt_mul_of_pos_right hab htd
    have hy := Nat.mul_le_mul_left (sigma 1 b) hR
    have hz := Nat.mul_le_mul_right (numProd n ps) hrat
    linarith only [hx, hy, hz]

private lemma smallCheck_sound {reqDiv forbid forbidMod : ℕ} :
    ∀ (rem : ℕ) {n b lo : ℕ} {ps psTab eList : List ℕ},
      Problem n → ¬ n.Pseudoperfect → Rest n b ps → ps.length = rem →
      sigma 1 n - 2 * n ∈ eList → reqDiv ∣ sigma 1 n →
      (forbidMod = 0 ∨ ¬ forbidMod ∣ sigma 1 n) →
      Nat.Coprime (numProd n ps) forbid →
      (∀ q ∈ ps, lo ≤ q) → PrimeTable forbid lo psTab →
      smallCheck reqDiv forbid forbidMod rem b (sigma 1 b) psTab lo eList = true → False
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hchk => by
    simp [smallCheck] at hchk
  | rem + 1, n, b, lo, ps, psTab, eList, P, hnp, h, hlen, hEmem, hreq, hfm, hcop, hlo, htab, hchk => by
    simp only [smallCheck] at hchk
    have hel_ne : eList.isEmpty = false := List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem hEmem)
    have hps_ne : ps ≠ [] := by intro h0; simp [h0] at hlen
    have hdef : sigma 1 b < 2 * b := h.deficient P hps_ne
    rw [hel_ne, Bool.false_or, decide_eq_false (not_le_of_gt hdef)] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    have hfm_b : (forbidMod != 0 && sigma 1 b % forbidMod == 0) = false := by
      rcases hfm with rfl | hndvd
      · simp
      · simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
        right
        intro h0
        have hd1 : forbidMod ∣ sigma 1 b := Nat.dvd_of_mod_eq_zero h0
        exact hndvd (hd1.trans (h.sigma_eq ▸ dvd_mul_right _ _))
    rw [hfm_b] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    set defic := 2 * b - sigma 1 b
    set lo' := if 1 ≤ rem then max lo (oddAtLeast (sigma 1 b / defic + 1)) else lo
    have hlo_le : lo ≤ lo' := by
      dsimp only [lo']; split
      · exact le_max_left _ _
      · exact le_rfl
    have hlo' : ∀ q ∈ ps, lo' ≤ q := by
      dsimp only [lo']; split
      · rename_i hrem1
        rcases ps with _ | ⟨q1, _ | ⟨q2, qs⟩⟩
        · simp at hlen
        · simp at hlen; omega
        · have hfl := prim_floor_of_dvd P h (by simp) dvd_rfl hdef
          exact h.all_ge_head (max_le (hlo q1 (by simp)) hfl)
      · exact hlo
    set ps' := dropBelow psTab lo'
    have htab' : PrimeTable forbid lo' ps' := htab.dropBelow_ok hlo_le
    obtain ⟨hN, hR, htd⟩ := tailFromList_bounds h hcop hlo' htab'
    rw [hlen] at hN hR htd
    set t := tailFromList (rem + 1) ps' lo'
    have hnot_dead : (decide (LIMIT ≤ b * t.1) || decide (sigma 1 b * t.1 ≤ 2 * b * t.2)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨fun h1 => bound_contradiction P h hN hR htd (Or.inl h1),
        fun h2 => bound_contradiction P h hN hR htd (Or.inr h2)⟩
    rw [show (tailFromList (rem + 1) ps' lo').1 = t.1 from rfl,
      show (tailFromList (rem + 1) ps' lo').2 = t.2 from rfl] at hchk
    have hdead_if : ¬ (LIMIT ≤ b * t.1 ∨ sigma 1 b * t.1 ≤ 2 * b * t.2) := by
      rintro (h1 | h2) <;> exact bound_contradiction P h hN hR htd (by tauto)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk
    rw [if_neg hdead_if] at hchk
    obtain ⟨mod, cstep, m0s, hprep, hcc⟩ := congr_sound P h rfl hEmem hreq hfm hcop hN
    rw [hprep] at hchk
    dsimp only at hchk
    rw [hcc] at hchk
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    cases rem with
    | zero => simp at hchk
    | succ rem' =>
      simp only [beq_iff_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hchk
      rcases ps with _ | ⟨q, qs⟩
      · simp at hlen
      have hqlen : qs.length = rem' + 1 := by simp at hlen; omega
      obtain ⟨hq_cop, hqs_cop⟩ := coprime_head_tail h hcop
      have hqp := h.prime q (by simp)
      have hqo := h.odd q (by simp)
      -- Helper to close loopOddTree when q >= p0
      have hOddTree : ∀ (d p0 : ℕ) (r : Bool), Odd p0 → 501 ≤ p0 → p0 ≤ q →
          loopOddTree (fun b' sb' ps2 lo2 el2 =>
            smallCheck reqDiv forbid forbidMod (rem' + 1) b' sb' ps2 lo2 el2)
            b (sigma 1 b) (rem' + 1) (b * forbid) mod cstep forbidMod m0s eList d p0 = some r →
          if r then False else p0 + 2 * 2 ^ d ≤ q := by
        intro d
        induction d with
        | zero =>
          intro p0 r hp0odd hp02 hp0q hl
          simp only [loopOddTree] at hl
          have htb := h.tailBounds (by omega : 1 ≤ p0) (h.all_ge_head hp0q)
          rw [List.length_cons, hqlen, oddNum, oddDen] at htb
          rw [tailOdd_eq] at hl
          dsimp only at hl
          have htd_pos : 0 < (p0 - 1) * oddDen (rem' + 1) (p0 + 2) :=
            Nat.mul_pos (by omega) (oddDen_pos (rem' + 1) (by omega))
          have hnd2 : ¬ (LIMIT ≤ b * (p0 * oddNum (rem' + 1) (p0 + 2)) ∨
              sigma 1 b * (p0 * oddNum (rem' + 1) (p0 + 2)) ≤
                2 * b * ((p0 - 1) * oddDen (rem' + 1) (p0 + 2))) := by
            rintro (h1 | h2) <;> exact bound_contradiction P h htb.1 htb.2 htd_pos (by tauto)
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hl
          rw [if_neg hnd2] at hl
          obtain ⟨mod2, cstep2, m0s2, hprep2, hcc2⟩ := congr_sound P h rfl hEmem hreq hfm hcop htb.1
          rw [hprep] at hprep2; cases hprep2
          rw [hcc2] at hl
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hl
          split at hl
          · cases hl
          · rename_i hok
            cases hl
            simp only [Bool.false_eq_true, ↓reduceIte, pow_zero, mul_one]
            by_cases hqp0 : q = p0
            · exfalso
              subst hqp0
              have hta_le : oddNum (rem' + 1) (q + 2) ≤ numProd n qs := by
                have := (h.push.tailBounds (by omega : 1 ≤ q + 2) (h.lower_next le_rfl)).1
                rwa [hqlen] at this
              have hsz_q : b * q ^ n.factorization q * oddNum (rem' + 1) (q + 2) < LIMIT := by
                have hle := Nat.mul_le_mul_left (b * q ^ n.factorization q) hta_le
                exact hle.trans_lt (h.push.eq_mul ▸ P.size)
              have hf := loopExpB_sound hqp (h.exp q (by simp)) hsz_q 30
                (by simpa [pow_one, powSum, Nat.add_comm] using hok)
              have hsig_q : sigma 1 (b * q ^ n.factorization q) =
                  sigma 1 b * powSum q (n.factorization q) := h.sigma_mul_head _
              rcases (Bool.or_eq_true _ _).mp hf with hbad | hsc
              · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
                  decide_eq_true_eq] at hbad
                rcases hfm with rfl | hndvd
                · exact hbad.1 rfl
                · have hd1 : forbidMod ∣ sigma 1 (b * q ^ n.factorization q) :=
                    hsig_q ▸ Nat.dvd_of_mod_eq_zero hbad.2
                  exact hndvd (hd1.trans (h.push.sigma_eq ▸ dvd_mul_right _ _))
              · have htab_empty : PrimeTable forbid (q + 2) [] :=
                  ⟨.nil, fun _ hm => (List.not_mem_nil hm).elim, fun r hr _ _ hr500 _ => by omega⟩
                exact smallCheck_sound (rem' + 1) P hnp h.push hqlen hEmem hreq hfm hqs_cop
                  (h.lower_next le_rfl) htab_empty (hsig_q ▸ hsc)
            · exact oddGap hp0odd hqo (lt_of_le_of_ne hp0q (Ne.symm hqp0))
        | succ d ihTree =>
          intro p0 r hp0odd hp02 hp0q hl
          simp only [loopOddTree] at hl
          cases h1 : loopOddTree (fun b' sb' ps2 lo2 el2 =>
              smallCheck reqDiv forbid forbidMod (rem' + 1) b' sb' ps2 lo2 el2)
              b (sigma 1 b) (rem' + 1) (b * forbid) mod cstep forbidMod m0s eList d p0 with
          | none => simp [h1] at hl
          | some r1 =>
            cases r1 with
            | true =>
              exact (ihTree p0 true hp0odd hp02 hp0q h1).elim
            | false =>
              simp only [h1] at hl
              have hmid : p0 + 2 * 2 ^ d ≤ q := ihTree p0 false hp0odd hp02 hp0q h1
              have hmid_odd : Odd (p0 + 2 * 2 ^ d) := by
                obtain ⟨k, rfl⟩ := hp0odd; exact ⟨k + 2 ^ d, by ring⟩
              have h2 := ihTree (p0 + 2 * 2 ^ d) r hmid_odd (by omega) hmid hl
              cases r with
              | true => exact h2
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at h2 ⊢
                rw [pow_succ]; omega
      -- Now walk ps' with loopListP
      have hListLoop : ∀ (curTab : List ℕ) (curLo : ℕ),
          (∀ r ∈ q :: qs, curLo ≤ r) → PrimeTable forbid curLo curTab →
          loopListP (fun b' sb' ps2 lo2 el2 =>
            smallCheck reqDiv forbid forbidMod (rem' + 1) b' sb' ps2 lo2 el2)
            b (sigma 1 b) (rem' + 1) (b * forbid) mod cstep forbidMod m0s eList curTab curLo = true →
          False := by
        intro curTab
        induction curTab with
        | nil =>
          intro curLo hcurLo hcurTab hl
          simp only [loopListP] at hl
          have hq501 : 501 ≤ q := by
            by_contra! hlt
            exact List.not_mem_nil (hcurTab.2.2 q (hcurLo q (by simp)) hqp hqo (by omega) hq_cop)
          have hqmax : oddAtLeast (max curLo 501) ≤ q :=
            oddAtLeast_le (max_le (hcurLo q (by simp)) hq501) hqo
          have hlo501 : 501 ≤ oddAtLeast (max curLo 501) :=
            (le_max_right curLo 501).trans (oddAtLeast_ge _)
          exact hOddTree 14 _ true (oddAtLeast_odd _) hlo501 hqmax (beq_iff_eq.mp hl)
        | cons p rest ihList =>
          intro curLo hcurLo hcurTab hl
          simp only [loopListP] at hl
          obtain ⟨hN2, hR2, htd2⟩ := tailFromList_bounds h hcop hcurLo hcurTab
          simp only [List.length_cons, hqlen, tailFromList] at hN2 hR2 htd2
          set ta := (tailFromList (rem' + 1) rest (p + 2)).1
          set da := (tailFromList (rem' + 1) rest (p + 2)).2
          have hnd2 : ¬ (LIMIT ≤ b * (p * ta) ∨ sigma 1 b * (p * ta) ≤ 2 * b * ((p - 1) * da)) := by
            rintro (h1 | h2) <;> exact bound_contradiction P h hN2 hR2 htd2 (by tauto)
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hl
          rw [if_neg hnd2] at hl
          obtain ⟨mod2, cstep2, m0s2, hprep2, hcc2⟩ := congr_sound P h rfl hEmem hreq hfm hcop hN2
          rw [hprep] at hprep2; cases hprep2
          rw [hcc2] at hl
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hl
          have hp_info := hcurTab.2.1 p (by simp)
          have hpq : p ≤ q := by
            by_contra! hlt
            have hm := hcurTab.2.2 q (hcurLo q (by simp)) hqp hqo (by omega) hq_cop
            rcases List.mem_cons.mp hm with rfl | hm
            · omega
            · have := (List.pairwise_cons.mp hcurTab.1).1 q hm; omega
          obtain ⟨hok, hnext_hl⟩ := ite_not_false_eq_true hl
          by_cases hqp_eq : q = p
          · subst hqp_eq
            have hta_le : ta ≤ numProd n qs := by
              have := (tailFromList_bounds h.push hqs_cop (h.lower_next le_rfl) hcurTab.tail).1
              rwa [hqlen] at this
            have hsz_q : b * q ^ n.factorization q * ta < LIMIT := by
              have hle := Nat.mul_le_mul_left (b * q ^ n.factorization q) hta_le
              exact hle.trans_lt (h.push.eq_mul ▸ P.size)
            have hf := loopExpB_sound hqp (h.exp q (by simp)) hsz_q 30
              (by simpa [pow_one, powSum, Nat.add_comm] using hok)
            have hsig_q : sigma 1 (b * q ^ n.factorization q) =
                sigma 1 b * powSum q (n.factorization q) := h.sigma_mul_head _
            rcases (Bool.or_eq_true _ _).mp hf with hbad | hrest
            · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
                decide_eq_true_eq] at hbad
              rcases hfm with rfl | hndvd
              · exact hbad.1 rfl
              · have hd1 : forbidMod ∣ sigma 1 (b * q ^ n.factorization q) :=
                  hsig_q ▸ Nat.dvd_of_mod_eq_zero hbad.2
                exact hndvd (hd1.trans (h.push.sigma_eq ▸ dvd_mul_right _ _))
            · set el2 := if q ≤ 65 then filterDivs (b * q ^ n.factorization q) eList else eList
              have hE2 : sigma 1 n - 2 * n ∈ el2 := by
                dsimp only [el2]; split
                · exact mem_filterDivs_of_not_pseudo P hnp h.push.m_dvd
                    (h.push.m_lt P (by intro h0; simp [h0] at hqlen)) hEmem
                · exact hEmem
              rcases (Bool.or_eq_true _ _).mp hrest with hempty | hsc
              · exact List.ne_nil_of_mem hE2 (of_decide_eq_true hempty)
              · exact smallCheck_sound (rem' + 1) P hnp h.push hqlen hE2 hreq hfm hqs_cop
                  (h.lower_next le_rfl) hcurTab.tail (hsig_q ▸ hsc)
          · have hnext : p + 2 ≤ q := oddGap hp_info.2.2.1 hqo (lt_of_le_of_ne hpq (Ne.symm hqp_eq))
            exact ihList (p + 2) (h.all_ge_head hnext) hcurTab.tail hnext_hl
      exact hListLoop ps' lo' hlo' htab' hchk

-- Root-level exponent loop helper for clean chunking
private def loopExpRoot (reqDiv forbid forbidMod rem : ℕ) (psTab : List ℕ) (lo : ℕ)
    (eList : List ℕ) (b0 sb0 p : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe, sp =>
    let (ta, _) := tailFromList rem psTab lo
    if LIMIT ≤ b0 * pe * ta then true
    else
      let b := b0 * pe
      let sb := sb0 * sp
      let ok := if forbidMod != 0 && sb % forbidMod == 0 then true
                else
                  let el := filterDivs b eList
                  if el.isEmpty then true
                  else smallCheck reqDiv forbid forbidMod rem b sb psTab lo el
      if !ok then false
      else loopExpRoot reqDiv forbid forbidMod rem psTab lo eList b0 sb0 p fuel (pe * p) (sp * p + 1)

private lemma loopExpRoot_sound {reqDiv forbid forbidMod n b0 p lo e₀ : ℕ}
    {qs psTab eList : List ℕ} (P : Problem n) (hnp : ¬ n.Pseudoperfect)
    (h : Rest n b0 (p :: qs)) (hsb0 : sigma 1 b0 = sb0)
    (he : e₀ ≤ n.factorization p) (hEmem : sigma 1 n - 2 * n ∈ eList)
    (hreq : reqDiv ∣ sigma 1 n) (hfm : forbidMod = 0 ∨ ¬ forbidMod ∣ sigma 1 n)
    (hcop : Nat.Coprime (numProd n qs) forbid) (hlo : ∀ q ∈ qs, lo ≤ q)
    (htab : PrimeTable forbid lo psTab) (hqne : qs ≠ [])
    (hchk : loopExpRoot reqDiv forbid forbidMod qs.length psTab lo eList b0 sb0 p
      30 (p ^ e₀) (powSum p e₀) = true) : False := by
  have hp := h.prime p (by simp)
  have hta_le := (tailFromList_bounds h.push hcop hlo htab).1
  have hsz : b0 * p ^ n.factorization p * (tailFromList qs.length psTab lo).1 < LIMIT :=
    (Nat.mul_le_mul_left (b0 * p ^ n.factorization p) hta_le).trans_lt (h.push.eq_mul ▸ P.size)
  -- Induct on fuel = 30
  have hgo : ∀ (fuel e : ℕ), e ≤ n.factorization p →
      loopExpRoot reqDiv forbid forbidMod qs.length psTab lo eList b0 sb0 p
        fuel (p ^ e) (powSum p e) = true → False := by
    intro fuel
    induction fuel with
    | zero => intro _ _ hc; simp [loopExpRoot] at hc
    | succ fuel ih =>
      intro e hle hc
      simp only [loopExpRoot] at hc
      have hnot : ¬ LIMIT ≤ b0 * p ^ e * (tailFromList qs.length psTab lo).1 := by
        have h1 := Nat.mul_le_mul_right (tailFromList qs.length psTab lo).1
          (Nat.mul_le_mul_left b0 (Nat.pow_le_pow_right hp.pos hle))
        omega
      rw [if_neg hnot] at hc
      by_cases heq : e = n.factorization p
      · subst heq
        have hsig_p : sigma 1 (b0 * p ^ n.factorization p) =
            sb0 * powSum p (n.factorization p) := hsb0 ▸ h.sigma_mul_head _
        have hfm_p : (forbidMod != 0 &&
            (sb0 * powSum p (n.factorization p)) % forbidMod == 0) = false := by
          rcases hfm with rfl | hndvd
          · simp
          · simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
            right; intro h0
            have hd1 : forbidMod ∣ sigma 1 (b0 * p ^ n.factorization p) :=
              hsig_p ▸ Nat.dvd_of_mod_eq_zero h0
            exact hndvd (hd1.trans (h.push.sigma_eq ▸ dvd_mul_right _ _))
        rw [hfm_p] at hc
        simp only [Bool.false_eq_true, ↓reduceIte] at hc
        have hE' := mem_filterDivs_of_not_pseudo P hnp h.push.m_dvd (h.push.m_lt P hqne) hEmem
        have hel_ne : (filterDivs (b0 * p ^ n.factorization p) eList).isEmpty = false :=
          List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem hE')
        rw [hel_ne] at hc
        simp only [Bool.false_eq_true, ↓reduceIte] at hc
        cases hsc : smallCheck reqDiv forbid forbidMod qs.length
            (b0 * p ^ n.factorization p) (sb0 * powSum p (n.factorization p))
            psTab lo (filterDivs (b0 * p ^ n.factorization p) eList) with
        | false => simp [hsc] at hc
        | true =>
          exact smallCheck_sound qs.length P hnp h.push rfl hE' hreq hfm hcop hlo htab
            (hsig_p ▸ hsc)
      · obtain ⟨_, hnext_hc⟩ := ite_not_false_eq_true hc
        have hstep : p ^ e * p = p ^ (e + 1) := (pow_succ p e).symm
        have hsp : powSum p e * p + 1 = powSum p (e + 1) := rfl
        rw [hstep, hsp] at hnext_hc
        exact ih (e + 1) (by omega) hnext_hc
  exact hgo 30 e₀ he hchk

-- The 11 kernel-checked small-excess theorems
private def eListB4a : List ℕ := [2, 10, 14, 22, 26, 34, 38, 46, 50, 58, 62]

private lemma eListB4a_mem {x : ℕ} (hx : x < 66) (h4 : x % 4 = 2) (h3 : x % 3 ≠ 0) :
    x ∈ eListB4a := by
  have htab : (List.range 66).all (fun y =>
      decide (y % 4 ≠ 2) || decide (y % 3 = 0) || eListB4a.contains y) = true := by decide +kernel
  have hmem := List.all_eq_true.mp htab x (List.mem_range.mpr hx)
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_eq_mem] at hmem
  rcases hmem with (h1 | h2) | h3'
  · exact (h1 h4).elim
  · exact (h3 h2).elim
  · exact h3'

set_option maxHeartbeats 0 in
private theorem check_b3_e7_1_p19_e1 :
    smallCheck 36 (5 * 11 * 13 * 17) 0 7 (63 * 19) (104 * 20)
      (dropBelow primesB3 23) 23 (filterDivs (63 * 19) [18, 54]) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_b3_e7_1_p19_ge2 :
    loopExpRoot 36 (5 * 11 * 13 * 17) 0 7 (dropBelow primesB3 23) 23 [18, 54]
      63 104 19 30 (19 ^ 2) (powSum 19 2) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_b3_e7_1_ge23 :
    smallCheck 36 (5 * 11 * 13 * 17) 0 8 63 104
      (dropBelow primesB3 23) 23 (filterDivs 63 [18, 54]) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_b3_e7_2 :
    smallCheck 36 (5 * 11 * 13 * 17) 0 8 (9 * 7 ^ 2) (13 * powSum 7 2)
      primesB3 19 (filterDivs (9 * 7 ^ 2) [18, 54]) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_b3_e7_3 :
    smallCheck 36 (5 * 11 * 13 * 17) 0 8 (9 * 7 ^ 3) (13 * powSum 7 3)
      primesB3 19 (filterDivs (9 * 7 ^ 3) [18, 54]) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_b3_e7_ge4 :
    loopExpRoot 36 (5 * 11 * 13 * 17) 0 8 primesB3 19 [18, 54]
      9 13 7 30 (7 ^ 4) (powSum 7 4) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_b4a_all :
    loopExpRoot 4 (5 * 13) 3 8 primesB4 11 eListB4a
      9 13 7 30 (7 ^ 1) (powSum 7 1) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_b4b_e7_1_p11_e1 :
    smallCheck 12 (5 * 13) 9 7 (63 * 11) (104 * 12)
      (dropBelow primesB4 17) 17 (filterDivs (63 * 11) [6, 42]) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_b4b_e7_1_p11_ge2 :
    loopExpRoot 12 (5 * 13) 9 7 (dropBelow primesB4 17) 17 [6, 42]
      63 104 11 30 (11 ^ 2) (powSum 11 2) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_b4b_e7_1_ge17 :
    smallCheck 12 (5 * 13) 9 8 63 104
      (dropBelow primesB4 17) 17 (filterDivs 63 [6, 42]) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_b4b_e7_ge2 :
    loopExpRoot 12 (5 * 13) 9 8 primesB4 11 [6, 42]
      9 13 7 30 (7 ^ 2) (powSum 7 2) = true := by decide +kernel

-- Helper: coprimality of numProd n qs with forbidden primes
private lemma coprime_numProd_of_not_dvd {n p : ℕ} {qs : List ℕ}
    (hp : p.Prime) (hnd : ¬ p ∣ n) (hdvd : numProd n qs ∣ n) :
    Nat.Coprime (numProd n qs) p :=
  (hp.coprime_iff_not_dvd.mpr fun h => hnd (h.trans hdvd)).symm

private lemma numProd_dvd_n {n m : ℕ} {qs : List ℕ} (h : Rest n m qs) :
    numProd n qs ∣ n := by
  conv_rhs => rw [h.eq_mul]
  exact dvd_mul_left (numProd n qs) m

private lemma branch3_false {n : ℕ} {qs : List ℕ} (P : Problem n) (hnp : ¬ n.Pseudoperfect)
    (h7 : Rest n 9 (7 :: qs)) (hlen : qs.length = 8)
    (h4 : 4 ∣ sigma 1 n) (h9s : 9 ∣ sigma 1 n)
    (h5 : ¬ 5 ∣ n) (h11 : ¬ 11 ∣ n) (h13 : ¬ 13 ∣ n) (h17 : ¬ 17 ∣ n)
    (hE : sigma 1 n - 2 * n ∈ ([18, 54] : List ℕ)) : False := by
  have h36 : 36 ∣ sigma 1 n := (show Nat.Coprime 4 9 by decide).mul_dvd_of_dvd_of_dvd h4 h9s
  have hqdvd := numProd_dvd_n h7.push
  have hcop : Nat.Coprime (numProd n qs) (5 * 11 * 13 * 17) :=
    ((coprime_numProd_of_not_dvd (by decide) h5 hqdvd).mul_right
      (coprime_numProd_of_not_dvd (by decide) h11 hqdvd)).mul_right
      (coprime_numProd_of_not_dvd (by decide) h13 hqdvd) |>.mul_right
      (coprime_numProd_of_not_dvd (by decide) h17 hqdvd)
  have hlo19 : ∀ q ∈ qs, 19 ≤ q := by
    intro q hq
    have h9q : 9 ≤ q := h7.lower_next le_rfl q hq
    have hqp := h7.push.prime q hq
    have hqo := h7.push.odd q hq
    have hqd : q ∣ n := by
      have := h7.push.exp q hq
      have h1 : q ∣ q ^ n.factorization q := by simpa only [pow_one] using pow_dvd_pow q this
      have h2 : q ^ n.factorization q ∣ numProd n qs :=
        List.dvd_prod (List.mem_map.mpr ⟨q, hq, rfl⟩)
      exact (h1.trans h2).trans hqdvd
    by_contra! hlt
    obtain ⟨a, ha⟩ := hqo
    have hcases : q = 9 ∨ q = 11 ∨ q = 13 ∨ q = 15 ∨ q = 17 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact (by decide : ¬ Nat.Prime 9) hqp
    · exact h11 hqd
    · exact h13 hqd
    · exact (by decide : ¬ Nat.Prime 15) hqp
    · exact h17 hqd
  have he7 := h7.exp 7 (by simp)
  have hqne : qs ≠ [] := by intro h0; simp [h0] at hlen
  by_cases h1 : n.factorization 7 = 1
  · have h63 : 9 * 7 ^ n.factorization 7 = 63 := by rw [h1]; decide
    have h104 : sigma 1 (9 * 7 ^ n.factorization 7) = 104 := by
      rw [h7.sigma_mul_head, sigma_nine, h1]; rfl
    have hE63 := mem_filterDivs_of_not_pseudo P hnp h7.push.m_dvd (h7.push.m_lt P hqne) hE
    rcases qs with _ | ⟨p3, rs⟩
    · simp at hlen
    have hrlen : rs.length = 7 := by simp at hlen; omega
    have hrne : rs ≠ [] := by intro h0; simp [h0] at hrlen
    have hp3_19 := hlo19 p3 (by simp)
    by_cases hp19 : p3 = 19
    · subst hp19
      obtain ⟨_, hrs_cop⟩ := coprime_head_tail h7.push hcop
      have hlo23 : ∀ r ∈ rs, 23 ≤ r := by
        intro r hr
        have h21 : 21 ≤ r := h7.push.lower_next le_rfl r hr
        have hrp := h7.push.push.prime r hr
        have hro := h7.push.push.odd r hr
        by_contra! hlt
        obtain ⟨a, ha⟩ := hro
        have : r = 21 := by omega
        subst this; exact (by decide : ¬ Nat.Prime 21) hrp
      have htab23 := primesB3_table.dropBelow_ok (by decide : 19 ≤ 23)
      have he19 := h7.push.exp 19 (by simp)
      by_cases he19_1 : n.factorization 19 = 1
      · have hb1 : 9 * 7 ^ n.factorization 7 * 19 ^ n.factorization 19 = 63 * 19 := by
          rw [h63, he19_1]; ring
        have hs1 : sigma 1 (9 * 7 ^ n.factorization 7 * 19 ^ n.factorization 19) = 104 * 20 := by
          rw [h7.push.sigma_mul_head, h104, he19_1]; rfl
        have hE1 := mem_filterDivs_of_not_pseudo P hnp h7.push.push.m_dvd
          (h7.push.push.m_lt P hrne) hE
        have hchk := check_b3_e7_1_p19_e1
        rw [← hb1, ← hs1] at hchk
        exact smallCheck_sound 7 P hnp h7.push.push hrlen (hb1 ▸ hE1) h36 (Or.inl rfl)
          hrs_cop hlo23 htab23 hchk
      · have hrest63 : Rest n 63 (19 :: rs) := h63 ▸ h7.push
        exact loopExpRoot_sound P hnp hrest63 (h63 ▸ h104) (by omega : 2 ≤ n.factorization 19)
          hE h36 (Or.inl rfl) hrs_cop hlo23 htab23 hrne (hrlen ▸ check_b3_e7_1_p19_ge2)
    · have hp3_23 : 23 ≤ p3 := by
        have hp3p := h7.push.prime p3 (by simp)
        have hp3o := h7.push.odd p3 (by simp)
        by_contra! hlt
        obtain ⟨a, ha⟩ := hp3o
        have : p3 = 21 := by omega
        subst this; exact (by decide : ¬ Nat.Prime 21) hp3p
      have hlo23 := h7.push.all_ge_head hp3_23
      have htab23 := primesB3_table.dropBelow_ok (by decide : 19 ≤ 23)
      have hchk := check_b3_e7_1_ge23
      rw [← h63, ← h104] at hchk
      exact smallCheck_sound 8 P hnp h7.push hlen hE63 h36 (Or.inl rfl) hcop hlo23 htab23 hchk
  · by_cases h2 : n.factorization 7 = 2
    · have hE2 := mem_filterDivs_of_not_pseudo P hnp h7.push.m_dvd (h7.push.m_lt P hqne) hE
      have hsig2 : sigma 1 (9 * 7 ^ 2) = 13 * powSum 7 2 := by
        have := h7.sigma_mul_head 2; rw [sigma_nine] at this; exact this
      have hchk := check_b3_e7_2
      rw [← hsig2, ← h2] at hchk
      exact smallCheck_sound 8 P hnp h7.push hlen hE2 h36 (Or.inl rfl) hcop hlo19
        primesB3_table hchk
    · by_cases h3 : n.factorization 7 = 3
      · have hE3 := mem_filterDivs_of_not_pseudo P hnp h7.push.m_dvd (h7.push.m_lt P hqne) hE
        have hsig3 : sigma 1 (9 * 7 ^ 3) = 13 * powSum 7 3 := by
          have := h7.sigma_mul_head 3; rw [sigma_nine] at this; exact this
        have hchk := check_b3_e7_3
        rw [← hsig3, ← h3] at hchk
        exact smallCheck_sound 8 P hnp h7.push hlen hE3 h36 (Or.inl rfl) hcop hlo19
          primesB3_table hchk
      · exact loopExpRoot_sound P hnp h7 sigma_nine (by omega : 4 ≤ n.factorization 7)
          hE h36 (Or.inl rfl) hcop hlo19 primesB3_table hqne (hlen ▸ check_b3_e7_ge4)

private lemma branch4_lo11 {n : ℕ} {qs : List ℕ} (h7 : Rest n 9 (7 :: qs)) :
    ∀ q ∈ qs, 11 ≤ q := by
  intro q hq
  have h9q : 9 ≤ q := h7.lower_next le_rfl q hq
  have hqp := h7.push.prime q hq
  have hqo := h7.push.odd q hq
  by_contra! hlt
  obtain ⟨a, ha⟩ := hqo
  have : q = 9 := by omega
  subst this; exact (by decide : ¬ Nat.Prime 9) hqp

private lemma branch4a_false {n : ℕ} {qs : List ℕ} (P : Problem n) (hnp : ¬ n.Pseudoperfect)
    (h7 : Rest n 9 (7 :: qs)) (hlen : qs.length = 8)
    (h4 : 4 ∣ sigma 1 n) (hn3 : ¬ 3 ∣ sigma 1 n)
    (h5 : ¬ 5 ∣ n) (h13 : ¬ 13 ∣ n)
    (hE : sigma 1 n - 2 * n ∈ eListB4a) : False := by
  have hqdvd := numProd_dvd_n h7.push
  have hcop : Nat.Coprime (numProd n qs) (5 * 13) :=
    (coprime_numProd_of_not_dvd (by decide) h5 hqdvd).mul_right
      (coprime_numProd_of_not_dvd (by decide) h13 hqdvd)
  have hqne : qs ≠ [] := by intro h0; simp [h0] at hlen
  exact loopExpRoot_sound P hnp h7 sigma_nine (h7.exp 7 (by simp))
    hE h4 (Or.inr hn3) hcop (branch4_lo11 h7) primesB4_table hqne (hlen ▸ check_b4a_all)

private lemma branch4b_false {n : ℕ} {qs : List ℕ} (P : Problem n) (hnp : ¬ n.Pseudoperfect)
    (h7 : Rest n 9 (7 :: qs)) (hlen : qs.length = 8)
    (h4 : 4 ∣ sigma 1 n) (h3s : 3 ∣ sigma 1 n) (hn9s : ¬ 9 ∣ sigma 1 n)
    (h5 : ¬ 5 ∣ n) (h13 : ¬ 13 ∣ n)
    (hE : sigma 1 n - 2 * n ∈ ([6, 42] : List ℕ)) : False := by
  have h12 : 12 ∣ sigma 1 n := (show Nat.Coprime 4 3 by decide).mul_dvd_of_dvd_of_dvd h4 h3s
  have hqdvd := numProd_dvd_n h7.push
  have hcop : Nat.Coprime (numProd n qs) (5 * 13) :=
    (coprime_numProd_of_not_dvd (by decide) h5 hqdvd).mul_right
      (coprime_numProd_of_not_dvd (by decide) h13 hqdvd)
  have hlo11 := branch4_lo11 h7
  have he7 := h7.exp 7 (by simp)
  have hqne : qs ≠ [] := by intro h0; simp [h0] at hlen
  by_cases h1 : n.factorization 7 = 1
  · have h63 : 9 * 7 ^ n.factorization 7 = 63 := by rw [h1]; decide
    have h104 : sigma 1 (9 * 7 ^ n.factorization 7) = 104 := by
      rw [h7.sigma_mul_head, sigma_nine, h1]; rfl
    have hE63 := mem_filterDivs_of_not_pseudo P hnp h7.push.m_dvd (h7.push.m_lt P hqne) hE
    rcases qs with _ | ⟨p3, rs⟩
    · simp at hlen
    have hrlen : rs.length = 7 := by simp at hlen; omega
    have hrne : rs ≠ [] := by intro h0; simp [h0] at hrlen
    have hp3_11 := hlo11 p3 (by simp)
    by_cases hp11 : p3 = 11
    · subst hp11
      obtain ⟨_, hrs_cop⟩ := coprime_head_tail h7.push hcop
      have hlo17 : ∀ r ∈ rs, 17 ≤ r := by
        intro r hr
        have h13r : 13 ≤ r := h7.push.lower_next le_rfl r hr
        have hrp := h7.push.push.prime r hr
        have hro := h7.push.push.odd r hr
        have hrd : r ∣ n := by
          have := h7.push.push.exp r hr
          have h1' : r ∣ r ^ n.factorization r := by simpa only [pow_one] using pow_dvd_pow r this
          have h2' : r ^ n.factorization r ∣ numProd n rs :=
            List.dvd_prod (List.mem_map.mpr ⟨r, hr, rfl⟩)
          exact (h1'.trans h2').trans (numProd_dvd_n h7.push.push)
        by_contra! hlt
        obtain ⟨a, ha⟩ := hro
        have hcases : r = 13 ∨ r = 15 := by omega
        rcases hcases with rfl | rfl
        · exact h13 hrd
        · exact (by decide : ¬ Nat.Prime 15) hrp
      have htab17 := primesB4_table.dropBelow_ok (by decide : 11 ≤ 17)
      have he11 := h7.push.exp 11 (by simp)
      by_cases he11_1 : n.factorization 11 = 1
      · have hb1 : 9 * 7 ^ n.factorization 7 * 11 ^ n.factorization 11 = 63 * 11 := by
          rw [h63, he11_1]; ring
        have hs1 : sigma 1 (9 * 7 ^ n.factorization 7 * 11 ^ n.factorization 11) = 104 * 12 := by
          rw [h7.push.sigma_mul_head, h104, he11_1]; rfl
        have hE1 := mem_filterDivs_of_not_pseudo P hnp h7.push.push.m_dvd
          (h7.push.push.m_lt P hrne) hE
        have hchk := check_b4b_e7_1_p11_e1
        rw [← hb1, ← hs1] at hchk
        exact smallCheck_sound 7 P hnp h7.push.push hrlen (hb1 ▸ hE1) h12 (Or.inr hn9s)
          hrs_cop hlo17 htab17 hchk
      · have hrest63 : Rest n 63 (11 :: rs) := h63 ▸ h7.push
        exact loopExpRoot_sound P hnp hrest63 (h63 ▸ h104) (by omega : 2 ≤ n.factorization 11)
          hE h12 (Or.inr hn9s) hrs_cop hlo17 htab17 hrne (hrlen ▸ check_b4b_e7_1_p11_ge2)
    · have hp3_17 : 17 ≤ p3 := by
        have hp3p := h7.push.prime p3 (by simp)
        have hp3o := h7.push.odd p3 (by simp)
        have hp3d : p3 ∣ n := by
          have := h7.push.exp p3 (by simp)
          have h1' : p3 ∣ p3 ^ n.factorization p3 := by simpa only [pow_one] using pow_dvd_pow p3 this
          have h2' : p3 ^ n.factorization p3 ∣ numProd n (p3 :: rs) :=
            List.dvd_prod (List.mem_map.mpr ⟨p3, by simp, rfl⟩)
          exact (h1'.trans h2').trans hqdvd
        by_contra! hlt
        obtain ⟨a, ha⟩ := hp3o
        have hcases : p3 = 13 ∨ p3 = 15 := by omega
        rcases hcases with rfl | rfl
        · exact h13 hp3d
        · exact (by decide : ¬ Nat.Prime 15) hp3p
      have hlo17 := h7.push.all_ge_head hp3_17
      have htab17 := primesB4_table.dropBelow_ok (by decide : 11 ≤ 17)
      have hchk := check_b4b_e7_1_ge17
      rw [← h63, ← h104] at hchk
      exact smallCheck_sound 8 P hnp h7.push hlen hE63 h12 (Or.inr hn9s) hcop hlo17 htab17 hchk
  · exact loopExpRoot_sound P hnp h7 sigma_nine (by omega : 2 ≤ n.factorization 7)
      hE h12 (Or.inr hn9s) hcop hlo11 primesB4_table hqne (hlen ▸ check_b4b_e7_ge2)

-- Final assembly of H2
set_option maxHeartbeats 800000 in
private theorem h2_proof : H2 := by
  intro n hn ho ha hprim hcard h3 hn5 h7dvd
  have P : Problem n := ⟨hn, ha, hprim⟩
  have h3dvd : 3 ∣ n := by
    have h0 : n.factorization 3 ≠ 0 := by omega
    exact (Nat.prime_three.dvd_iff_one_le_factorization ha.pos.ne').mpr (by omega)
  obtain ⟨ps, hs⟩ := sorted_three ho ha.pos.ne' h3dvd
  have hl : n.primeFactors.sort.length = 10 := by simpa using hcard
  rw [hs] at hl
  obtain _ | ⟨p, qs⟩ := ps
  · simp at hl
  have hlen : qs.length = 8 := by simp at hl; omega
  have hRest : Rest n 9 (p :: qs) := by simpa [h3] using initialRest P ho hs
  have h7mem : 7 ∈ p :: qs := by
    have hm : 7 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h7dvd, ha.pos.ne'⟩
    have hm' := (Finset.mem_sort (r := (· ≤ ·))).mpr hm
    rw [hs] at hm'
    rcases List.mem_cons.mp hm' with h73 | h7in
    · omega
    · exact h7in
  have hp_eq : p = 7 := by
    have hsort : (3 :: p :: qs).Pairwise (· < ·) :=
      hs ▸ List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort n.primeFactors)
    have h3p : 3 < p := (List.pairwise_cons.mp hsort).1 p (by simp)
    have hp7 : p ≤ 7 := by
      rcases List.mem_cons.mp h7mem with rfl | h7q
      · exact le_rfl
      · exact ((List.pairwise_cons.mp hRest.sorted).1 7 h7q).le
    have hpo := hRest.odd p (by simp)
    have hpd : p ∣ n := Nat.dvd_of_mem_primeFactors
      ((Finset.mem_sort (r := (· ≤ ·))).mp (by simp [hs]))
    obtain ⟨a, ha'⟩ := hpo
    have hcases : p = 5 ∨ p = 7 := by omega
    rcases hcases with rfl | rfl
    · exact (hn5 hpd).elim
    · rfl
  subst hp_eq
  by_cases hex : 66 ≤ sigma 1 n - 2 * n
  · exact partA_large_excess P h3 hRest hlen hex
  · have hex : sigma 1 n - 2 * n < 66 := by omega
    by_cases h13 : 13 ∣ n
    · have h117 : 117 ∣ n :=
        (show Nat.Coprime 9 13 by decide).mul_dvd_of_dvd_of_dvd hRest.m_dvd h13
      have h13s : 13 ∣ sigma 1 n := by
        rw [hRest.sigma_eq, sigma_nine]; exact dvd_mul_right 13 _
      exact small13Pseudo P h117 h13s hex
    · by_contra hnp
      have h4 : 4 ∣ sigma 1 n := four_dvd_sigma P hRest hlen
      have hE4 : (sigma 1 n - 2 * n) % 4 = 2 := by
        obtain ⟨k, hk⟩ := h4
        obtain ⟨a, ha'⟩ := ho
        have hab := P.abund
        omega
      have h63 : 63 ∣ n := by
        have h7p : 7 ∣ 7 ^ n.factorization 7 := by
          simpa only [pow_one] using pow_dvd_pow 7 (hRest.exp 7 (by simp))
        exact (Nat.mul_dvd_mul_left 9 h7p).trans hRest.push.m_dvd
      have h63lt : 63 < n := by
        have hqne : qs ≠ [] := by intro h0; simp [h0] at hlen
        have h7le : 7 ≤ 7 ^ n.factorization 7 :=
          Nat.le_self_pow (by have := hRest.exp 7 (by simp); omega) 7
        exact (Nat.mul_le_mul_left 9 h7le).trans_lt (hRest.push.m_lt P hqne)
      by_cases h9s : 9 ∣ sigma 1 n
      · have hE9 : 9 ∣ sigma 1 n - 2 * n :=
          Nat.dvd_sub h9s (dvd_mul_of_dvd_right hRest.m_dvd 2)
        have hE18 : sigma 1 n - 2 * n = 18 ∨ sigma 1 n - 2 * n = 54 := by
          obtain ⟨k, hk⟩ := hE9
          omega
        by_cases h11 : 11 ∣ n
        · have h693 : 693 ∣ n :=
            (show Nat.Coprime 63 11 by decide).mul_dvd_of_dvd_of_dvd h63 h11
          have h693le : 693 ≤ n := Nat.le_of_dvd P.abundant.pos h693
          rcases hE18 with h18 | h54
          · exact hnp (pseudo_of_pair P (by decide : (7 : ℕ) ≠ 11)
              ((by decide : 7 ∣ 693).trans h693) (by omega)
              ((by decide : 11 ∣ 693).trans h693) (by omega) (by omega))
          · exact hnp (pseudo_of_pair P (by decide : (21 : ℕ) ≠ 33)
              ((by decide : 21 ∣ 693).trans h693) (by omega)
              ((by decide : 33 ∣ 693).trans h693) (by omega) (by omega))
        · by_cases h17 : 17 ∣ n
          · have h1071 : 1071 ∣ n :=
              (show Nat.Coprime 63 17 by decide).mul_dvd_of_dvd_of_dvd h63 h17
            have h1071le : 1071 ≤ n := Nat.le_of_dvd P.abundant.pos h1071
            rcases hE18 with h18 | h54
            · exact hnp (pseudo_of_pair P (by decide : (1 : ℕ) ≠ 17)
                (one_dvd n) (by omega)
                ((by decide : 17 ∣ 1071).trans h1071) (by omega) (by omega))
            · exact hnp (pseudo_of_pair P (by decide : (3 : ℕ) ≠ 51)
                ((by decide : 3 ∣ 1071).trans h1071) (by omega)
                ((by decide : 51 ∣ 1071).trans h1071) (by omega) (by omega))
          · exact branch3_false P hnp hRest hlen h4 h9s hn5 h11 h13 h17 (by
              simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hE18)
      · by_cases h3s : 3 ∣ sigma 1 n
        · have hE3 : 3 ∣ sigma 1 n - 2 * n :=
            Nat.dvd_sub h3s (dvd_mul_of_dvd_right ((by decide : 3 ∣ 9).trans hRest.m_dvd) 2)
          have hnE9 : ¬ 9 ∣ sigma 1 n - 2 * n := by
            intro h9e
            have h2n : 9 ∣ 2 * n := dvd_mul_of_dvd_right hRest.m_dvd 2
            have hab := P.abund
            have hsum : 2 * n + (sigma 1 n - 2 * n) = sigma 1 n := by omega
            exact h9s (hsum ▸ dvd_add h2n h9e)
          have hE3c : sigma 1 n - 2 * n = 6 ∨ sigma 1 n - 2 * n = 30 ∨ sigma 1 n - 2 * n = 42 := by
            obtain ⟨k, hk⟩ := hE3
            have hne9 : ¬ 9 ∣ 3 * k := by rwa [← hk]
            omega
          rcases hE3c with h6 | h30 | h42
          · exact branch4b_false P hnp hRest hlen h4 h3s h9s hn5 h13 (by simp [h6])
          · exact hnp (pseudo_of_pair P (by decide : (9 : ℕ) ≠ 21)
              ((by decide : 9 ∣ 63).trans h63) (by omega)
              ((by decide : 21 ∣ 63).trans h63) (by omega) (by omega))
          · exact branch4b_false P hnp hRest hlen h4 h3s h9s hn5 h13 (by simp [h42])
        · have hnE3 : ¬ 3 ∣ sigma 1 n - 2 * n := by
            intro h3e
            have h2n : 3 ∣ 2 * n := dvd_mul_of_dvd_right ((by decide : 3 ∣ 9).trans hRest.m_dvd) 2
            have hab := P.abund
            have hsum : 2 * n + (sigma 1 n - 2 * n) = sigma 1 n := by omega
            exact h3s (hsum ▸ dvd_add h2n h3e)
          have hE4a : sigma 1 n - 2 * n ∈ eListB4a :=
            eListB4a_mem hex hE4 (fun h0 => hnE3 (Nat.dvd_of_mod_eq_zero h0))
          exact branch4a_false P hnp hRest hlen h4 h3s hn5 h13 hE4a

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R1_H2_R1.H2Proof

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R1_H2_R1.H2 :=
  OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R1_H2_R1.H2Proof.h2_proof
