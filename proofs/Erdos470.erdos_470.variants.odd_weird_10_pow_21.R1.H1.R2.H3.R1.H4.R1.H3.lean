import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Tauto


/-!
The nine-prime branch with second prime eleven.
Adapted from the ordered factorisation, divisor coverage, and excess
replay of R1.H4.R1.H4 (by @zianyan233 / @unbowedgod).
-/

namespace OMA.OddWeirdNine11

open Finset ArithmeticFunction
open scoped BigOperators

def LIMIT : ℕ := 10 ^ 21

lemma sigma_prime_pow_succ {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ (e + 1)) = sigma 1 (p ^ e) * p + 1 := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
    Finset.sum_range_succ', pow_zero, Finset.sum_mul]
  simp_rw [pow_succ]

lemma sigma_prime_pow_mul_pred_add_one {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero =>
    simp only [pow_zero, zero_add, pow_one, sigma_one_apply, Nat.divisors_one, sum_singleton,
      one_mul]
    have := hp.two_le; omega
  | succ e ih =>
    rw [sigma_prime_pow_succ hp, add_mul, one_mul, mul_right_comm, pow_succ]
    have h1 : sigma 1 (p ^ e) * (p - 1) * p + p = p ^ (e + 1) * p := by
      have : (sigma 1 (p ^ e) * (p - 1) + 1) * p = p ^ (e + 1) * p := congrArg (· * p) ih
      linarith
    have := hp.two_le; omega

lemma sigma_prime_pow_mul_pred_lt {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) * (p - 1) < p ^ e * p := by
  have h := sigma_prime_pow_mul_pred_add_one hp e
  rw [pow_succ] at h
  omega

lemma sigma_prod_coprime {s : Finset ℕ} {f : ℕ → ℕ}
    (hcop : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Nat.Coprime (f a) (f b)) :
    sigma 1 (∏ a ∈ s, f a) = ∏ a ∈ s, sigma 1 (f a) := by
  classical
  revert hcop
  induction s using Finset.induction_on with
  | empty => intro _; simp [isMultiplicative_sigma.map_one]
  | @insert a s ha ih =>
    intro hcop
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hc : Nat.Coprime (f a) (∏ b ∈ s, f b) := by
      apply Nat.Coprime.prod_right
      intro b hb
      exact hcop a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb)
        (fun h => ha (h ▸ hb))
    rw [isMultiplicative_sigma.map_mul_of_coprime hc, ih]
    intro x hx y hy hxy
    exact hcop x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy

lemma pseudoperfect_of_excess_subset {n : ℕ} {t : Finset ℕ}
    (ha : n.Abundant) (ht : t ⊆ n.properDivisors)
    (hsum : ∑ d ∈ t, d = sigma 1 n - 2 * n) : n.Pseudoperfect := by
  have hsig : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0; simp at hsig
  refine ⟨hn_pos, n.properDivisors \ t, Finset.sdiff_subset, ?_⟩
  have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  rw [sigma_one_apply] at hsum
  omega

def powSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powSum p e * p + 1

lemma powSum_eq_sigma {p : ℕ} (hp : p.Prime) (e : ℕ) : powSum p e = sigma 1 (p ^ e) := by
  induction e with
  | zero => simp [powSum]
  | succ e ih => rw [powSum, ih, sigma_prime_pow_succ hp]


lemma sigma_deficient {n d : ℕ} (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hd : d ∣ n) (hlt : d < n) : sigma 1 d < 2 * d := by
  have hdef := hprim d (Nat.mem_properDivisors.mpr ⟨hd, hlt⟩)
  unfold Nat.Deficient at hdef
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

lemma excess_lt_sigma_ordCompl3 {n : ℕ} (hn0 : n ≠ 0) (hk : 1 ≤ n.factorization 3)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient) :
    sigma 1 n - 2 * n < sigma 1 (ordCompl[3] n) := by
  set k := n.factorization 3
  set u := ordCompl[3] n
  have h3 : Nat.Prime 3 := Nat.prime_three
  have hn_eq : n = 3 ^ k * u := (Nat.ordProj_mul_ordCompl_eq_self n 3).symm
  have hu0 : u ≠ 0 := by intro h; rw [h, mul_zero] at hn_eq; exact hn0 hn_eq
  have hsu_pos : 0 < sigma 1 u := by
    rw [sigma_one_apply]
    exact Finset.sum_pos (fun d hd => Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd)
      (Nat.pos_of_ne_zero hu0)) ⟨1, Nat.one_mem_divisors.mpr hu0⟩
  have hcop : Nat.Coprime (3 ^ k) u := (Nat.coprime_ordCompl h3 hn0).pow_left k
  have hcop1 : Nat.Coprime (3 ^ (k - 1)) u := (Nat.coprime_ordCompl h3 hn0).pow_left (k - 1)
  set m := 3 ^ (k - 1) * u
  have hm_mul : 3 * m = n := by
    rw [hn_eq]
    have hpow : 3 * 3 ^ (k - 1) = 3 ^ k := by
      rw [← pow_succ', Nat.sub_add_cancel hk]
    calc 3 * (3 ^ (k - 1) * u) = (3 * 3 ^ (k - 1)) * u := by ring
      _ = 3 ^ k * u := by rw [hpow]
  have hm_pdiv : m ∈ n.properDivisors := by
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    exact Nat.mem_properDivisors.mpr ⟨⟨3, by omega⟩, by omega⟩
  have hm_def : sigma 1 m < 2 * m := by
    have hd := hprim m hm_pdiv
    unfold Nat.Deficient at hd
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have hsig3 : sigma 1 (3 ^ k) = 1 + 3 * sigma 1 (3 ^ (k - 1)) := by
    have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    conv_lhs => rw [hk1]
    rw [sigma_prime_pow_succ h3]
    ring
  have hsn : sigma 1 n = sigma 1 (3 ^ k) * sigma 1 u := by
    rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop]
  have hsm : sigma 1 m = sigma 1 (3 ^ (k - 1)) * sigma 1 u :=
    isMultiplicative_sigma.map_mul_of_coprime hcop1
  have hsplit : sigma 1 n = sigma 1 u + 3 * sigma 1 m := by
    rw [hsn, hsm, hsig3]; ring
  omega


-- Stage 2: subset-sum coverage.

def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

lemma subsetSumIntervalInsert {D : Finset ℕ} {v a b : ℕ}
    (hv : v ∉ D) (hcover : Covered D a b) (hstep : a + v ≤ b + 1) :
    Covered (insert v D) a (b + v) := by
  intro x hlo hhi
  by_cases hxb : x ≤ b
  · obtain ⟨t, ht, hs⟩ := hcover x hlo hxb
    exact ⟨t, ht.trans (Finset.subset_insert v D), hs⟩
  · obtain ⟨t, ht, hs⟩ := hcover (x - v) (by omega) (by omega)
    have hvt : v ∉ t := fun hmem => hv (ht hmem)
    refine ⟨insert v t, Finset.insert_subset_insert v ht, ?_⟩
    rw [Finset.sum_insert hvt, hs]
    omega

lemma covered_mul_add {D E : Finset ℕ} {p C S T : ℕ}
    (hp : 2 ≤ p) (hC : 1 ≤ C)
    (hdisj : Disjoint D (E.image (p * ·)))
    (hS : ∑ d ∈ D, d = S) (hT : ∑ d ∈ E, d = T)
    (hcovD : Covered D C (S - C))
    (hcovE : Covered E C (T - C))
    (hstep : (p + 2) * C ≤ S + 1)
    (hT_ge : 2 * C ≤ T) :
    Covered (D ∪ E.image (p * ·)) C (S + p * T - C) := by
  have hp_pos : 0 < p := by omega
  have hstep' : p * C + 2 * C ≤ S + 1 := by linarith
  have hS_ge : 2 * C ≤ S := by nlinarith
  have hmul_inj : Function.Injective (p * ·) := fun a b h => Nat.eq_of_mul_eq_mul_left hp_pos h
  have hsum_img : ∀ t : Finset ℕ, ∑ d ∈ t.image (p * ·), d = p * ∑ d ∈ t, d := fun t => by
    rw [Finset.sum_image (fun a _ b _ h => hmul_inj h), Finset.mul_sum]
  intro x hxlo hxhi
  by_cases h1 : x ≤ S - C
  · obtain ⟨t, ht, hts⟩ := hcovD x hxlo h1
    exact ⟨t, ht.trans Finset.subset_union_left, hts⟩
  by_cases h2 : p * T + C ≤ x
  · obtain ⟨t, ht, hts⟩ := hcovD (x - p * T) (by omega) (by omega)
    have hdisj' : Disjoint t (E.image (p * ·)) := Disjoint.mono_left ht hdisj
    refine ⟨t ∪ E.image (p * ·), Finset.union_subset_union_left ht, ?_⟩
    rw [Finset.sum_union hdisj', hts, hsum_img, hT]
    omega
  · have hx_ge : p * C + C ≤ x := by omega
    have hx_le : x ≤ p * (T - C) + (S - C) := by
      have h1' : p * T + C ≤ p * (T - C) + (S - C) + 1 := by
        zify [show C ≤ T by omega, show C ≤ S by omega]
        nlinarith
      omega
    set y := min (T - C) ((x - C) / p)
    have hy_lo : C ≤ y := by
      apply le_min (by omega)
      have hcp : C * p ≤ x - C := by rw [mul_comm]; omega
      exact (Nat.le_div_iff_mul_le hp_pos).mpr hcp
    have hy_hi : y ≤ T - C := min_le_left _ _
    have hpy_le : p * y ≤ x - C :=
      (Nat.mul_le_mul_left p (min_le_right _ _)).trans (Nat.mul_div_le (x - C) p)
    set z := x - p * y
    have hz_hi : z ≤ S - C := by
      by_cases hmin : (x - C) / p ≤ T - C
      · have hy_eq : y = (x - C) / p := min_eq_right hmin
        have hmod : (x - C) - p * ((x - C) / p) < p := by
          have := Nat.div_add_mod (x - C) p
          have := Nat.mod_lt (x - C) hp_pos
          omega
        have hp_le : p ≤ S - 2 * C + 1 := by
          have : p ≤ p * C := Nat.le_mul_of_pos_right p hC
          omega
        change x - p * y ≤ S - C
        rw [hy_eq]; omega
      · have hy_eq : y = T - C := min_eq_left (by omega)
        change x - p * y ≤ S - C
        rw [hy_eq]; omega
    obtain ⟨t1, ht1, hts1⟩ := hcovD z (by omega) hz_hi
    obtain ⟨t2, ht2, hts2⟩ := hcovE y hy_lo hy_hi
    have hdisj' : Disjoint t1 (t2.image (p * ·)) :=
      Disjoint.mono ht1 (Finset.image_subset_image ht2) hdisj
    refine ⟨t1 ∪ t2.image (p * ·),
      Finset.union_subset_union ht1 (Finset.image_subset_image ht2), ?_⟩
    rw [Finset.sum_union hdisj', hts1, hsum_img, hts2]
    omega

/-- Lift a covered divisor set `D` of `m` through `p^k` using an auxiliary `p`-free covered set `A`
dividing `m`. Every element stays a proper divisor of `m * p^k`, and the sum grows by at least `p^k`. -/
lemma covered_mul_extend {D A : Finset ℕ} {m p C S SA : ℕ}
    (hp : p.Prime) (hC : 1 ≤ C)
    (hD_dvd : ∀ d ∈ D, d ∣ m ∧ d < m) (hS : ∑ d ∈ D, d = S)
    (hcovD : Covered D C (S - C)) (hS_ge : 2 * C ≤ S)
    (hA_dvd : ∀ a ∈ A, a ∣ m ∧ a < m ∧ ¬ p ∣ a) (hSA : ∑ a ∈ A, a = SA)
    (hcovA : Covered A C (SA - C)) (hstepA : (p + 2) * C ≤ SA + 1) :
    ∀ k : ℕ, ∃ E : Finset ℕ, ∃ SE : ℕ,
      (∀ d ∈ E, d ∣ m * p ^ k ∧ d < m * p ^ k) ∧
      ∑ d ∈ E, d = SE ∧
      p ^ k * S ≤ SE ∧
      Covered E C (SE - C) := by
  intro k
  induction k with
  | zero =>
    exact ⟨D, S, by simpa using hD_dvd, hS, by simp, hcovD⟩
  | succ k ih =>
    obtain ⟨E, SE, hE_dvd, hSE, hSE_ge, hcovE⟩ := ih
    have hdisj : Disjoint A (E.image (p * ·)) := by
      rw [Finset.disjoint_left]
      intro x hx hxi
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hxi
      exact (hA_dvd _ hx).2.2 (dvd_mul_right p d)
    have hmul_inj : Function.Injective (p * ·) :=
      fun a b h => Nat.eq_of_mul_eq_mul_left hp.pos h
    have hsum : ∑ d ∈ A ∪ E.image (p * ·), d = SA + p * SE := by
      rw [Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h => hmul_inj h),
        ← Finset.mul_sum, hSA, hSE]
    have hSE_ge2C : 2 * C ≤ SE := by
      have hp1 : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
      nlinarith
    refine ⟨A ∪ E.image (p * ·), SA + p * SE, ?_, hsum, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨hd1, hd2, _⟩ := hA_dvd x hx
        refine ⟨dvd_mul_of_dvd_left hd1 _, ?_⟩
        exact lt_of_lt_of_le hd2 (Nat.le_mul_of_pos_right m (pow_pos hp.pos _))
      · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hd1, hd2⟩ := hE_dvd d hd
        refine ⟨?_, ?_⟩
        · rw [pow_succ, ← mul_assoc, mul_comm p d]
          exact mul_dvd_mul hd1 dvd_rfl
        · rw [pow_succ, ← mul_assoc, mul_comm p d]
          exact Nat.mul_lt_mul_of_pos_right hd2 hp.pos
    · rw [pow_succ']
      calc p * p ^ k * S = p * (p ^ k * S) := by ring
        _ ≤ p * SE := Nat.mul_le_mul_left p hSE_ge
        _ ≤ SA + p * SE := Nat.le_add_left _ _
    · exact covered_mul_add hp.two_le hC hdisj hSA hSE hcovA hcovE hstepA hSE_ge2C

def subsetMask : List ℕ → ℕ
  | [] => 1

  | d :: ds =>
    let b := subsetMask ds
    b ||| (b <<< d)

lemma subsetSum_of_testBit : ∀ {l : List ℕ} {x : ℕ},
    l.Nodup → (subsetMask l).testBit x = true →
    ∃ t ⊆ l.toFinset, ∑ d ∈ t, d = x
  | [], x, _, htb => by
    simp only [subsetMask] at htb
    have hx0 : x = 0 := by
      cases x with
      | zero => rfl
      | succ k => simp [Nat.testBit_one_eq_true_iff_self_eq_zero] at htb
    subst hx0
    exact ⟨∅, Finset.empty_subset _, by simp⟩
  | d :: ds, x, hnd, htb => by
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [subsetMask, Nat.testBit_or, Bool.or_eq_true] at htb
    rcases htb with h1 | h2
    · obtain ⟨t, ht, hts⟩ := subsetSum_of_testBit hnd' h1
      exact ⟨t, ht.trans (by rw [List.toFinset_cons]; exact Finset.subset_insert d _), hts⟩
    · rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨hdx, htb'⟩ := h2
      obtain ⟨t, ht, hts⟩ := subsetSum_of_testBit hnd' htb'
      have hdt : d ∉ t := fun hm => hnot (List.mem_toFinset.mp (ht hm))
      refine ⟨insert d t, ?_, ?_⟩
      · rw [List.toFinset_cons]; exact Finset.insert_subset_insert d ht
      · rw [Finset.sum_insert hdt, hts]; omega

def strictlyInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && strictlyInc (b :: rest)

lemma strictlyInc_pairwise : ∀ {l : List ℕ}, strictlyInc l = true → l.Pairwise (· < ·)
  | [], _ => .nil
  | [_], _ => .cons (by simp) .nil
  | a :: b :: rest, h => by
    simp only [strictlyInc, Bool.and_eq_true, decide_eq_true_eq] at h
    have hpw := strictlyInc_pairwise h.2
    refine .cons ?_ hpw
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact h.1.trans ((List.pairwise_cons.mp hpw).1 c hc)

lemma strictlyInc_nodup {l : List ℕ} (h : strictlyInc l = true) : l.Nodup :=
  (strictlyInc_pairwise h).imp Nat.ne_of_lt

def checkGreedy (C : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | S, d :: rest => decide (2 * C + d ≤ S + 1) && checkGreedy C (S + d) rest

def checkBitsRange (bits C B : ℕ) : Bool :=
  let len := B - C + 1
  let mask := (1 <<< len) - 1
  ((bits >>> C) &&& mask) == mask

lemma testBit_of_checkBitsRange {bits C B x : ℕ}
    (hchk : checkBitsRange bits C B = true) (hlo : C ≤ x) (hhi : x ≤ B) :
    bits.testBit x = true := by
  simp only [checkBitsRange, beq_iff_eq] at hchk
  have h1 := congrArg (fun n => n.testBit (x - C)) hchk
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.shiftLeft_eq, one_mul,
    Nat.testBit_two_pow_sub_one] at h1
  have hlt : x - C < B - C + 1 := by omega
  simp only [hlt, decide_true, Bool.and_true] at h1
  rwa [show C + (x - C) = x by omega] at h1

def insNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | a :: as => if x ≤ a then x :: a :: as else a :: insNat x as

def insSort : List ℕ → List ℕ
  | [] => []
  | a :: as => insNat a (insSort as)

-- Keep a greedy insertion ordering from the short interval found by the bitset.
-- This ordering lets us insert scaled divisors even when the two layers overlap.
inductive Grow (P : Finset ℕ) : Finset ℕ → Prop
  | start : Grow P P
  | insert {D : Finset ℕ} {d : ℕ} : Grow P D → d ∉ D →
      132 + d ≤ (∑ x ∈ D, x) + 1 → Grow P (insert d D)

lemma Grow.covered {P D : Finset ℕ} (h : Grow P D)
    (hP : Covered P 66 ((∑ x ∈ P, x) - 66)) :
    Covered D 66 ((∑ x ∈ D, x) - 66) := by
  induction h with
  | start => exact hP
  | @insert D d hD hd hb ih =>
    rw [Finset.sum_insert hd, show d + (∑ x ∈ D, x) - 66 = (∑ x ∈ D, x) - 66 + d by omega]
    exact subsetSumIntervalInsert hd ih (by omega)

lemma checkGreedy_grow {P : Finset ℕ} :
    ∀ {rest : List ℕ} {D : Finset ℕ},
      checkGreedy 66 (∑ x ∈ D, x) rest = true →
      rest.Nodup → (∀ d ∈ rest, d ∉ D) → Grow P D → Grow P (D ∪ rest.toFinset)
  | [], _, _, _, _, h => by simpa using h
  | d :: rest, D, hchk, hnd, hdisj, h => by
    simp only [checkGreedy, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hd : d ∉ D := hdisj d (by simp)
    have hnext : checkGreedy 66 (∑ x ∈ insert d D, x) rest = true := by
      simpa [Finset.sum_insert hd, Nat.add_comm] using hchk.2
    have hdisj' : ∀ x ∈ rest, x ∉ insert d D := by
      intro x hx hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact hnot hx
      · exact hdisj x (by simp [hx]) hm
    have hg := checkGreedy_grow hnext hnd' hdisj' (h.insert hd hchk.1)
    have heq : insert d D ∪ rest.toFinset = D ∪ (d :: rest).toFinset := by
      ext x
      simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
      tauto
    rwa [heq] at hg

def baseNumber (a : ℕ) (xs : List ℕ) : ℕ := 3 ^ a * xs.prod

def baseDivs (a : ℕ) (xs : List ℕ) : List ℕ :=
  let seed := (List.range (a + 1)).map (3 ^ ·)
  let ds := xs.foldl (fun acc p => acc.flatMap fun x => [x, x * p]) seed
  insSort (ds.filter (· < baseNumber a xs))

def checkBase (a : ℕ) (xs : List ℕ) (k : ℕ) : Bool :=
  let ds := baseDivs a xs
  let pref := ds.take k
  let S := ds.sum
  strictlyInc ds &&
  ds.all (fun d => baseNumber a xs % d == 0 && decide (d < baseNumber a xs)) &&
  pref.all (fun d => decide (d ≤ 143)) &&
  decide (12000 ≤ S) &&
  decide (2 * baseNumber a xs + 198 ≤ 3 * S) &&
  decide (132 ≤ pref.sum) &&
  checkBitsRange (subsetMask pref) 66 (pref.sum - 66) &&
  checkGreedy 66 pref.sum (ds.drop k)

def Extendable (P : Finset ℕ) (m : ℕ) : Prop :=

  ∃ D : Finset ℕ, D ⊆ m.properDivisors ∧ Grow P D ∧
    12000 ≤ ∑ d ∈ D, d ∧ 2 * m + 198 ≤ 3 * ∑ d ∈ D, d

lemma baseSeed {a k : ℕ} {xs : List ℕ} (hchk : checkBase a xs k = true) :
    ∃ P : Finset ℕ, (∀ d ∈ P, d ≤ 143) ∧
      Covered P 66 ((∑ d ∈ P, d) - 66) ∧ Extendable P (baseNumber a xs) := by
  set ds := baseDivs a xs with hds
  set pref := ds.take k with hpref
  set rest := ds.drop k with hrest
  simp only [checkBase, ← hds, ← hpref, ← hrest, Bool.and_eq_true, List.all_eq_true,
    beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨hinc, hdvd⟩, hsmall⟩, hsum⟩, hratio⟩, _⟩, hbits⟩, hgreedy⟩ := hchk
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
  refine ⟨pref.toFinset, fun d hd => hsmall d (List.mem_toFinset.mp hd), ?_, ds.toFinset,
    ?_, ?_, hsumD.symm ▸ hsum, hsumD.symm ▸ hratio⟩
  · rw [hsumP]
    intro x hlo hhi
    exact subsetSum_of_testBit hpnd (testBit_of_checkBitsRange hbits hlo hhi)
  · intro d hd
    have h := hdvd d (List.mem_toFinset.mp hd)
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h.1, h.2⟩
  · rw [← hsplit, List.toFinset_append]
    exact checkGreedy_grow (by rwa [hsumP]) hrnd hdisj .start

lemma scale_sum {D : Finset ℕ} {p : ℕ} (hp : 0 < p) :
    ∑ d ∈ D.image (p * ·), d = p * ∑ d ∈ D, d := by
  rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp h), Finset.mul_sum]

lemma grow_union_of_small {P D E : Finset ℕ} (hD : Grow P D)
    (hsmall : ∀ d ∈ E, 132 + d ≤ (∑ x ∈ D, x) + 1) :
    Grow P (D ∪ E) := by
  induction E using Finset.induction_on with
  | empty => simpa using hD
  | @insert d E _ ih =>
    have hg := ih (fun x hx => hsmall x (Finset.mem_insert_of_mem hx))
    have hd := hsmall d (Finset.mem_insert_self d E)
    have hsum := Finset.sum_le_sum_of_subset (f := id) (Finset.subset_union_left (s₁ := D) (s₂ := E))
    change (∑ x ∈ D, x) ≤ ∑ x ∈ D ∪ E, x at hsum
    rw [Finset.union_insert]
    by_cases hm : d ∈ D ∪ E
    · simpa [Finset.insert_eq_of_mem hm] using hg
    · exact hg.insert hm (by omega)

lemma grow_union_image {P D E : Finset ℕ} {p : ℕ} (hp : 0 < p) (hD : Grow P D)
    (hE : Grow P E) (hsmall : ∀ d ∈ P, 132 + p * d ≤ (∑ x ∈ D, x) + 1) :
    Grow P (D ∪ E.image (p * ·)) := by
  induction hE with
  | start =>
    apply grow_union_of_small hD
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
      linarith only [hb, hsum, hp]

lemma extend_once {P : Finset ℕ} {m p : ℕ} (hp : 0 < p) (hp83 : p ≤ 83)
    (hP : ∀ d ∈ P, d ≤ 143) (hm : Extendable P m) : Extendable P (m * p) := by
  obtain ⟨D, hD, hg, hS, hmass⟩ := hm
  have hs : ∀ d ∈ P, 132 + p * d ≤ (∑ x ∈ D, x) + 1 := by
    intro d hd
    have hpd := Nat.mul_le_mul hp83 (hP d hd)
    omega
  let E := D ∪ D.image (p * ·)
  have hSE0 := Finset.sum_le_sum_of_subset (f := id) (show D ⊆ E from Finset.subset_union_left)
  have hSE := Finset.sum_le_sum_of_subset (f := id)
    (show D.image (p * ·) ⊆ E from Finset.subset_union_right)
  change (∑ x ∈ D, x) ≤ ∑ x ∈ E, x at hSE0
  change (∑ x ∈ D.image (p * ·), x) ≤ ∑ x ∈ E, x at hSE
  rw [scale_sum hp] at hSE
  refine ⟨E, ?_, grow_union_image hp hg hg hs, hS.trans hSE0, ?_⟩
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
  · have hpm := Nat.mul_le_mul_left p hmass
    nlinarith only [hpm, hSE, hp]

lemma extend_pow {P : Finset ℕ} {m p : ℕ} (hp : 0 < p) (hp83 : p ≤ 83)
    (hP : ∀ d ∈ P, d ≤ 143) (hm : Extendable P m) (k : ℕ) :
    Extendable P (m * p ^ k) := by
  induction k with
  | zero => simpa using hm
  | succ k ih =>
    rw [pow_succ, ← mul_assoc]
    exact extend_once hp hp83 hP ih


structure TailData (n m s a : ℕ) : Prop where
  prime : s.Prime
  exp : 1 ≤ a
  free : ¬ s ∣ m
  eq_mul : n = m * s ^ a
  abundant : n.Abundant
  primitive : ∀ d ∈ n.properDivisors, d.Deficient

lemma TailData.m_pos {n m s a : ℕ} (h : TailData n m s a) : 0 < m := by
  have hp := h.abundant.pos
  rw [h.eq_mul] at hp
  exact Nat.pos_of_mul_pos_right hp

lemma TailData.sigma_mul {n m s a d b : ℕ} (h : TailData n m s a) (hd : d ∣ m) :
    sigma 1 (d * s ^ b) = sigma 1 d * powSum s b := by
  have hc := h.prime.coprime_iff_not_dvd.mpr (fun hs => h.free (hs.trans hd))
  rw [isMultiplicative_sigma.map_mul_of_coprime (hc.symm.pow_right b), powSum_eq_sigma h.prime]

lemma TailData.sigma_eq {n m s a : ℕ} (h : TailData n m s a) :
    sigma 1 n = sigma 1 m * powSum s a := by
  conv_lhs => rw [h.eq_mul]
  exact h.sigma_mul dvd_rfl

lemma TailData.eq_of_nondef {n m s a d : ℕ} (h : TailData n m s a)
    (hd : d ∣ n) (hnd : 2 * d ≤ sigma 1 d) : d = n := by
  have hle := Nat.le_of_dvd h.abundant.pos hd
  by_contra hne
  exact (not_le_of_gt (sigma_deficient h.primitive hd (lt_of_le_of_ne hle hne))) hnd

lemma TailData.prefix_deficient {n m s a d : ℕ} (h : TailData n m s a)
    (hd : d ∣ m) : sigma 1 d < 2 * d := by
  have hpow : s ≤ s ^ a := by simpa using Nat.pow_le_pow_right h.prime.pos h.exp
  have hp := h.prime.two_le
  have hlt : m < n := by
    rw [h.eq_mul]
    have := Nat.mul_lt_mul_of_pos_left (show 1 < s ^ a by omega) h.m_pos
    simpa using this
  exact sigma_deficient h.primitive ((dvd_mul_of_dvd_left hd _).trans h.eq_mul.symm.dvd)
    ((Nat.le_of_dvd h.m_pos hd).trans_lt hlt)

lemma TailData.tail_ratio {n m s a : ℕ} (h : TailData n m s a) :
    2 * m * (s - 1) < sigma 1 m * s := by
  have hab := Nat.abundant_iff_sum_divisors.mp h.abundant
  rw [← sigma_one_apply, h.sigma_eq] at hab
  rw [h.eq_mul] at hab
  have hpos : 0 < s - 1 := by have := h.prime.two_le; omega
  have hx := Nat.mul_lt_mul_of_pos_right hab hpos
  have hy := Nat.mul_le_mul_left (sigma 1 m) (sigma_prime_pow_mul_pred_lt h.prime a).le
  rw [← powSum_eq_sigma h.prime] at hy
  apply Nat.lt_of_mul_lt_mul_right (a := s ^ a)
  linarith only [hx, hy]

lemma TailData.tail_gap_lt {n m s a : ℕ} (h : TailData n m s a) :
    s * (2 * m - sigma 1 m) < 2 * m := by
  have hm := h.prefix_deficient (d := m) dvd_rfl
  have hs := h.prime.two_le
  have hh := h.tail_ratio
  zify [hm.le, show 1 ≤ s by omega] at hh ⊢
  linarith only [hh]


lemma sigma_list_prod {ps : List ℕ} (hnd : ps.Nodup) (hpr : ∀ p ∈ ps, Nat.Prime p) (f : ℕ → ℕ) :
    sigma 1 ((ps.map fun p => p ^ f p).prod) = (ps.map fun p => sigma 1 (p ^ f p)).prod := by
  rw [← List.prod_toFinset _ hnd, ← List.prod_toFinset _ hnd]
  apply sigma_prod_coprime
  intro p hp q hq hne
  exact ((Nat.coprime_primes (hpr p (List.mem_toFinset.mp hp))
    (hpr q (List.mem_toFinset.mp hq))).mpr hne).pow _ _

lemma pow_eq_one_mul {p e : ℕ} (h : 1 ≤ e) : p ^ e = p * p ^ (e - 1) := by
  conv_lhs => rw [show e = (e - 1) + 1 by omega]
  rw [pow_succ']


-- The numeric tests use a fixed prefix and ordered lower bounds for the unfixed primes.
def oddNum : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, p => p * oddNum k (p + 2)

def oddDen : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, p => (p - 1) * oddDen k (p + 2)

def dead (k lo m T : ℕ) : Bool :=
  let N := oddNum k lo
  decide (LIMIT ≤ m * N) || decide (T * N ≤ 2 * m * oddDen k lo)

def oddAtLeast (p : ℕ) : ℕ := if p % 2 = 0 then p + 1 else p

def trial (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
    if p < d * d then true
    else if p % d = 0 then false
    else trial p fuel (d + 2)

def sieveProduct : ℕ := 749417494676758388331264226535081599786496989276363517363454269937199368732678212673604332988336116135490825788665595769374375572699465130

def isPrimeB (p : ℕ) : Bool :=
  if p < 349 then trial p 10 3
  else if p.gcd sieveProduct ≠ 1 then false
  else if p < 349 * 349 then true
  else trial p 10000 349

-- Only the returned coefficient is used. Its modular bound is checked anew.
def modCoeff (Q T : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | fuel + 1, a, b, u, v =>
    if b = 0 || 65 * v ≥ T then 0
    else if b * Q + 65 * v < T then v
    else
      let q := a / b
      let r := a % b
      if r = 0 then 0
      else modCoeff Q T fuel r (b % r) (u + q * v) (v + (b / r) * (u + q * v))

def skipExcess (holes : List ℕ) (m T : ℕ) : Bool :=
  let g := (2 * m).gcd T
  if 66 ≤ g || holes.all (fun e => decide (e % g ≠ 0)) then true
  else if 30000000000 ≤ m then
    let Q := (LIMIT - 1) / m
    let v := modCoeff Q T 40 T (2 * m - T) 0 1
    decide (0 < v) && decide ((v * (2 * m) % T) * Q + 65 * v < T)
  else false

def checkPowers (m T p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, e =>
    let N := m * p ^ e
    let S := T * powSum p e
    if LIMIT ≤ N then true
    else if 2 * N ≤ S then decide (2 * N + 66 ≤ S)
    else checkPowers m T p fuel (e + 1)

def checkLast (done : Bool) (lo m T : ℕ) : Bool :=
  let g := 2 * m - T
  let hi := min ((2 * m - 1) / g) ((LIMIT - 1) / m)
  if hi < lo then true
  else decide ((hi + 1) * 198 ≤ 2 * m) &&
    (if done then true else
      let p := (T - 1) / g
      let q := T / g + 1
      decide (66 ≤ g) &&
      (if p < lo || LIMIT ≤ m * p || 66 ≤ T - p * g then true else !isPrimeB p) &&
      (if q < lo || 2 * m ≤ q * g || LIMIT ≤ m * q * q then true
        else if !isPrimeB q then true else checkPowers m T q 20 2))

-- The power walk stops when its smallest suffix is too large or the prefix is nondeficient.
def scanPow (test : ℕ → ℕ → Bool) (p m T reserve : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | k + 1, P, S =>
    let M := m * P
    let R := T * S
    if LIMIT ≤ M * reserve || 2 * M ≤ R then true
    else test M R && scanPow test p m T reserve k (P * p) (S * p + 1)

def walkOdd (prune test : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | cnt + 1, lo =>
    if test lo then walkOdd prune test cnt (lo + 2) else prune lo

-- A balanced range walk keeps the certificate replay stack bounded.
def scanOdd (prune test : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, lo, cnt =>
    if prune lo then true
    else if cnt ≤ 24 then walkOdd prune test cnt lo
    else
      let mid := cnt / 2
      scanOdd prune test fuel lo mid && scanOdd prune test fuel (lo + 2 * mid) (cnt - mid)

def sizeCovered : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, lo, m =>
    let b := (2 * m) / 198
    decide (2 ≤ b) && decide (LIMIT ≤ m * oddNum (k + 1) b) &&
      sizeCovered k (lo + 2) (m * lo)

def coverAhead (k lo m T : ℕ) : Bool :=
  let b := (2 * m) / 198
  decide (2 ≤ b) && dead k b m T && sizeCovered (k - 1) (lo + 2) (m * lo)

def scanCap (k m T : ℕ) : ℕ :=
  let b := 2 * m * k / (2 * m - T) + 2
  if dead k b m T then b else (LIMIT - 1) / m

def checkTail (holes : List ℕ) : ℕ → Bool → ℕ → ℕ → ℕ → Bool
  | 0, done, _, _, _ => done
  | 1, done, lo, m, T =>
    if 2 * m ≤ T || dead 1 lo m T then true
    else if done && decide (400000000000 ≤ m) then true
    else checkLast done lo m T
  | k + 2, done, lo, m, T =>
    if 2 * m ≤ T then true
    else
      let first := oddAtLeast (max lo (T / (2 * m - T) + 1))
      if dead (k + 2) first m T then true
      else
        let enough := done || skipExcess holes m T
        if enough && (decide (400000000000 ≤ m) || coverAhead (k + 2) first m T) then true
        else
          let upper := scanCap (k + 2) m T
          scanOdd (fun p => dead (k + 2) p m T)
            (fun p => if !isPrimeB p then true else
              decide ((p + 1) * 198 ≤ 2 * m) &&
              scanPow (checkTail holes (k + 1) enough (p + 2)) p m T
                (oddNum (k + 1) (p + 2)) 20 p (p + 1))
            64 first ((upper - first) / 2 + 1)

lemma checkPowers_sound {n m s a b fuel : ℕ} (h : TailData n m s a)
    (hn : n < LIMIT) (hba : b ≤ a) (hc : checkPowers m (sigma 1 m) s fuel b = true) :
    66 ≤ sigma 1 n - 2 * n := by
  induction fuel generalizing b with
  | zero => simp [checkPowers] at hc
  | succ fuel ih =>
    have hdiv : m * s ^ b ∣ n := by rw [h.eq_mul]; exact mul_dvd_mul_left _ (pow_dvd_pow s hba)
    have hN := Nat.le_of_dvd h.abundant.pos hdiv
    have hS : sigma 1 (m * s ^ b) = sigma 1 m * powSum s b := h.sigma_mul dvd_rfl
    rw [checkPowers, if_neg (show ¬ LIMIT ≤ m * s ^ b by omega)] at hc
    by_cases hnd : 2 * (m * s ^ b) ≤ sigma 1 m * powSum s b
    · rw [if_pos hnd] at hc
      have hsame := h.eq_of_nondef hdiv (by rwa [hS])
      simp only [decide_eq_true_eq] at hc
      rw [← hsame, hS]
      omega
    · rw [if_neg hnd] at hc
      apply ih _ hc
      by_contra! hlt
      have he : b = a := by omega
      subst b
      have hab := Nat.abundant_iff_sum_divisors.mp h.abundant
      rw [← sigma_one_apply, h.sigma_eq, h.eq_mul] at hab
      omega


def Dense (m : ℕ) : Prop :=
  ∃ D : Finset ℕ, D ⊆ m.properDivisors ∧
    2 * m + 198 ≤ 3 * ∑ d ∈ D, d ∧
    Covered D 66 ((∑ d ∈ D, d) - 66)

lemma Extendable.dense {P : Finset ℕ} {m : ℕ} (h : Extendable P m)
    (hP : Covered P 66 ((∑ d ∈ P, d) - 66)) : Dense m := by
  obtain ⟨D, hD, hGrow, _, hmass⟩ := h
  exact ⟨D, hD, hmass, hGrow.covered hP⟩

private lemma dense_arith {m p S : ℕ} (hstep : (p + 1) * 198 ≤ 2 * m)
    (hmass : 2 * m + 198 ≤ 3 * S) :
    (p + 2) * 66 ≤ S + 1 ∧ 2 * 66 ≤ S := by
  have h : 3 * ((p + 2) * 66) ≤ 3 * S := calc
    3 * ((p + 2) * 66) = (p + 1) * 198 + 198 := by ring
    _ ≤ 2 * m + 198 := Nat.add_le_add_right hstep _
    _ ≤ _ := hmass
  have hS := Nat.le_of_mul_le_mul_left h (by decide : 0 < 3)
  exact ⟨hS.trans (Nat.le_succ _), (Nat.mul_le_mul_right 66 (Nat.le_add_left 2 p)).trans hS⟩

lemma Dense.liftPow {m p e : ℕ} (hm : Dense m) (hp : p.Prime)
    (hfree : ¬ p ∣ m) (hstep : (p + 1) * 198 ≤ 2 * m) : Dense (m * p ^ e) := by
  obtain ⟨D, hD, hmass, hcov⟩ := hm
  let S := ∑ d ∈ D, d
  change 2 * m + 198 ≤ 3 * S at hmass
  obtain ⟨hstep', hS⟩ := dense_arith hstep hmass
  have hdvd : ∀ d ∈ D, d ∣ m ∧ d < m := fun _ hd => Nat.mem_properDivisors.mp (hD hd)
  have haux : ∀ d ∈ D, d ∣ m ∧ d < m ∧ ¬ p ∣ d := by
    intro d hd
    obtain ⟨h1, h2⟩ := hdvd d hd
    exact ⟨h1, h2, fun hh => hfree (hh.trans h1)⟩
  obtain ⟨E, T, hE, hsum, hT, hcover⟩ := covered_mul_extend
    (D := D) (A := D) (S := S) (SA := S) hp (by decide : 1 ≤ 66)
    hdvd rfl hcov hS haux rfl hcov hstep' e
  refine ⟨E, fun d hd => Nat.mem_properDivisors.mpr (hE d hd), ?_, by rwa [hsum]⟩
  rw [hsum]
  have hmul := Nat.mul_le_mul_left (p ^ e) (show 2 * m + 198 ≤ 3 * S from hmass)
  have hpos := Nat.one_le_pow e p hp.pos
  nlinarith only [hmul, hT, hpos]

structure Problem (n : ℕ) : Prop where
  size : n < LIMIT
  abundant : n.Abundant
  primitive : ∀ d ∈ n.properDivisors, d.Deficient

lemma Problem.abund {n : ℕ} (h : Problem n) : 2 * n < sigma 1 n := by
  rw [sigma_one_apply]
  exact Nat.abundant_iff_sum_divisors.mp h.abundant

lemma Dense.toPseudo {n : ℕ} (hd : Dense n) (h : Problem n) (h3 : 1 ≤ n.factorization 3)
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
  obtain ⟨E, hE, hsum⟩ := hcov _ hex (by omega)
  exact pseudoperfect_of_excess_subset h.abundant (hE.trans hD) hsum

abbrev numProd (n : ℕ) (ps : List ℕ) : ℕ := (ps.map fun p => p ^ n.factorization p).prod
abbrev sigProd (n : ℕ) (ps : List ℕ) : ℕ := (ps.map fun p => sigma 1 (p ^ n.factorization p)).prod

structure Rest (n m : ℕ) (ps : List ℕ) : Prop where
  sorted : ps.Pairwise (· < ·)
  prime : ∀ p ∈ ps, p.Prime
  odd : ∀ p ∈ ps, Odd p
  exp : ∀ p ∈ ps, 1 ≤ n.factorization p
  free : ∀ p ∈ ps, ¬ p ∣ m
  eq_mul : n = m * numProd n ps

lemma numProd_pos {n : ℕ} {ps : List ℕ} (hprime : ∀ p ∈ ps, Nat.Prime p) :
    0 < numProd n ps := by
  induction ps with
  | nil => simp [numProd]
  | cons p ps ih =>
    simp only [numProd, List.map_cons, List.prod_cons]
    exact Nat.mul_pos (pow_pos (hprime p (by simp)).pos _)
      (ih fun q hq => hprime q (by simp [hq]))

lemma Rest.m_pos {n m : ℕ} {ps : List ℕ} (h : Rest n m ps) (P : Problem n) : 0 < m := by
  have hh := P.abundant.pos
  rw [h.eq_mul] at hh
  exact Nat.pos_of_mul_pos_right hh

lemma Rest.m_dvd {n m : ℕ} {ps : List ℕ} (h : Rest n m ps) : m ∣ n :=
  h.eq_mul ▸ dvd_mul_right m (numProd n ps)

lemma Rest.m_lt {n m : ℕ} {ps : List ℕ} (h : Rest n m ps) (P : Problem n)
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

lemma Rest.deficient {n m : ℕ} {ps : List ℕ} (h : Rest n m ps) (P : Problem n)
    (hne : ps ≠ []) : sigma 1 m < 2 * m :=
  sigma_deficient P.primitive h.m_dvd (h.m_lt P hne)

lemma Rest.sigma_mul_head {n m p : ℕ} {ps : List ℕ} (h : Rest n m (p :: ps)) (e : ℕ) :
    sigma 1 (m * p ^ e) = sigma 1 m * powSum p e := by
  have hp := h.prime p (by simp)
  have hcop := (hp.coprime_iff_not_dvd.mpr (h.free p (by simp))).symm.pow_right e
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop, powSum_eq_sigma hp]

lemma Rest.push {n m p : ℕ} {ps : List ℕ} (h : Rest n m (p :: ps)) :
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

lemma Rest.sigma_eq {n m : ℕ} {ps : List ℕ} (h : Rest n m ps) :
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

lemma oddGap {p q : ℕ} (hp : Odd p) (hq : Odd q) (hlt : p < q) : p + 2 ≤ q := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hq
  omega

lemma Rest.lower_next {n m p lo : ℕ} {ps : List ℕ}
    (h : Rest n m (p :: ps)) (hlo : lo ≤ p) : ∀ q ∈ ps, lo + 2 ≤ q := by
  intro q hq
  have hpq := (List.pairwise_cons.mp h.sorted).1 q hq
  exact (Nat.add_le_add_right hlo _).trans (oddGap (h.odd p (by simp)) (h.odd q (by simp [hq])) hpq)

lemma Rest.tailBounds {n m lo : ℕ} {ps : List ℕ} (h : Rest n m ps)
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

lemma oddDen_pos (k : ℕ) {lo : ℕ} (hlo : 2 ≤ lo) : 0 < oddDen k lo := by
  induction k generalizing lo with
  | zero => simp [oddDen]
  | succ k ih =>
    exact Nat.mul_pos (by omega) (ih (by omega : 2 ≤ lo + 2))

lemma dead_sound {n m lo : ℕ} {ps : List ℕ} (P : Problem n) (h : Rest n m ps)
    (hlo0 : 2 ≤ lo) (hlo : ∀ p ∈ ps, lo ≤ p)
    (htest : dead ps.length lo m (sigma 1 m) = true) : False := by
  obtain ⟨hn, hr⟩ := h.tailBounds (by omega) hlo
  simp only [dead, Bool.or_eq_true, decide_eq_true_eq] at htest
  rcases htest with hsz | hratio
  · have hl := hsz.trans (Nat.mul_le_mul_left m hn)
    exact (not_le_of_gt P.size) (h.eq_mul ▸ hl)
  · have hab := P.abund
    rw [h.sigma_eq] at hab
    nth_rw 1 [h.eq_mul] at hab
    have hx := Nat.mul_lt_mul_of_pos_right hab (oddDen_pos ps.length hlo0)
    have hy := Nat.mul_le_mul_left (sigma 1 m) hr
    have hz := Nat.mul_le_mul_right (numProd n ps) hratio
    linarith only [hx, hy, hz]

lemma Rest.cut_le {n m p : ℕ} {ps : List ℕ} (P : Problem n)
    (h : Rest n m (p :: ps)) (hne : ps ≠ []) :
    sigma 1 m / (2 * m - sigma 1 m) + 1 ≤ p := by
  have hdef := h.deficient P (by simp)
  have hd : m * p ∣ m * p ^ n.factorization p := by
    simpa using mul_dvd_mul_left m (pow_dvd_pow p (h.exp p (by simp)))
  have hdef' := sigma_deficient P.primitive (hd.trans h.push.m_dvd)
    ((Nat.le_of_dvd (h.push.m_pos P) hd).trans_lt (h.push.m_lt P hne))
  have hsig : sigma 1 (m * p) = sigma 1 m * (p + 1) := by
    simpa [powSum] using h.sigma_mul_head 1
  rw [hsig] at hdef'
  have h := congrArg (p * ·) (Nat.sub_add_cancel hdef.le)
  have hlt : sigma 1 m < p * (2 * m - sigma 1 m) := by linarith only [h, hdef']
  exact (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt

lemma trial_of_prime {p : ℕ} (hp : p.Prime) (fuel d : ℕ) (hd : 2 ≤ d) :
    trial p fuel d = true := by
  induction fuel generalizing d with
  | zero => rfl
  | succ k ih =>
    rw [trial]
    split
    · rfl
    · rename_i h
      rw [if_neg]
      · exact ih (d + 2) (by omega)
      · intro hmod
        rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h1 | h1
        · omega
        · subst d
          have := hp.two_le
          nlinarith

def sieveFactors : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347]

lemma sieveProduct_eq : sieveProduct = sieveFactors.prod := by decide +kernel

lemma sieveFactors_small : ∀ x ∈ sieveFactors, 0 < x ∧ x < 349 := by
  have h : sieveFactors.all (fun x => decide (0 < x ∧ x < 349)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using h

lemma prime_not_dvd_prod_of_lt {p : ℕ} (hp : p.Prime) (ps : List ℕ)
    (hsmall : ∀ x ∈ ps, 0 < x ∧ x < p) : ¬ p ∣ ps.prod := by
  induction ps with
  | nil => simpa using hp.not_dvd_one
  | cons q qs ih =>
    intro h
    rw [List.prod_cons] at h
    rcases hp.dvd_mul.mp h with hd | hd
    · exact (not_le_of_gt (hsmall q (by simp)).2) (Nat.le_of_dvd (hsmall q (by simp)).1 hd)
    · exact ih (fun x hx => hsmall x (by simp [hx])) hd

lemma isPrimeB_of_prime {p : ℕ} (hp : p.Prime) : isPrimeB p = true := by
  unfold isPrimeB
  split
  · exact trial_of_prime hp _ _ (by decide)
  · rename_i hlo
    have hnd : ¬ p ∣ sieveProduct := by
      rw [sieveProduct_eq]
      exact prime_not_dvd_prod_of_lt hp _ (fun x hx =>
        ⟨(sieveFactors_small x hx).1, (sieveFactors_small x hx).2.trans_le (by omega)⟩)
    rw [if_neg (not_not.mpr (hp.coprime_iff_not_dvd.mpr hnd))]
    split
    · rfl
    · exact trial_of_prime hp _ _ (by decide)

lemma oddAtLeast_ge (x : ℕ) : x ≤ oddAtLeast x := by
  unfold oddAtLeast
  split <;> omega

lemma oddAtLeast_le {x p : ℕ} (hle : x ≤ p) (hp : Odd p) : oddAtLeast x ≤ p := by
  obtain ⟨a, ha⟩ := hp
  unfold oddAtLeast
  split <;> omega

lemma oddAtLeast_odd (x : ℕ) : Odd (oddAtLeast x) := by
  refine ⟨x / 2, ?_⟩
  unfold oddAtLeast
  split <;> omega

lemma Rest.head_mul_le {n m p : ℕ} {ps : List ℕ}
    (P : Problem n) (h : Rest n m (p :: ps)) : m * p ≤ n := by
  have hd : m * p ∣ m * p ^ n.factorization p := by
    simpa using mul_dvd_mul_left m (pow_dvd_pow p (h.exp p (by simp)))
  exact Nat.le_of_dvd P.abundant.pos (hd.trans h.push.m_dvd)

lemma Rest.head_upper {n m p : ℕ} {ps : List ℕ}
    (P : Problem n) (h : Rest n m (p :: ps)) :
    p ≤ scanCap (p :: ps).length m (sigma 1 m) := by
  unfold scanCap
  dsimp only
  split
  · rename_i ht
    by_contra! hh
    apply dead_sound P h (Nat.le_add_left 2 _) _ ht
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hh.le
    · exact hh.le.trans ((List.pairwise_cons.mp h.sorted).1 q hq).le
  · apply (Nat.le_div_iff_mul_le (h.m_pos P)).mpr
    rw [mul_comm]
    exact (h.head_mul_le P).trans (Nat.le_sub_one_of_lt P.size)

lemma Rest.dense_of_large {n m : ℕ} {ps : List ℕ} (h : Rest n m ps)
    (P : Problem n) (hm : Dense m) (hbig : 400000000000 ≤ m) : Dense n := by
  induction ps generalizing m with
  | nil =>
    have he : n = m := by simpa [numProd] using h.eq_mul
    exact he ▸ hm
  | cons p ps ih =>
    have hp := h.prime p (by simp)
    have hle := h.head_mul_le P
    have hh := (Nat.mul_le_mul_right p hbig).trans hle
    have hstep : (p + 1) * 198 ≤ 2 * m := by
      have hs : n < 1000000000000000000000 := P.size
      omega
    exact ih h.push (hm.liftPow hp (h.free _ (by simp)) hstep)
      (hbig.trans (Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)))

def ExcessAdmissible (holes : List ℕ) (n : ℕ) : Prop :=
  66 ≤ sigma 1 n - 2 * n ∨ sigma 1 n - 2 * n ∉ holes

lemma skipExcess_sound {holes : List ℕ} {n m : ℕ} {ps : List ℕ} (P : Problem n) (h : Rest n m ps)
    (ht : skipExcess holes m (sigma 1 m) = true) : ExcessAdmissible holes n := by
  let T := sigma 1 m
  let E := sigma 1 n - 2 * n
  let Q := numProd n ps
  have he : 0 < E := by have := P.abund; omega
  have hEQ : E + (2 * m) * Q = T * sigProd n ps := by
    have hsum := Nat.sub_add_cancel P.abund.le
    change E + 2 * n = sigma 1 n at hsum
    rw [h.sigma_eq] at hsum
    convert hsum using 1
    rw [h.eq_mul, mul_assoc]
  change skipExcess holes m T = true at ht
  unfold skipExcess at ht
  dsimp only at ht
  split at ht
  · rename_i hg
    set g := (2 * m).gcd T with hg'
    have h1 : g ∣ (2 * m) * Q := (Nat.gcd_dvd_left _ _).trans (dvd_mul_right _ _)
    have h2 : g ∣ T * sigProd n ps := (Nat.gcd_dvd_right _ _).trans (dvd_mul_right _ _)
    have hE : g ∣ E := by
      have hh := Nat.dvd_sub h2 h1
      rwa [← hEQ, Nat.add_sub_cancel] at hh
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hg
    rcases hg with hh | hh
    · exact Or.inl (hh.trans (Nat.le_of_dvd he hE))
    · right
      intro hmem
      have hneq := List.all_eq_true.mp hh E hmem
      simp [Nat.mod_eq_zero_of_dvd hE] at hneq
  · left
    split at ht
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
      let v := modCoeff ((LIMIT - 1) / m) T 40 T (2 * m - T) 0 1
      change 0 < v ∧ (v * (2 * m) % T) * ((LIMIT - 1) / m) + 65 * v < T at ht
      have hQ : Q ≤ (LIMIT - 1) / m := by
        apply (Nat.le_div_iff_mul_le (h.m_pos P)).mpr
        rw [Nat.mul_comm, ← h.eq_mul]
        exact Nat.le_sub_one_of_lt P.size
      by_contra! hE
      have hh : v * E + (v * (2 * m) % T) * Q < T := calc
        _ ≤ 65 * v + (v * (2 * m) % T) * ((LIMIT - 1) / m) := by
          rw [mul_comm 65 v]
          exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega))
            (Nat.mul_le_mul_left _ hQ)
        _ < T := by simpa [add_comm] using ht.2
      let A := v * (2 * m)
      have hmod : (v * E + A % T * Q) % T = 0 := by
        have hsum : v * E + A * Q = T * (v * sigProd n ps) := by
          have h := congrArg (v * ·) hEQ
          simp only [Nat.mul_add, A] at h ⊢
          linarith only [h]
        have h0 : (v * E + A * Q) % T = 0 := by rw [hsum, Nat.mul_mod_right]
        have hcong : A % T ≡ A [MOD T] := by simp [Nat.ModEq]
        have h0' : v * E + A * Q ≡ 0 [MOD T] := by simpa [Nat.ModEq] using h0
        simpa [Nat.ModEq] using ((Nat.ModEq.refl (v * E)).add (hcong.mul_right Q)).trans h0'
      have hpos := Nat.mul_pos ht.1 he
      change (v * E + (v * (2 * m) % T) * Q) % T = 0 at hmod
      rw [Nat.mod_eq_of_lt hh] at hmod
      omega
    · simp at ht

lemma Rest.all_ge_head {n m p b : ℕ} {ps : List ℕ}
    (h : Rest n m (p :: ps)) (hb : b ≤ p) : ∀ q ∈ p :: ps, b ≤ q := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact hb
  · exact hb.trans ((List.pairwise_cons.mp h.sorted).1 q hq).le

lemma Rest.floor_push {n m m₀ p lo : ℕ} {ps : List ℕ} (h : Rest n m (p :: ps))
    (hm : m₀ ≤ m) (hlo : lo ≤ p) : m₀ * lo ≤ m * p ^ n.factorization p := by
  have hpow := Nat.le_self_pow (show n.factorization p ≠ 0 by
    have := h.exp p (by simp); omega) p
  exact Nat.mul_le_mul hm (hlo.trans hpow)

lemma cap_lift {b m p : ℕ} (hb : b = 2 * m / 198) (hp : p < b) :
    (p + 1) * 198 ≤ 2 * m := by
  have hdiv := Nat.mul_div_le (2 * m) 198
  omega

lemma sizeCovered_sound {n m m₀ lo : ℕ} {ps : List ℕ} (P : Problem n) (h : Rest n m ps)
    (hm : Dense m) (hm₀ : m₀ ≤ m) (hlo : ∀ p ∈ ps, lo ≤ p)
    (hc : sizeCovered ps.length lo m₀ = true) : Dense n := by
  induction ps generalizing m m₀ lo with
  | nil =>
    have he : n = m := by simpa [numProd] using h.eq_mul
    rwa [he]
  | cons p ps ih =>
    simp only [List.length_cons, sizeCovered, Bool.and_eq_true, decide_eq_true_eq] at hc
    set b := 2 * m₀ / 198 with hb
    have hplo := hlo p (by simp)
    have hpb : p < b := by
      by_contra! hle
      have hb0 : 1 ≤ b := by have := hc.1.1; omega
      obtain ⟨hN, _⟩ := h.tailBounds hb0 (h.all_ge_head hle)
      exact (not_le_of_gt P.size) (hc.1.2.trans
        (h.eq_mul ▸ Nat.mul_le_mul hm₀ hN))
    have hstep := (cap_lift hb hpb).trans (Nat.mul_le_mul_left 2 hm₀)
    exact ih h.push (hm.liftPow (h.prime p (by simp)) (h.free p (by simp)) hstep)
      (h.floor_push hm₀ hplo) (h.lower_next hplo) hc.2

lemma coverAhead_sound {n m p lo : ℕ} {ps : List ℕ} (P : Problem n) (h : Rest n m (p :: ps))
    (hm : Dense m) (hlo : lo ≤ p) (hc : coverAhead (p :: ps).length lo m (sigma 1 m) = true) :
    Dense n := by
  simp only [coverAhead, Bool.and_eq_true, decide_eq_true_eq, List.length_cons,
    Nat.add_sub_cancel] at hc
  let b := 2 * m / 198
  have hpb : p < b := by
    by_contra! hle
    exact dead_sound P h hc.1.1 (h.all_ge_head hle) hc.1.2
  have hstep := cap_lift (rfl : b = 2 * m / 198) hpb
  exact sizeCovered_sound P h.push (hm.liftPow (h.prime p (by simp)) (h.free p (by simp)) hstep)
    (h.floor_push le_rfl hlo) (h.lower_next hlo) hc.2

lemma scanPow_sound {n m p : ℕ} {ps : List ℕ} (P : Problem n) (h : Rest n m (p :: ps))
    (hne : ps ≠ []) {reserve : ℕ} (hres : reserve ≤ numProd n ps)
    {test : ℕ → ℕ → Bool} {fuel e : ℕ} (he : e ≤ n.factorization p)
    (hc : scanPow test p m (sigma 1 m) reserve fuel (p ^ e) (powSum p e) = true) :
    test (m * p ^ n.factorization p) (sigma 1 (m * p ^ n.factorization p)) = true := by
  induction fuel generalizing e with
  | zero => simp [scanPow] at hc
  | succ fuel ih =>
    have hp := h.prime p (by simp)
    have hdiv := mul_dvd_mul_left m (pow_dvd_pow p he)
    have hlt := (Nat.le_of_dvd (h.push.m_pos P) hdiv).trans_lt (h.push.m_lt P hne)
    have hdef := sigma_deficient P.primitive (hdiv.trans h.push.m_dvd) hlt
    rw [h.sigma_mul_head e] at hdef
    have hpm := Nat.pow_le_pow_right hp.pos he
    have hsize : m * p ^ e * reserve < LIMIT :=
      (Nat.mul_le_mul (Nat.mul_le_mul_left m hpm) hres).trans_lt
        (h.push.eq_mul ▸ P.size)
    simp only [scanPow, not_le.mpr hsize, not_le.mpr hdef, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      Bool.and_eq_true] at hc
    by_cases hh : e = n.factorization p
    · rw [← hh, h.sigma_mul_head e]
      exact hc.1
    · apply ih (e := e + 1) (by omega)
      simpa only [pow_succ, powSum] using hc.2

lemma walkOdd_sound {prune test : ℕ → Bool} {lo i cnt : ℕ} (hi : i < cnt)
    (hp : ∀ q, lo ≤ q → q ≤ lo + 2 * i → prune q = true → False)
    (hc : walkOdd prune test cnt lo = true) : test (lo + 2 * i) = true := by
  induction cnt generalizing lo i with
  | zero => omega
  | succ cnt ih =>
    rw [walkOdd] at hc
    by_cases hh : test lo = true
    · rw [if_pos hh] at hc
      cases i with
      | zero => simpa using hh
      | succ i =>
        rw [show lo + 2 * (i + 1) = lo + 2 + 2 * i by omega] at hp ⊢
        exact ih (by omega) (fun z hz => hp z (by omega)) hc
    · rw [if_neg hh] at hc
      exact (hp lo le_rfl (by omega) hc).elim

lemma scanOdd_sound {prune test : ℕ → Bool} {fuel lo i cnt : ℕ} (hi : i < cnt)
    (hp : ∀ q, lo ≤ q → q ≤ lo + 2 * i → prune q = true → False)
    (hc : scanOdd prune test fuel lo cnt = true) : test (lo + 2 * i) = true := by
  induction fuel generalizing lo i cnt with
  | zero => simp [scanOdd] at hc
  | succ fuel ih =>
    rw [scanOdd, if_neg (fun h => hp lo le_rfl (by omega) h)] at hc
    split at hc
    · exact walkOdd_sound hi hp hc
    · simp only [Bool.and_eq_true] at hc
      have hsplit := hc
      by_cases hleft : i < cnt / 2
      · exact ih hleft hp hsplit.1
      · have heq : lo + 2 * i = (lo + 2 * (cnt / 2)) + 2 * (i - cnt / 2) := by omega
        rw [heq] at hp ⊢
        exact ih (by omega) (fun z hz => hp z (by omega)) hsplit.2

lemma Rest.tailData_one {n m p : ℕ} (P : Problem n) (h : Rest n m [p]) :
    TailData n m p (n.factorization p) :=
  ⟨h.prime p (by simp), h.exp p (by simp), h.free p (by simp), by simpa [numProd] using h.eq_mul,
    P.abundant, P.primitive⟩

lemma checkLast_sound {holes : List ℕ} {n m p lo : ℕ} {done : Bool} (P : Problem n)
    (h : Rest n m [p]) (hlo : lo ≤ p) (hm : Dense m)
    (hdone : done = true → ExcessAdmissible holes n)
    (hc : checkLast done lo m (sigma 1 m) = true) :
    Dense n ∧ ExcessAdmissible holes n := by
  let a := n.factorization p
  have ht : TailData n m p a := h.tailData_one P
  let T := sigma 1 m
  let g := 2 * m - T
  have hdef : T < 2 * m := h.deficient P (by simp)
  have hg : 0 < g := by omega
  have hge : g + T = 2 * m := by omega
  have htail : p * g < 2 * m := ht.tail_gap_lt
  have hmul := h.head_mul_le P
  set hi := min ((2 * m - 1) / g) ((LIMIT - 1) / m) with hhi
  have hpHi : p ≤ hi := by
    apply le_min
    · exact (Nat.le_div_iff_mul_le hg).mpr (by omega)
    · exact (Nat.le_div_iff_mul_le (h.m_pos P)).mpr (by
        rw [mul_comm]; exact hmul.trans (Nat.le_sub_one_of_lt P.size))
  change (if hi < lo then true else _) = true at hc
  rw [if_neg (not_lt.mpr (hlo.trans hpHi))] at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  have hstep := (Nat.mul_le_mul_right 198 (Nat.add_le_add_right hpHi 1)).trans hc.1
  have hd : Dense n := ht.eq_mul ▸ hm.liftPow ht.prime ht.free (by simpa using hstep)
  refine ⟨hd, ?_⟩
  cases done with
  | true => exact hdone rfl
  | false =>
    left
    have hh := hc.2
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hh
    have hgap : 66 ≤ g := hh.1.1
    by_cases ha : a = 1
    · have hn : n = m * p := by rw [ht.eq_mul, ha, pow_one]
      have hs : sigma 1 n = T * (p + 1) := by
        have := ht.sigma_eq
        rwa [ha, powSum, powSum, one_mul] at this
      have hab := P.abund
      rw [hs, hn] at hab
      have heq := congrArg (p * ·) hge
      have hsg : p * g < T := by linarith only [hab, heq]
      have he : sigma 1 n - 2 * n = T - p * g := by
        have hident : T * (p + 1) = 2 * (m * p) + (T - p * g) := by
          linarith only [heq, Nat.sub_add_cancel hsg.le]
        rw [hs, hn, hident, Nat.add_sub_cancel_left]
      by_contra! hlt
      rw [he] at hlt
      have hpEq : (T - 1) / g = p := by
        apply le_antisymm
        · apply Nat.lt_succ_iff.mp
          apply (Nat.div_lt_iff_lt_mul hg).mpr
          change T - 1 < (p + 1) * g
          rw [add_mul, one_mul]
          omega
        · exact (Nat.le_div_iff_mul_le hg).mpr (by omega)
      have hsz : m * p < LIMIT := hmul.trans_lt P.size
      have hlin := hh.1.2
      change (if ((T - 1) / g < lo || LIMIT ≤ m * ((T - 1) / g) ||
          66 ≤ T - ((T - 1) / g) * g) then true else !isPrimeB ((T - 1) / g)) = true at hlin
      rw [hpEq] at hlin
      simp [not_lt.mpr hlo, not_le.mpr hsz, not_le.mpr hlt, isPrimeB_of_prime ht.prime] at hlin
    · have h2 : 2 ≤ a := by have := ht.exp; omega
      have hp2 : p ^ 2 ≤ p ^ a := Nat.pow_le_pow_right ht.prime.pos h2
      have hp_lt : p < p ^ a := by
        calc p = p * 1 := by simp
          _ < p * p := Nat.mul_lt_mul_of_pos_left ht.prime.one_lt ht.prime.pos
          _ = p ^ 2 := (pow_two p).symm
          _ ≤ p ^ a := hp2
      have hdvd : m * p ∣ n := by
        rw [ht.eq_mul]; simpa using mul_dvd_mul_left m (pow_dvd_pow p ht.exp)
      have hdef' := sigma_deficient P.primitive hdvd (by
        rw [ht.eq_mul]; exact Nat.mul_lt_mul_of_pos_left hp_lt (h.m_pos P))
      have hs : sigma 1 (m * p) = T * (p + 1) := by
        simpa [powSum] using h.sigma_mul_head 1
      rw [hs] at hdef'
      have heq := congrArg (p * ·) hge
      have hsg : T < p * g := by linarith only [hdef', heq]
      have hpEq : T / g + 1 = p := by
        apply le_antisymm ((Nat.div_lt_iff_lt_mul hg).mpr hsg)
        have hh : (p - 1) * g ≤ T := by
          have hh : (p - 1) * g + g = p * g := by
            rw [← Nat.add_one_mul, Nat.sub_add_cancel ht.prime.pos]
          omega
        have hh := (Nat.le_div_iff_mul_le hg).mpr hh
        omega
      have hsz : m * p * p < LIMIT := by
        have hle : m * p ^ 2 ≤ n := ht.eq_mul ▸ Nat.mul_le_mul_left _ hp2
        simpa [pow_two, mul_assoc] using hle.trans_lt P.size
      have hpow := hh.2
      change (if (T / g + 1 < lo || 2 * m ≤ (T / g + 1) * g ||
          LIMIT ≤ m * (T / g + 1) * (T / g + 1)) then true
        else if !isPrimeB (T / g + 1) then true else checkPowers m T (T / g + 1) 20 2) = true at hpow
      rw [hpEq] at hpow
      simp [not_lt.mpr hlo, not_le.mpr htail, not_le.mpr hsz, isPrimeB_of_prime ht.prime] at hpow
      exact checkPowers_sound ht P.size h2 hpow

set_option maxHeartbeats 1000000 in
lemma checkTail_sound {holes : List ℕ} {n : ℕ} (P : Problem n) :
    ∀ {ps m lo done}, Rest n m ps → 2 ≤ lo → (∀ p ∈ ps, lo ≤ p) → Dense m →
      (done = true → ExcessAdmissible holes n) →
      checkTail holes ps.length done lo m (sigma 1 m) = true →
      Dense n ∧ ExcessAdmissible holes n
  | [], m, _, done, h, _, _, hm, hd, hc => by
    have he : n = m := by simpa [numProd] using h.eq_mul
    exact ⟨he ▸ hm, hd hc⟩
  | [p], m, lo, done, h, hlo0, hlo, hm, hd, hc => by
    have hdef := h.deficient P (by simp)
    have hdead : ¬ dead 1 lo m (sigma 1 m) = true :=
      fun hh => dead_sound P h hlo0 hlo hh
    rw [List.length_cons, List.length_nil, checkTail] at hc
    have hb : ¬ (decide (2 * m ≤ sigma 1 m) || dead 1 lo m (sigma 1 m)) = true := by
      simp [not_le.mpr hdef, hdead]
    rw [if_neg hb] at hc
    by_cases hw : done = true ∧ 400000000000 ≤ m
    · exact ⟨h.dense_of_large P hm hw.2, hd hw.1⟩
    · rw [if_neg (by simpa only [Bool.and_eq_true, decide_eq_true_eq] using hw)] at hc
      exact checkLast_sound P h (hlo p (by simp)) hm hd hc
  | p :: q :: ps, m, lo, done, h, hlo0, hlo, hm, hd, hc => by
    let k := (p :: q :: ps).length
    let T := sigma 1 m
    let first := oddAtLeast (max lo (T / (2 * m - T) + 1))
    have hl₁ : lo ≤ first := (le_max_left _ _).trans (oddAtLeast_ge _)
    have hl₂ : first ≤ p := oddAtLeast_le
      (max_le (hlo p (by simp)) (h.cut_le P (by simp))) (h.odd p (by simp))
    have hdef := h.deficient P (by simp)
    have hdead : ¬ dead k first m T = true :=
      fun hh => dead_sound P h (hlo0.trans hl₁) (h.all_ge_head hl₂) hh
    let enough := done || skipExcess holes m T
    have hEnough : enough = true → ExcessAdmissible holes n := by
      intro he
      simp only [enough, Bool.or_eq_true] at he
      rcases he with h1 | h2
      · exact hd h1
      · exact skipExcess_sound P h h2
    rw [List.length_cons, List.length_cons, checkTail, if_neg (not_le.mpr hdef)] at hc
    change (if dead k first m T then true else _) = true at hc
    rw [if_neg hdead] at hc
    change (if enough && (decide (400000000000 ≤ m) || coverAhead k first m T)
      then true else _) = true at hc
    split at hc
    · rename_i htest
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at htest
      obtain ⟨he, hw | hw⟩ := htest
      · exact ⟨h.dense_of_large P hm hw, hEnough he⟩
      · exact ⟨coverAhead_sound P h hm hl₂ hw, hEnough he⟩
    · let test := fun z =>
        if !isPrimeB z then true else
          decide ((z + 1) * 198 ≤ 2 * m) &&
            scanPow (checkTail holes (q :: ps).length enough (z + 2)) z m T
              (oddNum (q :: ps).length (z + 2)) 20 z (z + 1)
      change scanOdd (fun z => dead k z m T) test 64 first
        ((scanCap k m T - first) / 2 + 1) = true at hc
      have hpI : ∃ i, p = first + 2 * i := by
        obtain ⟨a, ha⟩ := h.odd p (by simp)
        obtain ⟨b, hb⟩ := oddAtLeast_odd (max lo (T / (2 * m - T) + 1))
        exact ⟨a - b, by change first = 2 * b + 1 at hb; omega⟩
      obtain ⟨i, hi⟩ := hpI
      have hupper := h.head_upper P
      have hi' : i < (scanCap k m T - first) / 2 + 1 := by
        change p ≤ scanCap k m T at hupper
        omega
      have hpDead (z : ℕ) (hz₀ : first ≤ z) (hz : z ≤ first + 2 * i)
          (ht : dead k z m T = true) : False :=
        dead_sound P h ((hlo0.trans hl₁).trans hz₀) (h.all_ge_head (hi ▸ hz)) ht
      have ht := scanOdd_sound hi' hpDead hc
      rw [← hi] at ht
      have hp := h.prime p (by simp)
      simp only [test, isPrimeB_of_prime hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true, decide_eq_true_eq] at ht
      have hnext := h.lower_next (lo := p) le_rfl
      have hres := (h.push.tailBounds (by omega : 1 ≤ p + 2) hnext).1
      have hpw := scanPow_sound P h (by simp) hres (e := 1) (h.exp p (by simp))
        (by simpa [powSum] using ht.2)
      exact checkTail_sound P h.push (by omega) hnext
        (hm.liftPow hp (h.free p (by simp)) ht.1) hEnough hpw


-- Fifth-prime tail bounds for second prime 11.
def primesBetween (lo hi : ℕ) : List ℕ :=
  (List.range' lo (hi - lo)).filter fun p => decide p.Prime

lemma choices {p lo hi : ℕ} {ps : List ℕ} (hp : p.Prime)
    (hlo : lo ≤ p) (hhi : p < hi) (hps : primesBetween lo hi = ps) : p ∈ ps := by
  rw [← hps, primesBetween, List.mem_filter, decide_eq_true_eq, List.mem_range']
  exact ⟨⟨p - lo, by omega, by omega⟩, hp⟩

def primes17_149 : List ℕ :=
  [17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149]

lemma primes17_149_eq : primesBetween 17 150 = primes17_149 := by decide +kernel
lemma primes17_149_pw : primes17_149.Pairwise (· < ·) := by decide
lemma primes17_149_lt : ∀ q ∈ primes17_149, q < 150 := by decide

lemma geomSum_pred_mul {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    (∑ k ∈ Finset.range (e + 1), p ^ k) * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero => simp; omega
  | succ e ih =>
    rw [Finset.sum_range_succ, Nat.add_mul, Nat.add_right_comm, ih, pow_succ p (e + 1)]
    calc p ^ (e + 1) + p ^ (e + 1) * (p - 1)
        = p ^ (e + 1) * ((p - 1) + 1) := by ring
      _ = p ^ (e + 1) * p := by congr 1; omega

lemma prime_pow_sigma_mul_pred_lt {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) * (p - 1) < p ^ e * p := by
  rw [sigma_one_apply_prime_pow hp]
  have hg := geomSum_pred_mul hp.one_lt.le e
  rw [pow_succ] at hg
  omega

def CoveredPrimes (lo : ℕ) (L : List ℕ) : Prop :=
  L.Pairwise (· < ·) ∧ (∀ q ∈ L, lo ≤ q ∧ q < 150) ∧ (∀ p, lo ≤ p → p < 150 → p.Prime → p ∈ L)

lemma coveredPrimes_filter {lo : ℕ} (h17 : 17 ≤ lo) :
    CoveredPrimes lo (primes17_149.filter (decide <| lo ≤ ·)) := by
  refine ⟨primes17_149_pw.filter _, ?_, ?_⟩
  · intro q hq
    simp only [List.mem_filter, decide_eq_true_eq] at hq
    exact ⟨hq.2, primes17_149_lt q hq.1⟩
  · intro p hlo hhi hp
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨choices hp (h17.trans hlo) hhi primes17_149_eq, hlo⟩

lemma forall₂_take_le {L : List ℕ} :
    ∀ {lo : ℕ} {tail : List ℕ},
      CoveredPrimes lo L →
      tail.Pairwise (· < ·) →
      (∀ p ∈ tail, lo ≤ p ∧ p.Prime) →
      tail.length ≤ L.length →
      List.Forall₂ (· ≤ ·) (L.take tail.length) tail := by
  induction L with
  | nil =>
    intro lo tail _ _ _ hlen
    cases tail with
    | nil => simp
    | cons p tail' => simp at hlen
  | cons q L' ih =>
    intro lo tail hcov htail_pw htail_pr hlen
    cases tail with
    | nil => simp
    | cons p tail' =>
      obtain ⟨hL_pw, hL_bnd, hL_mem⟩ := hcov
      have htail'_pw := (List.pairwise_cons.mp htail_pw).2
      have hqp : q ≤ p := by
        by_contra! hpq
        have hp_lo : lo ≤ p := (htail_pr p (by simp)).1
        have hp_lt : p < 150 := hpq.trans (hL_bnd q (by simp)).2
        have hp_in : p ∈ q :: L' := hL_mem p hp_lo hp_lt (htail_pr p (by simp)).2
        rcases List.mem_cons.mp hp_in with rfl | hp_in'
        · exact hpq.ne rfl
        · have := (List.pairwise_cons.mp hL_pw).1 p hp_in'
          omega
      have hcov' : CoveredPrimes (q + 1) L' := by
        have hqL' := List.pairwise_cons.mp hL_pw
        refine ⟨hqL'.2, ?_, ?_⟩
        · intro x hx
          exact ⟨hqL'.1 x hx, (hL_bnd x (by simp [hx])).2⟩
        · intro r hr_lo hr_lt hr_p
          have hr_in := hL_mem r ((hL_bnd q (by simp)).1.trans (Nat.le_of_lt hr_lo)) hr_lt hr_p
          rcases List.mem_cons.mp hr_in with rfl | hr_in'
          · omega
          · exact hr_in'
      have ih_rec := ih (lo := q + 1) (tail := tail') hcov' htail'_pw
        (fun x hx => ⟨by have := (List.pairwise_cons.mp htail_pw).1 x hx; omega,
          (htail_pr x (by simp [hx])).2⟩)
        (by simpa using hlen)
      simpa [List.take_succ_cons] using List.Forall₂.cons hqp ih_rec

lemma prod_forall₂_le {qs tail : List ℕ} (h : List.Forall₂ (· ≤ ·) qs tail)
    (hq2 : ∀ q ∈ qs, 2 ≤ q) :
    tail.prod * (qs.map (· - 1)).prod ≤ qs.prod * (tail.map (· - 1)).prod := by
  induction h with
  | nil => simp
  | @cons q p qs tail hqp _ ih =>
    have hq : 2 ≤ q := hq2 q (by simp)
    have ih' := ih (fun x hx => hq2 x (by simp [hx]))
    have h1 : p * (q - 1) ≤ q * (p - 1) := by
      have hp1 : p * (q - 1) + p = p * q := by
        calc p * (q - 1) + p = p * ((q - 1) + 1) := by ring
          _ = p * q := by congr 1; omega
      have hq1 : q * (p - 1) + q = q * p := by
        calc q * (p - 1) + q = q * ((p - 1) + 1) := by ring
          _ = q * p := by congr 1; omega
      have hcomm : p * q = q * p := Nat.mul_comm p q
      omega
    simp only [List.map_cons, List.prod_cons]
    calc p * tail.prod * ((q - 1) * (qs.map (· - 1)).prod)
        = (p * (q - 1)) * (tail.prod * (qs.map (· - 1)).prod) := by ring
      _ ≤ (q * (p - 1)) * (qs.prod * (tail.map (· - 1)).prod) := Nat.mul_le_mul h1 ih'
      _ = q * qs.prod * ((p - 1) * (tail.map (· - 1)).prod) := by ring

lemma sigProd_mul_pred_le {n : ℕ} {ps : List ℕ} (hp : ∀ p ∈ ps, p.Prime) :
    sigProd n ps * (ps.map (· - 1)).prod ≤ numProd n ps * ps.prod := by
  induction ps with
  | nil => simp [sigProd, numProd]
  | cons p ps ih =>
    simp only [sigProd, numProd, List.map_cons, List.prod_cons]
    have hp1 := prime_pow_sigma_mul_pred_lt (hp p (by simp)) (n.factorization p)
    have ih' := ih (fun q hq => hp q (by simp [hq]))
    calc sigma 1 (p ^ n.factorization p) * sigProd n ps *
           ((p - 1) * (ps.map (· - 1)).prod)
        = (sigma 1 (p ^ n.factorization p) * (p - 1)) *
            (sigProd n ps * (ps.map (· - 1)).prod) := by ring
      _ ≤ (p ^ n.factorization p * p) * (numProd n ps * ps.prod) :=
          Nat.mul_le_mul hp1.le ih'
      _ = p ^ n.factorization p * numProd n ps * (p * ps.prod) := by ring

lemma three_ratio_two {n : ℕ} (h : Nat.factorization n 3 = 2) :
    sigma 1 (3 ^ n.factorization 3) * 9 ≤ 3 ^ n.factorization 3 * 13 := by
  rw [h]; decide

lemma three_ratio_three {n : ℕ} (h : Nat.factorization n 3 = 3) :
    sigma 1 (3 ^ n.factorization 3) * 27 ≤ 3 ^ n.factorization 3 * 40 := by
  rw [h]; decide

lemma three_ratio_any (n : ℕ) :
    sigma 1 (3 ^ n.factorization 3) * 2 ≤ 3 ^ n.factorization 3 * 3 :=
  (prime_pow_sigma_mul_pred_lt Nat.prime_three _).le

def natRejectsTail (n3 d3 r s lo : ℕ) : Bool :=
  let tail := (primes17_149.filter (lo ≤ ·)).take 5
  tail.length == 5 &&
  n3 * 11 * r * s * tail.prod ≤ 2 * (d3 * 10 * (r - 1) * (s - 1) * (tail.map (· - 1)).prod)

lemma natRejectsTail_sound {n n3 d3 r s lo : ℕ} {tail : List ℕ}
    (ha : 2 * n < sigma 1 n)
    (hd3 : 0 < d3)
    (heq : n = 3 ^ n.factorization 3 * numProd n (11 :: r :: s :: tail))
    (hsig : sigma 1 n = sigma 1 (3 ^ n.factorization 3) * sigProd n (11 :: r :: s :: tail))
    (h3 : sigma 1 (3 ^ n.factorization 3) * d3 ≤ 3 ^ n.factorization 3 * n3)
    (hr : r.Prime) (hs : s.Prime) (hs17 : 17 ≤ s) (hlo : 17 ≤ lo)
    (htail_pw : tail.Pairwise (· < ·))
    (htail_pr : ∀ p ∈ tail, p.Prime)
    (htail_lo : ∀ p ∈ tail, lo ≤ p)
    (htail_len : tail.length = 5)
    (hcheck : natRejectsTail n3 d3 r s lo = true) : False := by
  simp only [natRejectsTail, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcheck
  obtain ⟨hlen, hle⟩ := hcheck
  set L := primes17_149.filter (decide <| lo ≤ ·)
  set qs := L.take 5
  have hcov := coveredPrimes_filter hlo
  have hlen_qs : tail.length ≤ L.length := by
    have : qs.length ≤ L.length := by simp [qs]
    omega
  have hf2 : List.Forall₂ (· ≤ ·) qs tail := by
    simpa [qs, htail_len] using forall₂_take_le hcov htail_pw
      (fun p hp => ⟨htail_lo p hp, htail_pr p hp⟩) hlen_qs
  have hq_mem : ∀ q ∈ qs, lo ≤ q := fun q hq =>
    (hcov.2.1 q (List.mem_of_mem_take hq)).1
  have hq2 : ∀ q ∈ qs, 2 ≤ q := fun q hq => by have := hq_mem q hq; omega
  have hqprod_le : tail.prod * (qs.map (· - 1)).prod ≤ qs.prod * (tail.map (· - 1)).prod :=
    prod_forall₂_le hf2 hq2
  have htail_pos : 0 < (tail.map (· - 1)).prod := by
    refine List.prod_pos fun x hx => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    have := htail_lo p hp
    omega
  have hqs_pos : 0 < (qs.map (· - 1)).prod := by
    refine List.prod_pos fun x hx => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    have := hq2 q hq
    omega
  have hr2 := hr.two_le
  have hs2 := hs.two_le
  have hr1 : 0 < r - 1 := by omega
  have hs1 : 0 < s - 1 := by omega
  have h11 : sigma 1 (11 ^ n.factorization 11) * 10 ≤ 11 ^ n.factorization 11 * 11 :=
    (prime_pow_sigma_mul_pred_lt (by decide : Nat.Prime 11) _).le
  have hrp : sigma 1 (r ^ n.factorization r) * (r - 1) ≤ r ^ n.factorization r * r :=
    (prime_pow_sigma_mul_pred_lt hr _).le
  have hsp : sigma 1 (s ^ n.factorization s) * (s - 1) ≤ s ^ n.factorization s * s :=
    (prime_pow_sigma_mul_pred_lt hs _).le
  have htail_sig : sigProd n tail * (tail.map (· - 1)).prod ≤ numProd n tail * tail.prod :=
    sigProd_mul_pred_le htail_pr
  have hsig_le : sigma 1 n * (d3 * 10 * (r - 1) * (s - 1) * (tail.map (· - 1)).prod) ≤
      n * (n3 * 11 * r * s * tail.prod) := by
    conv_lhs => rw [hsig]
    conv_rhs => rw [heq]
    simp only [sigProd, numProd, List.map_cons, List.prod_cons]
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h3 h11) hrp) hsp) htail_sig
    calc (sigma 1 (3 ^ n.factorization 3) *
            (sigma 1 (11 ^ n.factorization 11) *
              (sigma 1 (r ^ n.factorization r) *
                (sigma 1 (s ^ n.factorization s) * sigProd n tail)))) *
            (d3 * 10 * (r - 1) * (s - 1) * (tail.map (· - 1)).prod)
        = sigma 1 (3 ^ n.factorization 3) * d3 *
            (sigma 1 (11 ^ n.factorization 11) * 10) *
            (sigma 1 (r ^ n.factorization r) * (r - 1)) *
            (sigma 1 (s ^ n.factorization s) * (s - 1)) *
            (sigProd n tail * (tail.map (· - 1)).prod) := by ring
      _ ≤ 3 ^ n.factorization 3 * n3 * (11 ^ n.factorization 11 * 11) *
            (r ^ n.factorization r * r) * (s ^ n.factorization s * s) *
            (numProd n tail * tail.prod) := hmul
      _ = 3 ^ n.factorization 3 * (11 ^ n.factorization 11 *
            (r ^ n.factorization r * (s ^ n.factorization s * numProd n tail))) *
            (n3 * 11 * r * s * tail.prod) := by ring
  have hp_pos : 0 < d3 * 10 * (r - 1) * (s - 1) * (tail.map (· - 1)).prod := by
    positivity
  have hlt1 : 2 * n * (d3 * 10 * (r - 1) * (s - 1) * (tail.map (· - 1)).prod) <
      n * (n3 * 11 * r * s * tail.prod) :=
    (Nat.mul_lt_mul_right hp_pos).mpr ha |>.trans_le hsig_le
  have hlt2 : 2 * n * (d3 * 10 * (r - 1) * (s - 1) * (tail.map (· - 1)).prod) * (qs.map (· - 1)).prod <
      n * (n3 * 11 * r * s * qs.prod * (tail.map (· - 1)).prod) := by
    have := (Nat.mul_lt_mul_right hqs_pos).mpr hlt1
    have hbig : n * (n3 * 11 * r * s * tail.prod) * (qs.map (· - 1)).prod ≤
        n * (n3 * 11 * r * s * qs.prod * (tail.map (· - 1)).prod) := by
      have h_assoc1 : n * (n3 * 11 * r * s * tail.prod) * (qs.map (· - 1)).prod =
          (n * (n3 * 11 * r * s)) * (tail.prod * (qs.map (· - 1)).prod) := by ring
      have h_assoc2 : n * (n3 * 11 * r * s * qs.prod * (tail.map (· - 1)).prod) =
          (n * (n3 * 11 * r * s)) * (qs.prod * (tail.map (· - 1)).prod) := by ring
      rw [h_assoc1, h_assoc2]
      exact Nat.mul_le_mul_left _ hqprod_le
    exact this.trans_le hbig
  have hlt3 : 2 * (d3 * 10 * (r - 1) * (s - 1) * (qs.map (· - 1)).prod) * (n * (tail.map (· - 1)).prod) <
      (n3 * 11 * r * s * qs.prod) * (n * (tail.map (· - 1)).prod) := by
    have ha1 : 2 * (d3 * 10 * (r - 1) * (s - 1) * (qs.map (· - 1)).prod) * (n * (tail.map (· - 1)).prod) =
        2 * n * (d3 * 10 * (r - 1) * (s - 1) * (tail.map (· - 1)).prod) * (qs.map (· - 1)).prod := by ring
    have ha2 : (n3 * 11 * r * s * qs.prod) * (n * (tail.map (· - 1)).prod) =
        n * (n3 * 11 * r * s * qs.prod * (tail.map (· - 1)).prod) := by ring
    rw [ha1, ha2]
    exact hlt2
  have hlt4 := Nat.lt_of_mul_lt_mul_right hlt3
  omega

def tCap11 (r s e : ℕ) : ℕ :=
  match r, s with
  | 13, 17 => if e = 1 then 19 else if e = 2 then 43 else if e = 3 then 71 else 83
  | 13, 19 => if e = 1 then 0 else if e = 2 then 43 else if e = 3 then 61 else 73
  | 13, 23 => if e = 1 then 0 else if e = 2 then 41 else if e = 3 then 53 else 61
  | 13, 29 => if e = 1 then 0 else if e = 2 then 37 else if e = 3 then 43 else 53
  | 13, 31 => if e = 1 then 0 else if e = 2 then 0 else if e = 3 then 43 else 53
  | 13, 37 => if e = 1 then 0 else if e = 2 then 0 else if e = 3 then 43 else 47
  | 13, 41 => if e = 1 then 0 else if e = 2 then 0 else if e = 3 then 0 else 47
  | 13, 43 => if e = 1 then 0 else if e = 2 then 0 else if e = 3 then 0 else 47
  | 17, 19 => if e = 1 then 0 else if e = 2 then 37 else if e = 3 then 43 else 53
  | 17, 23 => if e = 1 then 0 else if e = 2 then 31 else if e = 3 then 41 else 47
  | 17, 29 => if e = 1 then 0 else if e = 2 then 0 else if e = 3 then 37 else 43
  | 17, 31 => if e = 1 then 0 else if e = 2 then 0 else if e = 3 then 37 else 41
  | 17, 37 => if e = 1 then 0 else if e = 2 then 0 else if e = 3 then 0 else 41
  | 19, 23 => if e = 1 then 0 else if e = 2 then 29 else if e = 3 then 37 else 43
  | 19, 29 => if e = 1 then 0 else if e = 2 then 0 else if e = 3 then 37 else 41
  | 19, 31 => if e = 1 then 0 else if e = 2 then 0 else if e = 3 then 0 else 41
  | 23, 29 => if e = 1 then 0 else if e = 2 then 0 else if e = 3 then 31 else 37
  | 23, 31 => if e = 1 then 0 else if e = 2 then 0 else if e = 3 then 0 else 37
  | _, _ => 0

def sCap11 (r a : ℕ) : ℕ :=
  if a = 1 then if r = 13 then 17 else 0
  else if a = 2 then if r = 13 then 29 else if r = 17 ∨ r = 19 then 23 else 0
  else if a = 3 then if r = 13 then 37 else if r = 17 then 31 else if r = 19 ∨ r = 23 then 29 else 0
  else if r = 13 then 43 else if r = 17 then 37 else if r = 19 ∨ r = 23 then 31 else 0

lemma sCap11_le43 {r a : ℕ} (ha1 : a ≠ 1) (hr : r = 13 ∨ r = 17 ∨ r = 19 ∨ r = 23) :
    sCap11 r a ≤ 43 := by
  have h1 : a = 2 ∨ a = 3 ∨ (a ≠ 1 ∧ a ≠ 2 ∧ a ≠ 3) := by omega
  rcases hr with rfl | rfl | rfl | rfl <;>
    rcases h1 with rfl | rfl | ⟨h1', h2', h3'⟩ <;>
    simp [sCap11, *]

lemma tCap11_eq_4 {r s a : ℕ} (ha1 : a ≠ 1) (ha2 : a ≠ 2) (ha3 : a ≠ 3) :
    tCap11 r s a = tCap11 r s 4 := by
  unfold tCap11
  split <;> simp [ha1, ha2, ha3]

lemma sCap11_eq_4 {r a : ℕ} (ha1 : a ≠ 1) (ha2 : a ≠ 2) (ha3 : a ≠ 3) :
    sCap11 r a = sCap11 r 4 := by
  simp [sCap11, ha1, ha2, ha3]

def natRejectCheckAll : Bool :=
  [(13, 9, 2), (40, 27, 3), (3, 2, 4)].all fun x =>
    [13, 17, 19, 23].all fun r =>
      [17, 19, 23, 29, 31, 37, 41, 43].all fun s =>
        !(decide (r < s) && decide (s ≤ sCap11 r x.2.2)) ||
          natRejectsTail x.1 x.2.1 r s (max (s + 1) (tCap11 r s x.2.2 + 1))

lemma natRejectCheckAll_true : natRejectCheckAll = true := by decide +kernel



lemma boundSixthEleven {n r s t : ℕ} {ps : List ℕ}
    (P : Problem n)
    (h : Rest n (3 ^ n.factorization 3) (11 :: r :: s :: t :: ps))
    (hlen : ps.length = 4)
    (hr : r.Prime) (hs : s.Prime) (hrs : r < s)
    (hrCases : r = 13 ∨ r = 17 ∨ r = 19 ∨ r = 23)
    (hsle : s ≤ (if n.factorization 3 = 1 then
        if r = 13 then 17 else 0
      else if n.factorization 3 = 2 then
        if r = 13 then 29 else if r = 17 ∨ r = 19 then 23 else 0
      else if n.factorization 3 = 3 then
        if r = 13 then 37 else if r = 17 then 31 else if r = 19 ∨ r = 23 then 29 else 0
      else
        if r = 13 then 43 else if r = 17 then 37 else if r = 19 ∨ r = 23 then 31 else 0))
    (he1 : n.factorization 3 = 1 → r = 13 ∧ s = 17 ∧ t = 19) :
    t ≤ tCap11 r s (n.factorization 3) := by
  change s ≤ sCap11 r (n.factorization 3) at hsle
  by_cases h1 : n.factorization 3 = 1
  · obtain ⟨rfl, rfl, rfl⟩ := he1 h1
    simp [tCap11, h1]
  have hrMem : r ∈ ([13, 17, 19, 23] : List ℕ) := by simpa [List.mem_cons] using hrCases
  have hsle43 : s ≤ 43 := hsle.trans (sCap11_le43 h1 hrCases)
  have hsMem := choices hs (lo := 14) (hi := 44) (ps := [17, 19, 23, 29, 31, 37, 41, 43])
    (by rcases hrCases with rfl | rfl | rfl | rfl <;> omega) (by omega) (by decide +kernel)
  have hs17 : 17 ≤ s :=
    of_decide_eq_true (List.all_eq_true.mp (by decide : ([17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun x => decide (17 ≤ x)) = true) s hsMem)
  have htail_inst := h.push.push.push
  have hst : s < t := (List.pairwise_cons.mp h.push.push.sorted).1 t (by simp)
  have htail_pw : (t :: ps).Pairwise (· < ·) := htail_inst.sorted
  have htail_pr : ∀ p ∈ (t :: ps), p.Prime := htail_inst.prime
  have htail_len : (t :: ps).length = 5 := by simp [hlen]
  have fifth {n3 d3 u : ℕ} (hd3 : 0 < d3)
      (h3 : sigma 1 (3 ^ n.factorization 3) * d3 ≤ 3 ^ n.factorization 3 * n3)
      (hcheck : natRejectsTail n3 d3 r s (max (s + 1) (u + 1)) = true) : t ≤ u := by
    by_contra! hut
    have hlo17 : 17 ≤ max (s + 1) (u + 1) := by omega
    have htail_lo : ∀ p ∈ (t :: ps), max (s + 1) (u + 1) ≤ p := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact max_le (by omega) (by omega)
      · have htp := (List.pairwise_cons.mp htail_pw).1 p hp'
        exact max_le (by omega) (by omega)
    exact natRejectsTail_sound P.abund hd3 h.eq_mul h.sigma_eq h3 hr hs hs17 hlo17
      htail_pw htail_pr htail_lo htail_len hcheck
  have check_of {n3 d3 a : ℕ}
      (haMem : (n3, d3, a) ∈ ([(13, 9, 2), (40, 27, 3), (3, 2, 4)] : List (ℕ × ℕ × ℕ)))
      (hsCap : s ≤ sCap11 r a) :
      natRejectsTail n3 d3 r s (max (s + 1) (tCap11 r s a + 1)) = true := by
    have hA := List.all_eq_true.mp natRejectCheckAll_true (n3, d3, a) haMem
    have hR := List.all_eq_true.mp hA r hrMem
    have hS := List.all_eq_true.mp hR s hsMem
    have hcond : (decide (r < s) && decide (s ≤ sCap11 r a)) = true := by simp [hrs, hsCap]
    rw [hcond, Bool.not_true, Bool.false_or] at hS
    exact hS
  by_cases h2 : n.factorization 3 = 2
  · rw [h2] at hsle ⊢
    exact fifth (n3 := 13) (d3 := 9) (by omega) (three_ratio_two h2) (check_of (by simp) hsle)
  · by_cases h3 : n.factorization 3 = 3
    · rw [h3] at hsle ⊢
      exact fifth (n3 := 40) (d3 := 27) (by omega) (three_ratio_three h3) (check_of (by simp) hsle)
    · rw [tCap11_eq_4 h1 h2 h3]
      rw [sCap11_eq_4 h1 h2 h3] at hsle
      exact fifth (n3 := 3) (d3 := 2) (by omega) (three_ratio_any n) (check_of (by simp) hsle)

structure Core where
  q : ℕ
  r : ℕ
  s : ℕ
  t : ℕ
deriving DecidableEq

def Core.primes (c : Core) : List ℕ := [c.q, c.r, c.s, c.t]

def Core.minExp (c : Core) : ℕ :=
  if c.r = 13 ∧ c.s = 17 ∧ c.t = 19 then 1
  else if c.t ≤ tCap11 c.r c.s 2 then 2
  else if c.t ≤ tCap11 c.r c.s 3 then 3
  else 4

def Core.maxExp (_ : Core) : ℕ := 21

def cores : List Core :=
  [
    ⟨11, 13, 17, 19⟩,
    ⟨11, 13, 17, 23⟩,
    ⟨11, 13, 17, 29⟩,
    ⟨11, 13, 17, 31⟩,
    ⟨11, 13, 17, 37⟩,
    ⟨11, 13, 17, 41⟩,
    ⟨11, 13, 17, 43⟩,
    ⟨11, 13, 17, 47⟩,
    ⟨11, 13, 17, 53⟩,
    ⟨11, 13, 17, 59⟩,
    ⟨11, 13, 17, 61⟩,
    ⟨11, 13, 17, 67⟩,
    ⟨11, 13, 17, 71⟩,
    ⟨11, 13, 17, 73⟩,
    ⟨11, 13, 17, 79⟩,
    ⟨11, 13, 17, 83⟩,
    ⟨11, 13, 19, 23⟩,
    ⟨11, 13, 19, 29⟩,
    ⟨11, 13, 19, 31⟩,
    ⟨11, 13, 19, 37⟩,
    ⟨11, 13, 19, 41⟩,
    ⟨11, 13, 19, 43⟩,
    ⟨11, 13, 19, 47⟩,
    ⟨11, 13, 19, 53⟩,
    ⟨11, 13, 19, 59⟩,
    ⟨11, 13, 19, 61⟩,
    ⟨11, 13, 19, 67⟩,
    ⟨11, 13, 19, 71⟩,
    ⟨11, 13, 19, 73⟩,
    ⟨11, 13, 23, 29⟩,
    ⟨11, 13, 23, 31⟩,
    ⟨11, 13, 23, 37⟩,
    ⟨11, 13, 23, 41⟩,
    ⟨11, 13, 23, 43⟩,
    ⟨11, 13, 23, 47⟩,
    ⟨11, 13, 23, 53⟩,
    ⟨11, 13, 23, 59⟩,
    ⟨11, 13, 23, 61⟩,
    ⟨11, 13, 29, 31⟩,
    ⟨11, 13, 29, 37⟩,
    ⟨11, 13, 29, 41⟩,
    ⟨11, 13, 29, 43⟩,
    ⟨11, 13, 29, 47⟩,
    ⟨11, 13, 29, 53⟩,
    ⟨11, 13, 31, 37⟩,
    ⟨11, 13, 31, 41⟩,
    ⟨11, 13, 31, 43⟩,
    ⟨11, 13, 31, 47⟩,
    ⟨11, 13, 31, 53⟩,
    ⟨11, 13, 37, 41⟩,
    ⟨11, 13, 37, 43⟩,
    ⟨11, 13, 37, 47⟩,
    ⟨11, 13, 41, 43⟩,
    ⟨11, 13, 41, 47⟩,
    ⟨11, 13, 43, 47⟩,
    ⟨11, 17, 19, 23⟩,
    ⟨11, 17, 19, 29⟩,
    ⟨11, 17, 19, 31⟩,
    ⟨11, 17, 19, 37⟩,
    ⟨11, 17, 19, 41⟩,
    ⟨11, 17, 19, 43⟩,
    ⟨11, 17, 19, 47⟩,
    ⟨11, 17, 19, 53⟩,
    ⟨11, 17, 23, 29⟩,
    ⟨11, 17, 23, 31⟩,
    ⟨11, 17, 23, 37⟩,
    ⟨11, 17, 23, 41⟩,
    ⟨11, 17, 23, 43⟩,
    ⟨11, 17, 23, 47⟩,
    ⟨11, 17, 29, 31⟩,
    ⟨11, 17, 29, 37⟩,
    ⟨11, 17, 29, 41⟩,
    ⟨11, 17, 29, 43⟩,
    ⟨11, 17, 31, 37⟩,
    ⟨11, 17, 31, 41⟩,
    ⟨11, 17, 37, 41⟩,
    ⟨11, 19, 23, 29⟩,
    ⟨11, 19, 23, 31⟩,
    ⟨11, 19, 23, 37⟩,
    ⟨11, 19, 23, 41⟩,
    ⟨11, 19, 23, 43⟩,
    ⟨11, 19, 29, 31⟩,
    ⟨11, 19, 29, 37⟩,
    ⟨11, 19, 29, 41⟩,
    ⟨11, 19, 31, 37⟩,
    ⟨11, 19, 31, 41⟩,
    ⟨11, 23, 29, 31⟩,
    ⟨11, 23, 29, 37⟩,
    ⟨11, 23, 31, 37⟩]

def holesAt : Core → List ℕ
  | ⟨11, 13, 17, 19⟩ => [2, 5, 6, 7, 8, 9, 10, 26, 38]
  | ⟨11, 13, 17, 23⟩ => [2, 5, 6, 7, 8, 19]
  | ⟨11, 13, 17, 29⟩ => [2, 5, 6, 7, 8, 19, 35]
  | ⟨11, 13, 17, 31⟩ => [2, 5, 6, 7, 8, 19]
  | ⟨11, 13, 17, 37⟩ => [2, 5, 6, 7, 8, 19, 35]
  | ⟨11, 13, 17, 41⟩ => [2, 5, 6, 7, 8, 19, 35]
  | ⟨11, 13, 17, 43⟩ => [2, 5, 6, 7, 8, 19, 35]
  | ⟨11, 13, 17, 47⟩ => [2, 5, 6, 7, 8, 19, 35]
  | ⟨11, 13, 17, 53⟩ => [2, 5, 6, 7, 8, 19, 35]
  | ⟨11, 13, 17, 59⟩ => [2, 5, 6, 7, 8, 19, 35]
  | ⟨11, 13, 17, 61⟩ => [2, 5, 6, 7, 8, 19, 35]
  | ⟨11, 13, 17, 67⟩ => [2, 5, 6, 7, 8, 19, 35]
  | ⟨11, 13, 17, 71⟩ => [2, 5, 6, 7, 8, 19, 35]
  | ⟨11, 13, 17, 73⟩ => [2, 5, 6, 7, 8, 19, 35]
  | ⟨11, 13, 17, 79⟩ => [2, 5, 6, 7, 8, 19, 35]
  | ⟨11, 13, 17, 83⟩ => [2, 5, 6, 7, 8, 19, 35]
  | ⟨11, 13, 19, 23⟩ => [2, 5, 6, 7, 8, 18]
  | ⟨11, 13, 19, 29⟩ => [2, 5, 6, 7, 8, 18]
  | ⟨11, 13, 19, 31⟩ => [2, 5, 6, 7, 8, 18, 38]
  | ⟨11, 13, 19, 37⟩ => [2, 5, 6, 7, 8, 18]
  | ⟨11, 13, 19, 41⟩ => [2, 5, 6, 7, 8, 18, 38]
  | ⟨11, 13, 19, 43⟩ => [2, 5, 6, 7, 8, 18, 38]
  | ⟨11, 13, 19, 47⟩ => [2, 5, 6, 7, 8, 18]
  | ⟨11, 13, 19, 53⟩ => [2, 5, 6, 7, 8, 18]
  | ⟨11, 13, 19, 59⟩ => [2, 5, 6, 7, 8, 18]
  | ⟨11, 13, 19, 61⟩ => [2, 5, 6, 7, 8, 18]
  | ⟨11, 13, 19, 67⟩ => [2, 5, 6, 7, 8, 18]
  | ⟨11, 13, 19, 71⟩ => [2, 5, 6, 7, 8, 18]
  | ⟨11, 13, 19, 73⟩ => [2, 5, 6, 7, 8, 18]
  | ⟨11, 13, 23, 29⟩ => [2, 5, 6, 7, 8, 18, 19, 31]
  | ⟨11, 13, 23, 31⟩ => [2, 5, 6, 7, 8, 18, 19, 29, 30]
  | ⟨11, 13, 23, 37⟩ => [2, 5, 6, 7, 8, 18, 19, 29, 30, 31]
  | ⟨11, 13, 23, 41⟩ => [2, 5, 6, 7, 8, 18, 19, 29, 30, 31]
  | ⟨11, 13, 23, 43⟩ => [2, 5, 6, 7, 8, 18, 19, 29]
  | ⟨11, 13, 23, 47⟩ => [2, 5, 6, 7, 8, 18, 19, 29]
  | ⟨11, 13, 23, 53⟩ => [2, 5, 6, 7, 8, 18, 19, 29]
  | ⟨11, 13, 23, 59⟩ => [2, 5, 6, 7, 8, 18, 19, 29]
  | ⟨11, 13, 23, 61⟩ => [2, 5, 6, 7, 8, 18, 19, 29]
  | ⟨11, 13, 29, 31⟩ => [2, 5, 6, 7, 8, 18, 19]
  | ⟨11, 13, 29, 37⟩ => [2, 5, 6, 7, 8, 18, 19, 31, 35]
  | ⟨11, 13, 29, 41⟩ => [2, 5, 6, 7, 8, 18, 19, 35]
  | ⟨11, 13, 29, 43⟩ => [2, 5, 6, 7, 8, 18, 19, 35]
  | ⟨11, 13, 29, 47⟩ => [2, 5, 6, 7, 8, 18, 19, 35]
  | ⟨11, 13, 29, 53⟩ => [2, 5, 6, 7, 8, 18, 19, 35]
  | ⟨11, 13, 31, 37⟩ => [2, 5, 6, 7, 8, 18, 19, 29]
  | ⟨11, 13, 31, 41⟩ => [2, 5, 6, 7, 8, 18, 19, 29]
  | ⟨11, 13, 31, 43⟩ => [2, 5, 6, 7, 8, 18, 19, 29]
  | ⟨11, 13, 31, 47⟩ => [2, 5, 6, 7, 8, 18, 19, 29]
  | ⟨11, 13, 31, 53⟩ => [2, 5, 6, 7, 8, 18, 19, 29]
  | ⟨11, 13, 37, 41⟩ => [2, 5, 6, 7, 8, 18, 19, 29, 32, 35]
  | ⟨11, 13, 37, 43⟩ => [2, 5, 6, 7, 8, 18, 19, 29, 32, 35]
  | ⟨11, 13, 37, 47⟩ => [2, 5, 6, 7, 8, 18, 19, 29, 32, 35]
  | ⟨11, 13, 41, 43⟩ => [2, 5, 6, 7, 8, 18, 19, 29, 32, 35]
  | ⟨11, 13, 41, 47⟩ => [2, 5, 6, 7, 8, 18, 19, 29, 32, 35]
  | ⟨11, 13, 43, 47⟩ => [2, 5, 6, 7, 8, 18, 19, 29, 32, 35]
  | ⟨11, 17, 19, 23⟩ => [2, 5, 6, 7, 8, 16, 25]
  | ⟨11, 17, 19, 29⟩ => [2, 5, 6, 7, 8, 16, 25, 35]
  | ⟨11, 17, 19, 31⟩ => [2, 5, 6, 7, 8, 16, 25]
  | ⟨11, 17, 19, 37⟩ => [2, 5, 6, 7, 8, 16, 25, 35]
  | ⟨11, 17, 19, 41⟩ => [2, 5, 6, 7, 8, 16, 25, 35]
  | ⟨11, 17, 19, 43⟩ => [2, 5, 6, 7, 8, 16, 25, 35]
  | ⟨11, 17, 19, 47⟩ => [2, 5, 6, 7, 8, 16, 25, 35]
  | ⟨11, 17, 19, 53⟩ => [2, 5, 6, 7, 8, 16, 25, 35]
  | ⟨11, 17, 23, 29⟩ => [2, 5, 6, 7, 8, 16, 19, 22, 25]
  | ⟨11, 17, 23, 31⟩ => [2, 5, 6, 7, 8, 16, 19, 22, 25, 39]
  | ⟨11, 17, 23, 37⟩ => [2, 5, 6, 7, 8, 16, 19, 22, 25]
  | ⟨11, 17, 23, 41⟩ => [2, 5, 6, 7, 8, 16, 19, 22, 25]
  | ⟨11, 17, 23, 43⟩ => [2, 5, 6, 7, 8, 16, 19, 22, 25]
  | ⟨11, 17, 23, 47⟩ => [2, 5, 6, 7, 8, 16, 19, 22, 25]
  | ⟨11, 17, 29, 31⟩ => [2, 5, 6, 7, 8, 16, 19, 22, 25]
  | ⟨11, 17, 29, 37⟩ => [2, 5, 6, 7, 8, 16, 19, 22, 25, 35]
  | ⟨11, 17, 29, 41⟩ => [2, 5, 6, 7, 8, 16, 19, 22, 25, 35]
  | ⟨11, 17, 29, 43⟩ => [2, 5, 6, 7, 8, 16, 19, 22, 25, 35]
  | ⟨11, 17, 31, 37⟩ => [2, 5, 6, 7, 8, 16, 19, 22, 25]
  | ⟨11, 17, 31, 41⟩ => [2, 5, 6, 7, 8, 16, 19, 22, 25]
  | ⟨11, 17, 37, 41⟩ => [2, 5, 6, 7, 8, 16, 19, 22, 25, 35]
  | ⟨11, 19, 23, 29⟩ => [2, 5, 6, 7, 8, 16, 17, 18, 25]
  | ⟨11, 19, 23, 31⟩ => [2, 5, 6, 7, 8, 16, 17, 18, 25]
  | ⟨11, 19, 23, 37⟩ => [2, 5, 6, 7, 8, 16, 17, 18, 25]
  | ⟨11, 19, 23, 41⟩ => [2, 5, 6, 7, 8, 16, 17, 18, 25]
  | ⟨11, 19, 23, 43⟩ => [2, 5, 6, 7, 8, 16, 17, 18, 25]
  | ⟨11, 19, 29, 31⟩ => [2, 5, 6, 7, 8, 16, 17, 18, 25, 26]
  | ⟨11, 19, 29, 37⟩ => [2, 5, 6, 7, 8, 16, 17, 18, 25, 26, 35]
  | ⟨11, 19, 29, 41⟩ => [2, 5, 6, 7, 8, 16, 17, 18, 25, 26, 35]
  | ⟨11, 19, 31, 37⟩ => [2, 5, 6, 7, 8, 16, 17, 18, 25, 26]
  | ⟨11, 19, 31, 41⟩ => [2, 5, 6, 7, 8, 16, 17, 18, 25, 26]
  | ⟨11, 23, 29, 31⟩ => [2, 5, 6, 7, 8, 16, 17, 18, 19, 22, 25]
  | ⟨11, 23, 29, 37⟩ => [2, 5, 6, 7, 8, 16, 17, 18, 19, 22, 25]
  | ⟨11, 23, 31, 37⟩ => [2, 5, 6, 7, 8, 16, 17, 18, 19, 22, 25, 29]
  | _ => []

def checkFixed (test : ℕ → ℕ → Bool) (B : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], m, T => test m T
  | p :: xs, m, T =>
    scanPow (checkFixed test B xs) p m T (xs.prod * B) 20 p (p + 1)

def checkCore (c : Core) (a : ℕ) : Bool :=
  checkFixed (checkTail (holesAt c) 4 false (c.t + 2))
    (oddNum 4 (c.t + 2)) c.primes (3 ^ a) (powSum 3 a)

lemma initialRest {n : ℕ} {ps : List ℕ} (P : Problem n) (ho : Odd n)
    (hs : n.primeFactors.sort = 3 :: ps) :
    Rest n (3 ^ n.factorization 3) ps := by
  have hsort : (3 :: ps).Pairwise (· < ·) :=
    hs ▸ List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort n.primeFactors)
  have hpair := List.pairwise_cons.mp hsort
  have hmem (p : ℕ) (hp : p ∈ ps) : p ∈ n.primeFactors := by
    rw [← Finset.mem_sort (r := (· ≤ ·)), hs]
    exact List.mem_cons_of_mem _ hp
  refine ⟨hpair.2, fun p hp => Nat.prime_of_mem_primeFactors (hmem p hp),
    fun p hp => ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors (hmem p hp)),
    fun p hp => (Nat.prime_of_mem_primeFactors (hmem p hp)).factorization_pos_of_dvd
      P.abundant.pos.ne' (Nat.dvd_of_mem_primeFactors (hmem p hp)),
    fun p hp hd => by
      have hpp := Nat.prime_of_mem_primeFactors (hmem p hp)
      have h' := (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_three).mp (hpp.dvd_of_dvd_pow hd)
      exact (hpair.1 p hp).ne h'.symm,
    by
      have he := Nat.prod_primeFactors_pow_factorization P.abundant.pos.ne'
      rw [← Finset.sort_toFinset n.primeFactors (· ≤ ·),
        List.prod_toFinset _ (Finset.sort_nodup n.primeFactors (· ≤ ·)), hs] at he
      exact he⟩

lemma Rest.pushList {n m : ℕ} {xs ps : List ℕ} (h : Rest n m (xs ++ ps)) :
    Rest n (m * numProd n xs) ps := by
  induction xs generalizing m with
  | nil => simpa [numProd] using h
  | cons p xs ih =>
    change Rest n m (p :: (xs ++ ps)) at h
    simpa only [numProd, List.map_cons, List.prod_cons, mul_assoc] using ih h.push

lemma prod_dvd_numProd (n : ℕ) {xs : List ℕ}
    (he : ∀ p ∈ xs, 1 ≤ n.factorization p) : xs.prod ∣ numProd n xs := by
  induction xs with
  | nil => simp [numProd]
  | cons p xs ih =>
    simp only [numProd, List.map_cons, List.prod_cons]
    exact Nat.mul_dvd_mul
      (by simpa only [pow_one] using pow_dvd_pow p (he p (by simp)))
      (ih fun q hq => he q (by simp [hq]))

lemma checkFixed_sound {n m B : ℕ} {xs ps : List ℕ} {test : ℕ → ℕ → Bool}
    (P : Problem n) (h : Rest n m (xs ++ ps)) (hne : ps ≠ [])
    (hB : B ≤ numProd n ps) (hc : checkFixed test B xs m (sigma 1 m) = true) :
    test (m * numProd n xs) (sigma 1 (m * numProd n xs)) = true := by
  induction xs generalizing m with
  | nil => simpa [checkFixed, numProd] using hc
  | cons p xs ih =>
    change Rest n m (p :: (xs ++ ps)) at h
    have hne' : xs ++ ps ≠ [] := by simp [hne]
    have hprime (q : ℕ) (hq : q ∈ xs) : q.Prime :=
      h.prime q (List.mem_cons_of_mem _ (List.mem_append_left _ hq))
    have hexp (q : ℕ) (hq : q ∈ xs) : 1 ≤ n.factorization q :=
      h.exp q (List.mem_cons_of_mem _ (List.mem_append_left _ hq))
    have hreserve : xs.prod * B ≤ numProd n (xs ++ ps) := by
      rw [numProd, List.map_append, List.prod_append]
      exact Nat.mul_le_mul (Nat.le_of_dvd (numProd_pos (n := n) hprime)
        (prod_dvd_numProd n hexp)) hB
    rw [checkFixed] at hc
    have hc' := scanPow_sound P h hne' hreserve (e := 1) (h.exp p (by simp)) (by
      simpa only [pow_one, powSum, one_mul] using hc)
    simpa only [numProd, List.map_cons, List.prod_cons, mul_assoc] using ih h.push hc'

lemma extendFixed {n m : ℕ} {A : Finset ℕ} {xs ps : List ℕ}
    (h : Rest n m (xs ++ ps)) (hsmall : ∀ d ∈ A, d ≤ 143)
    (hbound : ∀ p ∈ xs, p ≤ 83) (hm : Extendable A (m * xs.prod)) :
    Extendable A (m * numProd n xs) := by
  induction xs generalizing m with
  | nil => simpa [numProd] using hm
  | cons p xs ih =>
    change Rest n m (p :: (xs ++ ps)) at h
    have he := h.exp p (by simp)
    have hg := extend_pow (h.prime p (by simp)).pos (hbound p (by simp)) hsmall hm
      (n.factorization p - 1)
    have heq : m * (p :: xs).prod * p ^ (n.factorization p - 1) =
        (m * p ^ n.factorization p) * xs.prod := by
      rw [List.prod_cons, pow_eq_one_mul he]
      ac_rfl
    rw [heq] at hg
    simpa only [numProd, List.map_cons, List.prod_cons, mul_assoc] using
      ih h.push (fun q hq => hbound q (by simp [hq])) hg

lemma firstDense {n : ℕ} {c : Core} {ps : List ℕ}
    (h : Rest n (3 ^ n.factorization 3) (c.primes ++ ps))
    (hbound : ∀ p ∈ c.primes, p ≤ 83) (h3 : c.minExp ≤ n.factorization 3)
    (hc : checkBase c.minExp c.primes 10 = true ∨ checkBase c.minExp c.primes 11 = true) :
    Dense (3 ^ n.factorization 3 * numProd n c.primes) := by
  have hbase_ex : ∃ P : Finset ℕ, (∀ d ∈ P, d ≤ 143) ∧
      Covered P 66 ((∑ d ∈ P, d) - 66) ∧ Extendable P (baseNumber c.minExp c.primes) := by
    rcases hc with h10 | h11
    · exact baseSeed h10
    · exact baseSeed h11
  obtain ⟨A, hsmall, hcover, hbase⟩ := hbase_ex
  have hseed := extend_pow (p := 3) (by decide) (by decide) hsmall hbase
    (n.factorization 3 - c.minExp)
  have heq : baseNumber c.minExp c.primes * 3 ^ (n.factorization 3 - c.minExp) =
      3 ^ n.factorization 3 * c.primes.prod := by
    unfold baseNumber
    rw [mul_right_comm, ← pow_add, Nat.add_sub_of_le h3]
  exact (extendFixed h hsmall hbound (heq ▸ hseed)).dense hcover

def checkHoles (c : Core) : Bool :=
  let M := baseNumber c.minExp c.primes
  let ds := (baseDivs c.minExp c.primes).filter (· < 66)
  strictlyInc ds &&
    ds.all (fun x => M % x == 0 && decide (x < M)) &&
    (List.range' 1 65).all (fun x => decide (x ∈ holesAt c) || (subsetMask ds).testBit x)

lemma smallPseudo {n : ℕ} {c : Core} (P : Problem n) (hc : checkHoles c = true)
    (hd : baseNumber c.minExp c.primes ∣ n)
    (he : sigma 1 n - 2 * n < 66) (hmem : sigma 1 n - 2 * n ∉ holesAt c) :
    n.Pseudoperfect := by
  set M := baseNumber c.minExp c.primes with hM
  set ds := (baseDivs c.minExp c.primes).filter (· < 66) with hds
  let e := sigma 1 n - 2 * n
  have he₀ : 1 ≤ e := by have := P.abund; omega
  have her : e ∈ List.range' 1 65 := List.mem_range'_1.mpr ⟨he₀, he⟩
  simp only [checkHoles, ← hM, ← hds, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, beq_iff_eq] at hc
  have hbits := (hc.2 e her).resolve_left hmem
  obtain ⟨A, hA, hsum⟩ := subsetSum_of_testBit (strictlyInc_nodup hc.1.1) hbits
  refine pseudoperfect_of_excess_subset P.abundant (t := A) ?_ hsum
  intro x hx
  have hxx := hc.1.2 x (List.mem_toFinset.mp (hA hx))
  exact Nat.mem_properDivisors.mpr ⟨(Nat.dvd_of_mod_eq_zero hxx.1).trans hd,
    hxx.2.trans_le (Nat.le_of_dvd P.abundant.pos hd)⟩

set_option maxHeartbeats 1000000 in
lemma checkCore_sound {n : ℕ} {c : Core} {ps : List ℕ} (P : Problem n)
    (h : Rest n (3 ^ n.factorization 3) (c.primes ++ ps)) (hlen : ps.length = 4)
    (hbound : ∀ p ∈ c.primes, p ≤ 83)
    (h3 : c.minExp ≤ n.factorization 3) (h3pos : 1 ≤ n.factorization 3)
    (hb : checkBase c.minExp c.primes 10 = true ∨ checkBase c.minExp c.primes 11 = true)
    (hsum : checkHoles c = true)
    (hc : checkCore c (n.factorization 3) = true) : n.Pseudoperfect := by
  have hfront : Rest n (3 ^ n.factorization 3) (c.q :: c.r :: c.s :: c.t :: ps) := h
  have hlo := hfront.push.push.push.lower_next (lo := c.t) le_rfl
  have hRest := h.pushList
  have hB := (hRest.tailBounds (by omega : 1 ≤ c.t + 2) hlo).1
  have hne : ps ≠ [] := by intro he; simp [he] at hlen
  unfold checkCore at hc
  rw [powSum_eq_sigma Nat.prime_three] at hc
  have hB' : oddNum 4 (c.t + 2) ≤ numProd n ps := by simpa only [hlen] using hB
  have ht := checkFixed_sound P h hne hB' hc
  rw [← hlen] at ht
  obtain ⟨hD, hE⟩ := checkTail_sound P hRest (by omega) hlo (firstDense h hbound h3 hb) (by simp) ht
  rcases hE with he | he
  · exact hD.toPseudo P h3pos he
  · by_cases hlarge : 66 ≤ sigma 1 n - 2 * n
    · exact hD.toPseudo P h3pos hlarge
    · have hdiv : baseNumber c.minExp c.primes ∣ 3 ^ n.factorization 3 * numProd n c.primes :=
        Nat.mul_dvd_mul (pow_dvd_pow 3 h3)
          (prod_dvd_numProd n (fun p hp => h.exp p (List.mem_append_left _ hp)))
      exact smallPseudo P hsum (hdiv.trans hRest.m_dvd) (not_le.mp hlarge) he

lemma Core.minExp_le {c : Core} {a : ℕ} (h1 : 1 ≤ a) (ha1 : a = 1 → c.r = 13 ∧ c.s = 17 ∧ c.t = 19)
    (ht : c.t ≤ tCap11 c.r c.s a) : c.minExp ≤ a := by
  unfold Core.minExp
  by_cases hc : c.r = 13 ∧ c.s = 17 ∧ c.t = 19
  · rw [if_pos hc]; exact h1
  · rw [if_neg hc]
    have h2 : 2 ≤ a := by
      by_contra! hlt
      have ha1' : a = 1 := by omega
      exact hc (ha1 ha1')
    by_cases ha2 : a = 2
    · subst a; simp [ht]
    · by_cases ha3 : a = 3
      · subst a; split <;> decide
      · split
        · exact h2
        · split <;> omega

def tCap11_le83 : Bool :=
  [2, 3, 4].all fun a =>
    [13, 17, 19, 23].all fun r =>
      [17, 19, 23, 29, 31, 37, 41, 43].all fun s =>
        decide (tCap11 r s a ≤ 83)

lemma tCap11_le83_true : tCap11_le83 = true := by decide

def coreCheckAll : Bool :=
  [2, 3, 4].all fun a =>
    [13, 17, 19, 23].all fun r =>
      [17, 19, 23, 29, 31, 37, 41, 43].all fun s =>
        [19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83].all fun t =>
          !(decide (r < s) && decide (s < t) && decide (s ≤ sCap11 r a) && decide (t ≤ tCap11 r s a)) ||
          decide (⟨11, r, s, t⟩ ∈ cores)

lemma coreCheckAll_true : coreCheckAll = true := by decide +kernel

lemma core_mem {r s t a : ℕ} (hrs : r < s) (hst : s < t) (hsPrime : s.Prime) (hprime : t.Prime)
    (hr : r = 13 ∨ r = 17 ∨ r = 19 ∨ r = 23)
    (hs : s ≤ (if a = 1 then if r = 13 then 17 else 0
               else if a = 2 then if r = 13 then 29 else if r = 17 ∨ r = 19 then 23 else 0
               else if a = 3 then if r = 13 then 37 else if r = 17 then 31 else if r = 19 ∨ r = 23 then 29 else 0
               else if r = 13 then 43 else if r = 17 then 37 else if r = 19 ∨ r = 23 then 31 else 0))
    (ha1 : a = 1 → r = 13 ∧ s = 17 ∧ t = 19)
    (ht : t ≤ tCap11 r s a) : ⟨11, r, s, t⟩ ∈ cores := by
  change s ≤ sCap11 r a at hs
  by_cases ha1' : a = 1
  · obtain ⟨rfl, rfl, rfl⟩ := ha1 ha1'; decide
  have hrMem : r ∈ ([13, 17, 19, 23] : List ℕ) := by simpa [List.mem_cons] using hr
  have hs43 : s ≤ 43 := hs.trans (sCap11_le43 ha1' hr)
  have hsMem := choices hsPrime (lo := 14) (hi := 44) (ps := [17, 19, 23, 29, 31, 37, 41, 43])
    (by rcases hr with rfl | rfl | rfl | rfl <;> omega) (by omega) (by decide +kernel)
  have hs17 : 17 ≤ s :=
    of_decide_eq_true (List.all_eq_true.mp (by decide : ([17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun x => decide (17 ≤ x)) = true) s hsMem)
  have htCap_le : ∀ {k}, k ∈ ([2, 3, 4] : List ℕ) → tCap11 r s k ≤ 83 := fun hk => by
    have hA := List.all_eq_true.mp tCap11_le83_true _ hk
    have hR := List.all_eq_true.mp hA r hrMem
    have hS := List.all_eq_true.mp hR s hsMem
    exact of_decide_eq_true hS
  have check_at {k : ℕ} (hk : k ∈ ([2, 3, 4] : List ℕ)) (hsK : s ≤ sCap11 r k) (htK : t ≤ tCap11 r s k) :
      ⟨11, r, s, t⟩ ∈ cores := by
    have ht83 : t ≤ 83 := htK.trans (htCap_le hk)
    have htMem := choices hprime (lo := 18) (hi := 84)
      (ps := [19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83])
      (by omega) (by omega) (by decide +kernel)
    have hA := List.all_eq_true.mp coreCheckAll_true k hk
    have hR := List.all_eq_true.mp hA r hrMem
    have hS := List.all_eq_true.mp hR s hsMem
    have hT := List.all_eq_true.mp hS t htMem
    have hcond : (decide (r < s) && decide (s < t) && decide (s ≤ sCap11 r k) && decide (t ≤ tCap11 r s k)) = true := by
      simp [hrs, hst, hsK, htK]
    rw [hcond, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hT
    exact hT
  by_cases ha2' : a = 2
  · exact check_at (by simp) (ha2' ▸ hs) (ha2' ▸ ht)
  · by_cases ha3' : a = 3
    · exact check_at (by simp) (ha3' ▸ hs) (ha3' ▸ ht)
    · rw [sCap11_eq_4 ha1' ha2' ha3'] at hs
      rw [tCap11_eq_4 ha1' ha2' ha3'] at ht
      exact check_at (by simp) hs ht

def checkRow (c : Core) : Bool :=
  c.primes.all (fun p => decide (p ≤ 83)) &&
    (checkBase c.minExp c.primes 10 || checkBase c.minExp c.primes 11) &&
    checkHoles c &&
    (List.range' c.minExp (c.maxExp + 1 - c.minExp)).all (checkCore c)

lemma solution_of_rows (hRows : cores.all checkRow = true) :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R1.H3 := by
  intro n hn ho ha hprim hcard r s t ps hsort e h1 h21 hrle hsle he1
  let P : Problem n := ⟨hn, ha, hprim⟩
  let c : Core := ⟨11, r, s, t⟩
  have h := initialRest P ho hsort
  have hlen₀ : n.primeFactors.sort.length = 9 := by simpa using hcard
  rw [hsort] at hlen₀
  simp only [List.length_cons] at hlen₀
  have hlen : ps.length = 4 := by omega
  have h11r : 11 < r := (List.pairwise_cons.mp h.sorted).1 r (by simp)
  have hrs : r < s := (List.pairwise_cons.mp h.push.sorted).1 s (by simp)
  have hst : s < t := (List.pairwise_cons.mp h.push.push.sorted).1 t (by simp)
  have hrp := h.prime r (by simp)
  have hsp := h.prime s (by simp)
  have htp := h.prime t (by simp)
  have hrCases : r = 13 ∨ r = 17 ∨ r = 19 ∨ r = 23 := by
    have hm := choices hrp (lo := 12) (hi := 24) (ps := [13, 17, 19, 23])
      (by omega) (by omega) (by decide +kernel)
    simpa [List.mem_cons] using hm
  have hcap : t ≤ tCap11 r s (n.factorization 3) :=
    boundSixthEleven P h hlen hrp hsp hrs hrCases hsle he1
  have hc : c ∈ cores := core_mem hrs hst hsp htp hrCases hsle he1 hcap
  have hrow := List.all_eq_true.mp hRows c hc
  simp only [checkRow, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨⟨⟨hbnd, hbase⟩, hholes⟩, hrows⟩ := hrow
  have hmin : c.minExp ≤ n.factorization 3 := Core.minExp_le h1 he1 hcap
  have hmax : n.factorization 3 ≤ c.maxExp := h21
  have hae : n.factorization 3 ∈ List.range' c.minExp (c.maxExp + 1 - c.minExp) :=
    List.mem_range'_1.mpr ⟨hmin, by omega⟩
  exact checkCore_sound P h hlen hbnd hmin h1 hbase hholes (hrows _ hae)


set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_13_17_19 : checkRow ⟨11, 13, 17, 19⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_13_17_23 : checkRow ⟨11, 13, 17, 23⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_13_17_29 : checkRow ⟨11, 13, 17, 29⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_13_17_31 : checkRow ⟨11, 13, 17, 31⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_13_17_37 : checkRow ⟨11, 13, 17, 37⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_13_17_41 : checkRow ⟨11, 13, 17, 41⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_13_17_43 : checkRow ⟨11, 13, 17, 43⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_13_17_47 : checkRow ⟨11, 13, 17, 47⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_13_17_53 : checkRow ⟨11, 13, 17, 53⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_13_17_59 : checkRow ⟨11, 13, 17, 59⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_13_17_61 : checkRow ⟨11, 13, 17, 61⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_13_17_67 : checkRow ⟨11, 13, 17, 67⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_13_17_71 : checkRow ⟨11, 13, 17, 71⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_13_17_73 : checkRow ⟨11, 13, 17, 73⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_13_17_79 : checkRow ⟨11, 13, 17, 79⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_13_17_83 : checkRow ⟨11, 13, 17, 83⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_13_19_23 : checkRow ⟨11, 13, 19, 23⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_13_19_29 : checkRow ⟨11, 13, 19, 29⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_13_19_31 : checkRow ⟨11, 13, 19, 31⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_13_19_37 : checkRow ⟨11, 13, 19, 37⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_13_19_41 : checkRow ⟨11, 13, 19, 41⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_13_19_43 : checkRow ⟨11, 13, 19, 43⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_13_19_47 : checkRow ⟨11, 13, 19, 47⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_13_19_53 : checkRow ⟨11, 13, 19, 53⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_13_19_59 : checkRow ⟨11, 13, 19, 59⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_13_19_61 : checkRow ⟨11, 13, 19, 61⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_13_19_67 : checkRow ⟨11, 13, 19, 67⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_13_19_71 : checkRow ⟨11, 13, 19, 71⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_13_19_73 : checkRow ⟨11, 13, 19, 73⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_13_23_29 : checkRow ⟨11, 13, 23, 29⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_13_23_31 : checkRow ⟨11, 13, 23, 31⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_13_23_37 : checkRow ⟨11, 13, 23, 37⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_13_23_41 : checkRow ⟨11, 13, 23, 41⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_13_23_43 : checkRow ⟨11, 13, 23, 43⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_13_23_47 : checkRow ⟨11, 13, 23, 47⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_13_23_53 : checkRow ⟨11, 13, 23, 53⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_13_23_59 : checkRow ⟨11, 13, 23, 59⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_13_23_61 : checkRow ⟨11, 13, 23, 61⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_13_29_31 : checkRow ⟨11, 13, 29, 31⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_13_29_37 : checkRow ⟨11, 13, 29, 37⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_13_29_41 : checkRow ⟨11, 13, 29, 41⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_13_29_43 : checkRow ⟨11, 13, 29, 43⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_13_29_47 : checkRow ⟨11, 13, 29, 47⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_13_29_53 : checkRow ⟨11, 13, 29, 53⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_13_31_37 : checkRow ⟨11, 13, 31, 37⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_13_31_41 : checkRow ⟨11, 13, 31, 41⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_13_31_43 : checkRow ⟨11, 13, 31, 43⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_13_31_47 : checkRow ⟨11, 13, 31, 47⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_13_31_53 : checkRow ⟨11, 13, 31, 53⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_13_37_41 : checkRow ⟨11, 13, 37, 41⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_13_37_43 : checkRow ⟨11, 13, 37, 43⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_13_37_47 : checkRow ⟨11, 13, 37, 47⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_13_41_43 : checkRow ⟨11, 13, 41, 43⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_13_41_47 : checkRow ⟨11, 13, 41, 47⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_13_43_47 : checkRow ⟨11, 13, 43, 47⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_17_19_23 : checkRow ⟨11, 17, 19, 23⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_17_19_29 : checkRow ⟨11, 17, 19, 29⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_17_19_31 : checkRow ⟨11, 17, 19, 31⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_17_19_37 : checkRow ⟨11, 17, 19, 37⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_17_19_41 : checkRow ⟨11, 17, 19, 41⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_17_19_43 : checkRow ⟨11, 17, 19, 43⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_17_19_47 : checkRow ⟨11, 17, 19, 47⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_17_19_53 : checkRow ⟨11, 17, 19, 53⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_17_23_29 : checkRow ⟨11, 17, 23, 29⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_17_23_31 : checkRow ⟨11, 17, 23, 31⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_17_23_37 : checkRow ⟨11, 17, 23, 37⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_17_23_41 : checkRow ⟨11, 17, 23, 41⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_17_23_43 : checkRow ⟨11, 17, 23, 43⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_17_23_47 : checkRow ⟨11, 17, 23, 47⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_17_29_31 : checkRow ⟨11, 17, 29, 31⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_17_29_37 : checkRow ⟨11, 17, 29, 37⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_17_29_41 : checkRow ⟨11, 17, 29, 41⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_17_29_43 : checkRow ⟨11, 17, 29, 43⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_17_31_37 : checkRow ⟨11, 17, 31, 37⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_17_31_41 : checkRow ⟨11, 17, 31, 41⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_17_37_41 : checkRow ⟨11, 17, 37, 41⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_19_23_29 : checkRow ⟨11, 19, 23, 29⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_19_23_31 : checkRow ⟨11, 19, 23, 31⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_19_23_37 : checkRow ⟨11, 19, 23, 37⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_19_23_41 : checkRow ⟨11, 19, 23, 41⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_19_23_43 : checkRow ⟨11, 19, 23, 43⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_19_29_31 : checkRow ⟨11, 19, 29, 31⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_19_29_37 : checkRow ⟨11, 19, 29, 37⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_19_29_41 : checkRow ⟨11, 19, 29, 41⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_19_31_37 : checkRow ⟨11, 19, 31, 37⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_19_31_41 : checkRow ⟨11, 19, 31, 41⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_23_29_31 : checkRow ⟨11, 23, 29, 31⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_23_29_37 : checkRow ⟨11, 23, 29, 37⟩ = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 30000000 in
lemma row_11_23_31_37 : checkRow ⟨11, 23, 31, 37⟩ = true := by decide +kernel

lemma allRows : cores.all checkRow = true := by
  simp only [cores, List.all_cons, List.all_nil,
    row_11_13_17_19, row_11_13_17_23, row_11_13_17_29, row_11_13_17_31,
    row_11_13_17_37, row_11_13_17_41, row_11_13_17_43, row_11_13_17_47,
    row_11_13_17_53, row_11_13_17_59, row_11_13_17_61, row_11_13_17_67,
    row_11_13_17_71, row_11_13_17_73, row_11_13_17_79, row_11_13_17_83,
    row_11_13_19_23, row_11_13_19_29, row_11_13_19_31, row_11_13_19_37,
    row_11_13_19_41, row_11_13_19_43, row_11_13_19_47, row_11_13_19_53,
    row_11_13_19_59, row_11_13_19_61, row_11_13_19_67, row_11_13_19_71,
    row_11_13_19_73, row_11_13_23_29, row_11_13_23_31, row_11_13_23_37,
    row_11_13_23_41, row_11_13_23_43, row_11_13_23_47, row_11_13_23_53,
    row_11_13_23_59, row_11_13_23_61, row_11_13_29_31, row_11_13_29_37,
    row_11_13_29_41, row_11_13_29_43, row_11_13_29_47, row_11_13_29_53,
    row_11_13_31_37, row_11_13_31_41, row_11_13_31_43, row_11_13_31_47,
    row_11_13_31_53, row_11_13_37_41, row_11_13_37_43, row_11_13_37_47,
    row_11_13_41_43, row_11_13_41_47, row_11_13_43_47, row_11_17_19_23,
    row_11_17_19_29, row_11_17_19_31, row_11_17_19_37, row_11_17_19_41,
    row_11_17_19_43, row_11_17_19_47, row_11_17_19_53, row_11_17_23_29,
    row_11_17_23_31, row_11_17_23_37, row_11_17_23_41, row_11_17_23_43,
    row_11_17_23_47, row_11_17_29_31, row_11_17_29_37, row_11_17_29_41,
    row_11_17_29_43, row_11_17_31_37, row_11_17_31_41, row_11_17_37_41,
    row_11_19_23_29, row_11_19_23_31, row_11_19_23_37, row_11_19_23_41,
    row_11_19_23_43, row_11_19_29_31, row_11_19_29_37, row_11_19_29_41,
    row_11_19_31_37, row_11_19_31_41, row_11_23_29_31, row_11_23_29_37,
    row_11_23_31_37,
    Bool.and_self]

end OMA.OddWeirdNine11

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R1.H3 :=
  OMA.OddWeirdNine11.solution_of_rows OMA.OddWeirdNine11.allRows
