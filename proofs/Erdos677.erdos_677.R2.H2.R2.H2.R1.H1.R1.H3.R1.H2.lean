import OMAReductions.R_Erdos677_erdos_677_R2_H2_R2_H2_R1_H1_R1_H3_R1
import Mathlib
-- Author: Ethan Cheung (@Ethan-prog-netizen)

namespace OMA677RoughSplitK5
/-
Erdos Problem 677 -- Wall 1B k = 5 Rough-Graph Splitting & Balanced Components (Pure-Nat, Lean 4.33.1)
-/

open Finset

-- SECTION 1: CANONICAL DEFINITIONS & COMPUTABLE PRODUCT ENGINE
private def lInt (s k : Nat) : Nat := (Ioc s (s + k)).lcm id
private def prodInterval (s k : Nat) : Nat := ∏ i ∈ Ioc s (s + k), i
private def L_nat (k : Nat) : Nat := (Icc 1 k).lcm id

private def prodIntervalComp (s : Nat) : Nat -> Nat
  | 0 => 1
  | k + 1 => Nat.mul (prodIntervalComp s k) (Nat.add (Nat.add s k) 1)

private abbrev defM (s k : Nat) : Nat := prodInterval s k / lInt s k
private abbrev redM (m n k : Nat) : Nat := defM m k / Nat.gcd (defM m k) (defM n k)
private abbrev redN (m n k : Nat) : Nat := defM n k / Nat.gcd (defM m k) (defM n k)

private abbrev vp (p n : Nat) : Nat := n.factorization p

private lemma nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
private lemma nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
private lemma nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl

private lemma ble_true_iff (a b : Nat) : Nat.ble a b = true <-> a <= b := by rw [Nat.ble_eq]
private lemma ble_false_iff (a b : Nat) : Nat.ble a b = false <-> b < a := by
  cases hb : Nat.ble a b with
  | false =>
    simp only [true_iff]
    by_contra h
    rw [(ble_true_iff a b).mpr (by omega)] at hb
    exact Bool.noConfusion hb
  | true => have := (ble_true_iff a b).mp hb; simp; omega

private lemma ble_succ_true_iff (a b : Nat) : Nat.ble (Nat.add a 1) b = true <-> a < b := by
  change Nat.ble (a + 1) b = true <-> a < b; rw [Nat.ble_eq]; omega

private lemma beq_true_iff (a b : Nat) : Nat.beq a b = true <-> a = b := by rw [Nat.beq_eq]

private lemma prodIntervalComp_succ (s k : Nat) :
    prodIntervalComp s (k + 1) = prodIntervalComp s k * (s + k + 1) := rfl

private theorem prodIntervalComp_eq_prodInterval (s k : Nat) :
    prodIntervalComp s k = prodInterval s k := by
  induction k with
  | zero => simp [prodIntervalComp, prodInterval]
  | succ k ih =>
    rw [prodIntervalComp_succ]
    unfold prodInterval at ih ⊢
    have hins : Ioc s (s + (k + 1)) = insert (s + k + 1) (Ioc s (s + k)) := by
      ext x; simp only [mem_Ioc, mem_insert]; omega
    have hnot : s + k + 1 ∉ Ioc s (s + k) := by simp [mem_Ioc]
    rw [hins, prod_insert hnot, Nat.mul_comm, ih]

private lemma prodIntervalComp_mono {m1 m2 k : Nat} (h : m1 <= m2) :
    prodIntervalComp m1 k <= prodIntervalComp m2 k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    rw [prodIntervalComp_succ, prodIntervalComp_succ]
    exact Nat.mul_le_mul ih (by omega)

private lemma prodIntervalComp_step (s k : Nat) :
    prodIntervalComp s k * (s + 1 + k) = (s + 1) * prodIntervalComp (s + 1) k := by
  induction k with
  | zero => simp [prodIntervalComp]
  | succ k ih =>
    rw [prodIntervalComp_succ, prodIntervalComp_succ]
    have h1 : s + k + 1 = s + 1 + k := by omega
    have h2 : s + 1 + (k + 1) = s + 1 + k + 1 := by omega
    rw [h1, h2, ih, Nat.mul_assoc]

private lemma prodIntervalComp_next (s k : Nat) :
    Nat.div (Nat.mul (prodIntervalComp s k) (Nat.add (Nat.add s 1) k)) (Nat.add s 1) =
      prodIntervalComp (s + 1) k := by
  change (prodIntervalComp s k * (s + 1 + k)) / (s + 1) = prodIntervalComp (s + 1) k
  rw [prodIntervalComp_step, Nat.mul_div_cancel_left _ (by omega)]

private lemma ioc_pos {s k x : Nat} (hx : x ∈ Ioc s (s + k)) : 0 < x := by
  have := mem_Ioc.mp hx; omega

private theorem prodInterval_pos (s k : Nat) : 0 < prodInterval s k :=
  Finset.prod_pos fun _ hx => ioc_pos hx

private lemma lcm_dvd_prod (s k : Nat) : lInt s k ∣ prodInterval s k :=
  Finset.lcm_dvd fun _ hx => Finset.dvd_prod_of_mem id hx

private theorem lcmInterval_pos (s k : Nat) : 0 < lInt s k :=
  Nat.pos_of_dvd_of_pos (lcm_dvd_prod s k) (prodInterval_pos s k)

private lemma def_pos (s k : Nat) : 0 < defM s k :=
  Nat.pos_of_ne_zero fun h => by
    have e : lInt s k * defM s k = prodInterval s k := Nat.mul_div_cancel' (lcm_dvd_prod s k)
    rw [h, mul_zero] at e
    exact (prodInterval_pos s k).ne' e.symm

private lemma fac_mul {a b p : Nat} (ha : 0 < a) (hb : 0 < b) :
    vp p (a * b) = vp p a + vp p b := by
  rw [vp, Nat.factorization_mul ha.ne' hb.ne', Finsupp.add_apply]

private lemma fac_pow (a k p : Nat) : vp p (a ^ k) = k * vp p a := by
  rw [vp, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]

private lemma dvd_of_fac {a b : Nat} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ p, p.Prime -> vp p a <= vp p b) : a ∣ b := by
  rw [← Nat.factorization_le_iff_dvd ha.ne' hb.ne']
  intro p
  by_cases hp : p.Prime
  · exact h p hp
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private lemma eq_of_fac {a b : Nat} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ p, p.Prime -> vp p a = vp p b) : a = b :=
  Nat.dvd_antisymm (dvd_of_fac ha hb fun p hp => (h p hp).le)
    (dvd_of_fac hb ha fun p hp => (h p hp).ge)

private lemma finset_vp_prod {s : Finset Nat} {f : Nat -> Nat} {p : Nat}
    (hnz : ∀ x ∈ s, 0 < f x) :
    vp p (∏ x ∈ s, f x) = ∑ x ∈ s, vp p (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [vp]
  | insert a s ha ih =>
    have ha0 : 0 < f a := hnz a (mem_insert_self a s)
    have hs0 : ∀ x ∈ s, 0 < f x := fun x hx => hnz x (mem_insert_of_mem hx)
    have hsp : 0 < ∏ x ∈ s, f x := Finset.prod_pos hs0
    rw [prod_insert ha, sum_insert ha, fac_mul ha0 hsp, ih hs0]

private lemma finset_vp_lcm {s : Finset Nat} {f : Nat -> Nat} {p : Nat}
    (hnz : ∀ x ∈ s, 0 < f x) :
    vp p (s.lcm f) = s.sup (fun x => vp p (f x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [vp]
  | insert a s ha ih =>
    have ha0 : f a ≠ 0 := (hnz a (mem_insert_self a s)).ne'
    have hs0 : ∀ x ∈ s, 0 < f x := fun x hx => hnz x (mem_insert_of_mem hx)
    have hslcm : s.lcm f ≠ 0 := by
      intro h0
      have hdv : s.lcm f ∣ ∏ x ∈ s, f x := Finset.lcm_dvd fun x hx => Finset.dvd_prod_of_mem f hx
      rw [h0, zero_dvd_iff] at hdv
      exact (Finset.prod_pos hs0).ne' hdv
    rw [lcm_insert, sup_insert]
    change vp p (Nat.lcm (f a) (s.lcm f)) = vp p (f a) ⊔ s.sup (fun x => vp p (f x))
    rw [vp, Nat.factorization_lcm ha0 hslcm, Finsupp.sup_apply]
    exact congrArg (vp p (f a) ⊔ ·) (ih hs0)

private lemma sup_eq_sum_of_disjoint {s : Finset Nat} {g : Nat -> Nat}
    (hdisj : ∀ x ∈ s, ∀ y ∈ s, x ≠ y -> g x = 0 ∨ g y = 0) :
    s.sup g = ∑ x ∈ s, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sup_insert, sum_insert ha]
    have hih := ih fun x hx y hy hne => hdisj x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) hne
    rw [hih]
    by_cases hga : g a = 0
    · rw [hga, zero_add]; exact bot_sup_eq _
    · have hs0 : ∀ x ∈ s, g x = 0 := fun x hx => by
        rcases hdisj a (mem_insert_self a s) x (mem_insert_of_mem hx) (fun h => ha (h ▸ hx)) with h1 | h2
        · exact absurd h1 hga
        · exact h2
      rw [Finset.sum_eq_zero hs0, add_zero]; exact sup_bot_eq _

-- SECTION 2: 5-SMOOTH / 5-ROUGH DECOMPOSITION & EXACT LCM SPLITTING
private def smoothPart5 (x : Nat) : Nat :=
  2 ^ (vp 2 x) * 3 ^ (vp 3 x) * 5 ^ (vp 5 x)

private def roughPart5 (x : Nat) : Nat := x / smoothPart5 x

private def smoothLcm5 (s : Nat) : Nat := (Ioc s (s + 5)).lcm smoothPart5
private def roughProd5 (s : Nat) : Nat := ∏ x ∈ Ioc s (s + 5), roughPart5 x

private theorem smoothPart5_pos (x : Nat) : 0 < smoothPart5 x := by
  unfold smoothPart5
  exact Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))

private lemma vp_prime_self {p : Nat} (hp : p.Prime) : vp p p = 1 :=
  hp.factorization_self

private lemma vp_prime_ne {p q : Nat} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) : vp p q = 0 :=
  Nat.factorization_eq_zero_of_not_dvd fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)

private lemma vp_smoothPart5 {x p : Nat} (hp : p.Prime) :
    vp p (smoothPart5 x) = if p = 2 ∨ p = 3 ∨ p = 5 then vp p x else 0 := by
  unfold smoothPart5
  rw [fac_mul (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide)),
      fac_mul (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)),
      fac_pow, fac_pow, fac_pow]
  by_cases h2 : p = 2
  · subst h2
    rw [vp_prime_self Nat.prime_two, vp_prime_ne Nat.prime_two Nat.prime_three (by decide),
        vp_prime_ne Nat.prime_two Nat.prime_five (by decide)]
    simp
  · by_cases h3 : p = 3
    · subst h3
      rw [vp_prime_ne Nat.prime_three Nat.prime_two (by decide), vp_prime_self Nat.prime_three,
          vp_prime_ne Nat.prime_three Nat.prime_five (by decide)]
      simp
    · by_cases h5 : p = 5
      · subst h5
        rw [vp_prime_ne Nat.prime_five Nat.prime_two (by decide),
            vp_prime_ne Nat.prime_five Nat.prime_three (by decide), vp_prime_self Nat.prime_five]
        simp
      · rw [vp_prime_ne hp Nat.prime_two h2, vp_prime_ne hp Nat.prime_three h3, vp_prime_ne hp Nat.prime_five h5]
        simp [h2, h3, h5]

private theorem smoothPart5_dvd {x : Nat} (hx : 0 < x) : smoothPart5 x ∣ x :=
  dvd_of_fac (smoothPart5_pos x) hx fun p hp => by
    rw [vp_smoothPart5 hp]; split_ifs <;> omega

private theorem smoothPart5_mul_roughPart5 {x : Nat} (hx : 0 < x) :
    smoothPart5 x * roughPart5 x = x :=
  Nat.mul_div_cancel' (smoothPart5_dvd hx)

private theorem roughPart5_pos {x : Nat} (hx : 0 < x) : 0 < roughPart5 x :=
  Nat.pos_of_ne_zero fun h => by
    have e := smoothPart5_mul_roughPart5 hx
    rw [h, mul_zero] at e
    exact hx.ne' e.symm

private lemma vp_roughPart5 {x p : Nat} (hx : 0 < x) (hp : p.Prime) :
    vp p (roughPart5 x) = if p = 2 ∨ p = 3 ∨ p = 5 then 0 else vp p x := by
  have hm := congrArg (vp p) (smoothPart5_mul_roughPart5 hx)
  rw [fac_mul (smoothPart5_pos x) (roughPart5_pos hx), vp_smoothPart5 hp] at hm
  split_ifs at hm ⊢ <;> omega

private theorem roughPart5_coprime_30 {x : Nat} (hx : 0 < x) : Nat.Coprime (roughPart5 x) 30 := by
  refine Nat.coprime_of_dvd fun p hp hpr hp30 => ?_
  have hp235 : p = 2 ∨ p = 3 ∨ p = 5 := by
    have hle : p <= 30 := Nat.le_of_dvd (by decide) hp30
    have : ∀ q ∈ List.range 31, q.Prime -> q ∣ 30 -> q = 2 ∨ q = 3 ∨ q = 5 := by decide
    exact this p (List.mem_range.mpr (by omega)) hp hp30
  have hvp : 1 <= vp p (roughPart5 x) := by
    simpa using (hp.pow_dvd_iff_le_factorization (roughPart5_pos hx).ne').mp (by simpa using hpr : p ^ 1 ∣ roughPart5 x)
  rw [vp_roughPart5 hx hp, if_pos hp235] at hvp
  omega

private theorem roughPart5_pairwise_coprime {s x y : Nat}
    (hx : x ∈ Ioc s (s + 5)) (hy : y ∈ Ioc s (s + 5)) (hne : x ≠ y) :
    Nat.Coprime (roughPart5 x) (roughPart5 y) := by
  refine Nat.coprime_of_dvd fun p hp hpx hpy => ?_
  have hx' := mem_Ioc.mp hx
  have hy' := mem_Ioc.mp hy
  have hdx : p ∣ x := hpx.trans ⟨smoothPart5 x, by rw [mul_comm]; exact (smoothPart5_mul_roughPart5 (by omega)).symm⟩
  have hdy : p ∣ y := hpy.trans ⟨smoothPart5 y, by rw [mul_comm]; exact (smoothPart5_mul_roughPart5 (by omega)).symm⟩
  have hple4 : p <= 4 := by
    by_cases hlt : x < y
    · exact le_trans (Nat.le_of_dvd (by omega) (Nat.dvd_sub hdy hdx)) (by omega)
    · exact le_trans (Nat.le_of_dvd (by omega) (Nat.dvd_sub hdx hdy)) (by omega)
  have hp23 : p = 2 ∨ p = 3 := by
    have := hp.two_le
    by_cases h4 : p = 4
    · subst h4; exact absurd hp (by decide)
    · omega
  have hp30 : p ∣ 30 := by rcases hp23 with rfl | rfl <;> decide
  have hcop := roughPart5_coprime_30 (show 0 < x by omega)
  have hd1 : p ∣ 1 := by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd hpx hp30
  exact hp.not_dvd_one hd1

private lemma smoothLcm5_pos (s : Nat) : 0 < smoothLcm5 s := by
  have hdv : smoothLcm5 s ∣ ∏ x ∈ Ioc s (s + 5), smoothPart5 x :=
    Finset.lcm_dvd fun x hx => Finset.dvd_prod_of_mem smoothPart5 hx
  exact Nat.pos_of_dvd_of_pos hdv (Finset.prod_pos fun x _ => smoothPart5_pos x)

private lemma roughProd5_pos (s : Nat) : 0 < roughProd5 s :=
  Finset.prod_pos fun _x hx => roughPart5_pos (ioc_pos hx)

private theorem lcmInterval5_eq_smooth_mul_rough_prod (s : Nat) :
    lInt s 5 = smoothLcm5 s * roughProd5 s := by
  refine eq_of_fac (lcmInterval_pos s 5) (Nat.mul_pos (smoothLcm5_pos s) (roughProd5_pos s)) fun p hp => ?_
  rw [fac_mul (smoothLcm5_pos s) (roughProd5_pos s)]
  have hlcm : vp p (lInt s 5) = (Ioc s (s + 5)).sup (fun x => vp p x) :=
    finset_vp_lcm (f := id) fun x hx => ioc_pos hx
  have hsm : vp p (smoothLcm5 s) = (Ioc s (s + 5)).sup (fun x => vp p (smoothPart5 x)) :=
    finset_vp_lcm (f := smoothPart5) fun x _ => smoothPart5_pos x
  have hrg : vp p (roughProd5 s) = ∑ x ∈ Ioc s (s + 5), vp p (roughPart5 x) :=
    finset_vp_prod (f := roughPart5) fun x hx => roughPart5_pos (ioc_pos hx)
  rw [hlcm, hsm, hrg]
  by_cases hp235 : p = 2 ∨ p = 3 ∨ p = 5
  · have hr0 : ∑ x ∈ Ioc s (s + 5), vp p (roughPart5 x) = 0 :=
      Finset.sum_eq_zero fun x hx => by rw [vp_roughPart5 (ioc_pos hx) hp, if_pos hp235]
    have hsm_eq : (Ioc s (s + 5)).sup (fun x => vp p (smoothPart5 x)) = (Ioc s (s + 5)).sup (fun x => vp p x) :=
      Finset.sup_congr rfl fun x _ => by rw [vp_smoothPart5 hp, if_pos hp235]
    rw [hr0, add_zero, hsm_eq]
  · have hsm0 : (Ioc s (s + 5)).sup (fun x => vp p (smoothPart5 x)) = 0 := by
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun x _ => ?_)
      rw [vp_smoothPart5 hp, if_neg hp235]
    have hrg_eq : (Ioc s (s + 5)).sup (fun x => vp p x) = (Ioc s (s + 5)).sup (fun x => vp p (roughPart5 x)) :=
      Finset.sup_congr rfl fun x hx => by rw [vp_roughPart5 (ioc_pos hx) hp, if_neg hp235]
    have hdisj : ∀ x ∈ Ioc s (s + 5), ∀ y ∈ Ioc s (s + 5), x ≠ y ->
        vp p (roughPart5 x) = 0 ∨ vp p (roughPart5 y) = 0 := fun x hx y hy hne => by
      by_contra hboth
      have hx1 : 1 <= vp p (roughPart5 x) := by omega
      have hy1 : 1 <= vp p (roughPart5 y) := by omega
      have hdx : p ∣ roughPart5 x := by
        simpa using (hp.pow_dvd_iff_le_factorization (roughPart5_pos (ioc_pos hx)).ne').mpr hx1
      have hdy : p ∣ roughPart5 y := by
        simpa using (hp.pow_dvd_iff_le_factorization (roughPart5_pos (ioc_pos hy)).ne').mpr hy1
      have hcop := roughPart5_pairwise_coprime hx hy hne
      have hd1 : p ∣ 1 := by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd hdx hdy
      exact hp.not_dvd_one hd1
    rw [hsm0, zero_add, hrg_eq, sup_eq_sum_of_disjoint hdisj]

private theorem lcmInterval5_eq_iff_smooth_rough (m n : Nat) :
    lInt m 5 = lInt n 5 ↔ smoothLcm5 m = smoothLcm5 n ∧ roughProd5 m = roughProd5 n := by
  constructor
  · intro heq
    have hsm : smoothLcm5 m = smoothLcm5 n := by
      refine eq_of_fac (smoothLcm5_pos m) (smoothLcm5_pos n) fun p hp => ?_
      by_cases hp235 : p = 2 ∨ p = 3 ∨ p = 5
      · have hL : ∀ s, vp p (lInt s 5) = vp p (smoothLcm5 s) := fun s => by
          rw [lcmInterval5_eq_smooth_mul_rough_prod s, fac_mul (smoothLcm5_pos s) (roughProd5_pos s),
              roughProd5, finset_vp_prod (fun _x hx => roughPart5_pos (ioc_pos hx)),
              Finset.sum_eq_zero (fun x hx => by rw [vp_roughPart5 (ioc_pos hx) hp, if_pos hp235]), add_zero]
        rw [← hL m, ← hL n, heq]
      · have h0 : ∀ s, vp p (smoothLcm5 s) = 0 := fun s => by
          rw [smoothLcm5, finset_vp_lcm (fun x _ => smoothPart5_pos x)]
          exact Nat.eq_zero_of_le_zero (Finset.sup_le fun x _ => by rw [vp_smoothPart5 hp, if_neg hp235])
        rw [h0 m, h0 n]
    rw [lcmInterval5_eq_smooth_mul_rough_prod m, lcmInterval5_eq_smooth_mul_rough_prod n, hsm] at heq
    exact ⟨hsm, Nat.eq_of_mul_eq_mul_left (smoothLcm5_pos n) heq⟩
  · rintro ⟨h1, h2⟩
    rw [lcmInterval5_eq_smooth_mul_rough_prod m, lcmInterval5_eq_smooth_mul_rough_prod n, h1, h2]

-- SECTION 3: EXACT PERIOD-12 DEFECT TABLE, 7 VALID RATIOS & SHARP CEILINGS FOR k = 5
private lemma fact_mul_prod (s k : Nat) : s.factorial * prodInterval s k = (s + k).factorial := by
  induction k with
  | zero => simp [prodInterval]
  | succ k ih =>
    unfold prodInterval at ih ⊢
    rw [← Nat.add_assoc, Finset.prod_Ioc_succ_top (by omega), ← mul_assoc, ih, Nat.factorial_succ, Nat.mul_comm]

private lemma card_filter_eq_sum (s : Finset Nat) (P : Nat -> Prop) [DecidablePred P] :
    (s.filter P).card = ∑ x ∈ s, if P x then 1 else 0 := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]

private lemma fac_def_sum {s k p B : Nat} (hk : 1 <= k) (hp : p.Prime) (hB : prodInterval s k < B) :
    vp p (defM s k) = ∑ j ∈ Ico 1 B, ((s + k) / p ^ j - s / p ^ j - 1) := by
  have hB1 : Nat.log p (s + k) < B :=
    lt_of_le_of_lt (Nat.log_le_self _ _)
      (lt_of_le_of_lt (Nat.le_of_dvd (prodInterval_pos s k)
        (Finset.dvd_prod_of_mem id (mem_Ioc.mpr ⟨by omega, le_rfl⟩))) hB)
  have hB2 : lInt s k < p ^ B :=
    lt_of_le_of_lt (Nat.le_of_dvd (prodInterval_pos s k) (lcm_dvd_prod s k))
      (lt_trans hB (lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp.two_le B)))
  have hlcm : vp p (lInt s k) = ∑ j ∈ Ico 1 B, if s / p ^ j < (s + k) / p ^ j then 1 else 0 := by
    rw [vp, Nat.factorization_eq_card_pow_dvd_of_lt hp (lcmInterval_pos s k) hB2, card_filter_eq_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine if_congr ?_ rfl rfl
    set d := p ^ j; have hd : 0 < d := Nat.pow_pos hp.pos
    constructor
    · intro h
      have hle : j <= (Ioc s (s + k)).sup (vp p) := by
        have hfl := finset_vp_lcm (s := Ioc s (s + k)) (f := id) (p := p) (fun _ ha => ioc_pos ha)
        have hge := (hp.pow_dvd_iff_le_factorization (lcmInterval_pos s k).ne').mp h
        simpa [lInt, hfl] using hge
      obtain ⟨x, hx, hs⟩ := Finset.exists_mem_eq_sup (Ioc s (s + k))
        ⟨s + 1, mem_Ioc.mpr ⟨by omega, by omega⟩⟩ (vp p)
      have hx' := mem_Ioc.mp hx
      obtain ⟨q, rfl⟩ := (hp.pow_dvd_iff_le_factorization (ioc_pos hx).ne').mpr (hs ▸ hle)
      have hq1 : s / d < q := Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.mul_div_le s d) hx'.1)
      have hq2 : q <= (s + k) / d := (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm q]; exact hx'.2)
      omega
    · intro hlt
      exact (dvd_mul_right d _).trans (Finset.dvd_lcm
        (mem_Ioc.mpr ⟨Nat.lt_mul_div_succ s hd, le_trans (Nat.mul_le_mul_left d hlt) (Nat.mul_div_le _ _)⟩))
  have h1 := congrArg (vp p) (fact_mul_prod s k)
  have h2 := congrArg (vp p) (show lInt s k * defM s k = prodInterval s k from Nat.mul_div_cancel' (lcm_dvd_prod s k))
  rw [fac_mul (Nat.factorial_pos s) (prodInterval_pos s k)] at h1
  have hf1 : vp p s.factorial = ∑ i ∈ Ico 1 B, s / p ^ i :=
    Nat.factorization_factorial hp (lt_of_le_of_lt (Nat.log_mono_right (by omega)) hB1)
  have hf2 : vp p (s + k).factorial = ∑ i ∈ Ico 1 B, (s + k) / p ^ i :=
    Nat.factorization_factorial hp hB1
  rw [hf1, hf2] at h1
  rw [fac_mul (lcmInterval_pos s k) (def_pos s k), hlcm] at h2
  suffices ∑ j ∈ Ico 1 B,
      ((s + k) / p ^ j - s / p ^ j - 1 + (if s / p ^ j < (s + k) / p ^ j then 1 else 0) + s / p ^ j) =
      ∑ j ∈ Ico 1 B, (s + k) / p ^ j by
    simp only [Finset.sum_add_distrib] at this; omega
  exact Finset.sum_congr rfl fun j _ => by
    have := Nat.div_le_div_right (c := p ^ j) (show s <= s + k by omega)
    split_ifs <;> omega

private theorem k5_defM_period_12 (s : Nat) : defM s 5 = defM (s % 12) 5 := by
  refine eq_of_fac (def_pos s 5) (def_pos (s % 12) 5) fun p hp => ?_
  set r := s % 12
  set B := prodInterval s 5 + prodInterval r 5 + 2
  have hBs : prodInterval s 5 < B := by omega
  have hBr : prodInterval r 5 < B := by omega
  rw [fac_def_sum (by omega) hp hBs, fac_def_sum (by omega) hp hBr]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj1 : 1 <= j := (mem_Ico.mp hj).1
  set d := p ^ j
  have hd : 0 < d := Nat.pow_pos hp.pos
  by_cases hd5 : 5 < d
  · rw [Nat.add_div hd, Nat.add_div hd, Nat.div_eq_of_lt hd5]
    have := Nat.mod_lt s hd; have := Nat.mod_lt r hd
    split_ifs <;> omega
  · by_cases hd12 : d ∣ 12
    · obtain ⟨q, hq⟩ := hd12
      have hs_eq : s = r + d * (q * (s / 12)) := by
        have hdm : 12 * (s / 12) + r = s := Nat.div_add_mod s 12
        have hmul : 12 * (s / 12) = d * q * (s / 12) := congrArg (· * (s / 12)) hq
        linarith [show d * q * (s / 12) = d * (q * (s / 12)) by ring]
      have hmod : s % d = r % d := by rw [hs_eq, Nat.add_mul_mod_self_left]
      rw [Nat.add_div hd, Nat.add_div hd, hmod]
      split_ifs <;> omega
    · have hd5eq : d = 5 := by
        have := hp.two_le
        have hpe : p <= d := by simpa using Nat.pow_le_pow_right hp.pos hj1
        by_cases h1 : d = 2
        · exact absurd (h1 ▸ (by decide : 2 ∣ 12)) hd12
        · by_cases h2 : d = 3
          · exact absurd (h2 ▸ (by decide : 3 ∣ 12)) hd12
          · by_cases h3 : d = 4
            · exact absurd (h3 ▸ (by decide : 4 ∣ 12)) hd12
            · omega
      rw [hd5eq, Nat.add_div (by decide), Nat.add_div (by decide)]
      have := Nat.mod_lt s (by decide : 0 < 5)
      have := Nat.mod_lt r (by decide : 0 < 5)
      split_ifs <;> omega

private def lcmInterval5Comp (s : Nat) : Nat :=
  Nat.lcm (Nat.lcm (Nat.lcm (Nat.lcm (s + 1) (s + 2)) (s + 3)) (s + 4)) (s + 5)

private lemma lcmInterval5Comp_eq (s : Nat) : lcmInterval5Comp s = lInt s 5 := by
  unfold lcmInterval5Comp lInt
  have h5 : Ioc s (s + 5) = {s + 1, s + 2, s + 3, s + 4, s + 5} := by
    ext x; simp only [mem_Ioc, mem_insert, mem_singleton]; omega
  have hnorm : normalize (s + 5) = s + 5 := by simp
  rw [h5]
  simp only [lcm_insert, lcm_singleton, id_eq, hnorm]
  change Nat.lcm (Nat.lcm (Nat.lcm (Nat.lcm (s + 1) (s + 2)) (s + 3)) (s + 4)) (s + 5) =
    Nat.lcm (s + 1) (Nat.lcm (s + 2) (Nat.lcm (s + 3) (Nat.lcm (s + 4) (s + 5))))
  simp only [Nat.lcm_assoc]

private def defM5Comp (s : Nat) : Nat := prodIntervalComp s 5 / lcmInterval5Comp s

private lemma defM5Comp_eq (s : Nat) : defM5Comp s = defM s 5 := by
  unfold defM5Comp defM
  rw [prodIntervalComp_eq_prodInterval, lcmInterval5Comp_eq]

private def validRatios5 : List (Nat × Nat) := [(2, 1), (3, 1), (3, 2), (4, 1), (4, 3), (6, 1), (12, 1)]

private lemma defM5Comp_ratios_ok :
    (List.range 12).all (fun r1 =>
      (List.range 12).all (fun r2 =>
        let d1 := defM5Comp r1
        let d2 := defM5Comp r2
        let g := Nat.gcd d1 d2
        let a := d1 / g
        let b := d2 / g
        if b < a then validRatios5.any (fun p => Nat.beq p.1 a && Nat.beq p.2 b) else true)) = true := by decide

private theorem lcmInterval_eq_iff_reduced_prod (m n k : Nat) :
    lInt m k = lInt n k ↔
      redN m n k * prodInterval m k = redM m n k * prodInterval n k := by
  set g := Nat.gcd (defM m k) (defM n k)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (def_pos m k)
  have hmP : 0 < redM m n k := Nat.pos_of_ne_zero fun h => by
    have e : g * redM m n k = defM m k := Nat.mul_div_cancel' (Nat.gcd_dvd_left (defM m k) (defM n k))
    rw [h, mul_zero] at e; exact (def_pos m k).ne' e.symm
  have hnP : 0 < redN m n k := Nat.pos_of_ne_zero fun h => by
    have e : g * redN m n k = defM n k := Nat.mul_div_cancel' (Nat.gcd_dvd_right (defM m k) (defM n k))
    rw [h, mul_zero] at e; exact (def_pos n k).ne' e.symm
  have hp : 0 < g * redM m n k * redN m n k := Nat.mul_pos (Nat.mul_pos hg hmP) hnP
  have hm1 : lInt m k * defM m k = prodInterval m k := Nat.mul_div_cancel' (lcm_dvd_prod m k)
  have hm2 : g * redM m n k = defM m k := Nat.mul_div_cancel' (Nat.gcd_dvd_left (defM m k) (defM n k))
  have hn1 : lInt n k * defM n k = prodInterval n k := Nat.mul_div_cancel' (lcm_dvd_prod n k)
  have hn2 : g * redN m n k = defM n k := Nat.mul_div_cancel' (Nat.gcd_dvd_right (defM m k) (defM n k))
  have hl : redN m n k * prodInterval m k = (g * redM m n k * redN m n k) * lInt m k := by
    rw [← hm1, ← hm2]; ring
  have hr : redM m n k * prodInterval n k = (g * redM m n k * redN m n k) * lInt n k := by
    rw [← hn1, ← hn2]; ring
  rw [hl, hr]; exact ⟨fun h => by rw [h], fun h => Nat.eq_of_mul_eq_mul_left hp h⟩

private lemma prodInterval5_strict_bounds {m n : Nat} (hnm : n < m) :
    prodInterval n 5 * (m + 5) ^ 5 < prodInterval m 5 * (n + 5) ^ 5 ∧
    prodInterval m 5 * (n + 1) ^ 5 < prodInterval n 5 * (m + 1) ^ 5 := by
  have hsh : ∀ s, prodInterval s 5 = (s + 1) * (s + 2) * (s + 3) * (s + 4) * (s + 5) := fun s => by
    rw [← prodIntervalComp_eq_prodInterval]; simp only [prodIntervalComp, nat_add_eq, nat_mul_eq]; ring
  rw [hsh n, hsh m]
  constructor
  · have h1 : (n + 1) * (m + 5) < (m + 1) * (n + 5) := by nlinarith
    have h2 : (n + 2) * (m + 5) <= (m + 2) * (n + 5) := by nlinarith
    have h3 : (n + 3) * (m + 5) <= (m + 3) * (n + 5) := by nlinarith
    have h4 : (n + 4) * (m + 5) <= (m + 4) * (n + 5) := by nlinarith
    have h5 : (n + 5) * (m + 5) <= (m + 5) * (n + 5) := by nlinarith
    have h25 : ((n + 2) * (m + 5)) * ((n + 3) * (m + 5)) * ((n + 4) * (m + 5)) * ((n + 5) * (m + 5)) <=
        ((m + 2) * (n + 5)) * ((m + 3) * (n + 5)) * ((m + 4) * (n + 5)) * ((m + 5) * (n + 5)) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h2 h3) h4) h5
    have hpos : 0 < ((n + 2) * (m + 5)) * ((n + 3) * (m + 5)) * ((n + 4) * (m + 5)) * ((n + 5) * (m + 5)) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.mul_pos (by omega) (by omega)))
        (Nat.mul_pos (by omega) (by omega))) (Nat.mul_pos (by omega) (by omega))
    have hlt := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 hpos) (Nat.mul_le_mul_left _ h25)
    calc (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (m + 5) ^ 5
        = ((n + 1) * (m + 5)) * (((n + 2) * (m + 5)) * ((n + 3) * (m + 5)) * ((n + 4) * (m + 5)) * ((n + 5) * (m + 5))) := by ring
      _ < ((m + 1) * (n + 5)) * (((m + 2) * (n + 5)) * ((m + 3) * (n + 5)) * ((m + 4) * (n + 5)) * ((m + 5) * (n + 5))) := hlt
      _ = (m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (n + 5) ^ 5 := by ring
  · have h1 : (m + 1) * (n + 1) <= (n + 1) * (m + 1) := by nlinarith
    have h2 : (m + 2) * (n + 1) <= (n + 2) * (m + 1) := by nlinarith
    have h3 : (m + 3) * (n + 1) <= (n + 3) * (m + 1) := by nlinarith
    have h4 : (m + 4) * (n + 1) <= (n + 4) * (m + 1) := by nlinarith
    have h5 : (m + 5) * (n + 1) < (n + 5) * (m + 1) := by nlinarith
    have h14 : ((m + 1) * (n + 1)) * ((m + 2) * (n + 1)) * ((m + 3) * (n + 1)) * ((m + 4) * (n + 1)) <=
        ((n + 1) * (m + 1)) * ((n + 2) * (m + 1)) * ((n + 3) * (m + 1)) * ((n + 4) * (m + 1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
    have hpos : 0 < ((m + 1) * (n + 1)) * ((m + 2) * (n + 1)) * ((m + 3) * (n + 1)) * ((m + 4) * (n + 1)) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.mul_pos (by omega) (by omega)))
        (Nat.mul_pos (by omega) (by omega))) (Nat.mul_pos (by omega) (by omega))
    have hlt := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h5 hpos) (Nat.mul_le_mul_right _ h14)
    calc (m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (n + 1) ^ 5
        = (((m + 1) * (n + 1)) * ((m + 2) * (n + 1)) * ((m + 3) * (n + 1)) * ((m + 4) * (n + 1))) * ((m + 5) * (n + 1)) := by ring
      _ < (((n + 1) * (m + 1)) * ((n + 2) * (m + 1)) * ((n + 3) * (m + 1)) * ((n + 4) * (m + 1))) * ((n + 5) * (m + 1)) := hlt
      _ = (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (m + 1) ^ 5 := by ring

private theorem k5_valid_defect_ratios {m n : Nat} (hsep : n + 5 <= m)
    (heq : lInt m 5 = lInt n 5) :
    (redM m n 5, redN m n 5) ∈ validRatios5 ∧
    redN m n 5 * prodInterval m 5 = redM m n 5 * prodInterval n 5 ∧
    3 * (m + 5) < 5 * (n + 5) ∧
    20 * (m + 5) < 33 * (n + 5) ∧
    31 * (m + 5) < 51 * (n + 5) := by
  have hprod := (lcmInterval_eq_iff_reduced_prod m n 5).mp heq
  have hnP : 0 < redN m n 5 := Nat.pos_of_ne_zero fun h => by
    have e : Nat.gcd (defM m 5) (defM n 5) * redN m n 5 = defM n 5 :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_right (defM m 5) (defM n 5))
    rw [h, mul_zero] at e; exact (def_pos n 5).ne' e.symm
  have hlt_prod : prodInterval n 5 < prodInterval m 5 := by
    rw [← prodIntervalComp_eq_prodInterval, ← prodIntervalComp_eq_prodInterval]
    simp only [prodIntervalComp, nat_add_eq, nat_mul_eq]
    have h1 : n + 1 < m + 1 := by omega
    have h2 : n + 2 <= m + 2 := by omega
    have h3 : n + 3 <= m + 3 := by omega
    have h4 : n + 4 <= m + 4 := by omega
    have h5 : n + 5 <= m + 5 := by omega
    have hpos : 0 < (n + 2) * (n + 3) * (n + 4) * (n + 5) := by positivity
    have h25 : (n + 2) * (n + 3) * (n + 4) * (n + 5) <= (m + 2) * (m + 3) * (m + 4) * (m + 5) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h2 h3) h4) h5
    have hlt := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 hpos) (Nat.mul_le_mul_left _ h25)
    calc 1 * (n + 0 + 1) * (n + 1 + 1) * (n + 2 + 1) * (n + 3 + 1) * (n + 4 + 1)
        = (n + 1) * ((n + 2) * (n + 3) * (n + 4) * (n + 5)) := by ring
      _ < (m + 1) * ((m + 2) * (m + 3) * (m + 4) * (m + 5)) := hlt
      _ = 1 * (m + 0 + 1) * (m + 1 + 1) * (m + 2 + 1) * (m + 3 + 1) * (m + 4 + 1) := by ring
  have hba : redN m n 5 < redM m n 5 :=
    Nat.lt_of_mul_lt_mul_right (by rw [← hprod]; exact Nat.mul_lt_mul_of_pos_left hlt_prod hnP)
  have hmem : (redM m n 5, redN m n 5) ∈ validRatios5 := by
    have h1 : redM m n 5 = defM5Comp (m % 12) / Nat.gcd (defM5Comp (m % 12)) (defM5Comp (n % 12)) := by
      unfold redM; rw [k5_defM_period_12 m, k5_defM_period_12 n, defM5Comp_eq, defM5Comp_eq]
    have h2 : redN m n 5 = defM5Comp (n % 12) / Nat.gcd (defM5Comp (m % 12)) (defM5Comp (n % 12)) := by
      unfold redN; rw [k5_defM_period_12 m, k5_defM_period_12 n, defM5Comp_eq, defM5Comp_eq]
    have hall := defM5Comp_ratios_ok
    rw [List.all_eq_true] at hall
    have hr1 := hall (m % 12) (List.mem_range.mpr (Nat.mod_lt m (by decide)))
    rw [List.all_eq_true] at hr1
    have hr2 := hr1 (n % 12) (List.mem_range.mpr (Nat.mod_lt n (by decide)))
    dsimp only at hr2
    rw [← h1, ← h2] at hr2
    rw [if_pos hba, List.any_eq_true] at hr2
    rcases hr2 with ⟨⟨u, v⟩, huv, hok⟩
    simp only [Bool.and_eq_true, Nat.beq_eq] at hok
    rw [← hok.1, ← hok.2]; exact huv
  have h12 : redM m n 5 <= 12 * redN m n 5 := by
    have : ∀ p ∈ validRatios5, p.1 <= 12 * p.2 := by decide
    exact this (redM m n 5, redN m n 5) hmem
  have hpow12 : (m + 5) ^ 5 < 12 * (n + 5) ^ 5 := by
    have hsb := (prodInterval5_strict_bounds (by omega : n < m)).1
    have h1 : redN m n 5 * prodInterval n 5 * (m + 5) ^ 5 < redN m n 5 * prodInterval n 5 * (12 * (n + 5) ^ 5) := by
      calc redN m n 5 * prodInterval n 5 * (m + 5) ^ 5
          = redN m n 5 * (prodInterval n 5 * (m + 5) ^ 5) := by ring
        _ < redN m n 5 * (prodInterval m 5 * (n + 5) ^ 5) := Nat.mul_lt_mul_of_pos_left hsb hnP
        _ = (redN m n 5 * prodInterval m 5) * (n + 5) ^ 5 := by ring
        _ = (redM m n 5 * prodInterval n 5) * (n + 5) ^ 5 := by rw [hprod]
        _ <= (12 * redN m n 5 * prodInterval n 5) * (n + 5) ^ 5 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h12)
        _ = redN m n 5 * prodInterval n 5 * (12 * (n + 5) ^ 5) := by ring
    exact Nat.lt_of_mul_lt_mul_left h1
  have hceil : ∀ P Q : Nat, 0 < Q -> Q ^ 5 * 12 <= P ^ 5 -> Q * (m + 5) < P * (n + 5) := fun P Q hQ hPQ => by
    have hp5 : (Q * (m + 5)) ^ 5 < (P * (n + 5)) ^ 5 := by
      calc (Q * (m + 5)) ^ 5 = Q ^ 5 * (m + 5) ^ 5 := mul_pow _ _ _
        _ < Q ^ 5 * (12 * (n + 5) ^ 5) := Nat.mul_lt_mul_of_pos_left hpow12 (Nat.pow_pos hQ)
        _ = (Q ^ 5 * 12) * (n + 5) ^ 5 := by ring
        _ <= P ^ 5 * (n + 5) ^ 5 := Nat.mul_le_mul_right _ hPQ
        _ = (P * (n + 5)) ^ 5 := (mul_pow _ _ _).symm
    by_contra hge
    exact Nat.not_lt.mpr (Nat.pow_le_pow_left (Nat.le_of_not_lt hge) 5) hp5
  exact ⟨hmem, hprod, hceil 5 3 (by decide) (by decide), hceil 33 20 (by decide) (by decide), hceil 51 31 (by decide) (by decide)⟩

-- SECTION 6: CHUNKED (<= 1000) SMALL-n KERNEL SWEEP FOR ALL 7 VALID k = 5 RATIOS
private def sweepAux (k a b N0 : Nat) : Nat -> Nat -> Nat -> Nat -> Nat -> Bool
  | 0, _, _, _, _ => false
  | fuel + 1, n, pn, m, pm =>
    let lhs := Nat.mul a pn
    let rhs := Nat.mul b pm
    match Nat.ble (Nat.add lhs 1) rhs with
    | true =>
      match Nat.ble N0 (Nat.add n 1) with
      | true => true
      | false =>
        let n' := Nat.add n 1
        let pn' := Nat.div (Nat.mul pn (Nat.add n' k)) n'
        match Nat.ble (Nat.add n' k) m with
        | true => sweepAux k a b N0 fuel n' pn' m pm
        | false =>
          let m' := Nat.add m 1
          sweepAux k a b N0 fuel n' pn' m' (Nat.div (Nat.mul pm (Nat.add m' k)) m')
    | false =>
      match Nat.ble (Nat.add rhs 1) lhs with
      | true =>
        let m' := Nat.add m 1
        sweepAux k a b N0 fuel n pn m' (Nat.div (Nat.mul pm (Nat.add m' k)) m')
      | false => false

private lemma sweepAux_sound {k a b N0 fuel n pn m pm : Nat}
    (hpn : pn = prodIntervalComp n k) (hpm : pm = prodIntervalComp m k) (hlo : n + k <= m)
    (hinv : ∀ m', n + k <= m' -> m' < m -> b * prodIntervalComp m' k < a * prodIntervalComp n k)
    (hs : sweepAux k a b N0 fuel n pn m pm = true) :
    ∀ n', n <= n' -> n' < N0 -> ∀ m', n' + k <= m' -> b * prodInterval m' k ≠ a * prodInterval n' k := by
  induction fuel generalizing n pn m pm with
  | zero => unfold sweepAux at hs; exact Bool.noConfusion hs
  | succ fuel ih =>
    unfold sweepAux at hs; dsimp only at hs
    set lhs := Nat.mul a pn; set rhs := Nat.mul b pm
    have hlhs : lhs = a * prodIntervalComp n k := by change a * pn = _; rw [hpn]
    have hrhs : rhs = b * prodIntervalComp m k := by change b * pm = _; rw [hpm]
    cases hlt : Nat.ble (Nat.add lhs 1) rhs with
    | true =>
      rw [hlt] at hs
      have hlt_nat : a * prodIntervalComp n k < b * prodIntervalComp m k := by
        have := (ble_succ_true_iff lhs rhs).mp hlt; omega
      have hcur : ∀ m', n + k <= m' -> b * prodInterval m' k ≠ a * prodInterval n k := by
        intro m' hm'; rw [← prodIntervalComp_eq_prodInterval, ← prodIntervalComp_eq_prodInterval]
        by_cases hcmp : m' < m
        · have := hinv m' hm' hcmp; omega
        · have := Nat.mul_le_mul_left b (prodIntervalComp_mono (k := k) (by omega : m <= m')); omega
      cases hstop : Nat.ble N0 (Nat.add n 1) with
      | true =>
        have hstop_le : N0 <= n + 1 := (ble_true_iff N0 (Nat.add n 1)).mp hstop
        intro n' hn1 hn2 m' hm'
        rw [show n' = n by omega] at hm' ⊢; exact hcur m' hm'
      | false =>
        rw [hstop] at hs
        have hpn' : Nat.div (Nat.mul pn (Nat.add (Nat.add n 1) k)) (Nat.add n 1) = prodIntervalComp (n + 1) k := by
          rw [hpn]; exact prodIntervalComp_next n k
        cases hmlo : Nat.ble (Nat.add (Nat.add n 1) k) m with
        | true =>
          rw [hmlo] at hs; have hlo' : n + 1 + k <= m := (ble_true_iff _ _).mp hmlo
          have hinv' : ∀ m', n + 1 + k <= m' -> m' < m -> b * prodIntervalComp m' k < a * prodIntervalComp (n + 1) k :=
            fun m' hm1 hm2 => by
              have := hinv m' (by omega) hm2
              have := Nat.mul_le_mul_left a (prodIntervalComp_mono (k := k) (by omega : n <= n + 1))
              omega
          have htail := ih hpn' hpm hlo' hinv' hs
          intro n' hn1 hn2 m' hm'
          by_cases hneq : n' = n
          · rw [hneq] at hm' ⊢; exact hcur m' hm'
          · exact htail n' (by omega) hn2 m' hm'
        | false =>
          rw [hmlo] at hs; have hlt_m : m < n + 1 + k := (ble_false_iff (Nat.add (Nat.add n 1) k) m).mp hmlo
          have hpm' : Nat.div (Nat.mul pm (Nat.add (Nat.add m 1) k)) (Nat.add m 1) = prodIntervalComp (m + 1) k := by
            rw [hpm]; exact prodIntervalComp_next m k
          have htail := ih hpn' hpm' (by omega) (fun _ h1 h2 => by omega) hs
          intro n' hn1 hn2 m' hm'
          by_cases hneq : n' = n
          · rw [hneq] at hm' ⊢; exact hcur m' hm'
          · exact htail n' (by omega) hn2 m' hm'
    | false =>
      rw [hlt] at hs
      cases hgt : Nat.ble (Nat.add rhs 1) lhs with
      | false => rw [hgt] at hs; exact Bool.noConfusion hs
      | true =>
        rw [hgt] at hs
        have hgt_nat : b * prodIntervalComp m k < a * prodIntervalComp n k := by
          have := (ble_succ_true_iff rhs lhs).mp hgt; omega
        have hpm' : Nat.div (Nat.mul pm (Nat.add (Nat.add m 1) k)) (Nat.add m 1) = prodIntervalComp (m + 1) k := by
          rw [hpm]; exact prodIntervalComp_next m k
        refine ih hpn hpm' (by omega) (fun m' hm1 hm2 => ?_) hs
        by_cases hcmp : m' < m
        · exact hinv m' hm1 hcmp
        · rw [show m' = m by omega]; exact hgt_nat

private def checkChunk (a b nStart nStop mStart : Nat) : Bool :=
  let pn := prodIntervalComp nStart 5
  let pm := prodIntervalComp mStart 5
  let okStart :=
    match Nat.ble (Nat.add nStart 5) mStart with
    | false => false
    | true =>
      match Nat.beq (Nat.add nStart 5) mStart with
      | true => true
      | false =>
        Nat.ble (Nat.add (Nat.mul b (prodIntervalComp (Nat.sub mStart 1) 5)) 1) (Nat.mul a pn)
  match okStart with
  | false => false
  | true =>
    let len := Nat.sub nStop nStart
    let fuel := Nat.add (Nat.mul 3 len) 64
    sweepAux 5 a b nStop fuel nStart pn mStart pm

private lemma checkChunk_sound {a b nStart nStop mStart : Nat}
    (h : checkChunk a b nStart nStop mStart = true) :
    ∀ n, nStart <= n -> n < nStop -> ∀ m, n + 5 <= m -> b * prodInterval m 5 ≠ a * prodInterval n 5 := by
  unfold checkChunk at h; dsimp only at h
  cases hlo : Nat.ble (Nat.add nStart 5) mStart with
  | false => rw [hlo] at h; exact Bool.noConfusion h
  | true =>
    rw [hlo] at h; have hlo_nat : nStart + 5 <= mStart := (ble_true_iff _ _).mp hlo
    cases heq : Nat.beq (Nat.add nStart 5) mStart with
    | true =>
      rw [heq] at h; dsimp only at h
      have heq_nat : nStart + 5 = mStart := (beq_true_iff _ _).mp heq
      exact sweepAux_sound rfl rfl hlo_nat (fun m' h1 h2 => by omega) h
    | false =>
      rw [heq] at h
      cases hprev : Nat.ble (Nat.add (Nat.mul b (prodIntervalComp (Nat.sub mStart 1) 5)) 1) (Nat.mul a (prodIntervalComp nStart 5)) with
      | false => rw [hprev] at h; exact Bool.noConfusion h
      | true =>
        rw [hprev] at h; dsimp only at h
        have hprev_nat : b * prodIntervalComp (mStart - 1) 5 < a * prodIntervalComp nStart 5 := by
          have := (ble_succ_true_iff _ _).mp hprev
          rwa [nat_mul_eq, nat_mul_eq, nat_sub_eq] at this
        refine sweepAux_sound rfl rfl hlo_nat (fun m' h1 h2 => ?_) h
        have hmono := Nat.mul_le_mul_left b (prodIntervalComp_mono (k := 5) (by omega : m' <= mStart - 1))
        omega

private theorem k5_chunk_2_1_0 : checkChunk 2 1 0 765 5 = true := by decide +kernel
private theorem k5_chunk_3_1_0 : checkChunk 3 1 0 600 5 = true := by decide +kernel
private theorem k5_chunk_3_1_1 : checkChunk 3 1 600 1167 749 = true := by decide +kernel
private theorem k5_chunk_3_2_0 : checkChunk 3 2 0 395 5 = true := by decide +kernel
private theorem k5_chunk_4_1_0 : checkChunk 4 1 0 950 5 = true := by decide +kernel
private theorem k5_chunk_4_1_1 : checkChunk 4 1 950 1900 1255 = true := by decide +kernel
private theorem k5_chunk_4_1_2 : checkChunk 4 1 1900 2785 2509 = true := by decide +kernel
private theorem k5_chunk_4_3_0 : checkChunk 4 3 0 1000 5 = true := by decide +kernel
private theorem k5_chunk_4_3_1 : checkChunk 4 3 1000 2000 1060 = true := by decide +kernel
private theorem k5_chunk_4_3_2 : checkChunk 4 3 2000 2949 2119 = true := by decide +kernel
private theorem k5_chunk_6_1_0 : checkChunk 6 1 0 461 5 = true := by decide +kernel
private theorem k5_chunk_12_1_0 : checkChunk 12 1 0 607 5 = true := by decide +kernel

private def smallNBound5 : Nat -> Nat -> Nat
  | 2, 1 => 765
  | 3, 1 => 1167
  | 3, 2 => 395
  | 4, 1 => 2785
  | 4, 3 => 2949
  | 6, 1 => 461
  | 12, 1 => 607
  | _, _ => 0

private theorem k5_no_sol_below_bound {a b n m : Nat}
    (hab : (a, b) ∈ validRatios5) (hn : n < smallNBound5 a b) (hsep : n + 5 <= m) :
    b * prodInterval m 5 ≠ a * prodInterval n 5 := by
  simp only [validRatios5, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hab
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact checkChunk_sound k5_chunk_2_1_0 n (Nat.zero_le n) hn m hsep
  · by_cases h1 : n < 600
    · exact checkChunk_sound k5_chunk_3_1_0 n (Nat.zero_le n) h1 m hsep
    · exact checkChunk_sound k5_chunk_3_1_1 n (by omega) hn m hsep
  · exact checkChunk_sound k5_chunk_3_2_0 n (Nat.zero_le n) hn m hsep
  · by_cases h1 : n < 950
    · exact checkChunk_sound k5_chunk_4_1_0 n (Nat.zero_le n) h1 m hsep
    · by_cases h2 : n < 1900
      · exact checkChunk_sound k5_chunk_4_1_1 n (by omega) h2 m hsep
      · exact checkChunk_sound k5_chunk_4_1_2 n (by omega) hn m hsep
  · by_cases h1 : n < 1000
    · exact checkChunk_sound k5_chunk_4_3_0 n (Nat.zero_le n) h1 m hsep
    · by_cases h2 : n < 2000
      · exact checkChunk_sound k5_chunk_4_3_1 n (by omega) h2 m hsep
      · exact checkChunk_sound k5_chunk_4_3_2 n (by omega) hn m hsep
  · exact checkChunk_sound k5_chunk_6_1_0 n (Nat.zero_le n) hn m hsep
  · exact checkChunk_sound k5_chunk_12_1_0 n (Nat.zero_le n) hn m hsep

private theorem k5_rough_split_leaf (m n : Nat) (hsep : n + 5 <= m)
    (hcond : 51 * (n + 5) <= 31 * (m + 5) ∨
      ∀ a b : Nat,
        ((a = 2 ∧ b = 1 ∧ 765 <= n) ∨ (a = 3 ∧ b = 1 ∧ 1167 <= n) ∨
          (a = 3 ∧ b = 2 ∧ 395 <= n) ∨ (a = 4 ∧ b = 1 ∧ 2785 <= n) ∨
          (a = 4 ∧ b = 3 ∧ 2949 <= n) ∨ (a = 6 ∧ b = 1 ∧ 461 <= n) ∨
          (a = 12 ∧ b = 1 ∧ 607 <= n)) ->
        b * prodInterval m 5 ≠ a * prodInterval n 5) :
    lInt m 5 ≠ lInt n 5 := by
  intro heq
  obtain ⟨hmem, hprod, _, _, h51⟩ := k5_valid_defect_ratios hsep heq
  rcases hcond with hge51 | hno
  · exact Nat.not_lt_of_ge hge51 h51
  · simp only [validRatios5, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb] at hprod
      by_cases hn : n < 765
      · exact k5_no_sol_below_bound (by decide : (2, 1) ∈ validRatios5) hn hsep hprod
      · exact hno 2 1 (Or.inl ⟨rfl, rfl, Nat.le_of_not_lt hn⟩) hprod
    · rw [ha, hb] at hprod
      by_cases hn : n < 1167
      · exact k5_no_sol_below_bound (by decide : (3, 1) ∈ validRatios5) hn hsep hprod
      · exact hno 3 1 (Or.inr (Or.inl ⟨rfl, rfl, Nat.le_of_not_lt hn⟩)) hprod
    · rw [ha, hb] at hprod
      by_cases hn : n < 395
      · exact k5_no_sol_below_bound (by decide : (3, 2) ∈ validRatios5) hn hsep hprod
      · exact hno 3 2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Nat.le_of_not_lt hn⟩))) hprod
    · rw [ha, hb] at hprod
      by_cases hn : n < 2785
      · exact k5_no_sol_below_bound (by decide : (4, 1) ∈ validRatios5) hn hsep hprod
      · exact hno 4 1 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Nat.le_of_not_lt hn⟩)))) hprod
    · rw [ha, hb] at hprod
      by_cases hn : n < 2949
      · exact k5_no_sol_below_bound (by decide : (4, 3) ∈ validRatios5) hn hsep hprod
      · exact hno 4 3 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Nat.le_of_not_lt hn⟩))))) hprod
    · rw [ha, hb] at hprod
      by_cases hn : n < 461
      · exact k5_no_sol_below_bound (by decide : (6, 1) ∈ validRatios5) hn hsep hprod
      · exact hno 6 1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Nat.le_of_not_lt hn⟩)))))) hprod
    · rw [ha, hb] at hprod
      by_cases hn : n < 607
      · exact k5_no_sol_below_bound (by decide : (12, 1) ∈ validRatios5) hn hsep hprod
      · exact hno 12 1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, Nat.le_of_not_lt hn⟩)))))) hprod

end OMA677RoughSplitK5

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R2_H2_R1_H1_R1_H3_R1.H2 := by
  intro m n hsep hcond
  exact OMA677RoughSplitK5.k5_rough_split_leaf m n hsep hcond
