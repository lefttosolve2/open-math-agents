import OMAReductions.R_Erdos677_erdos_677_R2_H2_R2_H2_R1_H1_R1_H3_R1
import Mathlib
-- Author: Ethan Cheung (@Ethan-prog-netizen)

namespace OMA677SharpCeilings
/-
Erdos Problem 677 -- Wall 1B Sharp Ratio Ceilings & Unconditional m < 2*n (Pure-Nat, Lean 4.33.1)
-/

open Finset

-- SECTION 1: CORE DEFINITIONS & STRICT LEGENDRE DEFECT-RATIO ENGINE
private def lInt (s k : Nat) : Nat := (Ioc s (s + k)).lcm id
private def prodInterval (s k : Nat) : Nat := ∏ i ∈ Ioc s (s + k), i
private def L_nat (k : Nat) : Nat := (Icc 1 k).lcm id

private def prodIntervalComp (s : Nat) : Nat -> Nat
  | 0 => 1
  | k + 1 => Nat.mul (prodIntervalComp s k) (Nat.add (Nat.add s k) 1)

private def lcmIntervalComp (s : Nat) : Nat -> Nat
  | 0 => 1
  | k + 1 => Nat.lcm (lcmIntervalComp s k) (Nat.add (Nat.add s k) 1)

private def L_rec : Nat -> Nat
  | 0 => 1
  | k + 1 => Nat.lcm (L_rec k) (k + 1)

private abbrev defM (s k : Nat) : Nat := prodInterval s k / lInt s k
private abbrev redM (m n k : Nat) : Nat := defM m k / Nat.gcd (defM m k) (defM n k)
private abbrev redN (m n k : Nat) : Nat := defM n k / Nat.gcd (defM m k) (defM n k)

private abbrev vp (p n : Nat) : Nat := n.factorization p

private lemma nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
private lemma nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl

private lemma prodIntervalComp_succ (s k : Nat) :
    prodIntervalComp s (k + 1) = prodIntervalComp s k * (s + k + 1) := rfl

private lemma lcmIntervalComp_succ (s k : Nat) :
    lcmIntervalComp s (k + 1) = Nat.lcm (lcmIntervalComp s k) (s + k + 1) := rfl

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

private theorem lcmIntervalComp_eq_lcmInterval (s k : Nat) :
    lcmIntervalComp s k = lInt s k := by
  induction k with
  | zero => simp [lcmIntervalComp, lInt]
  | succ k ih =>
    rw [lcmIntervalComp_succ]
    unfold lInt at ih ⊢
    have hins : Ioc s (s + (k + 1)) = insert (s + k + 1) (Ioc s (s + k)) := by
      ext x; simp only [mem_Ioc, mem_insert]; omega
    rw [hins, lcm_insert, id_eq]
    change Nat.lcm (lcmIntervalComp s k) (s + k + 1) = Nat.lcm (s + k + 1) ((Ioc s (s + k)).lcm id)
    rw [ih, Nat.lcm_comm]

private theorem L_nat_eq_L_rec (k : Nat) : L_nat k = L_rec k := by
  induction k with
  | zero => simp [L_nat, L_rec]
  | succ k ih =>
    have h : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [L_nat, h, lcm_insert, id_eq]
    change Nat.lcm (k + 1) (L_nat k) = Nat.lcm (L_rec k) (k + 1)
    rw [ih, Nat.lcm_comm]

private lemma ioc_pos {s k x : Nat} (hx : x ∈ Ioc s (s + k)) : 0 < x := by
  have := mem_Ioc.mp hx; omega

private theorem prodInterval_pos (s k : Nat) : 0 < prodInterval s k :=
  Finset.prod_pos fun _ hx => ioc_pos hx

private lemma lcm_dvd_prod (s k : Nat) : lInt s k ∣ prodInterval s k :=
  Finset.lcm_dvd fun _ hx => Finset.dvd_prod_of_mem id hx

private theorem lcmInterval_pos (s k : Nat) : 0 < lInt s k :=
  Nat.pos_of_dvd_of_pos (lcm_dvd_prod s k) (prodInterval_pos s k)

private theorem L_nat_pos (k : Nat) : 0 < L_nat k := by
  rw [L_nat_eq_L_rec]
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.lcm_pos ih (by omega)

private lemma def_pos (s k : Nat) : 0 < defM s k :=
  Nat.pos_of_ne_zero fun h => by
    have e : lInt s k * defM s k = prodInterval s k := Nat.mul_div_cancel' (lcm_dvd_prod s k)
    rw [h, mul_zero] at e
    exact (prodInterval_pos s k).ne' e.symm

private lemma prodInterval_mono {m1 m2 k : Nat} (h : m1 <= m2) :
    prodInterval m1 k <= prodInterval m2 k := by
  rw [← prodIntervalComp_eq_prodInterval, ← prodIntervalComp_eq_prodInterval]
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    rw [prodIntervalComp_succ, prodIntervalComp_succ]
    exact Nat.mul_le_mul ih (by omega)

private lemma prodInterval_succ (s k : Nat) :
    (s + 1) * prodInterval (s + 1) k = (s + k + 1) * prodInterval s k := by
  rw [← prodIntervalComp_eq_prodInterval, ← prodIntervalComp_eq_prodInterval]
  suffices h : prodIntervalComp s k * (s + 1 + k) = (s + 1) * prodIntervalComp (s + 1) k by
    rw [show s + 1 + k = s + k + 1 by omega, Nat.mul_comm] at h; exact h.symm
  induction k with
  | zero => simp [prodIntervalComp]
  | succ k ih =>
    rw [prodIntervalComp_succ, prodIntervalComp_succ]
    have h1 : s + k + 1 = s + 1 + k := by omega
    have h2 : s + 1 + (k + 1) = s + 1 + k + 1 := by omega
    rw [h1, h2, ih, Nat.mul_assoc]

private lemma fact_mul_prod (s k : Nat) : s.factorial * prodInterval s k = (s + k).factorial := by
  induction k with
  | zero => simp [prodInterval]
  | succ k ih =>
    unfold prodInterval at ih ⊢
    rw [← Nat.add_assoc, Finset.prod_Ioc_succ_top (by omega), ← mul_assoc, ih, Nat.factorial_succ, Nat.mul_comm]

private lemma fac_mul {a b p : Nat} (ha : 0 < a) (hb : 0 < b) :
    vp p (a * b) = vp p a + vp p b := by
  rw [vp, Nat.factorization_mul ha.ne' hb.ne', Finsupp.add_apply]

private lemma dvd_of_fac {a b : Nat} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ p, p.Prime -> vp p a <= vp p b) : a ∣ b := by
  rw [← Nat.factorization_le_iff_dvd ha.ne' hb.ne']
  intro p
  by_cases hp : p.Prime
  · exact h p hp
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private lemma finset_vp_lcm {s : Finset Nat} {p : Nat} (hnz : ∀ x ∈ s, x ≠ 0) :
    vp p (s.lcm id) = s.sup (vp p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [vp]
  | insert a s ha ih =>
    have ha0 : a ≠ 0 := hnz a (mem_insert_self a s)
    have hs0 : ∀ x ∈ s, x ≠ 0 := fun x hx => hnz x (mem_insert_of_mem hx)
    have hslcm : s.lcm id ≠ 0 := by
      intro h0
      have hdv : s.lcm id ∣ ∏ x ∈ s, x := Finset.lcm_dvd fun x hx => Finset.dvd_prod_of_mem id hx
      rw [h0, zero_dvd_iff] at hdv
      exact (Finset.prod_ne_zero_iff.mpr hs0) hdv
    rw [lcm_insert, id_eq, sup_insert]
    change vp p (Nat.lcm a (s.lcm id)) = vp p a ⊔ s.sup (vp p)
    rw [vp, Nat.factorization_lcm ha0 hslcm, Finsupp.sup_apply]
    exact congrArg (vp p a ⊔ ·) (ih hs0)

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
    set d := p ^ j
    have hd : 0 < d := Nat.pow_pos hp.pos
    constructor
    · intro h
      have hle : j <= (Ioc s (s + k)).sup (vp p) := by
        have hfl := finset_vp_lcm (s := Ioc s (s + k)) (p := p) (fun _ ha => (ioc_pos ha).ne')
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

private lemma fac_diff_gap {m n k p : Nat} (hk : 1 <= k) (hnm : n <= m) (hp : p.Prime) :
    vp p (Nat.lcm k (Nat.gcd (m - n) (L_nat k))) + vp p (defM m k) <=
      vp p (defM n k) + vp p (L_nat k) := by
  set G := Nat.lcm k (Nat.gcd (m - n) (L_nat k))
  have hG_pos : 0 < G := Nat.lcm_pos (by omega) (Nat.gcd_pos_of_pos_right (m - n) (L_nat_pos k))
  have hk_dvd_L : k ∣ L_nat k := Finset.dvd_lcm (mem_Icc.mpr ⟨hk, le_rfl⟩)
  have hG_dvd_L : G ∣ L_nat k := Nat.lcm_dvd hk_dvd_L (Nat.gcd_dvd_right (m - n) (L_nat k))
  set B := prodInterval m k + prodInterval n k + L_nat k + k + 1
  have hBp : B < p ^ B := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp.two_le B)
  have hBG : G < p ^ B := lt_of_le_of_lt (Nat.le_of_dvd (L_nat_pos k) hG_dvd_L) (by omega)
  have hBL : L_nat k < p ^ B := by omega
  have hvG : vp p G = ((Ico 1 B).filter (fun j => p ^ j ∣ G)).card :=
    Nat.factorization_eq_card_pow_dvd_of_lt hp hG_pos hBG
  have hvL : vp p (L_nat k) = ((Ico 1 B).filter (fun j => p ^ j ∣ L_nat k)).card :=
    Nat.factorization_eq_card_pow_dvd_of_lt hp (L_nat_pos k) hBL
  have hBm : prodInterval m k < B := by omega
  have hBn : prodInterval n k < B := by omega
  rw [fac_def_sum hk hp hBm, fac_def_sum hk hp hBn, hvG, hvL,
    card_filter_eq_sum, card_filter_eq_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  set d := p ^ j
  have hd : 0 < d := Nat.pow_pos hp.pos
  rw [Nat.add_div hd, Nat.add_div hd]
  by_cases hdG : d ∣ G
  · have hdL : d ∣ L_nat k := hdG.trans hG_dvd_L
    have hor : d ∣ k ∨ d ∣ m - n := by
      have hfac := (hp.pow_dvd_iff_le_factorization hG_pos.ne').mp hdG
      have hgcd_pos : 0 < Nat.gcd (m - n) (L_nat k) := Nat.gcd_pos_of_pos_right (m - n) (L_nat_pos k)
      have hlcm : G.factorization p = max (k.factorization p) ((Nat.gcd (m - n) (L_nat k)).factorization p) := by
        dsimp [G]; rw [Nat.factorization_lcm (by omega) hgcd_pos.ne', Finsupp.sup_apply]
      rw [hlcm, le_max_iff] at hfac
      rcases hfac with h1 | h2
      · exact Or.inl ((hp.pow_dvd_iff_le_factorization (by omega)).mpr h1)
      · exact Or.inr (((hp.pow_dvd_iff_le_factorization hgcd_pos.ne').mpr h2).trans (Nat.gcd_dvd_left (m - n) (L_nat k)))
    simp only [hdG, hdL, ↓reduceIte]
    rcases hor with hdk | hdgap
    · have hkm := Nat.mod_eq_zero_of_dvd hdk
      have := Nat.mod_lt m hd; have := Nat.mod_lt n hd
      split_ifs <;> omega
    · obtain ⟨q, hq⟩ := hdgap
      have hm_eq : m = n + d * q := by omega
      have hmod : m % d = n % d := by rw [hm_eq, Nat.add_mul_mod_self_left]
      rw [hmod]; split_ifs <;> omega
  · by_cases hle : d <= k
    · have hdL : d ∣ L_nat k := Finset.dvd_lcm (mem_Icc.mpr ⟨hd, hle⟩)
      simp only [hdG, hdL, ↓reduceIte]
      split_ifs <;> omega
    · rw [Nat.div_eq_of_lt (by omega : k < d)]
      simp only [hdG, ↓reduceIte]
      split_ifs <;> omega

private theorem gap_lcm_mul_prod_le {m n k : Nat} (hk : 1 <= k) (hnm : n <= m)
    (heq : lInt m k = lInt n k) :
    Nat.lcm k (Nat.gcd (m - n) (L_nat k)) * prodInterval m k <= L_nat k * prodInterval n k := by
  set G := Nat.lcm k (Nat.gcd (m - n) (L_nat k))
  have hG_pos : 0 < G := Nat.lcm_pos (by omega) (Nat.gcd_pos_of_pos_right (m - n) (L_nat_pos k))
  have hdvd : G * defM m k ∣ defM n k * L_nat k :=
    dvd_of_fac (Nat.mul_pos hG_pos (def_pos m k)) (Nat.mul_pos (def_pos n k) (L_nat_pos k)) fun p hp => by
      rw [fac_mul hG_pos (def_pos m k), fac_mul (def_pos n k) (L_nat_pos k)]
      exact fac_diff_gap hk hnm hp
  have hm := Nat.mul_dvd_mul_left (lInt m k) hdvd
  have hl : lInt m k * (G * defM m k) = G * prodInterval m k := by
    calc lInt m k * (G * defM m k)
        = G * (lInt m k * defM m k) := by ring
      _ = G * prodInterval m k := by rw [Nat.mul_div_cancel' (lcm_dvd_prod m k)]
  have hr : lInt m k * (defM n k * L_nat k) = L_nat k * prodInterval n k := by
    calc lInt m k * (defM n k * L_nat k)
        = L_nat k * (lInt n k * defM n k) := by rw [heq]; ring
      _ = L_nat k * prodInterval n k := by rw [Nat.mul_div_cancel' (lcm_dvd_prod n k)]
  rw [hl, hr] at hm
  exact Nat.le_of_dvd (Nat.mul_pos (L_nat_pos k) (prodInterval_pos n k)) hm

private lemma prodInterval_shift (s k : Nat) :
    prodInterval s k = ∏ i ∈ Icc 1 k, (s + i) :=
  Finset.prod_bij (fun x _ => x - s)
    (fun _ hx => by have := mem_Ioc.mp hx; exact mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun _ h1 _ h2 h => by have := mem_Ioc.mp h1; have := mem_Ioc.mp h2; omega)
    (fun i hi => by have := mem_Icc.mp hi; exact ⟨s + i, mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun _ hx => by have := mem_Ioc.mp hx; omega)

private lemma prodInterval_strict_pow_ratio {m n k : Nat} (hk : 2 <= k) (hnm : n < m) :
    prodInterval n k * (m + k) ^ k < prodInterval m k * (n + k) ^ k := by
  rw [prodInterval_shift n k, prodInterval_shift m k,
    show (m + k) ^ k = ∏ _i ∈ Icc 1 k, (m + k) by simp,
    show (n + k) ^ k = ∏ _i ∈ Icc 1 k, (n + k) by simp,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  have h1mem : (1 : Nat) ∈ Icc 1 k := mem_Icc.mpr ⟨le_rfl, by omega⟩
  rw [← Finset.mul_prod_erase (Icc 1 k) (fun i => (n + i) * (m + k)) h1mem,
      ← Finset.mul_prod_erase (Icc 1 k) (fun i => (m + i) * (n + k)) h1mem]
  have hlt1 : (n + 1) * (m + k) < (m + 1) * (n + k) := by nlinarith
  have hle_rest : ∏ i ∈ (Icc 1 k).erase 1, ((n + i) * (m + k)) <=
      ∏ i ∈ (Icc 1 k).erase 1, ((m + i) * (n + k)) :=
    Finset.prod_le_prod' fun i hi => by
      have := mem_Icc.mp (Finset.mem_of_mem_erase hi)
      nlinarith
  have hpos_rest : 0 < ∏ i ∈ (Icc 1 k).erase 1, ((n + i) * (m + k)) :=
    Finset.prod_pos fun i hi => by
      have := mem_Icc.mp (Finset.mem_of_mem_erase hi)
      exact Nat.mul_pos (by omega) (by omega)
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt1 hpos_rest)
    (Nat.mul_le_mul_left _ hle_rest)

private theorem gap_divisibility_sharpening {m n k : Nat} (hk : 2 <= k) (hsep : n + k <= m)
    (heq : lInt m k = lInt n k) :
    Nat.lcm k (Nat.gcd (m - n) (L_nat k)) * (m + k) ^ k < L_nat k * (n + k) ^ k := by
  set G := Nat.lcm k (Nat.gcd (m - n) (L_nat k))
  have hG_pos : 0 < G := Nat.lcm_pos (by omega) (Nat.gcd_pos_of_pos_right (m - n) (L_nat_pos k))
  have hP := gap_lcm_mul_prod_le (by omega) (by omega) heq
  have hrat := prodInterval_strict_pow_ratio hk (by omega : n < m)
  apply Nat.lt_of_mul_lt_mul_left (a := prodInterval n k)
  calc prodInterval n k * (G * (m + k) ^ k)
      = G * (prodInterval n k * (m + k) ^ k) := by ring
    _ < G * (prodInterval m k * (n + k) ^ k) := Nat.mul_lt_mul_of_pos_left hrat hG_pos
    _ = (G * prodInterval m k) * (n + k) ^ k := by ring
    _ <= (L_nat k * prodInterval n k) * (n + k) ^ k := Nat.mul_le_mul_right _ hP
    _ = prodInterval n k * (L_nat k * (n + k) ^ k) := by ring

private theorem defect_ratio_strict {m n k : Nat} (hk : 2 <= k) (hsep : n + k <= m)
    (heq : lInt m k = lInt n k) :
    k * (m + k) ^ k < L_nat k * (n + k) ^ k := by
  have hk_le : k <= Nat.lcm k (Nat.gcd (m - n) (L_nat k)) :=
    Nat.le_of_dvd (Nat.lcm_pos (by omega) (Nat.gcd_pos_of_pos_right (m - n) (L_nat_pos k)))
      (Nat.dvd_lcm_left k _)
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hk_le) (gap_divisibility_sharpening hk hsep heq)

private theorem k_mul_prod_le_L_nat_mul_prod {m n k : Nat} (hk : 1 <= k) (hnm : n <= m)
    (heq : lInt m k = lInt n k) :
    k * prodInterval m k <= L_nat k * prodInterval n k := by
  have hk_le : k <= Nat.lcm k (Nat.gcd (m - n) (L_nat k)) :=
    Nat.le_of_dvd (Nat.lcm_pos (by omega) (Nat.gcd_pos_of_pos_right (m - n) (L_nat_pos k)))
      (Nat.dvd_lcm_left k _)
  exact le_trans (Nat.mul_le_mul_right _ hk_le) (gap_lcm_mul_prod_le hk hnm heq)

private theorem ratio_bound_of_mul_L_nat_le {m n k P Q : Nat} (hk : 2 <= k) (hsep : n + k <= m)
    (heq : lInt m k = lInt n k) (hQ : 0 < Q)
    (hL : Q ^ k * L_nat k <= k * P ^ k) :
    Q * (m + k) < P * (n + k) := by
  have hpow : k * (Q * (m + k)) ^ k < k * (P * (n + k)) ^ k := by
    calc k * (Q * (m + k)) ^ k
        = Q ^ k * (k * (m + k) ^ k) := by rw [mul_pow]; ring
      _ < Q ^ k * (L_nat k * (n + k) ^ k) :=
          Nat.mul_lt_mul_of_pos_left (defect_ratio_strict hk hsep heq) (Nat.pow_pos hQ)
      _ = (Q ^ k * L_nat k) * (n + k) ^ k := by ring
      _ <= (k * P ^ k) * (n + k) ^ k := Nat.mul_le_mul_right _ hL
      _ = k * (P * (n + k)) ^ k := by rw [mul_pow]; ring
  have hlt := Nat.lt_of_mul_lt_mul_left hpow
  by_contra hge
  exact Nat.not_lt.mpr (Nat.pow_le_pow_left (Nat.le_of_not_lt hge) k) hlt

-- SECTION 2: UNIFORM 85/36 & OPTIMAL PER-k SHARP RATIO CEILINGS (5 <= k <= 28)
private def L_tbl : Nat -> Nat
  | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 6 | 4 => 12 | 5 => 60 | 6 => 60 | 7 => 420
  | 8 => 840 | 9 => 2520 | 10 => 2520 | 11 => 27720 | 12 => 27720 | 13 => 360360
  | 14 => 360360 | 15 => 360360 | 16 => 720720 | 17 => 12252240 | 18 => 12252240
  | 19 => 232792560 | 20 => 232792560 | 21 => 232792560 | 22 => 232792560
  | 23 => 5354228880 | 24 => 5354228880 | 25 => 26771144400 | 26 => 26771144400
  | 27 => 80313433200 | 28 => 80313433200 | _ => 0

private lemma L_rec_eq_tbl : ∀ k ∈ List.range 29, L_rec k = L_tbl k := by decide

private lemma L_nat_eq_tbl {k : Nat} (hk : k <= 28) : L_nat k = L_tbl k := by
  rw [L_nat_eq_L_rec]; exact L_rec_eq_tbl k (List.mem_range.mpr (by omega))

private def checkUniform85_36 : Bool :=
  (List.range 29).all fun k =>
    match Nat.ble 5 k with
    | false => true
    | true => Nat.ble (Nat.mul (Nat.pow 36 k) (L_tbl k)) (Nat.mul k (Nat.pow 85 k))

private theorem checkUniform85_36_ok : checkUniform85_36 = true := by decide +kernel

private theorem uniform_sharp_ratio_ceiling_5_28 {m n k : Nat} (hk5 : 5 <= k) (hk28 : k <= 28)
    (hsep : n + k <= m) (heq : lInt m k = lInt n k) :
    36 * (m + k) < 85 * (n + k) := by
  have hall := checkUniform85_36_ok
  unfold checkUniform85_36 at hall
  rw [List.all_eq_true] at hall
  have hk := hall k (List.mem_range.mpr (by omega))
  have h5 : Nat.ble 5 k = true := Nat.ble_eq.mpr hk5
  rw [h5] at hk
  have hle : 36 ^ k * L_tbl k <= k * 85 ^ k := Nat.ble_eq.mp hk
  rw [← L_nat_eq_tbl hk28] at hle
  exact ratio_bound_of_mul_L_nat_le (by omega) hsep heq (by omega) hle

private def sharpCeilingQ10 : Nat -> Nat × Nat
  | 5 => (5, 3) | 6 => (3, 2) | 7 => (9, 5) | 8 => (9, 5)
  | 9 => (15, 8) | 10 => (7, 4) | 11 => (21, 10) | 12 => (2, 1)
  | 13 => (11, 5) | 14 => (21, 10) | 15 => (2, 1) | 16 => (2, 1)
  | 17 => (20, 9) | 18 => (19, 9) | 19 => (19, 8) | 20 => (16, 7)
  | 21 => (13, 6) | 22 => (21, 10) | 23 => (7, 3) | 24 => (9, 4)
  | 25 => (23, 10) | 26 => (20, 9) | 27 => (9, 4) | 28 => (11, 5)
  | _ => (85, 36)

private def sharpCeilingQ36 : Nat -> Nat × Nat
  | 5 => (51, 31) | 6 => (47, 32) | 7 => (9, 5) | 8 => (34, 19)
  | 9 => (58, 31) | 10 => (40, 23) | 11 => (53, 26) | 12 => (21, 11)
  | 13 => (11, 5) | 14 => (31, 15) | 15 => (49, 25) | 16 => (43, 22)
  | 17 => (73, 33) | 18 => (19, 9) | 19 => (85, 36) | 20 => (79, 35)
  | 21 => (13, 6) | 22 => (48, 23) | 23 => (37, 16) | 24 => (78, 35)
  | 25 => (23, 10) | 26 => (20, 9) | 27 => (9, 4) | 28 => (61, 28)
  | _ => (85, 36)

private def checkTableCeiling (tbl : Nat -> Nat × Nat) : Bool :=
  (List.range 29).all fun k =>
    match Nat.ble 5 k with
    | false => true
    | true =>
      let pq := tbl k
      Nat.ble 1 pq.2 && Nat.ble (Nat.mul (Nat.pow pq.2 k) (L_tbl k)) (Nat.mul k (Nat.pow pq.1 k))

private theorem checkTableQ10_ok : checkTableCeiling sharpCeilingQ10 = true := by decide +kernel
private theorem checkTableQ36_ok : checkTableCeiling sharpCeilingQ36 = true := by decide +kernel

private theorem ceiling_of_table {tbl : Nat -> Nat × Nat} (hok : checkTableCeiling tbl = true)
    {m n k : Nat} (hk5 : 5 <= k) (hk28 : k <= 28)
    (hsep : n + k <= m) (heq : lInt m k = lInt n k) :
    (tbl k).2 * (m + k) < (tbl k).1 * (n + k) := by
  unfold checkTableCeiling at hok
  rw [List.all_eq_true] at hok
  have hk := hok k (List.mem_range.mpr (by omega))
  have h5 : Nat.ble 5 k = true := Nat.ble_eq.mpr hk5
  rw [h5] at hk
  simp only [Bool.and_eq_true] at hk
  have hQ : 1 <= (tbl k).2 := Nat.ble_eq.mp hk.1
  have hL : (tbl k).2 ^ k * L_tbl k <= k * (tbl k).1 ^ k := Nat.ble_eq.mp hk.2
  rw [← L_nat_eq_tbl hk28] at hL
  exact ratio_bound_of_mul_L_nat_le (by omega) hsep heq (by omega) hL

private theorem sharp_ceiling_small_den_5_28 {m n k : Nat} (hk5 : 5 <= k) (hk28 : k <= 28)
    (hsep : n + k <= m) (heq : lInt m k = lInt n k) :
    (sharpCeilingQ10 k).2 * (m + k) < (sharpCeilingQ10 k).1 * (n + k) :=
  ceiling_of_table checkTableQ10_ok hk5 hk28 hsep heq

private theorem per_k_sharp_ratio_ceiling {m n k : Nat} (hk5 : 5 <= k) (hk28 : k <= 28)
    (hsep : n + k <= m) (heq : lInt m k = lInt n k) :
    (sharpCeilingQ36 k).2 * (m + k) < (sharpCeilingQ36 k).1 * (n + k) :=
  ceiling_of_table checkTableQ36_ok hk5 hk28 hsep heq

-- SECTION 3: EXACT m + k < 2 * (n + k) AND UNCONDITIONAL m < 2 * n FOR 9 VALUES OF k
private def lt2Set : List Nat := [5, 6, 7, 8, 9, 10, 12, 15, 16]

private def checkLt2Offset : Bool :=
  lt2Set.all fun k => Nat.ble 2 k && Nat.ble k 28 && Nat.ble (L_tbl k) (Nat.mul k (Nat.pow 2 k))

private theorem checkLt2Offset_ok : checkLt2Offset = true := by decide +kernel

private theorem ratio_lt_two_offset_9 {m n k : Nat} (hk : k ∈ lt2Set)
    (hsep : n + k <= m) (heq : lInt m k = lInt n k) :
    m + k < 2 * (n + k) := by
  have hall := checkLt2Offset_ok
  unfold checkLt2Offset at hall
  rw [List.all_eq_true] at hall
  have h1 := hall k hk
  simp only [Bool.and_eq_true] at h1
  have hk2 : 2 <= k := Nat.ble_eq.mp h1.1.1
  have hk28 : k <= 28 := Nat.ble_eq.mp h1.1.2
  have hL : L_tbl k <= k * 2 ^ k := Nat.ble_eq.mp h1.2
  rw [← L_nat_eq_tbl hk28] at hL
  simpa using ratio_bound_of_mul_L_nat_le hk2 hsep heq Nat.zero_lt_one (by simpa using hL)

-- 5-line monotonicity lemma for prodInterval (2*n) k / prodInterval n k
private lemma prodInterval_double_ratio_mono (n k : Nat) :
    prodInterval (n + 1) k * prodInterval (2 * n) k <=
      prodInterval n k * prodInterval (2 * (n + 1)) k := by
  have hs1 := prodInterval_succ (2 * n) k
  have hs2 := prodInterval_succ (2 * n + 1) k
  have hsn := prodInterval_succ n k
  have h2step : (2 * n + 1) * (2 * n + 2) * prodInterval (2 * (n + 1)) k =
      (2 * n + k + 1) * (2 * n + k + 2) * prodInterval (2 * n) k := by
    have hmul : (2 * n + 1) * ((2 * n + 2) * prodInterval (2 * (n + 1)) k) =
        (2 * n + k + 2) * ((2 * n + 1) * prodInterval (2 * n + 1) k) := by
      have h2' : (2 * n + 2) * prodInterval (2 * (n + 1)) k =
          (2 * n + k + 2) * prodInterval (2 * n + 1) k := by
        simpa [show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
               show 2 * n + 1 + 1 = 2 * n + 2 by omega,
               show 2 * n + 1 + k + 1 = 2 * n + k + 2 by omega] using hs2
      rw [h2']; ring
    rw [hs1] at hmul; linarith
  have hineq : (2 * n + 1) * (2 * n + 2) * (n + k + 1) <=
      (n + 1) * ((2 * n + k + 1) * (2 * n + k + 2)) := by
    have hdiff : (n + 1) * ((2 * n + k + 1) * (2 * n + k + 2)) =
        (2 * n + 1) * (2 * n + 2) * (n + k + 1) + (n + 1) * (k * k + k) := by ring
    omega
  have hpos : 0 < (n + 1) * ((2 * n + 1) * (2 * n + 2)) := by positivity
  apply Nat.le_of_mul_le_mul_left _ hpos
  calc (n + 1) * ((2 * n + 1) * (2 * n + 2)) * (prodInterval (n + 1) k * prodInterval (2 * n) k)
      = (2 * n + 1) * (2 * n + 2) * ((n + 1) * prodInterval (n + 1) k) * prodInterval (2 * n) k := by ring
    _ = ((2 * n + 1) * (2 * n + 2) * (n + k + 1)) * (prodInterval n k * prodInterval (2 * n) k) := by
        rw [hsn]; ring
    _ <= ((n + 1) * ((2 * n + k + 1) * (2 * n + k + 2))) * (prodInterval n k * prodInterval (2 * n) k) :=
        Nat.mul_le_mul_right _ hineq
    _ = (n + 1) * prodInterval n k * ((2 * n + k + 1) * (2 * n + k + 2) * prodInterval (2 * n) k) := by ring
    _ = (n + 1) * prodInterval n k * ((2 * n + 1) * (2 * n + 2) * prodInterval (2 * (n + 1)) k) := by
        rw [← h2step]
    _ = (n + 1) * ((2 * n + 1) * (2 * n + 2)) * (prodInterval n k * prodInterval (2 * (n + 1)) k) := by ring

private lemma double_prod_gt_of_ge {k N2 n : Nat}
    (hN : L_nat k * prodInterval N2 k < k * prodInterval (2 * N2) k) (hn : N2 <= n) :
    L_nat k * prodInterval n k < k * prodInterval (2 * n) k := by
  induction hn with
  | refl => exact hN
  | @step r _ ih =>
    apply Nat.lt_of_mul_lt_mul_left (a := prodInterval r k)
    calc prodInterval r k * (L_nat k * prodInterval (r + 1) k)
        = prodInterval (r + 1) k * (L_nat k * prodInterval r k) := by ring
      _ < prodInterval (r + 1) k * (k * prodInterval (2 * r) k) :=
          Nat.mul_lt_mul_of_pos_left ih (prodInterval_pos (r + 1) k)
      _ = k * (prodInterval (r + 1) k * prodInterval (2 * r) k) := by ring
      _ <= k * (prodInterval r k * prodInterval (2 * (r + 1)) k) :=
          Nat.mul_le_mul_left k (prodInterval_double_ratio_mono r k)
      _ = prodInterval r k * (k * prodInterval (2 * (r + 1)) k) := by ring

-- Pure GMP-kernel modular divisor witness: if any x in (m, m+k] fails to divide prodInterval n k, then lInt m k != lInt n k
private def hasNonDvd (pn m : Nat) : Nat -> Bool
  | 0 => false
  | j + 1 =>
    match Nat.beq (Nat.mod pn (Nat.add (Nat.add m j) 1)) 0 with
    | false => true
    | true => hasNonDvd pn m j

private lemma hasNonDvd_sound {pn m k : Nat} (h : hasNonDvd pn m k = true) :
    ∃ x ∈ Ioc m (m + k), ¬ (x ∣ pn) := by
  induction k with
  | zero => unfold hasNonDvd at h; exact Bool.noConfusion h
  | succ j ih =>
    unfold hasNonDvd at h
    cases hmod : Nat.beq (Nat.mod pn (Nat.add (Nat.add m j) 1)) 0 with
    | false =>
      refine ⟨m + j + 1, mem_Ioc.mpr ⟨by omega, by omega⟩, fun hdvd => ?_⟩
      have h0 : Nat.mod pn (Nat.add (Nat.add m j) 1) = 0 := Nat.mod_eq_zero_of_dvd hdvd
      have htr : Nat.beq (Nat.mod pn (Nat.add (Nat.add m j) 1)) 0 = true := Nat.beq_eq.mpr h0
      rw [htr] at hmod; exact Bool.noConfusion hmod
    | true =>
      rw [hmod] at h
      obtain ⟨x, hx, hnd⟩ := ih h
      have hx' := mem_Ioc.mp hx
      exact ⟨x, mem_Ioc.mpr ⟨hx'.1, by omega⟩, hnd⟩

private def checkMWindow (k Lk pn : Nat) : Nat -> Nat -> Bool
  | _, 0 => true
  | m, len + 1 =>
    let pm := prodIntervalComp m k
    let ok :=
      match Nat.ble (Nat.add (Nat.mul Lk pn) 1) (Nat.mul k pm) with
      | true => true
      | false => hasNonDvd pn m k
    match ok with
    | false => false
    | true => checkMWindow k Lk pn (Nat.add m 1) len

private def checkNRange (k Lk : Nat) : Nat -> Bool
  | 0 => true
  | n + 1 =>
    let lo := match Nat.ble (Nat.add n k) (Nat.mul 2 n) with | true => Nat.mul 2 n | false => Nat.add n k
    let hi := Nat.add (Nat.mul 2 n) k
    let ok :=
      match Nat.ble hi lo with
      | true => true
      | false => checkMWindow k Lk (prodIntervalComp n k) lo (Nat.sub hi lo)
    match ok with
    | false => false
    | true => checkNRange k Lk n

private def checkLt2Strict (k N2 : Nat) : Bool :=
  let Lk := L_tbl k
  Nat.ble (Nat.add (Nat.mul Lk (prodIntervalComp N2 k)) 1)
          (Nat.mul k (prodIntervalComp (Nat.mul 2 N2) k)) &&
  checkNRange k Lk N2

private lemma checkMWindow_sound {k Lk n pn m len : Nat}
    (hLk : Lk = L_nat k) (hpn : pn = prodInterval n k)
    (hok : checkMWindow k Lk pn m len = true) :
    ∀ m', m <= m' -> m' < m + len ->
      L_nat k * prodInterval n k < k * prodInterval m' k ∨ lInt m' k ≠ lInt n k := by
  induction len generalizing m with
  | zero => intro m' h1 h2; omega
  | succ len ih =>
    unfold checkMWindow at hok
    dsimp only at hok
    cases hprod : Nat.ble (Nat.add (Nat.mul Lk pn) 1) (Nat.mul k (prodIntervalComp m k)) with
    | true =>
      rw [hprod] at hok
      dsimp only at hok
      have hlt : L_nat k * prodInterval n k < k * prodInterval m k := by
        have h1 := Nat.ble_eq.mp hprod
        rw [nat_add_eq, nat_mul_eq, nat_mul_eq, hLk, hpn, prodIntervalComp_eq_prodInterval] at h1
        omega
      intro m' h1 h2
      by_cases hm : m' = m
      · rw [hm]; exact Or.inl hlt
      · exact ih hok m' (by rw [nat_add_eq]; omega) (by rw [nat_add_eq]; omega)
    | false =>
      rw [hprod] at hok
      cases hnd : hasNonDvd pn m k with
      | false => rw [hnd] at hok; exact Bool.noConfusion hok
      | true =>
        rw [hnd] at hok
        dsimp only at hok
        have hne : lInt m k ≠ lInt n k := by
          intro heq
          obtain ⟨x, hx, hnot⟩ := hasNonDvd_sound hnd
          have hdvd : x ∣ pn := by
            rw [hpn]
            exact (Finset.dvd_lcm hx).trans (heq ▸ lcm_dvd_prod n k)
          exact hnot hdvd
        intro m' h1 h2
        by_cases hm : m' = m
        · rw [hm]; exact Or.inr hne
        · exact ih hok m' (by rw [nat_add_eq]; omega) (by rw [nat_add_eq]; omega)

private lemma checkNRange_sound {k Lk N2 : Nat} (hLk : Lk = L_nat k)
    (hok : checkNRange k Lk N2 = true) :
    ∀ n < N2, ∀ m, n + k <= m -> 2 * n <= m -> m < 2 * n + k ->
      L_nat k * prodInterval n k < k * prodInterval m k ∨ lInt m k ≠ lInt n k := by
  induction N2 with
  | zero => intro n hn; omega
  | succ N2 ih =>
    unfold checkNRange at hok
    dsimp only at hok
    set lo := match Nat.ble (Nat.add N2 k) (Nat.mul 2 N2) with | true => Nat.mul 2 N2 | false => Nat.add N2 k
    set hi := Nat.add (Nat.mul 2 N2) k
    have hlo_le : ∀ m, N2 + k <= m -> 2 * N2 <= m -> lo <= m := fun m h1 h2 => by
      dsimp only [lo]
      cases Nat.ble (Nat.add N2 k) (Nat.mul 2 N2) with
      | true => exact h2
      | false => exact h1
    cases hhi : Nat.ble hi lo with
    | true =>
      rw [hhi] at hok; dsimp only at hok
      have hge : hi <= lo := Nat.ble_eq.mp hhi
      intro n hn m h1 h2 h3
      by_cases hlt : n < N2
      · exact ih hok n hlt m h1 h2 h3
      · obtain rfl : n = N2 := by omega
        have := hlo_le m h1 h2
        have hhi_eq : hi = 2 * n + k := rfl
        omega
    | false =>
      rw [hhi] at hok
      cases hwin : checkMWindow k Lk (prodIntervalComp N2 k) lo (Nat.sub hi lo) with
      | false => rw [hwin] at hok; exact Bool.noConfusion hok
      | true =>
        rw [hwin] at hok; dsimp only at hok
        have hlo_lt_hi : lo < hi := by
          by_contra hge
          have htr : Nat.ble hi lo = true := Nat.ble_eq.mpr (by omega)
          rw [htr] at hhi; exact Bool.noConfusion hhi
        intro n hn m h1 h2 h3
        by_cases hlt : n < N2
        · exact ih hok n hlt m h1 h2 h3
        · obtain rfl : n = N2 := by omega
          have hlo_m := hlo_le m h1 h2
          have hm_hi : m < lo + Nat.sub hi lo := by
            have hhi_eq : hi = 2 * n + k := rfl
            change m < lo + (hi - lo); omega
          exact checkMWindow_sound hLk (prodIntervalComp_eq_prodInterval n k) hwin m hlo_m hm_hi

private lemma strict_lt_two_of_check {k N2 : Nat} (hk : k ∈ lt2Set)
    (hok : checkLt2Strict k N2 = true) :
    ∀ m n, n + k <= m -> lInt m k = lInt n k -> m < 2 * n := by
  have hk_bnd : 1 <= k ∧ k <= 28 :=
    (by decide : ∀ x ∈ lt2Set, 1 <= x ∧ x <= 28) k hk
  unfold checkLt2Strict at hok
  simp only [Bool.and_eq_true] at hok
  have hN2 : L_nat k * prodInterval N2 k < k * prodInterval (2 * N2) k := by
    have h1 := Nat.ble_eq.mp hok.1
    rw [nat_add_eq, nat_mul_eq, nat_mul_eq, nat_mul_eq,
      ← L_nat_eq_tbl hk_bnd.2, prodIntervalComp_eq_prodInterval, prodIntervalComp_eq_prodInterval] at h1
    omega
  have hsmall := checkNRange_sound (L_nat_eq_tbl hk_bnd.2).symm hok.2
  intro m n hsep heq
  have hoff := ratio_lt_two_offset_9 hk hsep heq
  have hP := k_mul_prod_le_L_nat_mul_prod hk_bnd.1 (by omega) heq
  by_contra hge
  have hm2n : 2 * n <= m := by omega
  by_cases hn : n < N2
  · rcases hsmall n hn m hsep hm2n (by omega) with hlt | hne
    · omega
    · exact hne heq
  · have hbig := double_prod_gt_of_ge hN2 (by omega : N2 <= n)
    have hmono : k * prodInterval (2 * n) k <= k * prodInterval m k :=
      Nat.mul_le_mul_left k (prodInterval_mono hm2n)
    omega

private theorem checkLt2_5_ok : checkLt2Strict 5 6 = true := by decide +kernel
private theorem checkLt2_6_ok : checkLt2Strict 6 3 = true := by decide +kernel
private theorem checkLt2_7_ok : checkLt2Strict 7 15 = true := by decide +kernel
private theorem checkLt2_8_ok : checkLt2Strict 8 17 = true := by decide +kernel
private theorem checkLt2_9_ok : checkLt2Strict 9 33 = true := by decide +kernel
private theorem checkLt2_10_ok : checkLt2Strict 10 15 = true := by decide +kernel
private theorem checkLt2_12_ok : checkLt2Strict 12 62 = true := by decide +kernel
private theorem checkLt2_15_ok : checkLt2Strict 15 186 = true := by decide +kernel
private theorem checkLt2_16_ok : checkLt2Strict 16 174 = true := by decide +kernel

private theorem ratio_lt_two_strict_9 {m n k : Nat} (hk : k ∈ lt2Set)
    (hsep : n + k <= m) (heq : lInt m k = lInt n k) :
    m < 2 * n := by
  simp only [lt2Set, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact strict_lt_two_of_check (by decide) checkLt2_5_ok m n hsep heq
  · exact strict_lt_two_of_check (by decide) checkLt2_6_ok m n hsep heq
  · exact strict_lt_two_of_check (by decide) checkLt2_7_ok m n hsep heq
  · exact strict_lt_two_of_check (by decide) checkLt2_8_ok m n hsep heq
  · exact strict_lt_two_of_check (by decide) checkLt2_9_ok m n hsep heq
  · exact strict_lt_two_of_check (by decide) checkLt2_10_ok m n hsep heq
  · exact strict_lt_two_of_check (by decide) checkLt2_12_ok m n hsep heq
  · exact strict_lt_two_of_check (by decide) checkLt2_15_ok m n hsep heq
  · exact strict_lt_two_of_check (by decide) checkLt2_16_ok m n hsep heq

private theorem sharp_ceilings_leaf (m n k : Nat) (hk5 : 5 <= k) (hk28 : k <= 28) (hsep : n + k <= m)
    (hcond : 85 * (n + k) <= 36 * (m + k) ∨
      (k ∈ ({5, 6, 7, 8, 9, 10, 12, 15, 16} : Finset Nat) ∧ 2 * n <= m)) :
    lInt m k ≠ lInt n k := by
  intro heq
  rcases hcond with h85 | ⟨hk9, hm2n⟩
  · exact Nat.not_lt_of_ge h85 (uniform_sharp_ratio_ceiling_5_28 hk5 hk28 hsep heq)
  · have hkl : k ∈ lt2Set := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk9
      rcases hk9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact Nat.not_lt_of_ge hm2n (ratio_lt_two_strict_9 hkl hsep heq)

end OMA677SharpCeilings

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R2_H2_R1_H1_R1_H3_R1.H1 := by
  intro m n k hk5 hk28 hsep hcond
  exact OMA677SharpCeilings.sharp_ceilings_leaf m n k hk5 hk28 hsep hcond
