import OMAReductions.R_oeis_a264797_R1
import Mathlib

open Finset PowerSeries OMA.S_oeis_a264797

private def ringOn (t d : ℕ) : Bool :=
  if t % 2 = 0 then decide (d ≤ t ∧ d % 4 = t % 4)
  else decide (d ≤ t ∧ d % 4 ≠ (t + 1) % 4)

private lemma rule342_bit (c : Bool) (s : ℕ) (hs : s ≤ 4) :
    (342 : ℕ).testBit (c.toNat + 2 * s) = if s = 0 then c else !c := by
  cases c <;> interval_cases s <;> decide

private lemma ringOn_step (t d : ℕ) :
    ringOn (t + 1) d =
      if (ringOn t (d + 1) || (decide (0 < d) && ringOn t (d - 1)))
      then !(ringOn t d) else ringOn t d := by
  unfold ringOn
  have ht4 : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  have hd4 : d % 4 = 0 ∨ d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3 := by omega
  rcases lt_trichotomy d t with hlt | rfl | hgt
  · rcases eq_or_ne d 0 with rfl | hd0
    · rcases ht4 with h | h | h | h <;>
        simp [h, show 1 ≤ t by omega,
          show t % 2 = (t % 4) % 2 by omega, show (t + 1) % 2 = ((t % 4) + 1) % 2 by omega,
          show (t + 1) % 4 = ((t % 4) + 1) % 4 by omega,
          show (t + 2) % 4 = ((t % 4) + 2) % 4 by omega]
    · rcases ht4 with h | h | h | h <;> rcases hd4 with g | g | g | g <;>
        simp [h, g, show 0 < d by omega, show d ≤ t by omega, show d ≤ t + 1 by omega,
          show d + 1 ≤ t by omega, show d - 1 ≤ t by omega,
          show t % 2 = (t % 4) % 2 by omega, show (t + 1) % 2 = ((t % 4) + 1) % 2 by omega,
          show (t + 1) % 4 = ((t % 4) + 1) % 4 by omega,
          show (t + 2) % 4 = ((t % 4) + 2) % 4 by omega,
          show (d + 1) % 4 = ((d % 4) + 1) % 4 by omega,
          show (d - 1) % 4 = ((d % 4) + 3) % 4 by omega]
  · rcases eq_or_ne d 0 with rfl | hd0
    · decide
    · rcases ht4 with h | h | h | h <;>
        simp [h, show 0 < d by omega, show d ≤ d + 1 by omega,
          show ¬ (d + 1 ≤ d) by omega, show d - 1 ≤ d by omega,
          show d % 2 = (d % 4) % 2 by omega, show (d + 1) % 2 = ((d % 4) + 1) % 2 by omega,
          show (d + 1) % 4 = ((d % 4) + 1) % 4 by omega,
          show (d + 2) % 4 = ((d % 4) + 2) % 4 by omega,
          show (d - 1) % 4 = ((d % 4) + 3) % 4 by omega]
  · rcases eq_or_ne d (t + 1) with rfl | hne
    · rcases ht4 with h | h | h | h <;>
        simp [h, show ¬ (t + 1 ≤ t) by omega, show ¬ (t + 2 ≤ t) by omega,
          show t % 2 = (t % 4) % 2 by omega, show (t + 1) % 2 = ((t % 4) + 1) % 2 by omega,
          show (t + 1) % 4 = ((t % 4) + 1) % 4 by omega,
          show (t + 2) % 4 = ((t % 4) + 2) % 4 by omega]
    · have h1 : ¬ (d ≤ t) := by omega
      have h2 : ¬ (d ≤ t + 1) := by omega
      have h3 : ¬ (d + 1 ≤ t) := by omega
      have h4 : ¬ (d - 1 ≤ t) := by omega
      rcases ht4 with h | h | h | h <;>
        simp [h, h1, h2, h3, h4, show t % 2 = (t % 4) % 2 by omega,
          show (t + 1) % 2 = ((t % 4) + 1) % 2 by omega]

private lemma cell_342_eq (t : ℕ) (i j : ℤ) :
    cell 342 t i j = ringOn t (i.natAbs + j.natAbs) := by
  induction t generalizing i j with
  | zero =>
    change decide (i = 0 ∧ j = 0) = ringOn 0 (i.natAbs + j.natAbs)
    unfold ringOn
    simp only [Nat.zero_mod, ↓reduceIte, decide_eq_decide]
    omega
  | succ t ih =>
    change (342 : ℕ).testBit ((cell 342 t i j).toNat + 2 *
      ((cell 342 t (i + 1) j).toNat + (cell 342 t (i - 1) j).toNat +
       (cell 342 t i (j + 1)).toNat + (cell 342 t i (j - 1)).toNat)) =
      ringOn (t + 1) (i.natAbs + j.natAbs)
    rw [ih i j, ih (i + 1) j, ih (i - 1) j, ih i (j + 1), ih i (j - 1)]
    set d := i.natAbs + j.natAbs
    set b1 := ringOn t ((i + 1).natAbs + j.natAbs)
    set b2 := ringOn t ((i - 1).natAbs + j.natAbs)
    set b3 := ringOn t (i.natAbs + (j + 1).natAbs)
    set b4 := ringOn t (i.natAbs + (j - 1).natAbs)
    set s := b1.toNat + b2.toNat + b3.toNat + b4.toNat
    have hs4 : s ≤ 4 := by
      have h1 : b1.toNat ≤ 1 := by cases b1 <;> decide
      have h2 : b2.toNat ≤ 1 := by cases b2 <;> decide
      have h3 : b3.toNat ≤ 1 := by cases b3 <;> decide
      have h4 : b4.toNat ≤ 1 := by cases b4 <;> decide
      omega
    rw [rule342_bit _ s hs4, ringOn_step]
    have hnb_eq : (s ≠ 0) ↔
        ((ringOn t (d + 1) || (decide (0 < d) && ringOn t (d - 1))) = true) := by
      have hs_iff : s ≠ 0 ↔ b1 = true ∨ b2 = true ∨ b3 = true ∨ b4 = true := by
        have hbool : ∀ x1 x2 x3 x4 : Bool,
            x1.toNat + x2.toNat + x3.toNat + x4.toNat ≠ 0 ↔
              x1 = true ∨ x2 = true ∨ x3 = true ∨ x4 = true := by decide
        exact hbool b1 b2 b3 b4
      rw [hs_iff, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      have h1_cases : (i + 1).natAbs + j.natAbs = d + 1 ∨ (0 < d ∧ (i + 1).natAbs + j.natAbs = d - 1) := by omega
      have h2_cases : (i - 1).natAbs + j.natAbs = d + 1 ∨ (0 < d ∧ (i - 1).natAbs + j.natAbs = d - 1) := by omega
      have h3_cases : i.natAbs + (j + 1).natAbs = d + 1 ∨ (0 < d ∧ i.natAbs + (j + 1).natAbs = d - 1) := by omega
      have h4_cases : i.natAbs + (j - 1).natAbs = d + 1 ∨ (0 < d ∧ i.natAbs + (j - 1).natAbs = d - 1) := by omega
      constructor
      · rintro (h | h | h | h)
        · rcases h1_cases with e | ⟨hp, e⟩
          · left; simpa [b1, e] using h
          · right; exact ⟨hp, by simpa [b1, e] using h⟩
        · rcases h2_cases with e | ⟨hp, e⟩
          · left; simpa [b2, e] using h
          · right; exact ⟨hp, by simpa [b2, e] using h⟩
        · rcases h3_cases with e | ⟨hp, e⟩
          · left; simpa [b3, e] using h
          · right; exact ⟨hp, by simpa [b3, e] using h⟩
        · rcases h4_cases with e | ⟨hp, e⟩
          · left; simpa [b4, e] using h
          · right; exact ⟨hp, by simpa [b4, e] using h⟩
      · rintro (h | ⟨hp, h⟩)
        · rcases le_or_gt 0 i with hi | hi
          · left; have e : (i + 1).natAbs + j.natAbs = d + 1 := by omega
            simpa [b1, e] using h
          · right; left; have e : (i - 1).natAbs + j.natAbs = d + 1 := by omega
            simpa [b2, e] using h
        · rcases lt_trichotomy i 0 with hi | hi | hi
          · left; have e : (i + 1).natAbs + j.natAbs = d - 1 := by omega
            simpa [b1, e] using h
          · rcases lt_trichotomy j 0 with hj | hj | hj
            · right; right; left; have e : i.natAbs + (j + 1).natAbs = d - 1 := by omega
              simpa [b3, e] using h
            · omega
            · right; right; right; have e : i.natAbs + (j - 1).natAbs = d - 1 := by omega
              simpa [b4, e] using h
          · right; left; have e : (i - 1).natAbs + j.natAbs = d - 1 := by omega
            simpa [b2, e] using h
    by_cases h0 : s = 0
    · have hf : (ringOn t (d + 1) || (decide (0 < d) && ringOn t (d - 1))) = false := by
        cases hval : (ringOn t (d + 1) || (decide (0 < d) && ringOn t (d - 1)))
        · rfl
        · exact (hnb_eq.mpr hval h0).elim
      simp [h0, hf]
    · have ht : (ringOn t (d + 1) || (decide (0 < d) && ringOn t (d - 1))) = true :=
        hnb_eq.mp h0
      simp [h0, ht]

private lemma card_diamond_ring (n r : ℕ) (hr : r ≤ n) :
    ((Icc (-(n : ℤ)) n ×ˢ Icc (-(n : ℤ)) n).filter
      (fun p => p.1.natAbs + p.2.natAbs = r)).card =
      if r = 0 then 1 else 4 * r := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp only [↓reduceIte]
    have heq : (Icc (-(n : ℤ)) n ×ˢ Icc (-(n : ℤ)) n).filter
        (fun p => p.1.natAbs + p.2.natAbs = 0) = {(0, 0)} := by
      ext ⟨i, j⟩
      simp only [mem_filter, mem_product, mem_Icc, mem_singleton, Prod.mk.injEq]
      omega
    rw [heq, card_singleton]
  · simp only [hr0, ↓reduceIte]
    let e : Fin 4 × Fin r → ℤ × ℤ := fun
      | (⟨0, _⟩, ⟨k, _⟩) => ((k : ℤ) + 1, (r : ℤ) - 1 - k)
      | (⟨1, _⟩, ⟨k, _⟩) => (-(k : ℤ), (r : ℤ) - k)
      | (⟨2, _⟩, ⟨k, _⟩) => (-((k : ℤ) + 1), -((r : ℤ) - 1 - k))
      | (⟨_, _⟩, ⟨k, _⟩) => ((k : ℤ), -((r : ℤ) - k))
    have hinj : Function.Injective e := by
      rintro ⟨⟨a, ha⟩, ⟨k1, hk1⟩⟩ ⟨⟨b, hb⟩, ⟨k2, hk2⟩⟩ h
      interval_cases a <;> interval_cases b <;>
        simp only [e, Prod.mk.injEq] at h <;>
        first | (exfalso; omega) | (exact Prod.ext rfl (Fin.ext (by change k1 = k2; omega)))
    have himg : Finset.univ.image e =
        (Icc (-(n : ℤ)) n ×ˢ Icc (-(n : ℤ)) n).filter
          (fun p => p.1.natAbs + p.2.natAbs = r) := by
      ext ⟨i, j⟩
      simp only [mem_image, mem_univ, true_and, mem_filter, mem_product, mem_Icc]
      constructor
      · rintro ⟨⟨⟨a, ha⟩, ⟨k, hk⟩⟩, heq⟩
        simp only [e] at heq
        interval_cases a <;> simp only [Prod.mk.injEq] at heq <;>
          rcases heq with ⟨rfl, rfl⟩ <;> omega
      · rintro ⟨⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩, hd⟩
        by_cases h1 : 0 < i ∧ 0 ≤ j
        · refine ⟨(⟨0, by decide⟩, ⟨(i - 1).toNat, by omega⟩), ?_⟩
          simp only [e, Prod.mk.injEq]; omega
        · by_cases h2 : i ≤ 0 ∧ 0 < j
          · refine ⟨(⟨1, by decide⟩, ⟨(-i).toNat, by omega⟩), ?_⟩
            simp only [e, Prod.mk.injEq]; omega
          · by_cases h3 : i < 0 ∧ j ≤ 0
            · refine ⟨(⟨2, by decide⟩, ⟨(-i - 1).toNat, by omega⟩), ?_⟩
              simp only [e, Prod.mk.injEq]; omega
            · refine ⟨(⟨3, by decide⟩, ⟨i.toNat, by omega⟩), ?_⟩
              simp only [e, Prod.mk.injEq]; omega
    rw [← himg, card_image_of_injective _ hinj, card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]

private lemma onCount_342_eq_sum (n : ℕ) :
    onCount 342 n =
      ∑ r ∈ range (n + 1), if ringOn n r then (if r = 0 then 1 else 4 * r) else 0 := by
  unfold onCount
  have h1 : ∀ i ∈ range (2 * n + 1), ∀ j ∈ range (2 * n + 1),
      (if cell 342 n ((i : ℤ) - n) ((j : ℤ) - n) then 1 else 0) =
      (if ringOn n (((i : ℤ) - n).natAbs + ((j : ℤ) - n).natAbs) then 1 else 0) := by
    intro i _ j _
    rw [cell_342_eq]
  rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => h1 i hi j hj]
  have hshift : ∀ f : ℤ → ℕ,
      ∑ i ∈ range (2 * n + 1), f ((i : ℤ) - n) = ∑ x ∈ Icc (-(n : ℤ)) n, f x := by
    intro f
    refine Finset.sum_nbij (fun i => (i : ℤ) - n) ?_ ?_ ?_ ?_
    · intro i hi
      rw [mem_range] at hi
      rw [mem_Icc]; omega
    · intro a _ b _ hab
      dsimp only at hab
      omega
    · intro x hx
      simp only [mem_coe, mem_Icc, Set.mem_image, mem_range] at hx ⊢
      exact ⟨(x + n).toNat, by omega, by omega⟩
    · intro _ _; rfl
  rw [hshift (fun x => ∑ j ∈ range (2 * n + 1), if ringOn n (x.natAbs + ((j : ℤ) - n).natAbs) then 1 else 0)]
  have hshift2 :
      ∑ x ∈ Icc (-(n : ℤ)) n, ∑ j ∈ range (2 * n + 1),
        (if ringOn n (x.natAbs + ((j : ℤ) - n).natAbs) then 1 else 0) =
      ∑ p ∈ Icc (-(n : ℤ)) n ×ˢ Icc (-(n : ℤ)) n,
        (if ringOn n (p.1.natAbs + p.2.natAbs) then 1 else 0) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => hshift (fun y => if ringOn n (x.natAbs + y.natAbs) then 1 else 0)
  rw [hshift2]
  have hzero : ∀ p ∈ Icc (-(n : ℤ)) n ×ˢ Icc (-(n : ℤ)) n,
      ¬ (p.1.natAbs + p.2.natAbs ≤ n) →
      (if ringOn n (p.1.natAbs + p.2.natAbs) then 1 else 0) = 0 := by
    intro p _ hgt
    have hf : ringOn n (p.1.natAbs + p.2.natAbs) = false := by
      unfold ringOn
      split_ifs <;> simp [hgt]
    simp [hf]
  rw [← Finset.sum_subset (Finset.filter_subset (fun p : ℤ × ℤ => p.1.natAbs + p.2.natAbs ≤ n) _)
    (fun p hp hnot => hzero p hp (fun hle => hnot (mem_filter.mpr ⟨hp, hle⟩)))]
  have hsplit :
      ∑ p ∈ (Icc (-(n : ℤ)) n ×ˢ Icc (-(n : ℤ)) n).filter (fun p => p.1.natAbs + p.2.natAbs ≤ n),
        (if ringOn n (p.1.natAbs + p.2.natAbs) then 1 else 0) =
      ∑ r ∈ range (n + 1),
        ∑ p ∈ (Icc (-(n : ℤ)) n ×ˢ Icc (-(n : ℤ)) n).filter (fun p => p.1.natAbs + p.2.natAbs = r),
          (if ringOn n (p.1.natAbs + p.2.natAbs) then 1 else 0) := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext p
      simp only [mem_biUnion, mem_range, mem_filter]
      constructor
      · rintro ⟨hp, hle⟩
        exact ⟨p.1.natAbs + p.2.natAbs, by omega, hp, rfl⟩
      · rintro ⟨r, hr, hp, hEq⟩
        exact ⟨hp, by omega⟩
    · intro r1 _ r2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rw [mem_filter] at hp1 hp2
      exact hne (hp1.2.symm.trans hp2.2)
  rw [hsplit]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrle : r ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hr)
  have hconst : ∀ p ∈ (Icc (-(n : ℤ)) n ×ˢ Icc (-(n : ℤ)) n).filter (fun p => p.1.natAbs + p.2.natAbs = r),
      (if ringOn n (p.1.natAbs + p.2.natAbs) then 1 else 0) = (if ringOn n r then 1 else 0) := by
    intro p hp
    rw [(mem_filter.mp hp).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, card_diamond_ring n r hrle]
  split_ifs <;> simp

private lemma onCount_342_mod4 (k : ℕ) :
    onCount 342 (4 * k) = 8 * k ^ 2 + 8 * k + 1 ∧
    onCount 342 (4 * k + 1) = 24 * k ^ 2 + 24 * k + 5 ∧
    onCount 342 (4 * k + 2) = 8 * k ^ 2 + 16 * k + 8 ∧
    onCount 342 (4 * k + 3) = 24 * k ^ 2 + 48 * k + 24 := by
  have hstep : ∀ m : ℕ,
      onCount 342 (m + 4) = onCount 342 m +
        (if ringOn (m + 4) (m + 1) then 4 * (m + 1) else 0) +
        (if ringOn (m + 4) (m + 2) then 4 * (m + 2) else 0) +
        (if ringOn (m + 4) (m + 3) then 4 * (m + 3) else 0) +
        (if ringOn (m + 4) (m + 4) then 4 * (m + 4) else 0) := by
    intro m
    rw [onCount_342_eq_sum (m + 4), onCount_342_eq_sum m]
    have h4 : m + 4 + 1 = m + 1 + 1 + 1 + 1 + 1 := by omega
    rw [h4, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ]
    have hprefix :
        ∑ r ∈ range (m + 1), (if ringOn (m + 4) r then (if r = 0 then 1 else 4 * r) else 0) =
        ∑ r ∈ range (m + 1), (if ringOn m r then (if r = 0 then 1 else 4 * r) else 0) := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrm : r ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hr)
      have hring : ringOn (m + 4) r = ringOn m r := by
        unfold ringOn
        have h1 : (m + 4) % 2 = m % 2 := by omega
        have h2 : (m + 4) % 4 = m % 4 := by omega
        have h3 : (m + 4 + 1) % 4 = (m + 1) % 4 := by omega
        simp [h1, h2, h3, hrm, show r ≤ m + 4 by omega]
      rw [hring]
    rw [hprefix]
    simp
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [onCount_342_eq_sum] <;> decide
  | succ k ih =>
    rcases ih with ⟨h0, h1, h2, h3⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hs := hstep (4 * k)
      have hm : (4 * k + 4) % 2 = 0 := by omega
      have hr1 : ringOn (4 * k + 4) (4 * k + 1) = false := by
        unfold ringOn; simp only [hm, ↓reduceIte, decide_eq_false_iff_not]; omega
      have hr2 : ringOn (4 * k + 4) (4 * k + 2) = false := by
        unfold ringOn; simp only [hm, ↓reduceIte, decide_eq_false_iff_not]; omega
      have hr3 : ringOn (4 * k + 4) (4 * k + 3) = false := by
        unfold ringOn; simp only [hm, ↓reduceIte, decide_eq_false_iff_not]; omega
      have hr4 : ringOn (4 * k + 4) (4 * k + 4) = true := by
        unfold ringOn; simp only [hm, ↓reduceIte]; exact decide_eq_true ⟨le_rfl, trivial⟩
      rw [show 4 * (k + 1) = 4 * k + 4 by omega, hs, h0, hr1, hr2, hr3, hr4]
      simp; ring
    · have hs := hstep (4 * k + 1)
      have hm : (4 * k + 1 + 4) % 2 = 1 := by omega
      have hr1 : ringOn (4 * k + 1 + 4) (4 * k + 1 + 1) = false := by
        unfold ringOn; simp only [hm, one_ne_zero, ↓reduceIte, decide_eq_false_iff_not]; omega
      have hr2 : ringOn (4 * k + 1 + 4) (4 * k + 1 + 2) = true := by
        unfold ringOn; simp only [hm, one_ne_zero, ↓reduceIte, decide_eq_true_eq]; omega
      have hr3 : ringOn (4 * k + 1 + 4) (4 * k + 1 + 3) = true := by
        unfold ringOn; simp only [hm, one_ne_zero, ↓reduceIte, decide_eq_true_eq]; omega
      have hr4 : ringOn (4 * k + 1 + 4) (4 * k + 1 + 4) = true := by
        unfold ringOn; simp only [hm, one_ne_zero, ↓reduceIte, decide_eq_true_eq]; omega
      rw [show 4 * (k + 1) + 1 = 4 * k + 1 + 4 by omega, hs, h1, hr1, hr2, hr3, hr4]
      simp; ring
    · have hs := hstep (4 * k + 2)
      have hm : (4 * k + 2 + 4) % 2 = 0 := by omega
      have hr1 : ringOn (4 * k + 2 + 4) (4 * k + 2 + 1) = false := by
        unfold ringOn; simp only [hm, ↓reduceIte, decide_eq_false_iff_not]; omega
      have hr2 : ringOn (4 * k + 2 + 4) (4 * k + 2 + 2) = false := by
        unfold ringOn; simp only [hm, ↓reduceIte, decide_eq_false_iff_not]; omega
      have hr3 : ringOn (4 * k + 2 + 4) (4 * k + 2 + 3) = false := by
        unfold ringOn; simp only [hm, ↓reduceIte, decide_eq_false_iff_not]; omega
      have hr4 : ringOn (4 * k + 2 + 4) (4 * k + 2 + 4) = true := by
        unfold ringOn; simp only [hm, ↓reduceIte]; exact decide_eq_true ⟨le_rfl, trivial⟩
      rw [show 4 * (k + 1) + 2 = 4 * k + 2 + 4 by omega, hs, h2, hr1, hr2, hr3, hr4]
      simp; ring
    · have hs := hstep (4 * k + 3)
      have hm : (4 * k + 3 + 4) % 2 = 1 := by omega
      have hr1 : ringOn (4 * k + 3 + 4) (4 * k + 3 + 1) = false := by
        unfold ringOn; simp only [hm, one_ne_zero, ↓reduceIte, decide_eq_false_iff_not]; omega
      have hr2 : ringOn (4 * k + 3 + 4) (4 * k + 3 + 2) = true := by
        unfold ringOn; simp only [hm, one_ne_zero, ↓reduceIte, decide_eq_true_eq]; omega
      have hr3 : ringOn (4 * k + 3 + 4) (4 * k + 3 + 3) = true := by
        unfold ringOn; simp only [hm, one_ne_zero, ↓reduceIte, decide_eq_true_eq]; omega
      have hr4 : ringOn (4 * k + 3 + 4) (4 * k + 3 + 4) = true := by
        unfold ringOn; simp only [hm, one_ne_zero, ↓reduceIte, decide_eq_true_eq]; omega
      rw [show 4 * (k + 1) + 3 = 4 * k + 3 + 4 by omega, hs, h3, hr1, hr2, hr3, hr4]
      simp; ring

private lemma a_recurrence (n : ℕ) (hn : 8 ≤ n) :
    (a n : ℚ) - 2 * a (n - 2) + 2 * a (n - 6) - a (n - 8) = 0 := by
  have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  set k := n / 4
  have hk : 2 ≤ k := by omega
  rcases hmod with hr | hr | hr | hr
  · have hn0 : n = 4 * k := by omega
    have hn2 : n - 2 = 4 * (k - 1) + 2 := by omega
    have hn6 : n - 6 = 4 * (k - 2) + 2 := by omega
    have hn8 : n - 8 = 4 * (k - 2) := by omega
    rw [hn2, hn6, hn8, hn0]
    simp only [a, (onCount_342_mod4 k).1, (onCount_342_mod4 (k - 1)).2.2.1,
      (onCount_342_mod4 (k - 2)).2.2.1, (onCount_342_mod4 (k - 2)).1]
    push_cast
    have hk1 : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have hk2 : ((k - 2 : ℕ) : ℚ) = (k : ℚ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
    rw [hk1, hk2]; ring
  · have hn0 : n = 4 * k + 1 := by omega
    have hn2 : n - 2 = 4 * (k - 1) + 3 := by omega
    have hn6 : n - 6 = 4 * (k - 2) + 3 := by omega
    have hn8 : n - 8 = 4 * (k - 2) + 1 := by omega
    rw [hn2, hn6, hn8, hn0]
    simp only [a, (onCount_342_mod4 k).2.1, (onCount_342_mod4 (k - 1)).2.2.2,
      (onCount_342_mod4 (k - 2)).2.2.2, (onCount_342_mod4 (k - 2)).2.1]
    push_cast
    have hk1 : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have hk2 : ((k - 2 : ℕ) : ℚ) = (k : ℚ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
    rw [hk1, hk2]; ring
  · have hn0 : n = 4 * k + 2 := by omega
    have hn2 : n - 2 = 4 * k := by omega
    have hn6 : n - 6 = 4 * (k - 1) := by omega
    have hn8 : n - 8 = 4 * (k - 2) + 2 := by omega
    rw [hn2, hn6, hn8, hn0]
    simp only [a, (onCount_342_mod4 k).2.2.1, (onCount_342_mod4 k).1,
      (onCount_342_mod4 (k - 1)).1, (onCount_342_mod4 (k - 2)).2.2.1]
    push_cast
    have hk1 : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have hk2 : ((k - 2 : ℕ) : ℚ) = (k : ℚ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
    rw [hk1, hk2]; ring
  · have hn0 : n = 4 * k + 3 := by omega
    have hn2 : n - 2 = 4 * k + 1 := by omega
    have hn6 : n - 6 = 4 * (k - 1) + 1 := by omega
    have hn8 : n - 8 = 4 * (k - 2) + 3 := by omega
    rw [hn2, hn6, hn8, hn0]
    simp only [a, (onCount_342_mod4 k).2.2.2, (onCount_342_mod4 k).2.1,
      (onCount_342_mod4 (k - 1)).2.1, (onCount_342_mod4 (k - 2)).2.2.2]
    push_cast
    have hk1 : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have hk2 : ((k - 2 : ℕ) : ℚ) = (k : ℚ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
    rw [hk1, hk2]; ring

theorem OMA.solution : OMA.R_oeis_a264797_R1.H2 := by
  unfold OMA.R_oeis_a264797_R1.H2
  have hpoly : ((1 - X) ^ 3 * (1 + X) ^ 3 * (1 + X ^ 2) : PowerSeries ℚ) =
      1 - 2 * X ^ 2 + 2 * X ^ 6 - X ^ 8 := by ring
  rw [hpoly]
  ext n
  set A : PowerSeries ℚ := PowerSeries.mk (fun k => (a k : ℚ))
  have hcoeffA : ∀ k, coeff k A = (a k : ℚ) := fun k => coeff_mk k _
  have hmul : A * (1 - 2 * X ^ 2 + 2 * X ^ 6 - X ^ 8) =
      A - C 2 * (A * X ^ 2) + C 2 * (A * X ^ 6) - A * X ^ 8 := by
    simp only [map_ofNat]; ring
  have hrhs : (1 + 5 * X + 6 * X ^ 2 + 14 * X ^ 3 + X ^ 4 + 5 * X ^ 5 : PowerSeries ℚ) =
      1 + C 5 * X + C 6 * X ^ 2 + C 14 * X ^ 3 + X ^ 4 + C 5 * X ^ 5 := by
    simp only [map_ofNat]
  rw [hmul, hrhs]
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', hcoeffA,
    coeff_one, coeff_X, coeff_X_pow]
  rcases lt_or_ge n 8 with hlt | hge
  · have hvals :
        (a 0 : ℚ) = 1 ∧ (a 1 : ℚ) = 5 ∧ (a 2 : ℚ) = 8 ∧ (a 3 : ℚ) = 24 ∧
        (a 4 : ℚ) = 17 ∧ (a 5 : ℚ) = 53 ∧ (a 6 : ℚ) = 32 ∧ (a 7 : ℚ) = 96 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have h := (onCount_342_mod4 0).1; norm_num at h; simp [a, h]
      · have h := (onCount_342_mod4 0).2.1; norm_num at h; simp [a, h]
      · have h := (onCount_342_mod4 0).2.2.1; norm_num at h; simp [a, h]
      · have h := (onCount_342_mod4 0).2.2.2; norm_num at h; simp [a, h]
      · have h := (onCount_342_mod4 1).1; norm_num at h; simp [a, h]
      · have h := (onCount_342_mod4 1).2.1; norm_num at h; simp [a, h]
      · have h := (onCount_342_mod4 1).2.2.1; norm_num at h; simp [a, h]
      · have h := (onCount_342_mod4 1).2.2.2; norm_num at h; simp [a, h]
    interval_cases n <;> simp [hvals] <;> norm_num
  · have h2 : 2 ≤ n := by omega
    have h3 : 3 ≤ n := by omega
    have h5 : 5 ≤ n := by omega
    have h6 : 6 ≤ n := by omega
    have h0 : n ≠ 0 := by omega
    have h1 : n ≠ 1 := by omega
    have h4 : n ≠ 4 := by omega
    have hn2 : n - 2 ≠ 0 := by omega
    have hn3 : n - 3 ≠ 0 := by omega
    have hn5 : n - 5 ≠ 0 := by omega
    simp only [h2, h3, h5, h6, hge, ↓reduceIte, h0, h1, h4, coeff_C, hn2, hn3, hn5,
      mul_zero, add_zero]
    exact a_recurrence n hge

