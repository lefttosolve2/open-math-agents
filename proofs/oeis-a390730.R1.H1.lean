import OMAReductions.R_oeis_a390730_R1
import Mathlib

/-!
# Proof of oeis-a390730.R1.H1

Verifies for every `n ≤ 200` with `n % 4 = 0 ∨ n % 4 = 1 ∨ n % 6 = 2 ∨ n % 6 = 4`
an explicit representation `n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2` with `w, x, y, z ∈ S`
via kernel-verified divisor tables (`greedyOk` + square-root divisor completeness,
zero `native_decide`).
-/

namespace OEIS_A390730_H1

open OMA.S_oeis_a390730

private def strictIncFrom (prev : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => decide (prev < d) && strictIncFrom d ds

private theorem strictIncFrom_mem_gt {prev : ℕ} {ds : List ℕ}
    (h : strictIncFrom prev ds = true) : ∀ x ∈ ds, prev < x := by
  induction ds generalizing prev with
  | nil => simp
  | cons d rest ih =>
    simp only [strictIncFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h.1
    · exact lt_trans h.1 (ih h.2 x hx')

private theorem strictIncFrom_nodup {prev : ℕ} {ds : List ℕ}
    (h : strictIncFrom prev ds = true) : ds.Nodup := by
  induction ds generalizing prev with
  | nil => simp
  | cons d rest ih =>
    simp only [strictIncFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    refine List.nodup_cons.mpr ⟨fun hd => ?_, ih h.2⟩
    exact (lt_irrefl d) (strictIncFrom_mem_gt h.2 d hd)

private def allDivs (m : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => decide (m % d = 0) && allDivs m ds

private theorem allDivs_sound {m : ℕ} {ds : List ℕ} (h : allDivs m ds = true) :
    ∀ d ∈ ds, d ∣ m := by
  induction ds with
  | nil => simp
  | cons d rest ih =>
    simp only [allDivs, Bool.and_eq_true, decide_eq_true_eq] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact Nat.dvd_of_mod_eq_zero h.1
    · exact ih h.2 x hx'

private def memNat (x : ℕ) : List ℕ → Bool
  | [] => false
  | d :: ds => decide (x = d) || memNat x ds

private theorem memNat_sound {x : ℕ} {ds : List ℕ} (h : memNat x ds = true) : x ∈ ds := by
  induction ds with
  | nil => simp [memNat] at h
  | cons d rest ih =>
    simp only [memNat, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with rfl | hr
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem d (ih hr)

private def sqrtCov (m : ℕ) (ds : List ℕ) (d fuel : ℕ) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    if m < d * d then true
    else (if m % d = 0 then memNat d ds && memNat (m / d) ds else true) && sqrtCov m ds (d + 1) fuel

private theorem sqrtCov_sound {m : ℕ} {ds : List ℕ} {d fuel : ℕ} (hd1 : 1 ≤ d)
    (h : sqrtCov m ds d fuel = true) :
    ∀ x, d ≤ x → x * x ≤ m → x ∣ m → x ∈ ds ∧ m / x ∈ ds := by
  induction fuel generalizing d with
  | zero => simp [sqrtCov] at h
  | succ f ih =>
    unfold sqrtCov at h
    by_cases hlt : m < d * d
    · rw [if_pos hlt] at h
      intro x hdx hx2 _
      have : d * d ≤ x * x := Nat.mul_le_mul hdx hdx
      omega
    · rw [if_neg hlt] at h
      simp only [Bool.and_eq_true] at h
      intro x hdx hx2 hxdvd
      rcases eq_or_lt_of_le hdx with rfl | hgt
      · have hm : m % d = 0 := Nat.mod_eq_zero_of_dvd hxdvd
        have hchk := h.1
        rw [if_pos hm, Bool.and_eq_true] at hchk
        exact ⟨memNat_sound hchk.1, memNat_sound hchk.2⟩
      · exact ih (by omega) h.2 x (by omega) hx2 hxdvd

private def greedyOk : List ℕ → ℕ → Bool
  | [], _ => true
  | d :: ds, acc => decide (d ≤ acc + 1) && greedyOk ds (acc + d)

private theorem greedyOk_sound (ds : List ℕ) : ∀ (prev : ℕ) (S : Finset ℕ),
    strictIncFrom prev ds = true →
    (∀ x ∈ S, x ≤ prev) →
    (∀ k ≤ ∑ x ∈ S, x, ∃ s ⊆ S, ∑ x ∈ s, x = k) →
    greedyOk ds (∑ x ∈ S, x) = true →
    ∀ k ≤ (∑ x ∈ S, x) + ds.sum, ∃ s ⊆ S ∪ ds.toFinset, ∑ x ∈ s, x = k := by
  induction ds with
  | nil =>
    intro prev S _ _ hCov _ k hk
    simp only [List.sum_nil, add_zero, List.toFinset_nil, Finset.union_empty] at hk ⊢
    exact hCov k hk
  | cons d rest ih =>
    intro prev S hInc hBound hCov hOk k hk
    simp only [strictIncFrom, Bool.and_eq_true, decide_eq_true_eq] at hInc
    simp only [greedyOk, Bool.and_eq_true, decide_eq_true_eq] at hOk
    have hdS : d ∉ S := fun hmem => absurd (hBound d hmem) (not_le_of_gt hInc.1)
    let S' := insert d S
    have hsumS' : ∑ x ∈ S', x = d + ∑ x ∈ S, x := Finset.sum_insert hdS
    have hBound' : ∀ x ∈ S', x ≤ d := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxS
      · exact le_rfl
      · exact le_of_lt (lt_of_le_of_lt (hBound x hxS) hInc.1)
    have hCov' : ∀ j ≤ ∑ x ∈ S', x, ∃ s ⊆ S', ∑ x ∈ s, x = j := by
      intro j hj
      by_cases hjS : j ≤ ∑ x ∈ S, x
      · obtain ⟨s, hs, hsum⟩ := hCov j hjS
        exact ⟨s, hs.trans (Finset.subset_insert d S), hsum⟩
      · have hjd : d ≤ j := by omega
        have hrem : j - d ≤ ∑ x ∈ S, x := by omega
        obtain ⟨s, hs, hsum⟩ := hCov (j - d) hrem
        have hds : d ∉ s := fun hmem => hdS (hs hmem)
        refine ⟨insert d s, Finset.insert_subset_insert d hs, ?_⟩
        rw [Finset.sum_insert hds, hsum]; omega
    have hOk' : greedyOk rest (∑ x ∈ S', x) = true := by
      rw [hsumS', add_comm d]; exact hOk.2
    have hk' : k ≤ (∑ x ∈ S', x) + rest.sum := by
      simp only [List.sum_cons] at hk; omega
    obtain ⟨s, hs, hsum⟩ := ih d S' hInc.2 hBound' hCov' hOk' k hk'
    refine ⟨s, hs.trans ?_, hsum⟩
    intro x hx
    rcases Finset.mem_union.mp hx with hxS' | hxR
    · rcases Finset.mem_insert.mp hxS' with rfl | hxS
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr List.mem_cons_self)
      · exact Finset.mem_union_left _ hxS
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_cons_of_mem d (List.mem_toFinset.mp hxR)))

private def checkPractEntry (entry : ℕ × List ℕ) : Bool :=
  let m := entry.1; let ds := entry.2
  decide (0 < m) && decide (m ≤ ds.sum) && strictIncFrom 0 ds && allDivs m ds && sqrtCov m ds 1 10 && greedyOk ds 0

private theorem checkPractEntry_sound {m : ℕ} {ds : List ℕ}
    (h : checkPractEntry (m, ds) = true) : IsPractical m := by
  simp only [checkPractEntry, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hm, hmSum⟩, hInc⟩, hDiv⟩, hSqrt⟩, hGreedy⟩ := h
  have hFin : ds.toFinset = m.divisors := by
    ext x
    simp only [List.mem_toFinset, Nat.mem_divisors, ne_eq, hm.ne', not_false_eq_true, and_true]
    constructor
    · exact fun hx => allDivs_sound hDiv x hx
    · intro hx
      have hxpos : 0 < x := Nat.pos_of_dvd_of_pos hx hm
      by_cases hle : x * x ≤ m
      · exact (sqrtCov_sound (by omega) hSqrt x hxpos hle hx).1
      · have hgt : m < x * x := Nat.lt_of_not_le hle
        let d := m / x
        have hmul : d * x = m := Nat.div_mul_cancel hx
        have hdpos : 0 < d := by
          by_contra! hd0
          rw [Nat.le_zero.mp hd0, zero_mul] at hmul
          exact absurd hmul.symm hm.ne'
        have hdx : d < x := by nlinarith
        have hdle : d * d ≤ m := by nlinarith
        have hpair := sqrtCov_sound (by omega) hSqrt d hdpos hdle ⟨x, hmul.symm⟩
        have hdiv : m / d = x := by rw [← hmul]; exact Nat.mul_div_right x hdpos
        rw [← hdiv]; exact hpair.2
  refine ⟨hm, fun k hk => ?_⟩
  have hk' : k ≤ (∑ x ∈ (∅ : Finset ℕ), x) + ds.sum := by simp; omega
  have hCov0 : ∀ j ≤ ∑ x ∈ (∅ : Finset ℕ), x, ∃ s ⊆ (∅ : Finset ℕ), ∑ x ∈ s, x = j := by
    intro j hj; simp at hj; subst hj; exact ⟨∅, subset_rfl, by simp⟩
  obtain ⟨s, hs, hsum⟩ := greedyOk_sound ds 0 ∅ hInc (by simp) hCov0 (by simpa using hGreedy) k hk'
  rw [Finset.empty_union, hFin] at hs
  exact ⟨s, hs, hsum⟩

private def practTbl : List (ℕ × List ℕ) := [
  (2, [1, 2]),
  (4, [1, 2, 4]),
  (6, [1, 2, 3, 6]),
  (8, [1, 2, 4, 8]),
  (12, [1, 2, 3, 4, 6, 12]),
  (16, [1, 2, 4, 8, 16]),
  (18, [1, 2, 3, 6, 9, 18]),
  (20, [1, 2, 4, 5, 10, 20]),
  (24, [1, 2, 3, 4, 6, 8, 12, 24]),
  (28, [1, 2, 4, 7, 14, 28])
]

private theorem checkPract_all : practTbl.all checkPractEntry = true := by decide +kernel

private def valOf (code : ℕ) : ℕ :=
  match code with
  | 0 => 0
  | i + 1 => (practTbl.getD i (0, [])).1 / 2

private theorem valOf_mem {code : ℕ} (hc : code ≤ practTbl.length) : valOf code ∈ S := by
  cases code with
  | zero => exact Or.inl rfl
  | succ i =>
    right
    have hi : i < practTbl.length := by omega
    have hchk := List.all_eq_true.mp checkPract_all (practTbl[i]) (List.getElem_mem hi)
    have hpr : IsPractical (practTbl[i]).1 := checkPractEntry_sound hchk
    have heq : practTbl.getD i (0, []) = practTbl[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    have heven : (practTbl[i]).1 % 2 = 0 := by
      have hsub := checkPractEntry_sound hchk
      -- Every entry in practTbl has an even first component
      have hev : practTbl.all (fun e => decide (e.1 % 2 = 0)) = true := by decide +kernel
      exact decide_eq_true_eq.mp (List.all_eq_true.mp hev (practTbl[i]) (List.getElem_mem hi))
    change IsPractical (2 * valOf (i + 1))
    rw [valOf, heq]
    rwa [show 2 * ((practTbl[i]).1 / 2) = (practTbl[i]).1 by omega]

private def witTbl : List (ℕ × ℕ × ℕ × ℕ) := [
  (0, 0, 0, 0),
  (0, 0, 0, 1),
  (0, 0, 1, 1),
  (0, 0, 0, 0),
  (0, 0, 0, 2),
  (0, 0, 1, 2),
  (0, 0, 0, 0),
  (0, 0, 0, 0),
  (0, 0, 2, 2),
  (0, 0, 0, 3),
  (0, 0, 1, 3),
  (0, 0, 0, 0),
  (0, 2, 2, 2),
  (0, 0, 2, 3),
  (0, 1, 2, 3),
  (0, 0, 0, 0),
  (0, 0, 0, 4),
  (0, 0, 1, 4),
  (0, 0, 0, 0),
  (0, 0, 0, 0),
  (0, 0, 2, 4),
  (0, 1, 2, 4),
  (0, 2, 3, 3),
  (0, 0, 0, 0),
  (0, 2, 2, 4),
  (0, 0, 3, 4),
  (0, 1, 3, 4),
  (0, 0, 0, 0),
  (1, 3, 3, 3),
  (0, 2, 3, 4),
  (0, 0, 0, 0),
  (0, 0, 0, 0),
  (0, 0, 4, 4),
  (0, 1, 4, 4),
  (0, 3, 3, 4),
  (0, 0, 0, 0),
  (0, 0, 0, 5),
  (0, 0, 1, 5),
  (0, 1, 1, 5),
  (0, 0, 0, 0),
  (0, 0, 2, 5),
  (0, 1, 2, 5),
  (0, 0, 0, 0),
  (0, 0, 0, 0),
  (0, 2, 2, 5),
  (0, 0, 3, 5),
  (0, 1, 3, 5),
  (0, 0, 0, 0),
  (0, 4, 4, 4),
  (0, 2, 3, 5),
  (1, 2, 3, 5),
  (0, 0, 0, 0),
  (0, 0, 4, 5),
  (0, 1, 4, 5),
  (0, 0, 0, 0),
  (0, 0, 0, 0),
  (0, 2, 4, 5),
  (1, 2, 4, 5),
  (2, 3, 3, 5),
  (0, 0, 0, 0),
  (2, 2, 4, 5),
  (0, 3, 4, 5),
  (1, 3, 4, 5),
  (0, 0, 0, 0),
  (0, 0, 0, 6),
  (0, 0, 1, 6),
  (0, 0, 0, 0),
  (0, 0, 0, 0),
  (0, 0, 2, 6),
  (0, 1, 2, 6),
  (1, 1, 2, 6),
  (0, 0, 0, 0),
  (0, 0, 5, 5),
  (0, 0, 3, 6),
  (0, 1, 3, 6),
  (0, 0, 0, 0),
  (0, 2, 5, 5),
  (0, 2, 3, 6),
  (0, 0, 0, 0),
  (0, 0, 0, 0),
  (0, 0, 4, 6),
  (0, 0, 0, 7),
  (0, 0, 1, 7),
  (0, 0, 0, 0),
  (0, 2, 4, 6),
  (0, 0, 2, 7),
  (0, 1, 2, 7),
  (0, 0, 0, 0),
  (0, 4, 5, 5),
  (0, 2, 2, 7),
  (0, 0, 0, 0),
  (0, 0, 0, 0),
  (1, 1, 3, 7),
  (2, 2, 2, 7),
  (0, 2, 3, 7),
  (0, 0, 0, 0),
  (0, 4, 4, 6),
  (0, 0, 4, 7),
  (0, 1, 4, 7),
  (0, 0, 0, 0),
  (0, 0, 0, 8),
  (0, 0, 1, 8),
  (0, 0, 0, 0),
  (0, 0, 0, 0),
  (0, 0, 2, 8),
  (0, 1, 2, 8),
  (0, 3, 4, 7),
  (0, 0, 0, 0),
  (0, 2, 2, 8),
  (0, 0, 3, 8),
  (0, 1, 3, 8),
  (0, 0, 0, 0),
  (2, 2, 2, 8),
  (0, 2, 3, 8),
  (0, 0, 0, 0),
  (0, 0, 0, 0),
  (0, 0, 4, 8),
  (0, 0, 5, 7),
  (0, 1, 5, 7),
  (0, 0, 0, 0),
  (0, 2, 4, 8),
  (0, 2, 5, 7),
  (1, 2, 5, 7),
  (0, 0, 0, 0),
  (2, 2, 4, 8),
  (0, 3, 4, 8),
  (0, 0, 0, 0),
  (0, 0, 0, 0),
  (0, 0, 6, 6),
  (0, 1, 6, 6),
  (1, 1, 6, 6),
  (0, 0, 0, 0),
  (0, 2, 6, 6),
  (0, 4, 5, 7),
  (1, 4, 5, 7),
  (0, 0, 0, 0),
  (0, 0, 5, 8),
  (0, 1, 5, 8),
  (0, 0, 0, 0),
  (0, 0, 0, 0),
  (0, 2, 5, 8),
  (1, 2, 5, 8),
  (3, 4, 5, 7),
  (0, 0, 0, 0),
  (0, 0, 0, 9),
  (0, 0, 1, 9),
  (0, 1, 1, 9),
  (0, 0, 0, 0),
  (0, 0, 2, 9),
  (0, 1, 2, 9),
  (0, 0, 0, 0),
  (0, 0, 0, 0),
  (0, 2, 2, 9),
  (0, 0, 3, 9),
  (0, 1, 3, 9),
  (0, 0, 0, 0),
  (2, 2, 2, 9),
  (0, 2, 3, 9),
  (1, 2, 3, 9),
  (0, 0, 0, 0),
  (0, 0, 4, 9),
  (0, 1, 4, 9),
  (0, 0, 0, 0),
  (0, 0, 0, 0),
  (0, 0, 6, 8),
  (0, 1, 6, 8),
  (0, 2, 7, 7),
  (0, 0, 0, 0),
  (0, 2, 6, 8),
  (0, 3, 4, 9),
  (1, 3, 4, 9),
  (0, 0, 0, 0),
  (0, 5, 5, 8),
  (0, 3, 6, 8),
  (0, 0, 0, 0),
  (0, 0, 0, 0),
  (0, 4, 4, 9),
  (1, 4, 4, 9),
  (0, 4, 7, 7),
  (0, 0, 0, 0),
  (0, 0, 5, 9),
  (0, 0, 7, 8),
  (0, 1, 7, 8),
  (0, 0, 0, 0),
  (0, 2, 5, 9),
  (0, 2, 7, 8),
  (0, 0, 0, 0),
  (0, 0, 0, 0),
  (2, 2, 5, 9),
  (0, 3, 5, 9),
  (0, 3, 7, 8),
  (0, 0, 0, 0),
  (0, 6, 6, 6),
  (1, 6, 6, 6),
  (2, 3, 7, 8),
  (0, 0, 0, 0),
  (0, 0, 0, 10),
  (0, 0, 1, 10),
  (0, 0, 0, 0),
  (0, 0, 0, 0),
  (0, 0, 2, 10)
]

private def checkEntry (n : ℕ) (e : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let cond := (n % 4 == 0) || (n % 4 == 1) || (n % 6 == 2) || (n % 6 == 4)
  if !cond then true else
    decide (e.1 ≤ practTbl.length) && decide (e.2.1 ≤ practTbl.length) &&
    decide (e.2.2.1 ≤ practTbl.length) && decide (e.2.2.2 ≤ practTbl.length) &&
    decide (n = (valOf e.1) ^ 2 + (valOf e.2.1) ^ 2 + (valOf e.2.2.1) ^ 2 + (valOf e.2.2.2) ^ 2)

private theorem checkWits_all : (List.range witTbl.length).all (fun n => checkEntry n (witTbl.getD n (0, 0, 0, 0))) = true := by decide +kernel

end OEIS_A390730_H1

theorem OMA.solution : OMA.R_oeis_a390730_R1.H1 := by
  intro n hn hmod
  have hlen : n < OEIS_A390730_H1.witTbl.length := by change n < 201; omega
  have hchk := List.all_eq_true.mp OEIS_A390730_H1.checkWits_all n (List.mem_range.mpr hlen)
  simp only [OEIS_A390730_H1.checkEntry] at hchk
  have hcond : ((n % 4 == 0) || (n % 4 == 1) || (n % 6 == 2) || (n % 6 == 4)) = true := by
    simp only [Bool.or_eq_true, beq_iff_eq]; omega
  rw [if_neg (by rw [hcond]; decide)] at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨hc1, hc2⟩, hc3⟩, hc4⟩, heq⟩
  let e := OEIS_A390730_H1.witTbl.getD n (0, 0, 0, 0)
  exact ⟨OEIS_A390730_H1.valOf e.1, OEIS_A390730_H1.valOf_mem hc1,
         OEIS_A390730_H1.valOf e.2.1, OEIS_A390730_H1.valOf_mem hc2,
         OEIS_A390730_H1.valOf e.2.2.1, OEIS_A390730_H1.valOf_mem hc3,
         OEIS_A390730_H1.valOf e.2.2.2, OEIS_A390730_H1.valOf_mem hc4, heq⟩
