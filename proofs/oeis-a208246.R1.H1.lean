import OMAReductions.R_oeis_a208246_R1
import Mathlib

/-!
# Proof of oeis-a208246.R1.H1

Proves that every `n` with `8 < n ≤ 3000` can be written as `n = p + q` with `p` prime
or practical and `q - 4`, `q`, `q + 4` all practical, using kernel-verified divisor
tables (`greedyOk` + square-root divisor completeness, zero `native_decide`) and `6k±1`
trial division.
-/

namespace OEIS_A208246_H1

open OMA.S_oeis_a208246

private def noDiv6 (n d fuel : ℕ) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    if n < d * d then true
    else if n % d = 0 then false
    else if n < (d + 2) * (d + 2) then true
    else if n % (d + 2) = 0 then false
    else noDiv6 n (d + 6) fuel

private theorem noDiv6_sound (n d fuel : ℕ) (hd : 5 ≤ d) (hd6 : d % 6 = 5)
    (h : noDiv6 n d fuel = true) :
    ∀ k, d ≤ k → (k % 6 = 1 ∨ k % 6 = 5) → k * k ≤ n → ¬ k ∣ n := by
  induction fuel generalizing d with
  | zero => simp [noDiv6] at h
  | succ f ih =>
    unfold noDiv6 at h
    split_ifs at h with hlt1 hdvd1 hlt2 hdvd2
    · intro k hdk _ hk2
      have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · intro k hdk hk6 hk2 hdkn
      rcases eq_or_lt_of_le hdk with rfl | hkgt
      · exact hdvd1 (Nat.mod_eq_zero_of_dvd hdkn)
      · have hkge : d + 2 ≤ k := by omega
        have : (d + 2) * (d + 2) ≤ k * k := Nat.mul_le_mul hkge hkge
        omega
    · intro k hdk hk6 hk2 hdkn
      rcases eq_or_lt_of_le hdk with rfl | hkgt
      · exact hdvd1 (Nat.mod_eq_zero_of_dvd hdkn)
      · have hkge : d + 2 ≤ k := by omega
        rcases eq_or_lt_of_le hkge with heq | hkgt2
        · rw [← heq] at hdkn
          exact hdvd2 (Nat.mod_eq_zero_of_dvd hdkn)
        · have hkge6 : d + 6 ≤ k := by omega
          exact ih (d + 6) (by omega) (by omega) h k hkge6 hk6 hk2 hdkn

private def isPrimeBool (n : ℕ) : Bool :=
  (n == 2) || (n == 3) || (decide (5 ≤ n) && decide (n % 2 = 1) && decide (n % 3 ≠ 0) && noDiv6 n 5 12)

private theorem isPrimeBool_sound {n : ℕ} (h : isPrimeBool n = true) : n.Prime := by
  simp only [isPrimeBool, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (rfl | rfl) | ⟨⟨⟨hn5, hn2⟩, hn3⟩, hnd⟩
  · exact Nat.prime_two
  · exact Nat.prime_three
  · rw [Nat.prime_def_lt']
    refine ⟨by omega, fun k hk2 hkn hd => ?_⟩
    have hnot2 : ¬ 2 ∣ k := fun hk => by have := hk.trans hd; omega
    have hnot3 : ¬ 3 ∣ k := fun hk => by have := hk.trans hd; omega
    have hk6 : k % 6 = 1 ∨ k % 6 = 5 := by omega
    have hnd_s := noDiv6_sound n 5 12 (by omega) (by omega) hnd
    by_cases hsq : k * k ≤ n
    · exact hnd_s k (by omega) hk6 hsq hd
    · obtain ⟨m, hm⟩ := hd
      have hm2 : 2 ≤ m := by nlinarith
      have hm6 : m % 6 = 1 ∨ m % 6 = 5 := by
        have h2m : ¬ 2 ∣ m := fun h2 => by
          have : 2 ∣ n := hm ▸ dvd_mul_of_dvd_right h2 k; omega
        have h3m : ¬ 3 ∣ m := fun h3 => by
          have : 3 ∣ n := hm ▸ dvd_mul_of_dvd_right h3 k; omega
        omega
      exact hnd_s m (by omega) hm6 (by nlinarith) ⟨k, by rw [hm, mul_comm]⟩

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
        rw [Finset.sum_insert hds, hsum]
        omega
    have hOk' : greedyOk rest (∑ x ∈ S', x) = true := by
      rw [hsumS', add_comm d]
      exact hOk.2
    have hk' : k ≤ (∑ x ∈ S', x) + rest.sum := by
      simp only [List.sum_cons] at hk
      omega
    obtain ⟨s, hs, hsum⟩ := ih d S' hInc.2 hBound' hCov' hOk' k hk'
    refine ⟨s, hs.trans ?_, hsum⟩
    intro x hx
    rcases Finset.mem_union.mp hx with hxS' | hxR
    · rcases Finset.mem_insert.mp hxS' with rfl | hxS
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr List.mem_cons_self)
      · exact Finset.mem_union_left _ hxS
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_cons_of_mem d (List.mem_toFinset.mp hxR)))

private def checkPractEntry (entry : ℕ × List ℕ) : Bool :=
  let m := entry.1
  let ds := entry.2
  decide (0 < m) && strictIncFrom 0 ds && allDivs m ds && sqrtCov m ds 1 100 && greedyOk ds 0

private theorem checkPractEntry_sound {m : ℕ} {ds : List ℕ}
    (h : checkPractEntry (m, ds) = true) : IsPractical m := by
  simp only [checkPractEntry, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hm, hInc⟩, hDiv⟩, hSqrt⟩, hGreedy⟩ := h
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
        have hddvd : d ∣ m := ⟨x, hmul.symm⟩
        have hpair := sqrtCov_sound (by omega) hSqrt d hdpos hdle hddvd
        have hdiv : m / d = x := by rw [← hmul]; exact Nat.mul_div_right x hdpos
        rw [← hdiv]
        exact hpair.2
  have hSig : ArithmeticFunction.sigma 1 m = ds.sum := by
    rw [ArithmeticFunction.sigma_apply]
    simp only [pow_one, ← hFin]
    rw [List.sum_toFinset (fun d => d) (strictIncFrom_nodup hInc)]
    simp
  refine ⟨hm, fun k hk => ?_⟩
  rw [hSig] at hk
  have hk' : k ≤ (∑ x ∈ (∅ : Finset ℕ), x) + ds.sum := by simpa using hk
  have hCov0 : ∀ j ≤ ∑ x ∈ (∅ : Finset ℕ), x, ∃ s ⊆ (∅ : Finset ℕ), ∑ x ∈ s, x = j := by
    intro j hj; simp at hj; subst hj; exact ⟨∅, subset_rfl, by simp⟩
  obtain ⟨s, hs, hsum⟩ := greedyOk_sound ds 0 ∅ hInc (by simp) hCov0 (by simpa using hGreedy) k hk'
  rw [Finset.empty_union, hFin] at hs
  exact ⟨s, hs, hsum⟩

private def practSub_0 : List (ℕ × List ℕ) := [
  (1, [1]),
  (4, [1, 2, 4]),
  (6, [1, 2, 3, 6]),
  (8, [1, 2, 4, 8]),
  (12, [1, 2, 3, 4, 6, 12]),
  (16, [1, 2, 4, 8, 16]),
  (18, [1, 2, 3, 6, 9, 18]),
  (20, [1, 2, 4, 5, 10, 20]),
  (24, [1, 2, 3, 4, 6, 8, 12, 24]),
  (28, [1, 2, 4, 7, 14, 28]),
  (30, [1, 2, 3, 5, 6, 10, 15, 30]),
  (32, [1, 2, 4, 8, 16, 32]),
  (36, [1, 2, 3, 4, 6, 9, 12, 18, 36]),
  (40, [1, 2, 4, 5, 8, 10, 20, 40]),
  (42, [1, 2, 3, 6, 7, 14, 21, 42]),
  (48, [1, 2, 3, 4, 6, 8, 12, 16, 24, 48])
]

private def practSub_1 : List (ℕ × List ℕ) := [
  (54, [1, 2, 3, 6, 9, 18, 27, 54]),
  (56, [1, 2, 4, 7, 8, 14, 28, 56]),
  (60, [1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60]),
  (64, [1, 2, 4, 8, 16, 32, 64]),
  (66, [1, 2, 3, 6, 11, 22, 33, 66]),
  (72, [1, 2, 3, 4, 6, 8, 9, 12, 18, 24, 36, 72]),
  (78, [1, 2, 3, 6, 13, 26, 39, 78]),
  (80, [1, 2, 4, 5, 8, 10, 16, 20, 40, 80]),
  (84, [1, 2, 3, 4, 6, 7, 12, 14, 21, 28, 42, 84]),
  (88, [1, 2, 4, 8, 11, 22, 44, 88]),
  (90, [1, 2, 3, 5, 6, 9, 10, 15, 18, 30, 45, 90]),
  (96, [1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 96]),
  (100, [1, 2, 4, 5, 10, 20, 25, 50, 100]),
  (104, [1, 2, 4, 8, 13, 26, 52, 104]),
  (108, [1, 2, 3, 4, 6, 9, 12, 18, 27, 36, 54, 108]),
  (112, [1, 2, 4, 7, 8, 14, 16, 28, 56, 112])
]

private def practSub_2 : List (ℕ × List ℕ) := [
  (120, [1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 20, 24, 30, 40, 60, 120]),
  (126, [1, 2, 3, 6, 7, 9, 14, 18, 21, 42, 63, 126]),
  (128, [1, 2, 4, 8, 16, 32, 64, 128]),
  (150, [1, 2, 3, 5, 6, 10, 15, 25, 30, 50, 75, 150]),
  (156, [1, 2, 3, 4, 6, 12, 13, 26, 39, 52, 78, 156]),
  (162, [1, 2, 3, 6, 9, 18, 27, 54, 81, 162]),
  (192, [1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 192]),
  (196, [1, 2, 4, 7, 14, 28, 49, 98, 196]),
  (198, [1, 2, 3, 6, 9, 11, 18, 22, 33, 66, 99, 198]),
  (200, [1, 2, 4, 5, 8, 10, 20, 25, 40, 50, 100, 200]),
  (204, [1, 2, 3, 4, 6, 12, 17, 34, 51, 68, 102, 204]),
  (208, [1, 2, 4, 8, 13, 16, 26, 52, 104, 208]),
  (210, [1, 2, 3, 5, 6, 7, 10, 14, 15, 21, 30, 35, 42, 70, 105, 210]),
  (216, [1, 2, 3, 4, 6, 8, 9, 12, 18, 24, 27, 36, 54, 72, 108, 216]),
  (220, [1, 2, 4, 5, 10, 11, 20, 22, 44, 55, 110, 220]),
  (224, [1, 2, 4, 7, 8, 14, 16, 28, 32, 56, 112, 224])
]

private def practSub_3 : List (ℕ × List ℕ) := [
  (228, [1, 2, 3, 4, 6, 12, 19, 38, 57, 76, 114, 228]),
  (234, [1, 2, 3, 6, 9, 13, 18, 26, 39, 78, 117, 234]),
  (252, [1, 2, 3, 4, 6, 7, 9, 12, 14, 18, 21, 28, 36, 42, 63, 84, 126, 252]),
  (256, [1, 2, 4, 8, 16, 32, 64, 128, 256]),
  (260, [1, 2, 4, 5, 10, 13, 20, 26, 52, 65, 130, 260]),
  (264, [1, 2, 3, 4, 6, 8, 11, 12, 22, 24, 33, 44, 66, 88, 132, 264]),
  (270, [1, 2, 3, 5, 6, 9, 10, 15, 18, 27, 30, 45, 54, 90, 135, 270]),
  (272, [1, 2, 4, 8, 16, 17, 34, 68, 136, 272]),
  (276, [1, 2, 3, 4, 6, 12, 23, 46, 69, 92, 138, 276]),
  (280, [1, 2, 4, 5, 7, 8, 10, 14, 20, 28, 35, 40, 56, 70, 140, 280]),
  (294, [1, 2, 3, 6, 7, 14, 21, 42, 49, 98, 147, 294]),
  (300, [1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 25, 30, 50, 60, 75, 100, 150, 300]),
  (304, [1, 2, 4, 8, 16, 19, 38, 76, 152, 304]),
  (306, [1, 2, 3, 6, 9, 17, 18, 34, 51, 102, 153, 306]),
  (308, [1, 2, 4, 7, 11, 14, 22, 28, 44, 77, 154, 308]),
  (312, [1, 2, 3, 4, 6, 8, 12, 13, 24, 26, 39, 52, 78, 104, 156, 312])
]

private def practSub_4 : List (ℕ × List ℕ) := [
  (330, [1, 2, 3, 5, 6, 10, 11, 15, 22, 30, 33, 55, 66, 110, 165, 330]),
  (342, [1, 2, 3, 6, 9, 18, 19, 38, 57, 114, 171, 342]),
  (360, [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 18, 20, 24, 30, 36, 40, 45, 60, 72, 90, 120, 180, 360]),
  (364, [1, 2, 4, 7, 13, 14, 26, 28, 52, 91, 182, 364]),
  (368, [1, 2, 4, 8, 16, 23, 46, 92, 184, 368]),
  (378, [1, 2, 3, 6, 7, 9, 14, 18, 21, 27, 42, 54, 63, 126, 189, 378]),
  (390, [1, 2, 3, 5, 6, 10, 13, 15, 26, 30, 39, 65, 78, 130, 195, 390]),
  (392, [1, 2, 4, 7, 8, 14, 28, 49, 56, 98, 196, 392]),
  (396, [1, 2, 3, 4, 6, 9, 11, 12, 18, 22, 33, 36, 44, 66, 99, 132, 198, 396]),
  (400, [1, 2, 4, 5, 8, 10, 16, 20, 25, 40, 50, 80, 100, 200, 400]),
  (414, [1, 2, 3, 6, 9, 18, 23, 46, 69, 138, 207, 414]),
  (456, [1, 2, 3, 4, 6, 8, 12, 19, 24, 38, 57, 76, 114, 152, 228, 456]),
  (460, [1, 2, 4, 5, 10, 20, 23, 46, 92, 115, 230, 460]),
  (464, [1, 2, 4, 8, 16, 29, 58, 116, 232, 464]),
  (468, [1, 2, 3, 4, 6, 9, 12, 13, 18, 26, 36, 39, 52, 78, 117, 156, 234, 468]),
  (486, [1, 2, 3, 6, 9, 18, 27, 54, 81, 162, 243, 486])
]

private def practSub_5 : List (ℕ × List ℕ) := [
  (496, [1, 2, 4, 8, 16, 31, 62, 124, 248, 496]),
  (500, [1, 2, 4, 5, 10, 20, 25, 50, 100, 125, 250, 500]),
  (504, [1, 2, 3, 4, 6, 7, 8, 9, 12, 14, 18, 21, 24, 28, 36, 42, 56, 63, 72, 84, 126, 168, 252, 504]),
  (510, [1, 2, 3, 5, 6, 10, 15, 17, 30, 34, 51, 85, 102, 170, 255, 510]),
  (512, [1, 2, 4, 8, 16, 32, 64, 128, 256, 512]),
  (522, [1, 2, 3, 6, 9, 18, 29, 58, 87, 174, 261, 522]),
  (546, [1, 2, 3, 6, 7, 13, 14, 21, 26, 39, 42, 78, 91, 182, 273, 546]),
  (552, [1, 2, 3, 4, 6, 8, 12, 23, 24, 46, 69, 92, 138, 184, 276, 552]),
  (558, [1, 2, 3, 6, 9, 18, 31, 62, 93, 186, 279, 558]),
  (570, [1, 2, 3, 5, 6, 10, 15, 19, 30, 38, 57, 95, 114, 190, 285, 570]),
  (608, [1, 2, 4, 8, 16, 19, 32, 38, 76, 152, 304, 608]),
  (612, [1, 2, 3, 4, 6, 9, 12, 17, 18, 34, 36, 51, 68, 102, 153, 204, 306, 612]),
  (616, [1, 2, 4, 7, 8, 11, 14, 22, 28, 44, 56, 77, 88, 154, 308, 616]),
  (620, [1, 2, 4, 5, 10, 20, 31, 62, 124, 155, 310, 620]),
  (624, [1, 2, 3, 4, 6, 8, 12, 13, 16, 24, 26, 39, 48, 52, 78, 104, 156, 208, 312, 624]),
  (640, [1, 2, 4, 5, 8, 10, 16, 20, 32, 40, 64, 80, 128, 160, 320, 640])
]

private def practSub_6 : List (ℕ × List ℕ) := [
  (644, [1, 2, 4, 7, 14, 23, 28, 46, 92, 161, 322, 644]),
  (648, [1, 2, 3, 4, 6, 8, 9, 12, 18, 24, 27, 36, 54, 72, 81, 108, 162, 216, 324, 648]),
  (666, [1, 2, 3, 6, 9, 18, 37, 74, 111, 222, 333, 666]),
  (690, [1, 2, 3, 5, 6, 10, 15, 23, 30, 46, 69, 115, 138, 230, 345, 690]),
  (696, [1, 2, 3, 4, 6, 8, 12, 24, 29, 58, 87, 116, 174, 232, 348, 696]),
  (700, [1, 2, 4, 5, 7, 10, 14, 20, 25, 28, 35, 50, 70, 100, 140, 175, 350, 700]),
  (702, [1, 2, 3, 6, 9, 13, 18, 26, 27, 39, 54, 78, 117, 234, 351, 702]),
  (704, [1, 2, 4, 8, 11, 16, 22, 32, 44, 64, 88, 176, 352, 704]),
  (714, [1, 2, 3, 6, 7, 14, 17, 21, 34, 42, 51, 102, 119, 238, 357, 714]),
  (726, [1, 2, 3, 6, 11, 22, 33, 66, 121, 242, 363, 726]),
  (736, [1, 2, 4, 8, 16, 23, 32, 46, 92, 184, 368, 736]),
  (740, [1, 2, 4, 5, 10, 20, 37, 74, 148, 185, 370, 740]),
  (744, [1, 2, 3, 4, 6, 8, 12, 24, 31, 62, 93, 124, 186, 248, 372, 744]),
  (750, [1, 2, 3, 5, 6, 10, 15, 25, 30, 50, 75, 125, 150, 250, 375, 750]),
  (798, [1, 2, 3, 6, 7, 14, 19, 21, 38, 42, 57, 114, 133, 266, 399, 798]),
  (810, [1, 2, 3, 5, 6, 9, 10, 15, 18, 27, 30, 45, 54, 81, 90, 135, 162, 270, 405, 810])
]

private def practSub_7 : List (ℕ × List ℕ) := [
  (812, [1, 2, 4, 7, 14, 28, 29, 58, 116, 203, 406, 812]),
  (816, [1, 2, 3, 4, 6, 8, 12, 16, 17, 24, 34, 48, 51, 68, 102, 136, 204, 272, 408, 816]),
  (820, [1, 2, 4, 5, 10, 20, 41, 82, 164, 205, 410, 820]),
  (858, [1, 2, 3, 6, 11, 13, 22, 26, 33, 39, 66, 78, 143, 286, 429, 858]),
  (860, [1, 2, 4, 5, 10, 20, 43, 86, 172, 215, 430, 860]),
  (864, [1, 2, 3, 4, 6, 8, 9, 12, 16, 18, 24, 27, 32, 36, 48, 54, 72, 96, 108, 144, 216, 288, 432, 864]),
  (868, [1, 2, 4, 7, 14, 28, 31, 62, 124, 217, 434, 868]),
  (870, [1, 2, 3, 5, 6, 10, 15, 29, 30, 58, 87, 145, 174, 290, 435, 870]),
  (918, [1, 2, 3, 6, 9, 17, 18, 27, 34, 51, 54, 102, 153, 306, 459, 918]),
  (920, [1, 2, 4, 5, 8, 10, 20, 23, 40, 46, 92, 115, 184, 230, 460, 920]),
  (924, [1, 2, 3, 4, 6, 7, 11, 12, 14, 21, 22, 28, 33, 42, 44, 66, 77, 84, 132, 154, 231, 308, 462, 924]),
  (928, [1, 2, 4, 8, 16, 29, 32, 58, 116, 232, 464, 928]),
  (930, [1, 2, 3, 5, 6, 10, 15, 30, 31, 62, 93, 155, 186, 310, 465, 930]),
  (990, [1, 2, 3, 5, 6, 9, 10, 11, 15, 18, 22, 30, 33, 45, 55, 66, 90, 99, 110, 165, 198, 330, 495, 990]),
  (1014, [1, 2, 3, 6, 13, 26, 39, 78, 169, 338, 507, 1014]),
  (1026, [1, 2, 3, 6, 9, 18, 19, 27, 38, 54, 57, 114, 171, 342, 513, 1026])
]

private def practSub_8 : List (ℕ × List ℕ) := [
  (1032, [1, 2, 3, 4, 6, 8, 12, 24, 43, 86, 129, 172, 258, 344, 516, 1032]),
  (1036, [1, 2, 4, 7, 14, 28, 37, 74, 148, 259, 518, 1036]),
  (1040, [1, 2, 4, 5, 8, 10, 13, 16, 20, 26, 40, 52, 65, 80, 104, 130, 208, 260, 520, 1040]),
  (1044, [1, 2, 3, 4, 6, 9, 12, 18, 29, 36, 58, 87, 116, 174, 261, 348, 522, 1044]),
  (1050, [1, 2, 3, 5, 6, 7, 10, 14, 15, 21, 25, 30, 35, 42, 50, 70, 75, 105, 150, 175, 210, 350, 525, 1050]),
  (1110, [1, 2, 3, 5, 6, 10, 15, 30, 37, 74, 111, 185, 222, 370, 555, 1110]),
  (1122, [1, 2, 3, 6, 11, 17, 22, 33, 34, 51, 66, 102, 187, 374, 561, 1122]),
  (1140, [1, 2, 3, 4, 5, 6, 10, 12, 15, 19, 20, 30, 38, 57, 60, 76, 95, 114, 190, 228, 285, 380, 570, 1140]),
  (1144, [1, 2, 4, 8, 11, 13, 22, 26, 44, 52, 88, 104, 143, 286, 572, 1144]),
  (1148, [1, 2, 4, 7, 14, 28, 41, 82, 164, 287, 574, 1148]),
  (1152, [1, 2, 3, 4, 6, 8, 9, 12, 16, 18, 24, 32, 36, 48, 64, 72, 96, 128, 144, 192, 288, 384, 576, 1152]),
  (1170, [1, 2, 3, 5, 6, 9, 10, 13, 15, 18, 26, 30, 39, 45, 65, 78, 90, 117, 130, 195, 234, 390, 585, 1170]),
  (1218, [1, 2, 3, 6, 7, 14, 21, 29, 42, 58, 87, 174, 203, 406, 609, 1218]),
  (1230, [1, 2, 3, 5, 6, 10, 15, 30, 41, 82, 123, 205, 246, 410, 615, 1230]),
  (1242, [1, 2, 3, 6, 9, 18, 23, 27, 46, 54, 69, 138, 207, 414, 621, 1242]),
  (1254, [1, 2, 3, 6, 11, 19, 22, 33, 38, 57, 66, 114, 209, 418, 627, 1254])
]

private def practSub_9 : List (ℕ × List ℕ) := [
  (1290, [1, 2, 3, 5, 6, 10, 15, 30, 43, 86, 129, 215, 258, 430, 645, 1290]),
  (1302, [1, 2, 3, 6, 7, 14, 21, 31, 42, 62, 93, 186, 217, 434, 651, 1302]),
  (1312, [1, 2, 4, 8, 16, 32, 41, 82, 164, 328, 656, 1312]),
  (1316, [1, 2, 4, 7, 14, 28, 47, 94, 188, 329, 658, 1316]),
  (1320, [1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 15, 20, 22, 24, 30, 33, 40, 44, 55, 60, 66, 88, 110, 120, 132, 165, 220, 264, 330, 440, 660, 1320]),
  (1368, [1, 2, 3, 4, 6, 8, 9, 12, 18, 19, 24, 36, 38, 57, 72, 76, 114, 152, 171, 228, 342, 456, 684, 1368]),
  (1372, [1, 2, 4, 7, 14, 28, 49, 98, 196, 343, 686, 1372]),
  (1376, [1, 2, 4, 8, 16, 32, 43, 86, 172, 344, 688, 1376]),
  (1380, [1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 23, 30, 46, 60, 69, 92, 115, 138, 230, 276, 345, 460, 690, 1380]),
  (1400, [1, 2, 4, 5, 7, 8, 10, 14, 20, 25, 28, 35, 40, 50, 56, 70, 100, 140, 175, 200, 280, 350, 700, 1400]),
  (1404, [1, 2, 3, 4, 6, 9, 12, 13, 18, 26, 27, 36, 39, 52, 54, 78, 108, 117, 156, 234, 351, 468, 702, 1404]),
  (1408, [1, 2, 4, 8, 11, 16, 22, 32, 44, 64, 88, 128, 176, 352, 704, 1408]),
  (1472, [1, 2, 4, 8, 16, 23, 32, 46, 64, 92, 184, 368, 736, 1472]),
  (1476, [1, 2, 3, 4, 6, 9, 12, 18, 36, 41, 82, 123, 164, 246, 369, 492, 738, 1476]),
  (1480, [1, 2, 4, 5, 8, 10, 20, 37, 40, 74, 148, 185, 296, 370, 740, 1480]),
  (1482, [1, 2, 3, 6, 13, 19, 26, 38, 39, 57, 78, 114, 247, 494, 741, 1482])
]

private def practSub_10 : List (ℕ × List ℕ) := [
  (1484, [1, 2, 4, 7, 14, 28, 53, 106, 212, 371, 742, 1484]),
  (1488, [1, 2, 3, 4, 6, 8, 12, 16, 24, 31, 48, 62, 93, 124, 186, 248, 372, 496, 744, 1488]),
  (1496, [1, 2, 4, 8, 11, 17, 22, 34, 44, 68, 88, 136, 187, 374, 748, 1496]),
  (1500, [1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 25, 30, 50, 60, 75, 100, 125, 150, 250, 300, 375, 500, 750, 1500]),
  (1504, [1, 2, 4, 8, 16, 32, 47, 94, 188, 376, 752, 1504]),
  (1518, [1, 2, 3, 6, 11, 22, 23, 33, 46, 66, 69, 138, 253, 506, 759, 1518]),
  (1530, [1, 2, 3, 5, 6, 9, 10, 15, 17, 18, 30, 34, 45, 51, 85, 90, 102, 153, 170, 255, 306, 510, 765, 1530]),
  (1650, [1, 2, 3, 5, 6, 10, 11, 15, 22, 25, 30, 33, 50, 55, 66, 75, 110, 150, 165, 275, 330, 550, 825, 1650]),
  (1692, [1, 2, 3, 4, 6, 9, 12, 18, 36, 47, 94, 141, 188, 282, 423, 564, 846, 1692]),
  (1696, [1, 2, 4, 8, 16, 32, 53, 106, 212, 424, 848, 1696]),
  (1700, [1, 2, 4, 5, 10, 17, 20, 25, 34, 50, 68, 85, 100, 170, 340, 425, 850, 1700]),
  (1760, [1, 2, 4, 5, 8, 10, 11, 16, 20, 22, 32, 40, 44, 55, 80, 88, 110, 160, 176, 220, 352, 440, 880, 1760]),
  (1764, [1, 2, 3, 4, 6, 7, 9, 12, 14, 18, 21, 28, 36, 42, 49, 63, 84, 98, 126, 147, 196, 252, 294, 441, 588, 882, 1764]),
  (1768, [1, 2, 4, 8, 13, 17, 26, 34, 52, 68, 104, 136, 221, 442, 884, 1768]),
  (1770, [1, 2, 3, 5, 6, 10, 15, 30, 59, 118, 177, 295, 354, 590, 885, 1770]),
  (1830, [1, 2, 3, 5, 6, 10, 15, 30, 61, 122, 183, 305, 366, 610, 915, 1830])
]

private def practSub_11 : List (ℕ × List ℕ) := [
  (1900, [1, 2, 4, 5, 10, 19, 20, 25, 38, 50, 76, 95, 100, 190, 380, 475, 950, 1900]),
  (1904, [1, 2, 4, 7, 8, 14, 16, 17, 28, 34, 56, 68, 112, 119, 136, 238, 272, 476, 952, 1904]),
  (1908, [1, 2, 3, 4, 6, 9, 12, 18, 36, 53, 106, 159, 212, 318, 477, 636, 954, 1908]),
  (1976, [1, 2, 4, 8, 13, 19, 26, 38, 52, 76, 104, 152, 247, 494, 988, 1976]),
  (1980, [1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 15, 18, 20, 22, 30, 33, 36, 44, 45, 55, 60, 66, 90, 99, 110, 132, 165, 180, 198, 220, 330, 396, 495, 660, 990, 1980]),
  (1984, [1, 2, 4, 8, 16, 31, 32, 62, 64, 124, 248, 496, 992, 1984]),
  (1998, [1, 2, 3, 6, 9, 18, 27, 37, 54, 74, 111, 222, 333, 666, 999, 1998]),
  (2120, [1, 2, 4, 5, 8, 10, 20, 40, 53, 106, 212, 265, 424, 530, 1060, 2120]),
  (2124, [1, 2, 3, 4, 6, 9, 12, 18, 36, 59, 118, 177, 236, 354, 531, 708, 1062, 2124]),
  (2128, [1, 2, 4, 7, 8, 14, 16, 19, 28, 38, 56, 76, 112, 133, 152, 266, 304, 532, 1064, 2128]),
  (2130, [1, 2, 3, 5, 6, 10, 15, 30, 71, 142, 213, 355, 426, 710, 1065, 2130]),
  (2296, [1, 2, 4, 7, 8, 14, 28, 41, 56, 82, 164, 287, 328, 574, 1148, 2296]),
  (2300, [1, 2, 4, 5, 10, 20, 23, 25, 46, 50, 92, 100, 115, 230, 460, 575, 1150, 2300]),
  (2304, [1, 2, 3, 4, 6, 8, 9, 12, 16, 18, 24, 32, 36, 48, 64, 72, 96, 128, 144, 192, 256, 288, 384, 576, 768, 1152, 2304]),
  (2432, [1, 2, 4, 8, 16, 19, 32, 38, 64, 76, 128, 152, 304, 608, 1216, 2432]),
  (2436, [1, 2, 3, 4, 6, 7, 12, 14, 21, 28, 29, 42, 58, 84, 87, 116, 174, 203, 348, 406, 609, 812, 1218, 2436])
]

private def practSub_12 : List (ℕ × List ℕ) := [
  (2440, [1, 2, 4, 5, 8, 10, 20, 40, 61, 122, 244, 305, 488, 610, 1220, 2440]),
  (2544, [1, 2, 3, 4, 6, 8, 12, 16, 24, 48, 53, 106, 159, 212, 318, 424, 636, 848, 1272, 2544]),
  (2548, [1, 2, 4, 7, 13, 14, 26, 28, 49, 52, 91, 98, 182, 196, 364, 637, 1274, 2548]),
  (2552, [1, 2, 4, 8, 11, 22, 29, 44, 58, 88, 116, 232, 319, 638, 1276, 2552]),
  (2556, [1, 2, 3, 4, 6, 9, 12, 18, 36, 71, 142, 213, 284, 426, 639, 852, 1278, 2556]),
  (2560, [1, 2, 4, 5, 8, 10, 16, 20, 32, 40, 64, 80, 128, 160, 256, 320, 512, 640, 1280, 2560]),
  (2624, [1, 2, 4, 8, 16, 32, 41, 64, 82, 164, 328, 656, 1312, 2624]),
  (2628, [1, 2, 3, 4, 6, 9, 12, 18, 36, 73, 146, 219, 292, 438, 657, 876, 1314, 2628]),
  (2632, [1, 2, 4, 7, 8, 14, 28, 47, 56, 94, 188, 329, 376, 658, 1316, 2632]),
  (2912, [1, 2, 4, 7, 8, 13, 14, 16, 26, 28, 32, 52, 56, 91, 104, 112, 182, 208, 224, 364, 416, 728, 1456, 2912]),
  (2916, [1, 2, 3, 4, 6, 9, 12, 18, 27, 36, 54, 81, 108, 162, 243, 324, 486, 729, 972, 1458, 2916]),
  (2920, [1, 2, 4, 5, 8, 10, 20, 40, 73, 146, 292, 365, 584, 730, 1460, 2920]),
  (2960, [1, 2, 4, 5, 8, 10, 16, 20, 37, 40, 74, 80, 148, 185, 296, 370, 592, 740, 1480, 2960]),
  (2964, [1, 2, 3, 4, 6, 12, 13, 19, 26, 38, 39, 52, 57, 76, 78, 114, 156, 228, 247, 494, 741, 988, 1482, 2964]),
  (2968, [1, 2, 4, 7, 8, 14, 28, 53, 56, 106, 212, 371, 424, 742, 1484, 2968])
]

private def practChunks : List (List (ℕ × List ℕ)) := [
  practSub_0, practSub_1, practSub_2, practSub_3, practSub_4, practSub_5, practSub_6, practSub_7, practSub_8, practSub_9, practSub_10, practSub_11, practSub_12
]

private theorem checkPractBlock_0 : (practSub_0.all checkPractEntry) = true := by decide +kernel

private theorem checkPractBlock_1 : (practSub_1.all checkPractEntry) = true := by decide +kernel

private theorem checkPractBlock_2 : (practSub_2.all checkPractEntry) = true := by decide +kernel

private theorem checkPractBlock_3 : (practSub_3.all checkPractEntry) = true := by decide +kernel

private theorem checkPractBlock_4 : (practSub_4.all checkPractEntry) = true := by decide +kernel

private theorem checkPractBlock_5 : (practSub_5.all checkPractEntry) = true := by decide +kernel

private theorem checkPractBlock_6 : (practSub_6.all checkPractEntry) = true := by decide +kernel

private theorem checkPractBlock_7 : (practSub_7.all checkPractEntry) = true := by decide +kernel

private theorem checkPractBlock_8 : (practSub_8.all checkPractEntry) = true := by decide +kernel

private theorem checkPractBlock_9 : (practSub_9.all checkPractEntry) = true := by decide +kernel

private theorem checkPractBlock_10 : (practSub_10.all checkPractEntry) = true := by decide +kernel

private theorem checkPractBlock_11 : (practSub_11.all checkPractEntry) = true := by decide +kernel

private theorem checkPractBlock_12 : (practSub_12.all checkPractEntry) = true := by decide +kernel

private theorem practChunks_ok : ∀ sub ∈ practChunks, ∀ e ∈ sub, checkPractEntry e = true := by
  intro sub hsub e he
  simp only [practChunks, List.mem_cons, List.not_mem_nil, or_false] at hsub
  rcases hsub with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact List.all_eq_true.mp checkPractBlock_0 e he
  · exact List.all_eq_true.mp checkPractBlock_1 e he
  · exact List.all_eq_true.mp checkPractBlock_2 e he
  · exact List.all_eq_true.mp checkPractBlock_3 e he
  · exact List.all_eq_true.mp checkPractBlock_4 e he
  · exact List.all_eq_true.mp checkPractBlock_5 e he
  · exact List.all_eq_true.mp checkPractBlock_6 e he
  · exact List.all_eq_true.mp checkPractBlock_7 e he
  · exact List.all_eq_true.mp checkPractBlock_8 e he
  · exact List.all_eq_true.mp checkPractBlock_9 e he
  · exact List.all_eq_true.mp checkPractBlock_10 e he
  · exact List.all_eq_true.mp checkPractBlock_11 e he
  · exact List.all_eq_true.mp checkPractBlock_12 e he

private def getPract (idx : ℕ) : ℕ :=
  ((practChunks.getD (idx / 16) []).getD (idx % 16) (0, [])).1

private theorem getPract_practical (idx : ℕ) (h : idx < 207) : IsPractical (getPract idx) := by
  have h1 : idx / 16 < practChunks.length := by change idx / 16 < 13; omega
  unfold getPract
  have hsub : practChunks[idx / 16] ∈ practChunks := List.getElem_mem h1
  have h2 : idx % 16 < practChunks[idx / 16].length := by
    have hok : ∀ k < 13, (if k < 12 then 16 else 15) ≤ (practChunks.getD k []).length := by decide
    have hk := hok (idx / 16) (by omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at hk
    split_ifs at hk <;> omega
  have he : (practChunks.getD (idx / 16) []).getD (idx % 16) (0, []) ∈ practChunks[idx / 16] := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.getD_some]
    exact List.getElem_mem h2
  exact checkPractEntry_sound (practChunks_ok _ hsub _ he)

private def qTable : List (ℕ × ℕ × ℕ × ℕ) := [
  (8, 1, 3, 4),
  (12, 3, 4, 5),
  (16, 4, 5, 7),
  (20, 5, 7, 8),
  (24, 7, 8, 9),
  (28, 8, 9, 11),
  (32, 9, 11, 12),
  (36, 11, 12, 13),
  (60, 17, 18, 19),
  (84, 23, 24, 25),
  (100, 27, 28, 29),
  (104, 28, 29, 30),
  (108, 29, 30, 31),
  (196, 38, 39, 41),
  (200, 39, 41, 42),
  (204, 41, 42, 43),
  (220, 45, 46, 47),
  (224, 46, 47, 48),
  (256, 50, 51, 52),
  (260, 51, 52, 53),
  (276, 55, 56, 57),
  (304, 59, 60, 62),
  (308, 60, 62, 63),
  (364, 66, 67, 68),
  (396, 71, 72, 73),
  (460, 75, 76, 77),
  (464, 76, 77, 78),
  (500, 80, 81, 82),
  (612, 90, 91, 92),
  (616, 91, 92, 93),
  (620, 92, 93, 94),
  (644, 95, 96, 97),
  (700, 100, 101, 103),
  (740, 106, 107, 108),
  (816, 112, 113, 114),
  (864, 116, 117, 118),
  (924, 121, 122, 123),
  (1036, 128, 129, 130),
  (1040, 129, 130, 131),
  (1144, 135, 136, 137),
  (1148, 136, 137, 138),
  (1316, 146, 147, 148),
  (1372, 149, 150, 151),
  (1376, 150, 151, 152),
  (1404, 153, 154, 155),
  (1476, 156, 157, 158),
  (1480, 157, 158, 160),
  (1484, 158, 160, 161),
  (1500, 162, 163, 164),
  (1696, 168, 169, 170),
  (1764, 171, 172, 173),
  (1904, 176, 177, 178),
  (1980, 179, 180, 181),
  (2124, 183, 184, 185),
  (2300, 187, 188, 189),
  (2436, 190, 191, 192),
  (2548, 193, 194, 195),
  (2552, 194, 195, 196),
  (2556, 195, 196, 197),
  (2628, 198, 199, 200),
  (2916, 201, 202, 203),
  (2964, 204, 205, 206)
]

private def checkQEntry (e : ℕ × ℕ × ℕ × ℕ) : Bool :=
  decide (4 ≤ e.1) && decide (e.2.1 < 207) && decide (e.2.2.1 < 207) && decide (e.2.2.2 < 207) &&
    decide (getPract e.2.1 = e.1 - 4) && decide (getPract e.2.2.1 = e.1) && decide (getPract e.2.2.2 = e.1 + 4)

private theorem checkQTable_ok : qTable.all checkQEntry = true := by decide +kernel

private def checkWit (n : ℕ) (w : ℕ × ℕ × ℕ) : Bool :=
  let p := w.1
  let qi := w.2.1
  let code := w.2.2
  decide (qi < 62) &&
  decide (n = p + (qTable.getD qi (0, 0, 0, 0)).1) &&
  (if code = 0 then isPrimeBool p else decide (code - 1 < 207) && decide (getPract (code - 1) = p))

private def checkWitBlk (start : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | w :: ws => checkWit start w && checkWitBlk (start + 1) ws

private theorem checkWitBlk_sound (start : ℕ) (ws : List (ℕ × ℕ × ℕ))
    (h : checkWitBlk start ws = true) :
    ∀ i (hi : i < ws.length), checkWit (start + i) ws[i] = true := by
  induction ws generalizing start with
  | nil => intro i hi; simp at hi
  | cons w rest ih =>
    intro i hi
    simp only [checkWitBlk, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ j =>
      have := ih (start + 1) h.2 j (by simp at hi; omega)
      rwa [Nat.add_assoc, Nat.add_comm 1 j] at this

private theorem checkWit_sound {n : ℕ} {w : ℕ × ℕ × ℕ} (h : checkWit n w = true) :
    ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧
      IsPractical (q + 4) ∧ n = p + q := by
  simp only [checkWit, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hqi, hsum⟩, hp⟩ := h
  have hqlen : w.2.1 < qTable.length := by simpa [qTable] using hqi
  have hqmem : qTable.getD w.2.1 (0, 0, 0, 0) ∈ qTable := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hqlen]
    exact List.getElem_mem hqlen
  have hqe := List.all_eq_true.mp checkQTable_ok _ hqmem
  simp only [checkQEntry, Bool.and_eq_true, decide_eq_true_eq] at hqe
  obtain ⟨⟨⟨⟨⟨⟨hq4, hi0⟩, hi1⟩, hi2⟩, hp0⟩, hp1⟩, hp2⟩ := hqe
  let q := (qTable.getD w.2.1 (0, 0, 0, 0)).1
  refine ⟨w.1, q, ?_, ?_, ?_, ?_, hsum⟩
  · split_ifs at hp with hcode
    · exact Or.inl (isPrimeBool_sound hp)
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      exact Or.inr (hp.2 ▸ getPract_practical (w.2.2 - 1) hp.1)
  · dsimp only [q]; exact hp0 ▸ getPract_practical _ hi0
  · dsimp only [q]; exact hp1 ▸ getPract_practical _ hi1
  · dsimp only [q]; exact hp2 ▸ getPract_practical _ hi2

private def wC_0 : List (ℕ × ℕ × ℕ) := [(1, 0, 1), (2, 0, 0), (3, 0, 0), (4, 0, 2), (5, 0, 0), (2, 1, 0), (7, 0, 0), (4, 1, 2), (5, 1, 0), (2, 2, 0), (11, 0, 0), (4, 2, 2), (13, 0, 0), (2, 3, 0), (11, 1, 0), (4, 3, 2)]
private def wC_1 : List (ℕ × ℕ × ℕ) := [(17, 0, 0), (2, 4, 0), (19, 0, 0), (4, 4, 2), (17, 1, 0), (2, 5, 0), (23, 0, 0), (4, 5, 2), (17, 2, 0), (2, 6, 0), (23, 1, 0), (4, 6, 2), (29, 0, 0), (2, 7, 0), (31, 0, 0), (4, 7, 2)]
private def wC_2 : List (ℕ × ℕ × ℕ) := [(29, 1, 0), (6, 7, 3), (31, 1, 0), (8, 7, 4), (37, 0, 0), (18, 5, 7), (31, 2, 0), (12, 7, 5), (41, 0, 0), (18, 6, 7), (43, 0, 0), (16, 7, 6), (41, 1, 0), (18, 7, 7), (47, 0, 0), (20, 7, 8)]
private def wC_3 : List (ℕ × ℕ × ℕ) := [(41, 2, 0), (30, 5, 11), (47, 1, 0), (24, 7, 9), (53, 0, 0), (2, 8, 0), (47, 2, 0), (4, 8, 2), (53, 1, 0), (6, 8, 3), (59, 0, 0), (8, 8, 4), (61, 0, 0), (42, 5, 15), (59, 1, 0), (12, 8, 5)]
private def wC_4 : List (ℕ × ℕ × ℕ) := [(61, 1, 0), (42, 6, 15), (67, 0, 0), (16, 8, 6), (61, 2, 0), (18, 8, 7), (71, 0, 0), (20, 8, 8), (73, 0, 0), (54, 5, 17), (71, 1, 0), (24, 8, 9), (73, 1, 0), (2, 9, 0), (79, 0, 0), (4, 9, 2)]
private def wC_5 : List (ℕ × ℕ × ℕ) := [(73, 2, 0), (6, 9, 3), (83, 0, 0), (8, 9, 4), (73, 3, 0), (66, 5, 21), (83, 1, 0), (12, 9, 5), (89, 0, 0), (66, 6, 21), (83, 2, 0), (16, 9, 6), (89, 1, 0), (2, 10, 0), (83, 3, 0), (4, 10, 2)]
private def wC_6 : List (ℕ × ℕ × ℕ) := [(97, 0, 0), (2, 11, 0), (83, 4, 0), (4, 11, 2), (101, 0, 0), (2, 12, 0), (103, 0, 0), (4, 12, 2), (101, 1, 0), (6, 12, 3), (107, 0, 0), (8, 12, 4), (109, 0, 0), (18, 10, 7), (107, 1, 0), (12, 12, 5)]
private def wC_7 : List (ℕ × ℕ × ℕ) := [(113, 0, 0), (18, 11, 7), (107, 2, 0), (16, 12, 6), (113, 1, 0), (18, 12, 7), (107, 3, 0), (20, 12, 8), (113, 2, 0), (30, 10, 11), (107, 4, 0), (24, 12, 9), (113, 3, 0), (30, 11, 11), (127, 0, 0), (28, 12, 10)]
private def wC_8 : List (ℕ × ℕ × ℕ) := [(113, 4, 0), (30, 12, 11), (131, 0, 0), (32, 12, 12), (113, 5, 0), (42, 10, 15), (131, 1, 0), (36, 12, 13), (137, 0, 0), (42, 11, 15), (139, 0, 0), (40, 12, 14), (137, 1, 0), (42, 12, 15), (139, 1, 0), (48, 11, 16)]
private def wC_9 : List (ℕ × ℕ × ℕ) := [(137, 2, 0), (54, 10, 17), (139, 2, 0), (48, 12, 16), (149, 0, 0), (54, 11, 17), (151, 0, 0), (56, 11, 18), (149, 1, 0), (54, 12, 17), (151, 1, 0), (56, 12, 18), (157, 0, 0), (66, 10, 21), (151, 2, 0), (60, 12, 19)]
private def wC_10 : List (ℕ × ℕ × ℕ) := [(157, 1, 0), (66, 11, 21), (163, 0, 0), (64, 12, 20), (157, 2, 0), (66, 12, 21), (167, 0, 0), (72, 11, 22), (157, 3, 0), (78, 10, 23), (167, 1, 0), (72, 12, 22), (173, 0, 0), (78, 11, 23), (167, 2, 0), (80, 11, 24)]
private def wC_11 : List (ℕ × ℕ × ℕ) := [(173, 1, 0), (78, 12, 23), (179, 0, 0), (80, 12, 24), (181, 0, 0), (90, 10, 27), (179, 1, 0), (84, 12, 25), (181, 1, 0), (90, 11, 27), (179, 2, 0), (88, 12, 26), (181, 2, 0), (2, 13, 0), (191, 0, 0), (4, 13, 2)]
private def wC_12 : List (ℕ × ℕ × ℕ) := [(193, 0, 0), (2, 14, 0), (191, 1, 0), (4, 14, 2), (197, 0, 0), (2, 15, 0), (199, 0, 0), (4, 15, 2), (197, 1, 0), (6, 15, 3), (199, 1, 0), (8, 15, 4), (197, 2, 0), (18, 13, 7), (199, 2, 0), (12, 15, 5)]
private def wC_13 : List (ℕ × ℕ × ℕ) := [(197, 3, 0), (18, 14, 7), (211, 0, 0), (16, 15, 6), (197, 4, 0), (2, 16, 0), (211, 1, 0), (4, 16, 2), (197, 5, 0), (2, 17, 0), (211, 2, 0), (4, 17, 2), (197, 6, 0), (6, 17, 3), (223, 0, 0), (8, 17, 4)]
private def wC_14 : List (ℕ × ℕ × ℕ) := [(197, 7, 0), (30, 15, 11), (227, 0, 0), (12, 17, 5), (229, 0, 0), (18, 16, 7), (227, 1, 0), (16, 17, 6), (233, 0, 0), (18, 17, 7), (227, 2, 0), (20, 17, 8), (233, 1, 0), (42, 15, 15), (239, 0, 0), (24, 17, 9)]
private def wC_15 : List (ℕ × ℕ × ℕ) := [(241, 0, 0), (30, 16, 11), (239, 1, 0), (28, 17, 10), (241, 1, 0), (30, 17, 11), (239, 2, 0), (32, 17, 12), (241, 2, 0), (2, 18, 0), (251, 0, 0), (4, 18, 2), (241, 3, 0), (2, 19, 0), (251, 1, 0), (4, 19, 2)]
private def wC_16 : List (ℕ × ℕ × ℕ) := [(257, 0, 0), (6, 19, 3), (251, 2, 0), (8, 19, 4), (257, 1, 0), (66, 15, 21), (263, 0, 0), (12, 19, 5), (257, 2, 0), (18, 18, 7), (263, 1, 0), (16, 19, 6), (269, 0, 0), (2, 20, 0), (271, 0, 0), (4, 20, 2)]
private def wC_17 : List (ℕ × ℕ × ℕ) := [(269, 1, 0), (6, 20, 3), (271, 1, 0), (8, 20, 4), (277, 0, 0), (30, 18, 11), (271, 2, 0), (12, 20, 5), (281, 0, 0), (30, 19, 11), (283, 0, 0), (16, 20, 6), (281, 1, 0), (18, 20, 7), (283, 1, 0), (20, 20, 8)]
private def wC_18 : List (ℕ × ℕ × ℕ) := [(281, 2, 0), (42, 18, 15), (283, 2, 0), (24, 20, 9), (293, 0, 0), (42, 19, 15), (283, 3, 0), (28, 20, 10), (293, 1, 0), (2, 21, 0), (283, 4, 0), (4, 21, 2), (293, 2, 0), (2, 22, 0), (283, 5, 0), (4, 22, 2)]
private def wC_19 : List (ℕ × ℕ × ℕ) := [(293, 3, 0), (6, 22, 3), (307, 0, 0), (8, 22, 4), (293, 4, 0), (42, 20, 15), (311, 0, 0), (12, 22, 5), (313, 0, 0), (18, 21, 7), (311, 1, 0), (16, 22, 6), (317, 0, 0), (18, 22, 7), (311, 2, 0), (20, 22, 8)]
private def wC_20 : List (ℕ × ℕ × ℕ) := [(317, 1, 0), (54, 20, 17), (311, 3, 0), (24, 22, 9), (317, 2, 0), (30, 21, 11), (311, 4, 0), (28, 22, 10), (317, 3, 0), (30, 22, 11), (331, 0, 0), (32, 22, 12), (317, 4, 0), (66, 20, 21), (331, 1, 0), (36, 22, 13)]
private def wC_21 : List (ℕ × ℕ × ℕ) := [(337, 0, 0), (42, 21, 15), (331, 2, 0), (40, 22, 14), (337, 1, 0), (42, 22, 15), (331, 3, 0), (48, 21, 16), (337, 2, 0), (78, 20, 23), (347, 0, 0), (48, 22, 16), (349, 0, 0), (54, 21, 17), (347, 1, 0), (56, 21, 18)]
private def wC_22 : List (ℕ × ℕ × ℕ) := [(353, 0, 0), (54, 22, 17), (347, 2, 0), (56, 22, 18), (353, 1, 0), (2, 23, 0), (359, 0, 0), (4, 23, 2), (353, 2, 0), (6, 23, 3), (359, 1, 0), (8, 23, 4), (353, 3, 0), (66, 22, 21), (367, 0, 0), (12, 23, 5)]
private def wC_23 : List (ℕ × ℕ × ℕ) := [(353, 4, 0), (270, 12, 55), (367, 1, 0), (16, 23, 6), (373, 0, 0), (18, 23, 7), (367, 2, 0), (20, 23, 8), (373, 1, 0), (78, 22, 23), (379, 0, 0), (24, 23, 9), (373, 2, 0), (306, 9, 62), (383, 0, 0), (28, 23, 10)]
private def wC_24 : List (ℕ × ℕ × ℕ) := [(373, 3, 0), (30, 23, 11), (383, 1, 0), (32, 23, 12), (389, 0, 0), (2, 24, 0), (383, 2, 0), (4, 24, 2), (389, 1, 0), (6, 24, 3), (383, 3, 0), (8, 24, 4), (397, 0, 0), (42, 23, 15), (383, 4, 0), (12, 24, 5)]
private def wC_25 : List (ℕ × ℕ × ℕ) := [(401, 0, 0), (306, 11, 62), (383, 5, 0), (16, 24, 6), (401, 1, 0), (18, 24, 7), (383, 6, 0), (20, 24, 8), (409, 0, 0), (54, 23, 17), (383, 7, 0), (24, 24, 9), (409, 1, 0), (162, 19, 38), (227, 13, 0), (28, 24, 10)]
private def wC_26 : List (ℕ × ℕ × ℕ) := [(409, 2, 0), (30, 24, 11), (419, 0, 0), (32, 24, 12), (421, 0, 0), (66, 23, 21), (419, 1, 0), (36, 24, 13), (421, 1, 0), (126, 22, 34), (419, 2, 0), (40, 24, 14), (421, 2, 0), (42, 24, 15), (431, 0, 0), (216, 17, 46)]
private def wC_27 : List (ℕ × ℕ × ℕ) := [(433, 0, 0), (78, 23, 23), (431, 1, 0), (48, 24, 16), (433, 1, 0), (342, 11, 66), (439, 0, 0), (84, 23, 25), (433, 2, 0), (54, 24, 17), (443, 0, 0), (56, 24, 18), (433, 3, 0), (90, 23, 27), (443, 1, 0), (60, 24, 19)]
private def wC_28 : List (ℕ × ℕ × ℕ) := [(449, 0, 0), (150, 22, 36), (443, 2, 0), (64, 24, 20), (449, 1, 0), (2, 25, 0), (443, 3, 0), (4, 25, 2), (457, 0, 0), (2, 26, 0), (443, 4, 0), (4, 26, 2), (461, 0, 0), (6, 26, 3), (463, 0, 0), (8, 26, 4)]
private def wC_29 : List (ℕ × ℕ × ℕ) := [(461, 1, 0), (78, 24, 23), (467, 0, 0), (12, 26, 5), (461, 2, 0), (18, 25, 7), (467, 1, 0), (16, 26, 6), (461, 3, 0), (18, 26, 7), (467, 2, 0), (20, 26, 8), (461, 4, 0), (90, 24, 27), (479, 0, 0), (24, 26, 9)]
private def wC_30 : List (ℕ × ℕ × ℕ) := [(461, 5, 0), (30, 25, 11), (479, 1, 0), (28, 26, 10), (461, 6, 0), (30, 26, 11), (487, 0, 0), (32, 26, 12), (461, 7, 0), (294, 15, 59), (491, 0, 0), (36, 26, 13), (401, 10, 0), (2, 27, 0), (491, 1, 0), (4, 27, 2)]
private def wC_31 : List (ℕ × ℕ × ℕ) := [(421, 9, 0), (6, 27, 3), (499, 0, 0), (8, 27, 4), (449, 8, 0), (306, 15, 62), (503, 0, 0), (12, 27, 5), (409, 11, 0), (54, 25, 17), (503, 1, 0), (16, 27, 6), (509, 0, 0), (18, 27, 7), (503, 2, 0), (20, 27, 8)]
private def wC_32 : List (ℕ × ℕ × ℕ) := [(509, 1, 0), (126, 24, 34), (503, 3, 0), (24, 27, 9), (509, 2, 0), (66, 25, 21), (503, 4, 0), (28, 27, 10), (521, 0, 0), (30, 27, 11), (523, 0, 0), (32, 27, 12), (521, 1, 0), (330, 15, 65), (523, 1, 0), (36, 27, 13)]
private def wC_33 : List (ℕ × ℕ × ℕ) := [(521, 2, 0), (78, 25, 23), (523, 2, 0), (40, 27, 14), (521, 3, 0), (42, 27, 15), (523, 3, 0), (80, 26, 24), (521, 4, 0), (150, 24, 36), (523, 4, 0), (48, 27, 16), (541, 0, 0), (90, 25, 27), (523, 5, 0), (88, 26, 26)]
private def wC_34 : List (ℕ × ℕ × ℕ) := [(541, 1, 0), (54, 27, 17), (547, 0, 0), (56, 27, 18), (541, 2, 0), (162, 24, 38), (547, 1, 0), (60, 27, 19), (541, 3, 0), (306, 18, 62), (547, 2, 0), (64, 27, 20), (557, 0, 0), (66, 27, 21), (547, 3, 0), (104, 26, 30)]
private def wC_35 : List (ℕ × ℕ × ℕ) := [(557, 1, 0), (294, 20, 59), (563, 0, 0), (72, 27, 22), (557, 2, 0), (270, 21, 55), (563, 1, 0), (112, 26, 32), (569, 0, 0), (78, 27, 23), (571, 0, 0), (80, 27, 24), (569, 1, 0), (306, 20, 62), (571, 1, 0), (84, 27, 25)]
private def wC_36 : List (ℕ × ℕ × ℕ) := [(577, 0, 0), (126, 25, 34), (571, 2, 0), (88, 27, 26), (577, 1, 0), (90, 27, 27), (571, 3, 0), (196, 24, 40), (577, 2, 0), (198, 24, 41), (587, 0, 0), (96, 27, 28), (577, 3, 0), (294, 21, 59), (587, 1, 0), (100, 27, 29)]
private def wC_37 : List (ℕ × ℕ × ℕ) := [(593, 0, 0), (294, 22, 59), (587, 2, 0), (104, 27, 30), (593, 1, 0), (330, 20, 65), (599, 0, 0), (108, 27, 31), (601, 0, 0), (150, 25, 36), (599, 1, 0), (112, 27, 32), (601, 1, 0), (2, 28, 0), (607, 0, 0), (4, 28, 2)]
private def wC_38 : List (ℕ × ℕ × ℕ) := [(601, 2, 0), (2, 29, 0), (607, 1, 0), (4, 29, 2), (613, 0, 0), (2, 30, 0), (607, 2, 0), (4, 30, 2), (617, 0, 0), (6, 30, 3), (619, 0, 0), (8, 30, 4), (617, 1, 0), (18, 28, 7), (619, 1, 0), (12, 30, 5)]
private def wC_39 : List (ℕ × ℕ × ℕ) := [(617, 2, 0), (18, 29, 7), (619, 2, 0), (16, 30, 6), (617, 3, 0), (18, 30, 7), (631, 0, 0), (20, 30, 8), (617, 4, 0), (30, 28, 11), (631, 1, 0), (24, 30, 9), (617, 5, 0), (2, 31, 0), (631, 2, 0), (4, 31, 2)]
private def wC_40 : List (ℕ × ℕ × ℕ) := [(641, 0, 0), (6, 31, 3), (643, 0, 0), (8, 31, 4), (641, 1, 0), (42, 28, 15), (647, 0, 0), (12, 31, 5), (641, 2, 0), (42, 29, 15), (647, 1, 0), (16, 31, 6), (653, 0, 0), (18, 31, 7), (647, 2, 0), (20, 31, 8)]
private def wC_41 : List (ℕ × ℕ × ℕ) := [(653, 1, 0), (54, 28, 17), (659, 0, 0), (24, 31, 9), (661, 0, 0), (54, 29, 17), (659, 1, 0), (28, 31, 10), (661, 1, 0), (30, 31, 11), (659, 2, 0), (32, 31, 12), (661, 2, 0), (66, 28, 21), (659, 3, 0), (36, 31, 13)]
private def wC_42 : List (ℕ × ℕ × ℕ) := [(673, 0, 0), (66, 29, 21), (659, 4, 0), (40, 31, 14), (677, 0, 0), (42, 31, 15), (659, 5, 0), (72, 29, 22), (677, 1, 0), (78, 28, 23), (683, 0, 0), (48, 31, 16), (677, 2, 0), (78, 29, 23), (683, 1, 0), (80, 29, 24)]
private def wC_43 : List (ℕ × ℕ × ℕ) := [(677, 3, 0), (54, 31, 17), (691, 0, 0), (56, 31, 18), (677, 4, 0), (2, 32, 0), (691, 1, 0), (4, 32, 2), (677, 5, 0), (6, 32, 3), (691, 2, 0), (8, 32, 4), (701, 0, 0), (66, 31, 21), (691, 3, 0), (12, 32, 5)]
private def wC_44 : List (ℕ × ℕ × ℕ) := [(701, 1, 0), (510, 15, 84), (691, 4, 0), (16, 32, 6), (709, 0, 0), (18, 32, 7), (691, 5, 0), (20, 32, 8), (709, 1, 0), (78, 31, 23), (691, 6, 0), (24, 32, 9), (709, 2, 0), (330, 24, 65), (719, 0, 0), (28, 32, 10)]
private def wC_45 : List (ℕ × ℕ × ℕ) := [(709, 3, 0), (30, 32, 11), (719, 1, 0), (32, 32, 12), (709, 4, 0), (90, 31, 27), (727, 0, 0), (36, 32, 13), (709, 5, 0), (126, 28, 34), (727, 1, 0), (40, 32, 14), (733, 0, 0), (2, 33, 0), (727, 2, 0), (4, 33, 2)]
private def wC_46 : List (ℕ × ℕ × ℕ) := [(733, 1, 0), (6, 33, 3), (739, 0, 0), (8, 33, 4), (733, 2, 0), (546, 15, 87), (743, 0, 0), (12, 33, 5), (733, 3, 0), (54, 32, 17), (743, 1, 0), (16, 33, 6), (733, 4, 0), (18, 33, 7), (751, 0, 0), (20, 33, 8)]
private def wC_47 : List (ℕ × ℕ × ℕ) := [(733, 5, 0), (150, 28, 36), (751, 1, 0), (24, 33, 9), (757, 0, 0), (66, 32, 21), (751, 2, 0), (28, 33, 10), (761, 0, 0), (30, 33, 11), (751, 3, 0), (32, 33, 12), (761, 1, 0), (162, 28, 38), (751, 4, 0), (36, 33, 13)]
private def wC_48 : List (ℕ × ℕ × ℕ) := [(769, 0, 0), (78, 32, 23), (751, 5, 0), (40, 33, 14), (773, 0, 0), (42, 33, 15), (751, 6, 0), (84, 32, 25), (773, 1, 0), (510, 20, 84), (751, 7, 0), (48, 33, 16), (773, 2, 0), (90, 32, 27), (691, 10, 0), (396, 24, 73)]
private def wC_49 : List (ℕ × ℕ × ℕ) := [(773, 3, 0), (54, 33, 17), (787, 0, 0), (56, 33, 18), (773, 4, 0), (522, 20, 86), (787, 1, 0), (60, 33, 19), (773, 5, 0), (342, 25, 66), (787, 2, 0), (64, 33, 20), (797, 0, 0), (66, 33, 21), (787, 3, 0), (108, 32, 31)]
private def wC_50 : List (ℕ × ℕ × ℕ) := [(797, 1, 0), (198, 28, 41), (787, 4, 0), (72, 33, 22), (797, 2, 0), (198, 29, 41), (787, 5, 0), (196, 30, 40), (809, 0, 0), (2, 34, 0), (811, 0, 0), (4, 34, 2), (809, 1, 0), (6, 34, 3), (811, 1, 0), (8, 34, 4)]
private def wC_51 : List (ℕ × ℕ × ℕ) := [(809, 2, 0), (126, 32, 34), (811, 2, 0), (12, 34, 5), (821, 0, 0), (90, 33, 27), (823, 0, 0), (16, 34, 6), (821, 1, 0), (18, 34, 7), (827, 0, 0), (20, 34, 8), (829, 0, 0), (378, 25, 70), (827, 1, 0), (24, 34, 9)]
private def wC_52 : List (ℕ × ℕ × ℕ) := [(829, 1, 0), (198, 31, 41), (827, 2, 0), (28, 34, 10), (829, 2, 0), (30, 34, 11), (839, 0, 0), (32, 34, 12), (829, 3, 0), (150, 32, 36), (839, 1, 0), (36, 34, 13), (829, 4, 0), (546, 22, 87), (839, 2, 0), (40, 34, 14)]
private def wC_53 : List (ℕ × ℕ × ℕ) := [(829, 5, 0), (42, 34, 15), (839, 3, 0), (216, 31, 46), (853, 0, 0), (162, 32, 38), (839, 4, 0), (48, 34, 16), (857, 0, 0), (2, 35, 0), (859, 0, 0), (4, 35, 2), (857, 1, 0), (6, 35, 3), (863, 0, 0), (8, 35, 4)]
private def wC_54 : List (ℕ × ℕ × ℕ) := [(857, 2, 0), (510, 23, 84), (863, 1, 0), (12, 35, 5), (857, 3, 0), (378, 27, 70), (863, 2, 0), (16, 35, 6), (857, 4, 0), (18, 35, 7), (863, 3, 0), (20, 35, 8), (877, 0, 0), (270, 29, 55), (863, 4, 0), (24, 35, 9)]
private def wC_55 : List (ℕ × ℕ × ℕ) := [(881, 0, 0), (150, 33, 36), (883, 0, 0), (28, 35, 10), (881, 1, 0), (30, 35, 11), (887, 0, 0), (32, 35, 12), (881, 2, 0), (198, 32, 41), (887, 1, 0), (36, 35, 13), (881, 3, 0), (162, 33, 38), (887, 2, 0), (40, 35, 14)]
private def wC_56 : List (ℕ × ℕ × ℕ) := [(881, 4, 0), (42, 35, 15), (887, 3, 0), (208, 32, 44), (881, 5, 0), (294, 29, 59), (887, 4, 0), (48, 35, 16), (881, 6, 0), (270, 31, 55), (907, 0, 0), (100, 34, 29), (881, 7, 0), (54, 35, 17), (911, 0, 0), (56, 35, 18)]
private def wC_57 : List (ℕ × ℕ × ℕ) := [(821, 10, 0), (306, 29, 62), (911, 1, 0), (60, 35, 19), (821, 11, 0), (2, 36, 0), (919, 0, 0), (4, 36, 2), (829, 10, 0), (6, 36, 3), (919, 1, 0), (8, 36, 4), (829, 11, 0), (234, 32, 50), (919, 2, 0), (12, 36, 5)]
private def wC_58 : List (ℕ × ℕ × ℕ) := [(929, 0, 0), (198, 33, 41), (919, 3, 0), (16, 36, 6), (929, 1, 0), (18, 36, 7), (919, 4, 0), (20, 36, 8), (937, 0, 0), (330, 29, 65), (919, 5, 0), (24, 36, 9), (941, 0, 0), (306, 31, 62), (919, 6, 0), (28, 36, 10)]
private def wC_59 : List (ℕ × ℕ × ℕ) := [(941, 1, 0), (30, 36, 11), (947, 0, 0), (32, 36, 12), (941, 2, 0), (342, 29, 66), (947, 1, 0), (36, 36, 13), (953, 0, 0), (342, 30, 66), (947, 2, 0), (40, 36, 14), (953, 1, 0), (42, 36, 15), (947, 3, 0), (104, 35, 30)]
private def wC_60 : List (ℕ × ℕ × ℕ) := [(953, 2, 0), (270, 32, 55), (947, 4, 0), (48, 36, 16), (953, 3, 0), (234, 33, 50), (967, 0, 0), (112, 35, 32), (953, 4, 0), (54, 36, 17), (971, 0, 0), (56, 36, 18), (953, 5, 0), (522, 25, 86), (971, 1, 0), (60, 36, 19)]
private def wC_61 : List (ℕ × ℕ × ℕ) := [(977, 0, 0), (342, 31, 66), (971, 2, 0), (64, 36, 20), (977, 1, 0), (66, 36, 21), (983, 0, 0), (252, 33, 51), (977, 2, 0), (294, 32, 59), (983, 1, 0), (72, 36, 22), (977, 3, 0), (378, 30, 70), (991, 0, 0), (260, 33, 53)]
private def wC_62 : List (ℕ × ℕ × ℕ) := [(977, 4, 0), (78, 36, 23), (991, 1, 0), (80, 36, 24), (997, 0, 0), (306, 32, 62), (991, 2, 0), (84, 36, 25), (997, 1, 0), (270, 33, 55), (991, 3, 0), (88, 36, 26), (997, 2, 0), (90, 36, 27), (991, 4, 0), (200, 34, 42)]
private def wC_63 : List (ℕ × ℕ × ℕ) := [(1009, 0, 0), (558, 25, 89), (991, 5, 0), (96, 36, 28), (1013, 0, 0), (378, 31, 70), (991, 6, 0), (100, 36, 29), (1013, 1, 0), (162, 35, 38), (1019, 0, 0), (104, 36, 30), (1021, 0, 0), (330, 32, 65), (1019, 1, 0), (108, 36, 31)]
private def wC_64 : List (ℕ × ℕ × ℕ) := [(1021, 1, 0), (294, 33, 59), (1019, 2, 0), (112, 36, 32), (1021, 2, 0), (2, 37, 0), (1031, 0, 0), (4, 37, 2), (1033, 0, 0), (2, 38, 0), (1031, 1, 0), (4, 38, 2), (1033, 1, 0), (6, 38, 3), (1039, 0, 0), (8, 38, 4)]
private def wC_65 : List (ℕ × ℕ × ℕ) := [(1033, 2, 0), (126, 36, 34), (1039, 1, 0), (12, 38, 5), (1033, 3, 0), (18, 37, 7), (1039, 2, 0), (16, 38, 6), (1049, 0, 0), (18, 38, 7), (1051, 0, 0), (20, 38, 8), (1049, 1, 0), (198, 35, 41), (1051, 1, 0), (24, 38, 9)]
private def wC_66 : List (ℕ × ℕ × ℕ) := [(1049, 2, 0), (30, 37, 11), (1051, 2, 0), (28, 38, 10), (1061, 0, 0), (30, 38, 11), (1063, 0, 0), (32, 38, 12), (1061, 1, 0), (150, 36, 36), (1063, 1, 0), (36, 38, 13), (1069, 0, 0), (42, 37, 15), (1063, 2, 0), (40, 38, 14)]
private def wC_67 : List (ℕ × ℕ × ℕ) := [(1069, 1, 0), (42, 38, 15), (1063, 3, 0), (48, 37, 16), (1069, 2, 0), (162, 36, 38), (1063, 4, 0), (48, 38, 16), (1069, 3, 0), (54, 37, 17), (1063, 5, 0), (56, 37, 18), (1069, 4, 0), (54, 38, 17), (1087, 0, 0), (56, 38, 18)]
private def wC_68 : List (ℕ × ℕ × ℕ) := [(1069, 5, 0), (234, 35, 50), (1091, 0, 0), (60, 38, 19), (1093, 0, 0), (66, 37, 21), (1091, 1, 0), (64, 38, 20), (1097, 0, 0), (66, 38, 21), (1091, 2, 0), (72, 37, 22), (1097, 1, 0), (294, 34, 59), (1103, 0, 0), (72, 38, 22)]
private def wC_69 : List (ℕ × ℕ × ℕ) := [(1097, 2, 0), (78, 37, 23), (1103, 1, 0), (80, 37, 24), (1109, 0, 0), (78, 38, 23), (1103, 2, 0), (80, 38, 24), (1109, 1, 0), (198, 36, 41), (1103, 3, 0), (84, 38, 25), (1117, 0, 0), (90, 37, 27), (1103, 4, 0), (88, 38, 26)]
private def wC_70 : List (ℕ × ℕ × ℕ) := [(1117, 1, 0), (90, 38, 27), (1123, 0, 0), (96, 37, 28), (1117, 2, 0), (270, 35, 55), (1123, 1, 0), (96, 38, 28), (1129, 0, 0), (522, 29, 86), (1123, 2, 0), (100, 38, 29), (1129, 1, 0), (522, 30, 86), (1123, 3, 0), (104, 38, 30)]
private def wC_71 : List (ℕ × ℕ × ℕ) := [(1129, 2, 0), (2, 39, 0), (1123, 4, 0), (4, 39, 2), (1129, 3, 0), (2, 40, 0), (1123, 5, 0), (4, 40, 2), (1129, 4, 0), (6, 40, 3), (1123, 6, 0), (8, 40, 4), (1129, 5, 0), (234, 36, 50), (1151, 0, 0), (12, 40, 5)]
private def wC_72 : List (ℕ × ℕ × ℕ) := [(1153, 0, 0), (18, 39, 7), (1151, 1, 0), (16, 40, 6), (1153, 1, 0), (18, 40, 7), (1151, 2, 0), (20, 40, 8), (1153, 2, 0), (306, 35, 62), (1163, 0, 0), (24, 40, 9), (1153, 3, 0), (30, 39, 11), (1163, 1, 0), (28, 40, 10)]
private def wC_73 : List (ℕ × ℕ × ℕ) := [(1153, 4, 0), (30, 40, 11), (1171, 0, 0), (32, 40, 12), (1153, 5, 0), (570, 28, 90), (1171, 1, 0), (36, 40, 13), (1153, 6, 0), (42, 39, 15), (1171, 2, 0), (40, 40, 14), (1181, 0, 0), (42, 40, 15), (1171, 3, 0), (48, 39, 16)]
private def wC_74 : List (ℕ × ℕ × ℕ) := [(1181, 1, 0), (270, 36, 55), (1187, 0, 0), (48, 40, 16), (1181, 2, 0), (54, 39, 17), (1187, 1, 0), (56, 39, 18), (1193, 0, 0), (54, 40, 17), (1187, 2, 0), (56, 40, 18), (1193, 1, 0), (342, 35, 66), (1187, 3, 0), (60, 40, 19)]
private def wC_75 : List (ℕ × ℕ × ℕ) := [(1201, 0, 0), (66, 39, 21), (1187, 4, 0), (64, 40, 20), (1201, 1, 0), (66, 40, 21), (1187, 5, 0), (72, 39, 22), (1201, 2, 0), (294, 36, 59), (1187, 6, 0), (72, 40, 22), (1213, 0, 0), (78, 39, 23), (1187, 7, 0), (80, 39, 24)]
private def wC_76 : List (ℕ × ℕ × ℕ) := [(1217, 0, 0), (78, 40, 23), (1123, 11, 0), (80, 40, 24), (1217, 1, 0), (306, 36, 62), (1223, 0, 0), (84, 40, 25), (1217, 2, 0), (90, 39, 27), (1223, 1, 0), (88, 40, 26), (1229, 0, 0), (90, 40, 27), (1231, 0, 0), (96, 39, 28)]
private def wC_77 : List (ℕ × ℕ × ℕ) := [(1229, 1, 0), (378, 35, 70), (1231, 1, 0), (96, 40, 28), (1237, 0, 0), (546, 32, 87), (1231, 2, 0), (100, 40, 29), (1237, 1, 0), (510, 33, 84), (1231, 3, 0), (104, 40, 30), (1237, 2, 0), (330, 36, 65), (1231, 4, 0), (108, 40, 31)]
private def wC_78 : List (ℕ × ℕ × ℕ) := [(1249, 0, 0), (558, 32, 89), (1231, 5, 0), (112, 40, 32), (1249, 1, 0), (522, 33, 86), (1231, 6, 0), (224, 38, 48), (1249, 2, 0), (342, 36, 66), (1259, 0, 0), (228, 38, 49), (1249, 3, 0), (126, 39, 34), (1259, 1, 0), (456, 34, 76)]
private def wC_79 : List (ℕ × ℕ × ℕ) := [(1249, 4, 0), (126, 40, 34), (1259, 2, 0), (460, 34, 77), (1249, 5, 0), (414, 35, 75), (1259, 3, 0), (464, 34, 78), (1249, 6, 0), (666, 29, 99), (1259, 4, 0), (360, 36, 67), (1277, 0, 0), (546, 33, 87), (1279, 0, 0), (252, 37, 51)]
private def wC_80 : List (ℕ × ℕ × ℕ) := [(1277, 1, 0), (1014, 20, 127), (1283, 0, 0), (252, 38, 51), (1277, 2, 0), (150, 39, 36), (1283, 1, 0), (256, 38, 52), (1289, 0, 0), (150, 40, 36), (1291, 0, 0), (260, 38, 53), (1289, 1, 0), (378, 36, 70), (1291, 1, 0), (264, 38, 54)]
private def wC_81 : List (ℕ × ℕ × ℕ) := [(1297, 0, 0), (162, 39, 38), (1291, 2, 0), (272, 37, 56), (1301, 0, 0), (162, 40, 38), (1303, 0, 0), (272, 38, 56), (1301, 1, 0), (390, 36, 71), (1307, 0, 0), (276, 38, 57), (1301, 2, 0), (2, 41, 0), (1307, 1, 0), (4, 41, 2)]
private def wC_82 : List (ℕ × ℕ × ℕ) := [(1301, 3, 0), (6, 41, 3), (1307, 2, 0), (8, 41, 4), (1301, 4, 0), (510, 34, 84), (1319, 0, 0), (12, 41, 5), (1321, 0, 0), (294, 37, 59), (1319, 1, 0), (16, 41, 6), (1321, 1, 0), (18, 41, 7), (1327, 0, 0), (20, 41, 8)]
private def wC_83 : List (ℕ × ℕ × ℕ) := [(1321, 2, 0), (414, 36, 75), (1327, 1, 0), (24, 41, 9), (1321, 3, 0), (198, 39, 41), (1327, 2, 0), (28, 41, 10), (1321, 4, 0), (30, 41, 11), (1327, 3, 0), (32, 41, 12), (1321, 5, 0), (486, 35, 80), (1327, 4, 0), (36, 41, 13)]
private def wC_84 : List (ℕ × ℕ × ℕ) := [(1321, 6, 0), (210, 39, 45), (1327, 5, 0), (40, 41, 14), (1321, 7, 0), (42, 41, 15), (1327, 6, 0), (216, 39, 46), (1301, 8, 0), (546, 34, 87), (1327, 7, 0), (48, 41, 16), (1109, 18, 0), (330, 37, 65), (1307, 8, 0), (220, 40, 47)]
private def wC_85 : List (ℕ × ℕ × ℕ) := [(1361, 0, 0), (54, 41, 17), (1171, 14, 0), (56, 41, 18), (1361, 1, 0), (2, 42, 0), (1367, 0, 0), (4, 42, 2), (1361, 2, 0), (2, 43, 0), (1367, 1, 0), (4, 43, 2), (1373, 0, 0), (6, 43, 3), (1367, 2, 0), (8, 43, 4)]
private def wC_86 : List (ℕ × ℕ × ℕ) := [(1373, 1, 0), (522, 35, 86), (1367, 3, 0), (12, 43, 5), (1381, 0, 0), (18, 42, 7), (1367, 4, 0), (16, 43, 6), (1381, 1, 0), (18, 43, 7), (1367, 5, 0), (20, 43, 8), (1381, 2, 0), (1122, 20, 135), (1367, 6, 0), (24, 43, 9)]
private def wC_87 : List (ℕ × ℕ × ℕ) := [(1381, 3, 0), (30, 42, 11), (1367, 7, 0), (28, 43, 10), (1381, 4, 0), (2, 44, 0), (1399, 0, 0), (4, 44, 2), (1381, 5, 0), (6, 44, 3), (1399, 1, 0), (8, 44, 4), (1381, 6, 0), (42, 42, 15), (1399, 2, 0), (12, 44, 5)]
private def wC_88 : List (ℕ × ℕ × ℕ) := [(1409, 0, 0), (42, 43, 15), (1399, 3, 0), (16, 44, 6), (1409, 1, 0), (18, 44, 7), (1399, 4, 0), (20, 44, 8), (1409, 2, 0), (54, 42, 17), (1399, 5, 0), (24, 44, 9), (1409, 3, 0), (54, 43, 17), (1423, 0, 0), (28, 44, 10)]
private def wC_89 : List (ℕ × ℕ × ℕ) := [(1409, 4, 0), (30, 44, 11), (1427, 0, 0), (32, 44, 12), (1429, 0, 0), (66, 42, 21), (1427, 1, 0), (36, 44, 13), (1433, 0, 0), (66, 43, 21), (1427, 2, 0), (40, 44, 14), (1433, 1, 0), (42, 44, 15), (1439, 0, 0), (72, 43, 22)]
private def wC_90 : List (ℕ × ℕ × ℕ) := [(1433, 2, 0), (78, 42, 23), (1439, 1, 0), (48, 44, 16), (1433, 3, 0), (78, 43, 23), (1447, 0, 0), (80, 43, 24), (1433, 4, 0), (54, 44, 17), (1451, 0, 0), (56, 44, 18), (1453, 0, 0), (90, 42, 27), (1451, 1, 0), (60, 44, 19)]
private def wC_91 : List (ℕ × ℕ × ℕ) := [(1453, 1, 0), (90, 43, 27), (1459, 0, 0), (64, 44, 20), (1453, 2, 0), (66, 44, 21), (1459, 1, 0), (96, 43, 28), (1453, 3, 0), (330, 39, 65), (1459, 2, 0), (72, 44, 22), (1453, 4, 0), (2, 45, 0), (1471, 0, 0), (4, 45, 2)]
private def wC_92 : List (ℕ × ℕ × ℕ) := [(1453, 5, 0), (2, 46, 0), (1471, 1, 0), (4, 46, 2), (1453, 6, 0), (2, 47, 0), (1471, 2, 0), (4, 47, 2), (1481, 0, 0), (6, 47, 3), (1483, 0, 0), (8, 47, 4), (1481, 1, 0), (18, 45, 7), (1487, 0, 0), (12, 47, 5)]
private def wC_93 : List (ℕ × ℕ × ℕ) := [(1489, 0, 0), (18, 46, 7), (1487, 1, 0), (16, 47, 6), (1493, 0, 0), (2, 48, 0), (1487, 2, 0), (4, 48, 2), (1493, 1, 0), (6, 48, 3), (1499, 0, 0), (8, 48, 4), (1493, 2, 0), (30, 46, 11), (1499, 1, 0), (12, 48, 5)]
private def wC_94 : List (ℕ × ℕ × ℕ) := [(1493, 3, 0), (30, 47, 11), (1499, 2, 0), (16, 48, 6), (1493, 4, 0), (18, 48, 7), (1511, 0, 0), (20, 48, 8), (1493, 5, 0), (42, 46, 15), (1511, 1, 0), (24, 48, 9), (1493, 6, 0), (42, 47, 15), (1511, 2, 0), (28, 48, 10)]
private def wC_95 : List (ℕ × ℕ × ℕ) := [(1493, 7, 0), (30, 48, 11), (1523, 0, 0), (32, 48, 12), (1433, 10, 0), (54, 46, 17), (1523, 1, 0), (36, 48, 13), (1453, 9, 0), (54, 47, 17), (1531, 0, 0), (40, 48, 14), (1481, 8, 0), (42, 48, 15), (1531, 1, 0), (60, 47, 19)]
private def wC_96 : List (ℕ × ℕ × ℕ) := [(1321, 17, 0), (66, 46, 21), (1531, 2, 0), (48, 48, 16), (1489, 8, 0), (66, 47, 21), (1543, 0, 0), (72, 46, 22), (1493, 8, 0), (54, 48, 17), (1543, 1, 0), (56, 48, 18), (1549, 0, 0), (78, 46, 23), (1543, 2, 0), (60, 48, 19)]
private def wC_97 : List (ℕ × ℕ × ℕ) := [(1553, 0, 0), (78, 47, 23), (1543, 3, 0), (64, 48, 20), (1553, 1, 0), (66, 48, 21), (1559, 0, 0), (84, 47, 25), (1553, 2, 0), (90, 46, 27), (1559, 1, 0), (72, 48, 22), (1553, 3, 0), (90, 47, 27), (1567, 0, 0), (96, 46, 28)]
private def wC_98 : List (ℕ × ℕ × ℕ) := [(1553, 4, 0), (78, 48, 23), (1571, 0, 0), (80, 48, 24), (1553, 5, 0), (210, 42, 45), (1571, 1, 0), (84, 48, 25), (1553, 6, 0), (210, 43, 45), (1579, 0, 0), (88, 48, 26), (1553, 7, 0), (90, 48, 27), (1583, 0, 0), (108, 47, 31)]
private def wC_99 : List (ℕ × ℕ × ℕ) := [(1493, 10, 0), (558, 37, 89), (1583, 1, 0), (96, 48, 28), (1493, 11, 0), (558, 38, 89), (1583, 2, 0), (100, 48, 29), (1493, 12, 0), (126, 45, 34), (1583, 3, 0), (104, 48, 30), (1597, 0, 0), (126, 46, 34), (1583, 4, 0), (108, 48, 31)]
private def wC_100 : List (ℕ × ℕ × ℕ) := [(1601, 0, 0), (126, 47, 34), (1583, 5, 0), (112, 48, 32), (1601, 1, 0), (210, 44, 45), (1607, 0, 0), (300, 41, 60), (1609, 0, 0), (918, 32, 121), (1607, 1, 0), (216, 44, 46), (1613, 0, 0), (306, 41, 62), (1607, 2, 0), (220, 44, 47)]
private def wC_101 : List (ℕ × ℕ × ℕ) := [(1613, 1, 0), (126, 48, 34), (1619, 0, 0), (224, 44, 48), (1621, 0, 0), (150, 46, 36), (1619, 1, 0), (228, 44, 49), (1621, 1, 0), (150, 47, 36), (1627, 0, 0), (260, 43, 53), (1621, 2, 0), (162, 45, 38), (1627, 1, 0), (264, 43, 54)]
private def wC_102 : List (ℕ × ℕ × ℕ) := [(1621, 3, 0), (162, 46, 38), (1627, 2, 0), (272, 42, 56), (1637, 0, 0), (162, 47, 38), (1627, 3, 0), (272, 43, 56), (1637, 1, 0), (150, 48, 36), (1627, 4, 0), (276, 43, 57), (1637, 2, 0), (510, 39, 84), (1627, 5, 0), (252, 44, 51)]
private def wC_103 : List (ℕ × ℕ × ℕ) := [(1637, 3, 0), (342, 41, 66), (1627, 6, 0), (256, 44, 52), (1637, 4, 0), (162, 48, 38), (1627, 7, 0), (260, 44, 53), (1657, 0, 0), (294, 42, 59), (1607, 8, 0), (192, 45, 39), (1657, 1, 0), (294, 43, 59), (1663, 0, 0), (192, 46, 39)]
private def wC_104 : List (ℕ × ℕ × ℕ) := [(1657, 2, 0), (198, 45, 41), (1667, 0, 0), (192, 47, 39), (1669, 0, 0), (198, 46, 41), (1667, 1, 0), (196, 47, 40), (1669, 1, 0), (198, 47, 41), (1667, 2, 0), (200, 47, 42), (1669, 2, 0), (210, 45, 45), (1667, 3, 0), (204, 47, 43)]
private def wC_105 : List (ℕ × ℕ × ℕ) := [(1669, 3, 0), (210, 46, 45), (1667, 4, 0), (192, 48, 39), (1669, 4, 0), (210, 47, 45), (1667, 5, 0), (196, 48, 40), (1669, 5, 0), (2, 49, 0), (1667, 6, 0), (4, 49, 2), (1693, 0, 0), (6, 49, 3), (1667, 7, 0), (8, 49, 4)]
private def wC_106 : List (ℕ × ℕ × ℕ) := [(1697, 0, 0), (330, 43, 65), (1699, 0, 0), (12, 49, 5), (1697, 1, 0), (210, 48, 45), (1699, 1, 0), (16, 49, 6), (1697, 2, 0), (18, 49, 7), (1699, 2, 0), (20, 49, 8), (1709, 0, 0), (234, 47, 50), (1699, 3, 0), (24, 49, 9)]
private def wC_107 : List (ℕ × ℕ × ℕ) := [(1709, 1, 0), (798, 36, 111), (1699, 4, 0), (28, 49, 10), (1709, 2, 0), (30, 49, 11), (1699, 5, 0), (32, 49, 12), (1721, 0, 0), (414, 41, 75), (1723, 0, 0), (36, 49, 13), (1721, 1, 0), (234, 48, 50), (1723, 1, 0), (40, 49, 14)]
private def wC_108 : List (ℕ × ℕ × ℕ) := [(1721, 2, 0), (42, 49, 15), (1723, 2, 0), (256, 47, 52), (1733, 0, 0), (1122, 30, 135), (1723, 3, 0), (48, 49, 16), (1733, 1, 0), (270, 45, 55), (1723, 4, 0), (264, 47, 54), (1741, 0, 0), (54, 49, 17), (1723, 5, 0), (56, 49, 18)]
private def wC_109 : List (ℕ × ℕ × ℕ) := [(1741, 1, 0), (270, 47, 55), (1747, 0, 0), (60, 49, 19), (1741, 2, 0), (1482, 20, 160), (1747, 1, 0), (64, 49, 20), (1753, 0, 0), (66, 49, 21), (1747, 2, 0), (264, 48, 54), (1753, 1, 0), (2, 50, 0), (1759, 0, 0), (4, 50, 2)]
private def wC_110 : List (ℕ × ℕ × ℕ) := [(1753, 2, 0), (6, 50, 3), (1759, 1, 0), (8, 50, 4), (1753, 3, 0), (78, 49, 23), (1759, 2, 0), (12, 50, 5), (1753, 4, 0), (294, 47, 59), (1759, 3, 0), (16, 50, 6), (1753, 5, 0), (18, 50, 7), (1759, 4, 0), (20, 50, 8)]
private def wC_111 : List (ℕ × ℕ × ℕ) := [(1777, 0, 0), (90, 49, 27), (1759, 5, 0), (24, 50, 9), (1777, 1, 0), (306, 47, 62), (1783, 0, 0), (28, 50, 10), (1777, 2, 0), (30, 50, 11), (1787, 0, 0), (32, 50, 12), (1789, 0, 0), (1770, 5, 175), (1787, 1, 0), (36, 50, 13)]
private def wC_112 : List (ℕ × ℕ × ℕ) := [(1789, 1, 0), (486, 41, 80), (1787, 2, 0), (40, 50, 14), (1789, 2, 0), (42, 50, 15), (1787, 3, 0), (112, 49, 32), (1801, 0, 0), (330, 46, 65), (1787, 4, 0), (48, 50, 16), (1801, 1, 0), (330, 47, 65), (1787, 5, 0), (500, 41, 82)]
private def wC_113 : List (ℕ × ℕ × ℕ) := [(1801, 2, 0), (54, 50, 17), (1811, 0, 0), (56, 50, 18), (1801, 3, 0), (126, 49, 34), (1811, 1, 0), (60, 50, 19), (1801, 4, 0), (342, 47, 66), (1811, 2, 0), (64, 50, 20), (1801, 5, 0), (66, 50, 21), (1823, 0, 0), (456, 43, 76)]
private def wC_114 : List (ℕ × ℕ × ℕ) := [(1801, 6, 0), (798, 37, 111), (1823, 1, 0), (72, 50, 22), (1801, 7, 0), (522, 41, 86), (1831, 0, 0), (360, 46, 67), (1741, 10, 0), (78, 50, 23), (1831, 1, 0), (80, 50, 24), (1741, 11, 0), (150, 49, 36), (1831, 2, 0), (84, 50, 25)]
private def wC_115 : List (ℕ × ℕ × ℕ) := [(1789, 8, 0), (702, 40, 103), (1831, 3, 0), (88, 50, 26), (1753, 10, 0), (90, 50, 27), (1847, 0, 0), (816, 38, 114), (1753, 11, 0), (162, 49, 38), (1847, 1, 0), (96, 50, 28), (1801, 8, 0), (378, 47, 70), (1847, 2, 0), (100, 50, 29)]
private def wC_116 : List (ℕ × ℕ × ℕ) := [(1669, 13, 0), (390, 45, 71), (1847, 3, 0), (104, 50, 30), (1861, 0, 0), (390, 46, 71), (1847, 4, 0), (108, 50, 31), (1861, 1, 0), (390, 47, 71), (1867, 0, 0), (112, 50, 32), (1861, 2, 0), (378, 48, 70), (1871, 0, 0), (396, 47, 73)]
private def wC_117 : List (ℕ × ℕ × ℕ) := [(1873, 0, 0), (510, 42, 84), (1871, 1, 0), (400, 47, 74), (1877, 0, 0), (510, 43, 84), (1879, 0, 0), (192, 49, 39), (1877, 1, 0), (126, 50, 34), (1879, 1, 0), (196, 49, 40), (1877, 2, 0), (198, 49, 41), (1879, 2, 0), (200, 49, 42)]
private def wC_118 : List (ℕ × ℕ × ℕ) := [(1889, 0, 0), (414, 47, 75), (1879, 3, 0), (204, 49, 43), (1889, 1, 0), (1290, 28, 145), (1879, 4, 0), (208, 49, 44), (1889, 2, 0), (2, 51, 0), (1879, 5, 0), (4, 51, 2), (1901, 0, 0), (6, 51, 3), (1879, 6, 0), (8, 51, 4)]
private def wC_119 : List (ℕ × ℕ × ℕ) := [(1901, 1, 0), (150, 50, 36), (1907, 0, 0), (12, 51, 5), (1901, 2, 0), (546, 42, 87), (1907, 1, 0), (16, 51, 6), (1913, 0, 0), (18, 51, 7), (1907, 2, 0), (20, 51, 8), (1913, 1, 0), (162, 50, 38), (1907, 3, 0), (24, 51, 9)]
private def wC_120 : List (ℕ × ℕ × ℕ) := [(1913, 2, 0), (234, 49, 50), (1907, 4, 0), (28, 51, 10), (1913, 3, 0), (30, 51, 11), (1907, 5, 0), (32, 51, 12), (1913, 4, 0), (1014, 36, 127), (1931, 0, 0), (36, 51, 13), (1933, 0, 0), (570, 42, 90), (1931, 1, 0), (40, 51, 14)]
private def wC_121 : List (ℕ × ℕ × ℕ) := [(1933, 1, 0), (42, 51, 15), (1931, 2, 0), (252, 49, 51), (1933, 2, 0), (546, 44, 87), (1931, 3, 0), (48, 51, 16), (1933, 3, 0), (918, 37, 121), (1931, 4, 0), (192, 50, 39), (1949, 0, 0), (54, 51, 17), (1951, 0, 0), (56, 51, 18)]
private def wC_122 : List (ℕ × ℕ × ℕ) := [(1949, 1, 0), (198, 50, 41), (1951, 1, 0), (60, 51, 19), (1949, 2, 0), (270, 49, 55), (1951, 2, 0), (64, 51, 20), (1949, 3, 0), (66, 51, 21), (1951, 3, 0), (208, 50, 44), (1949, 4, 0), (210, 50, 45), (1951, 4, 0), (72, 51, 22)]
private def wC_123 : List (ℕ × ℕ × ℕ) := [(1949, 5, 0), (1518, 25, 166), (1951, 5, 0), (216, 50, 46), (1973, 0, 0), (2, 52, 0), (1951, 6, 0), (4, 52, 2), (1973, 1, 0), (6, 52, 3), (1979, 0, 0), (8, 52, 4), (1973, 2, 0), (294, 49, 59), (1979, 1, 0), (12, 52, 5)]
private def wC_124 : List (ℕ × ℕ × ℕ) := [(1973, 3, 0), (90, 51, 27), (1987, 0, 0), (16, 52, 6), (1973, 4, 0), (18, 52, 7), (1987, 1, 0), (20, 52, 8), (1993, 0, 0), (306, 49, 62), (1987, 2, 0), (24, 52, 9), (1997, 0, 0), (522, 47, 86), (1999, 0, 0), (28, 52, 10)]
private def wC_125 : List (ℕ × ℕ × ℕ) := [(1997, 1, 0), (30, 52, 11), (2003, 0, 0), (32, 52, 12), (1997, 2, 0), (870, 39, 120), (2003, 1, 0), (36, 52, 13), (1997, 3, 0), (702, 41, 103), (2011, 0, 0), (40, 52, 14), (1997, 4, 0), (42, 52, 15), (2011, 1, 0), (260, 50, 53)]
private def wC_126 : List (ℕ × ℕ × ℕ) := [(2017, 0, 0), (330, 49, 65), (2011, 2, 0), (48, 52, 16), (2017, 1, 0), (126, 51, 34), (2011, 3, 0), (128, 51, 35), (2017, 2, 0), (54, 52, 17), (2027, 0, 0), (56, 52, 18), (2029, 0, 0), (342, 49, 66), (2027, 1, 0), (60, 52, 19)]
private def wC_127 : List (ℕ × ℕ × ℕ) := [(2029, 1, 0), (558, 47, 89), (2027, 2, 0), (64, 52, 20), (2029, 2, 0), (66, 52, 21), (2039, 0, 0), (644, 44, 97), (2029, 3, 0), (570, 46, 90), (2039, 1, 0), (72, 52, 22), (2029, 4, 0), (150, 51, 36), (2039, 2, 0), (360, 49, 67)]
private def wC_128 : List (ℕ × ℕ × ℕ) := [(2029, 5, 0), (78, 52, 23), (2039, 3, 0), (80, 52, 24), (2053, 0, 0), (918, 39, 121), (2039, 4, 0), (84, 52, 25), (2053, 1, 0), (162, 51, 38), (2039, 5, 0), (88, 52, 26), (2053, 2, 0), (90, 52, 27), (2063, 0, 0), (308, 50, 63)]
private def wC_129 : List (ℕ × ℕ × ℕ) := [(2053, 3, 0), (378, 49, 70), (2063, 1, 0), (96, 52, 28), (2069, 0, 0), (702, 43, 103), (2063, 2, 0), (100, 52, 29), (2069, 1, 0), (1218, 35, 141), (2063, 3, 0), (104, 52, 30), (2069, 2, 0), (390, 49, 71), (2063, 4, 0), (108, 52, 31)]
private def wC_130 : List (ℕ × ℕ × ℕ) := [(2081, 0, 0), (714, 43, 105), (2083, 0, 0), (112, 52, 32), (2081, 1, 0), (330, 50, 65), (2087, 0, 0), (192, 51, 39), (2089, 0, 0), (1482, 29, 160), (2087, 1, 0), (196, 51, 40), (2089, 1, 0), (198, 51, 41), (2087, 2, 0), (200, 51, 42)]
private def wC_131 : List (ℕ × ℕ × ℕ) := [(2089, 2, 0), (126, 52, 34), (2099, 0, 0), (128, 52, 35), (2089, 3, 0), (414, 49, 75), (2099, 1, 0), (208, 51, 44), (2089, 4, 0), (210, 51, 45), (2099, 2, 0), (616, 48, 93), (2089, 5, 0), (714, 44, 105), (2111, 0, 0), (216, 51, 46)]
private def wC_132 : List (ℕ × ℕ × ℕ) := [(2113, 0, 0), (750, 42, 110), (2111, 1, 0), (220, 51, 47), (2113, 1, 0), (2, 53, 0), (2111, 2, 0), (4, 53, 2), (2113, 2, 0), (6, 53, 3), (2111, 3, 0), (8, 53, 4), (2113, 3, 0), (1518, 29, 166), (2111, 4, 0), (12, 53, 5)]
private def wC_133 : List (ℕ × ℕ × ℕ) := [(2129, 0, 0), (234, 51, 50), (2131, 0, 0), (16, 53, 6), (2129, 1, 0), (18, 53, 7), (2131, 1, 0), (20, 53, 8), (2137, 0, 0), (666, 46, 99), (2131, 2, 0), (24, 53, 9), (2141, 0, 0), (666, 47, 99), (2143, 0, 0), (28, 53, 10)]
private def wC_134 : List (ℕ × ℕ × ℕ) := [(2141, 1, 0), (30, 53, 11), (2143, 1, 0), (32, 53, 12), (2141, 2, 0), (1014, 39, 127), (2143, 2, 0), (36, 53, 13), (2153, 0, 0), (1014, 40, 127), (2143, 3, 0), (40, 53, 14), (2153, 1, 0), (42, 53, 15), (2143, 4, 0), (264, 51, 54)]
private def wC_135 : List (ℕ × ℕ × ℕ) := [(2161, 0, 0), (798, 42, 111), (2143, 5, 0), (48, 53, 16), (2161, 1, 0), (270, 51, 55), (2143, 6, 0), (196, 52, 40), (2161, 2, 0), (54, 53, 17), (2143, 7, 0), (56, 53, 18), (2161, 3, 0), (486, 49, 80), (2099, 9, 0), (60, 53, 19)]
private def wC_136 : List (ℕ × ℕ × ℕ) := [(2161, 4, 0), (702, 47, 103), (2179, 0, 0), (64, 53, 20), (2161, 5, 0), (66, 53, 21), (2179, 1, 0), (496, 49, 81), (2161, 6, 0), (714, 46, 105), (2179, 2, 0), (72, 53, 22), (2161, 7, 0), (294, 51, 59), (2179, 3, 0), (220, 52, 47)]
private def wC_137 : List (ℕ × ℕ × ℕ) := [(2141, 8, 0), (78, 53, 23), (2179, 4, 0), (80, 53, 24), (1949, 18, 0), (510, 49, 84), (2179, 5, 0), (84, 53, 25), (1949, 19, 0), (306, 51, 62), (2203, 0, 0), (88, 53, 26), (2153, 8, 0), (90, 53, 27), (2207, 0, 0), (312, 51, 64)]
private def wC_138 : List (ℕ × ℕ × ℕ) := [(2113, 11, 0), (522, 49, 86), (2207, 1, 0), (96, 53, 28), (2213, 0, 0), (1482, 33, 160), (2207, 2, 0), (100, 53, 29), (2213, 1, 0), (750, 45, 110), (2207, 3, 0), (104, 53, 30), (2221, 0, 0), (750, 46, 110), (2207, 4, 0), (108, 53, 31)]
private def wC_139 : List (ℕ × ℕ × ℕ) := [(2221, 1, 0), (330, 51, 65), (2207, 5, 0), (112, 53, 32), (2221, 2, 0), (2130, 12, 187), (2207, 6, 0), (260, 52, 53), (2221, 3, 0), (546, 49, 87), (2207, 7, 0), (264, 52, 54), (2237, 0, 0), (342, 51, 66), (2239, 0, 0), (552, 49, 88)]
private def wC_140 : List (ℕ × ℕ × ℕ) := [(2237, 1, 0), (126, 53, 34), (2243, 0, 0), (128, 53, 35), (2237, 2, 0), (558, 49, 89), (2243, 1, 0), (276, 52, 57), (2237, 3, 0), (1218, 38, 141), (2251, 0, 0), (280, 52, 58), (2237, 4, 0), (858, 44, 116), (2251, 1, 0), (360, 51, 67)]
private def wC_141 : List (ℕ × ℕ × ℕ) := [(2237, 5, 0), (570, 49, 90), (2251, 2, 0), (364, 51, 68), (2237, 6, 0), (1122, 40, 135), (2251, 3, 0), (368, 51, 69), (2237, 7, 0), (150, 53, 36), (2267, 0, 0), (512, 50, 85), (2269, 0, 0), (798, 46, 111), (2267, 1, 0), (300, 52, 60)]
private def wC_142 : List (ℕ × ℕ × ℕ) := [(2273, 0, 0), (378, 51, 70), (2267, 2, 0), (304, 52, 61), (2273, 1, 0), (162, 53, 38), (2267, 3, 0), (308, 52, 63), (2281, 0, 0), (918, 42, 121), (2267, 4, 0), (312, 52, 64), (2281, 1, 0), (390, 51, 71), (2287, 0, 0), (392, 51, 72)]
private def wC_143 : List (ℕ × ℕ × ℕ) := [(2281, 2, 0), (798, 48, 111), (2287, 1, 0), (396, 51, 73), (2293, 0, 0), (2, 54, 0), (2287, 2, 0), (4, 54, 2), (2297, 0, 0), (6, 54, 3), (2287, 3, 0), (8, 54, 4), (2297, 1, 0), (330, 52, 65), (2287, 4, 0), (12, 54, 5)]
private def wC_144 : List (ℕ × ℕ × ℕ) := [(2297, 2, 0), (1170, 39, 140), (2287, 5, 0), (16, 54, 6), (2309, 0, 0), (18, 54, 7), (2311, 0, 0), (20, 54, 8), (2309, 1, 0), (198, 53, 41), (2311, 1, 0), (24, 54, 9), (2309, 2, 0), (1290, 37, 145), (2311, 2, 0), (28, 54, 10)]
private def wC_145 : List (ℕ × ℕ × ℕ) := [(2309, 3, 0), (30, 54, 11), (2311, 3, 0), (32, 54, 12), (2309, 4, 0), (210, 53, 45), (2311, 4, 0), (36, 54, 13), (2309, 5, 0), (858, 46, 116), (2311, 5, 0), (40, 54, 14), (2333, 0, 0), (42, 54, 15), (2311, 6, 0), (220, 53, 47)]
private def wC_146 : List (ℕ × ℕ × ℕ) := [(2333, 1, 0), (870, 45, 120), (2339, 0, 0), (48, 54, 16), (2341, 0, 0), (870, 46, 120), (2339, 1, 0), (228, 53, 49), (2341, 1, 0), (54, 54, 17), (2347, 0, 0), (56, 54, 18), (2341, 2, 0), (234, 53, 50), (2351, 0, 0), (60, 54, 19)]
private def wC_147 : List (ℕ × ℕ × ℕ) := [(2341, 3, 0), (666, 49, 99), (2351, 1, 0), (64, 54, 20), (2357, 0, 0), (66, 54, 21), (2351, 2, 0), (464, 51, 78), (2357, 1, 0), (390, 52, 71), (2351, 3, 0), (72, 54, 22), (2357, 2, 0), (1230, 39, 142), (2351, 4, 0), (252, 53, 51)]
private def wC_148 : List (ℕ × ℕ × ℕ) := [(2357, 3, 0), (78, 54, 23), (2371, 0, 0), (80, 54, 24), (2357, 4, 0), (1518, 35, 166), (2371, 1, 0), (84, 54, 25), (2377, 0, 0), (1014, 42, 127), (2371, 2, 0), (88, 54, 26), (2381, 0, 0), (90, 54, 27), (2383, 0, 0), (696, 49, 101)]
private def wC_149 : List (ℕ × ℕ × ℕ) := [(2381, 1, 0), (270, 53, 55), (2383, 1, 0), (96, 54, 28), (2389, 0, 0), (702, 49, 103), (2383, 2, 0), (100, 54, 29), (2393, 0, 0), (918, 47, 121), (2383, 3, 0), (104, 54, 30), (2393, 1, 0), (1482, 36, 160), (2399, 0, 0), (108, 54, 31)]
private def wC_150 : List (ℕ × ℕ × ℕ) := [(2393, 2, 0), (714, 49, 105), (2399, 1, 0), (112, 54, 32), (2393, 3, 0), (510, 51, 84), (2399, 2, 0), (512, 51, 85), (2393, 4, 0), (294, 53, 59), (2411, 0, 0), (920, 48, 122), (2393, 5, 0), (726, 49, 106), (2411, 1, 0), (300, 53, 60)]
private def wC_151 : List (ℕ × ℕ × ℕ) := [(2417, 0, 0), (126, 54, 34), (2411, 2, 0), (128, 54, 35), (2417, 1, 0), (306, 53, 62), (2423, 0, 0), (308, 53, 63), (2417, 2, 0), (1290, 39, 145), (2423, 1, 0), (312, 53, 64), (2417, 3, 0), (2, 55, 0), (2423, 2, 0), (4, 55, 2)]
private def wC_152 : List (ℕ × ℕ × ℕ) := [(2417, 4, 0), (6, 55, 3), (2423, 3, 0), (8, 55, 4), (2437, 0, 0), (750, 49, 110), (2423, 4, 0), (12, 55, 5), (2441, 0, 0), (150, 54, 36), (2423, 5, 0), (16, 55, 6), (2441, 1, 0), (18, 55, 7), (2447, 0, 0), (20, 55, 8)]
private def wC_153 : List (ℕ × ℕ × ℕ) := [(2441, 2, 0), (1998, 25, 183), (2447, 1, 0), (24, 55, 9), (2441, 3, 0), (162, 54, 38), (2447, 2, 0), (28, 55, 10), (2441, 4, 0), (30, 55, 11), (2459, 0, 0), (32, 55, 12), (2441, 5, 0), (1770, 32, 175), (2459, 1, 0), (36, 55, 13)]
private def wC_154 : List (ℕ × ℕ × ℕ) := [(2441, 6, 0), (570, 51, 90), (2467, 0, 0), (40, 55, 14), (2441, 7, 0), (42, 55, 15), (2467, 1, 0), (500, 52, 82), (2473, 0, 0), (1110, 42, 134), (2467, 2, 0), (48, 55, 16), (2477, 0, 0), (1110, 43, 134), (2467, 3, 0), (364, 53, 68)]
private def wC_155 : List (ℕ × ℕ × ℕ) := [(2477, 1, 0), (54, 55, 17), (2467, 4, 0), (56, 55, 18), (2477, 2, 0), (798, 49, 111), (2467, 5, 0), (60, 55, 19), (2477, 3, 0), (198, 54, 41), (2467, 6, 0), (64, 55, 20), (2477, 4, 0), (66, 55, 21), (2467, 7, 0), (204, 54, 43)]
private def wC_156 : List (ℕ × ℕ × ℕ) := [(2477, 5, 0), (810, 49, 112), (2447, 8, 0), (72, 55, 22), (2477, 6, 0), (210, 54, 45), (2503, 0, 0), (608, 51, 91), (2477, 7, 0), (78, 55, 23), (2503, 1, 0), (80, 55, 24), (2417, 10, 0), (1482, 37, 160), (2503, 2, 0), (84, 55, 25)]
private def wC_157 : List (ℕ × ℕ × ℕ) := [(2437, 9, 0), (1482, 38, 160), (2503, 3, 0), (88, 55, 26), (2441, 9, 0), (90, 55, 27), (2503, 4, 0), (228, 54, 49), (2521, 0, 0), (1050, 46, 133), (2503, 5, 0), (96, 55, 28), (2521, 1, 0), (234, 54, 50), (2503, 6, 0), (100, 55, 29)]
private def wC_158 : List (ℕ × ℕ × ℕ) := [(2521, 2, 0), (414, 53, 75), (2531, 0, 0), (104, 55, 30), (2521, 3, 0), (1170, 42, 140), (2531, 1, 0), (108, 55, 31), (2521, 4, 0), (1170, 43, 140), (2539, 0, 0), (112, 55, 32), (2521, 5, 0), (2, 56, 0), (2543, 0, 0), (4, 56, 2)]
private def wC_159 : List (ℕ × ℕ × ℕ) := [(2521, 6, 0), (2, 57, 0), (2543, 1, 0), (4, 57, 2), (2549, 0, 0), (2, 58, 0), (2551, 0, 0), (4, 58, 2), (2549, 1, 0), (6, 58, 3), (2551, 1, 0), (8, 58, 4), (2557, 0, 0), (18, 56, 7), (2551, 2, 0), (12, 58, 5)]
private def wC_160 : List (ℕ × ℕ × ℕ) := [(2557, 1, 0), (18, 57, 7), (2551, 3, 0), (16, 58, 6), (2557, 2, 0), (18, 58, 7), (2551, 4, 0), (20, 58, 8), (2557, 3, 0), (30, 56, 11), (2551, 5, 0), (24, 58, 9), (2557, 4, 0), (30, 57, 11), (2551, 6, 0), (28, 58, 10)]
private def wC_161 : List (ℕ × ℕ × ℕ) := [(2557, 5, 0), (30, 58, 11), (2579, 0, 0), (32, 58, 12), (2557, 6, 0), (42, 56, 15), (2579, 1, 0), (36, 58, 13), (2557, 7, 0), (42, 57, 15), (2579, 2, 0), (40, 58, 14), (2393, 15, 0), (42, 58, 15), (2591, 0, 0), (48, 57, 16)]
private def wC_162 : List (ℕ × ℕ × ℕ) := [(2593, 0, 0), (54, 56, 17), (2591, 1, 0), (48, 58, 16), (2593, 1, 0), (54, 57, 17), (2591, 2, 0), (56, 57, 18), (2593, 2, 0), (54, 58, 17), (2591, 3, 0), (56, 58, 18), (2593, 3, 0), (66, 56, 21), (2591, 4, 0), (60, 58, 19)]
private def wC_163 : List (ℕ × ℕ × ℕ) := [(2609, 0, 0), (66, 57, 21), (2591, 5, 0), (64, 58, 20), (2609, 1, 0), (66, 58, 21), (2591, 6, 0), (72, 57, 22), (2617, 0, 0), (78, 56, 23), (2591, 7, 0), (72, 58, 22), (2621, 0, 0), (2, 59, 0), (2531, 10, 0), (4, 59, 2)]
private def wC_164 : List (ℕ × ℕ × ℕ) := [(2621, 1, 0), (6, 59, 3), (2551, 9, 0), (8, 59, 4), (2621, 2, 0), (90, 56, 27), (2579, 8, 0), (12, 59, 5), (2633, 0, 0), (90, 57, 27), (2543, 10, 0), (16, 59, 6), (2633, 1, 0), (18, 59, 7), (2543, 11, 0), (20, 59, 8)]
private def wC_165 : List (ℕ × ℕ × ℕ) := [(2633, 2, 0), (1170, 46, 140), (2591, 8, 0), (24, 59, 9), (2633, 3, 0), (750, 51, 110), (2647, 0, 0), (28, 59, 10), (2633, 4, 0), (30, 59, 11), (2647, 1, 0), (32, 59, 12), (2633, 5, 0), (1290, 42, 145), (2647, 2, 0), (36, 59, 13)]
private def wC_166 : List (ℕ × ℕ × ℕ) := [(2657, 0, 0), (1290, 43, 145), (2659, 0, 0), (40, 59, 14), (2657, 1, 0), (42, 59, 15), (2663, 0, 0), (120, 57, 33), (2657, 2, 0), (126, 56, 34), (2663, 1, 0), (48, 59, 16), (2657, 3, 0), (126, 57, 34), (2671, 0, 0), (128, 57, 35)]
private def wC_167 : List (ℕ × ℕ × ℕ) := [(2657, 4, 0), (54, 59, 17), (2671, 1, 0), (56, 59, 18), (2677, 0, 0), (990, 49, 126), (2671, 2, 0), (60, 59, 19), (2677, 1, 0), (390, 54, 71), (2683, 0, 0), (64, 59, 20), (2677, 2, 0), (66, 59, 21), (2687, 0, 0), (260, 55, 53)]
private def wC_168 : List (ℕ × ℕ × ℕ) := [(2689, 0, 0), (150, 56, 36), (2687, 1, 0), (72, 59, 22), (2693, 0, 0), (150, 57, 36), (2687, 2, 0), (156, 56, 37), (2693, 1, 0), (78, 59, 23), (2699, 0, 0), (80, 59, 24), (2693, 2, 0), (162, 56, 38), (2699, 1, 0), (84, 59, 25)]
private def wC_169 : List (ℕ × ℕ × ℕ) := [(2693, 3, 0), (162, 57, 38), (2707, 0, 0), (88, 59, 26), (2693, 4, 0), (90, 59, 27), (2711, 0, 0), (740, 52, 108), (2713, 0, 0), (1026, 49, 128), (2711, 1, 0), (96, 59, 28), (2713, 1, 0), (1242, 47, 143), (2719, 0, 0), (100, 59, 29)]
private def wC_170 : List (ℕ × ℕ × ℕ) := [(2713, 2, 0), (294, 55, 59), (2719, 1, 0), (104, 59, 30), (2713, 3, 0), (1254, 46, 144), (2719, 2, 0), (108, 59, 31), (2729, 0, 0), (1254, 47, 144), (2731, 0, 0), (112, 59, 32), (2729, 1, 0), (306, 55, 62), (2731, 1, 0), (192, 57, 39)]
private def wC_171 : List (ℕ × ℕ × ℕ) := [(2729, 2, 0), (198, 56, 41), (2731, 2, 0), (120, 59, 33), (2741, 0, 0), (198, 57, 41), (2731, 3, 0), (196, 58, 40), (2741, 1, 0), (126, 59, 34), (2731, 4, 0), (128, 59, 35), (2749, 0, 0), (210, 56, 45), (2731, 5, 0), (204, 58, 43)]
private def wC_172 : List (ℕ × ℕ × ℕ) := [(2753, 0, 0), (210, 57, 45), (2731, 6, 0), (208, 58, 44), (2753, 1, 0), (210, 58, 45), (2731, 7, 0), (216, 57, 46), (2753, 2, 0), (1290, 46, 145), (2711, 8, 0), (216, 58, 46), (2753, 3, 0), (870, 51, 120), (2767, 0, 0), (220, 58, 47)]
private def wC_173 : List (ℕ × ℕ × ℕ) := [(2753, 4, 0), (150, 59, 36), (2767, 1, 0), (224, 58, 48), (2753, 5, 0), (234, 56, 50), (2767, 2, 0), (156, 59, 37), (2777, 0, 0), (234, 57, 50), (2767, 3, 0), (1312, 45, 147), (2777, 1, 0), (162, 59, 38), (2767, 4, 0), (812, 52, 113)]
private def wC_174 : List (ℕ × ℕ × ℕ) := [(2777, 2, 0), (1650, 39, 168), (2767, 5, 0), (360, 55, 67), (2789, 0, 0), (1482, 41, 160), (2791, 0, 0), (252, 56, 51), (2789, 1, 0), (1302, 48, 146), (2791, 1, 0), (252, 57, 51), (2797, 0, 0), (1110, 49, 134), (2791, 2, 0), (252, 58, 51)]
private def wC_175 : List (ℕ × ℕ × ℕ) := [(2801, 0, 0), (510, 54, 84), (2803, 0, 0), (256, 58, 52), (2801, 1, 0), (378, 55, 70), (2803, 1, 0), (260, 58, 53), (2801, 2, 0), (270, 56, 55), (2803, 2, 0), (192, 59, 39), (2801, 3, 0), (270, 57, 55), (2803, 3, 0), (196, 59, 40)]
private def wC_176 : List (ℕ × ℕ × ℕ) := [(2801, 4, 0), (198, 59, 41), (2819, 0, 0), (200, 59, 42), (2801, 5, 0), (2130, 32, 187), (2819, 1, 0), (204, 59, 43), (2801, 6, 0), (1518, 41, 166), (2819, 2, 0), (208, 59, 44), (2801, 7, 0), (210, 59, 45), (2819, 3, 0), (860, 52, 117)]
private def wC_177 : List (ℕ × ℕ × ℕ) := [(2833, 0, 0), (294, 56, 59), (2819, 4, 0), (216, 59, 46), (2837, 0, 0), (294, 57, 59), (2819, 5, 0), (220, 59, 47), (2837, 1, 0), (294, 58, 59), (2843, 0, 0), (224, 59, 48), (2837, 2, 0), (306, 56, 62), (2843, 1, 0), (228, 59, 49)]
private def wC_178 : List (ℕ × ℕ × ℕ) := [(2837, 3, 0), (306, 57, 62), (2851, 0, 0), (304, 58, 61), (2837, 4, 0), (234, 59, 50), (2851, 1, 0), (308, 58, 63), (2857, 0, 0), (1170, 49, 140), (2851, 2, 0), (312, 58, 64), (2861, 0, 0), (570, 54, 90), (2851, 3, 0), (1372, 48, 151)]
private def wC_179 : List (ℕ × ℕ × ℕ) := [(2861, 1, 0), (750, 53, 110), (2851, 4, 0), (1376, 48, 152), (2861, 2, 0), (330, 56, 65), (2851, 5, 0), (252, 59, 51), (2861, 3, 0), (330, 57, 65), (2851, 6, 0), (256, 59, 52), (2861, 4, 0), (330, 58, 65), (2879, 0, 0), (260, 59, 53)]
private def wC_180 : List (ℕ × ℕ × ℕ) := [(2861, 5, 0), (342, 56, 66), (2879, 1, 0), (264, 59, 54), (2861, 6, 0), (342, 57, 66), (2887, 0, 0), (460, 55, 77), (2861, 7, 0), (270, 59, 55), (2887, 1, 0), (272, 59, 56), (2801, 10, 0), (1530, 42, 167), (2887, 2, 0), (276, 59, 57)]
private def wC_181 : List (ℕ × ℕ × ℕ) := [(2897, 0, 0), (1530, 43, 167), (2887, 3, 0), (280, 59, 58), (2897, 1, 0), (930, 52, 125), (2903, 0, 0), (360, 57, 67), (2897, 2, 0), (1218, 49, 141), (2903, 1, 0), (360, 58, 67), (2909, 0, 0), (2, 60, 0), (2903, 2, 0), (4, 60, 2)]
private def wC_182 : List (ℕ × ℕ × ℕ) := [(2909, 1, 0), (6, 60, 3), (2903, 3, 0), (8, 60, 4), (2917, 0, 0), (378, 56, 70), (2903, 4, 0), (12, 60, 5), (2917, 1, 0), (378, 57, 70), (2903, 5, 0), (16, 60, 6), (2917, 2, 0), (18, 60, 7), (2927, 0, 0), (20, 60, 8)]
private def wC_183 : List (ℕ × ℕ × ℕ) := [(2917, 3, 0), (390, 56, 71), (2927, 1, 0), (24, 60, 9), (2917, 4, 0), (390, 57, 71), (2927, 2, 0), (28, 60, 10), (2917, 5, 0), (30, 60, 11), (2939, 0, 0), (32, 60, 12), (2917, 6, 0), (1254, 49, 144), (2939, 1, 0), (36, 60, 13)]
private def wC_184 : List (ℕ × ℕ × ℕ) := [(2917, 7, 0), (1050, 51, 133), (2939, 2, 0), (40, 60, 14), (2897, 8, 0), (42, 60, 15), (2939, 3, 0), (1476, 47, 158), (2953, 0, 0), (414, 56, 75), (2939, 4, 0), (48, 60, 16), (2957, 0, 0), (2, 61, 0), (2939, 5, 0), (4, 61, 2)]
private def wC_185 : List (ℕ × ℕ × ℕ) := [(2957, 1, 0), (6, 61, 3), (2963, 0, 0), (8, 61, 4), (2957, 2, 0), (1830, 39, 176), (2963, 1, 0), (12, 61, 5), (2969, 0, 0), (1830, 40, 176), (2971, 0, 0), (16, 61, 6), (2969, 1, 0), (18, 61, 7), (2971, 1, 0), (20, 61, 8)]
private def wC_186 : List (ℕ × ℕ × ℕ) := [(2969, 2, 0), (1290, 49, 145), (2971, 2, 0), (24, 61, 9), (2969, 3, 0), (690, 54, 100), (2971, 3, 0), (28, 61, 10), (2969, 4, 0), (30, 61, 11), (2971, 4, 0), (32, 61, 12), (2969, 5, 0), (1302, 49, 146), (2971, 5, 0), (36, 61, 13)]

private theorem checkC_0 : checkWitBlk 9 wC_0 = true := by decide +kernel
private theorem checkC_1 : checkWitBlk 25 wC_1 = true := by decide +kernel
private theorem checkC_2 : checkWitBlk 41 wC_2 = true := by decide +kernel
private theorem checkC_3 : checkWitBlk 57 wC_3 = true := by decide +kernel
private theorem checkC_4 : checkWitBlk 73 wC_4 = true := by decide +kernel
private theorem checkC_5 : checkWitBlk 89 wC_5 = true := by decide +kernel
private theorem checkC_6 : checkWitBlk 105 wC_6 = true := by decide +kernel
private theorem checkC_7 : checkWitBlk 121 wC_7 = true := by decide +kernel
private theorem checkC_8 : checkWitBlk 137 wC_8 = true := by decide +kernel
private theorem checkC_9 : checkWitBlk 153 wC_9 = true := by decide +kernel
private theorem checkC_10 : checkWitBlk 169 wC_10 = true := by decide +kernel
private theorem checkC_11 : checkWitBlk 185 wC_11 = true := by decide +kernel
private theorem checkC_12 : checkWitBlk 201 wC_12 = true := by decide +kernel
private theorem checkC_13 : checkWitBlk 217 wC_13 = true := by decide +kernel
private theorem checkC_14 : checkWitBlk 233 wC_14 = true := by decide +kernel
private theorem checkC_15 : checkWitBlk 249 wC_15 = true := by decide +kernel
private theorem checkC_16 : checkWitBlk 265 wC_16 = true := by decide +kernel
private theorem checkC_17 : checkWitBlk 281 wC_17 = true := by decide +kernel
private theorem checkC_18 : checkWitBlk 297 wC_18 = true := by decide +kernel
private theorem checkC_19 : checkWitBlk 313 wC_19 = true := by decide +kernel
private theorem checkC_20 : checkWitBlk 329 wC_20 = true := by decide +kernel
private theorem checkC_21 : checkWitBlk 345 wC_21 = true := by decide +kernel
private theorem checkC_22 : checkWitBlk 361 wC_22 = true := by decide +kernel
private theorem checkC_23 : checkWitBlk 377 wC_23 = true := by decide +kernel
private theorem checkC_24 : checkWitBlk 393 wC_24 = true := by decide +kernel
private theorem checkC_25 : checkWitBlk 409 wC_25 = true := by decide +kernel
private theorem checkC_26 : checkWitBlk 425 wC_26 = true := by decide +kernel
private theorem checkC_27 : checkWitBlk 441 wC_27 = true := by decide +kernel
private theorem checkC_28 : checkWitBlk 457 wC_28 = true := by decide +kernel
private theorem checkC_29 : checkWitBlk 473 wC_29 = true := by decide +kernel
private theorem checkC_30 : checkWitBlk 489 wC_30 = true := by decide +kernel
private theorem checkC_31 : checkWitBlk 505 wC_31 = true := by decide +kernel
private theorem checkC_32 : checkWitBlk 521 wC_32 = true := by decide +kernel
private theorem checkC_33 : checkWitBlk 537 wC_33 = true := by decide +kernel
private theorem checkC_34 : checkWitBlk 553 wC_34 = true := by decide +kernel
private theorem checkC_35 : checkWitBlk 569 wC_35 = true := by decide +kernel
private theorem checkC_36 : checkWitBlk 585 wC_36 = true := by decide +kernel
private theorem checkC_37 : checkWitBlk 601 wC_37 = true := by decide +kernel
private theorem checkC_38 : checkWitBlk 617 wC_38 = true := by decide +kernel
private theorem checkC_39 : checkWitBlk 633 wC_39 = true := by decide +kernel
private theorem checkC_40 : checkWitBlk 649 wC_40 = true := by decide +kernel
private theorem checkC_41 : checkWitBlk 665 wC_41 = true := by decide +kernel
private theorem checkC_42 : checkWitBlk 681 wC_42 = true := by decide +kernel
private theorem checkC_43 : checkWitBlk 697 wC_43 = true := by decide +kernel
private theorem checkC_44 : checkWitBlk 713 wC_44 = true := by decide +kernel
private theorem checkC_45 : checkWitBlk 729 wC_45 = true := by decide +kernel
private theorem checkC_46 : checkWitBlk 745 wC_46 = true := by decide +kernel
private theorem checkC_47 : checkWitBlk 761 wC_47 = true := by decide +kernel
private theorem checkC_48 : checkWitBlk 777 wC_48 = true := by decide +kernel
private theorem checkC_49 : checkWitBlk 793 wC_49 = true := by decide +kernel
private theorem checkC_50 : checkWitBlk 809 wC_50 = true := by decide +kernel
private theorem checkC_51 : checkWitBlk 825 wC_51 = true := by decide +kernel
private theorem checkC_52 : checkWitBlk 841 wC_52 = true := by decide +kernel
private theorem checkC_53 : checkWitBlk 857 wC_53 = true := by decide +kernel
private theorem checkC_54 : checkWitBlk 873 wC_54 = true := by decide +kernel
private theorem checkC_55 : checkWitBlk 889 wC_55 = true := by decide +kernel
private theorem checkC_56 : checkWitBlk 905 wC_56 = true := by decide +kernel
private theorem checkC_57 : checkWitBlk 921 wC_57 = true := by decide +kernel
private theorem checkC_58 : checkWitBlk 937 wC_58 = true := by decide +kernel
private theorem checkC_59 : checkWitBlk 953 wC_59 = true := by decide +kernel
private theorem checkC_60 : checkWitBlk 969 wC_60 = true := by decide +kernel
private theorem checkC_61 : checkWitBlk 985 wC_61 = true := by decide +kernel
private theorem checkC_62 : checkWitBlk 1001 wC_62 = true := by decide +kernel
private theorem checkC_63 : checkWitBlk 1017 wC_63 = true := by decide +kernel
private theorem checkC_64 : checkWitBlk 1033 wC_64 = true := by decide +kernel
private theorem checkC_65 : checkWitBlk 1049 wC_65 = true := by decide +kernel
private theorem checkC_66 : checkWitBlk 1065 wC_66 = true := by decide +kernel
private theorem checkC_67 : checkWitBlk 1081 wC_67 = true := by decide +kernel
private theorem checkC_68 : checkWitBlk 1097 wC_68 = true := by decide +kernel
private theorem checkC_69 : checkWitBlk 1113 wC_69 = true := by decide +kernel
private theorem checkC_70 : checkWitBlk 1129 wC_70 = true := by decide +kernel
private theorem checkC_71 : checkWitBlk 1145 wC_71 = true := by decide +kernel
private theorem checkC_72 : checkWitBlk 1161 wC_72 = true := by decide +kernel
private theorem checkC_73 : checkWitBlk 1177 wC_73 = true := by decide +kernel
private theorem checkC_74 : checkWitBlk 1193 wC_74 = true := by decide +kernel
private theorem checkC_75 : checkWitBlk 1209 wC_75 = true := by decide +kernel
private theorem checkC_76 : checkWitBlk 1225 wC_76 = true := by decide +kernel
private theorem checkC_77 : checkWitBlk 1241 wC_77 = true := by decide +kernel
private theorem checkC_78 : checkWitBlk 1257 wC_78 = true := by decide +kernel
private theorem checkC_79 : checkWitBlk 1273 wC_79 = true := by decide +kernel
private theorem checkC_80 : checkWitBlk 1289 wC_80 = true := by decide +kernel
private theorem checkC_81 : checkWitBlk 1305 wC_81 = true := by decide +kernel
private theorem checkC_82 : checkWitBlk 1321 wC_82 = true := by decide +kernel
private theorem checkC_83 : checkWitBlk 1337 wC_83 = true := by decide +kernel
private theorem checkC_84 : checkWitBlk 1353 wC_84 = true := by decide +kernel
private theorem checkC_85 : checkWitBlk 1369 wC_85 = true := by decide +kernel
private theorem checkC_86 : checkWitBlk 1385 wC_86 = true := by decide +kernel
private theorem checkC_87 : checkWitBlk 1401 wC_87 = true := by decide +kernel
private theorem checkC_88 : checkWitBlk 1417 wC_88 = true := by decide +kernel
private theorem checkC_89 : checkWitBlk 1433 wC_89 = true := by decide +kernel
private theorem checkC_90 : checkWitBlk 1449 wC_90 = true := by decide +kernel
private theorem checkC_91 : checkWitBlk 1465 wC_91 = true := by decide +kernel
private theorem checkC_92 : checkWitBlk 1481 wC_92 = true := by decide +kernel
private theorem checkC_93 : checkWitBlk 1497 wC_93 = true := by decide +kernel
private theorem checkC_94 : checkWitBlk 1513 wC_94 = true := by decide +kernel
private theorem checkC_95 : checkWitBlk 1529 wC_95 = true := by decide +kernel
private theorem checkC_96 : checkWitBlk 1545 wC_96 = true := by decide +kernel
private theorem checkC_97 : checkWitBlk 1561 wC_97 = true := by decide +kernel
private theorem checkC_98 : checkWitBlk 1577 wC_98 = true := by decide +kernel
private theorem checkC_99 : checkWitBlk 1593 wC_99 = true := by decide +kernel
private theorem checkC_100 : checkWitBlk 1609 wC_100 = true := by decide +kernel
private theorem checkC_101 : checkWitBlk 1625 wC_101 = true := by decide +kernel
private theorem checkC_102 : checkWitBlk 1641 wC_102 = true := by decide +kernel
private theorem checkC_103 : checkWitBlk 1657 wC_103 = true := by decide +kernel
private theorem checkC_104 : checkWitBlk 1673 wC_104 = true := by decide +kernel
private theorem checkC_105 : checkWitBlk 1689 wC_105 = true := by decide +kernel
private theorem checkC_106 : checkWitBlk 1705 wC_106 = true := by decide +kernel
private theorem checkC_107 : checkWitBlk 1721 wC_107 = true := by decide +kernel
private theorem checkC_108 : checkWitBlk 1737 wC_108 = true := by decide +kernel
private theorem checkC_109 : checkWitBlk 1753 wC_109 = true := by decide +kernel
private theorem checkC_110 : checkWitBlk 1769 wC_110 = true := by decide +kernel
private theorem checkC_111 : checkWitBlk 1785 wC_111 = true := by decide +kernel
private theorem checkC_112 : checkWitBlk 1801 wC_112 = true := by decide +kernel
private theorem checkC_113 : checkWitBlk 1817 wC_113 = true := by decide +kernel
private theorem checkC_114 : checkWitBlk 1833 wC_114 = true := by decide +kernel
private theorem checkC_115 : checkWitBlk 1849 wC_115 = true := by decide +kernel
private theorem checkC_116 : checkWitBlk 1865 wC_116 = true := by decide +kernel
private theorem checkC_117 : checkWitBlk 1881 wC_117 = true := by decide +kernel
private theorem checkC_118 : checkWitBlk 1897 wC_118 = true := by decide +kernel
private theorem checkC_119 : checkWitBlk 1913 wC_119 = true := by decide +kernel
private theorem checkC_120 : checkWitBlk 1929 wC_120 = true := by decide +kernel
private theorem checkC_121 : checkWitBlk 1945 wC_121 = true := by decide +kernel
private theorem checkC_122 : checkWitBlk 1961 wC_122 = true := by decide +kernel
private theorem checkC_123 : checkWitBlk 1977 wC_123 = true := by decide +kernel
private theorem checkC_124 : checkWitBlk 1993 wC_124 = true := by decide +kernel
private theorem checkC_125 : checkWitBlk 2009 wC_125 = true := by decide +kernel
private theorem checkC_126 : checkWitBlk 2025 wC_126 = true := by decide +kernel
private theorem checkC_127 : checkWitBlk 2041 wC_127 = true := by decide +kernel
private theorem checkC_128 : checkWitBlk 2057 wC_128 = true := by decide +kernel
private theorem checkC_129 : checkWitBlk 2073 wC_129 = true := by decide +kernel
private theorem checkC_130 : checkWitBlk 2089 wC_130 = true := by decide +kernel
private theorem checkC_131 : checkWitBlk 2105 wC_131 = true := by decide +kernel
private theorem checkC_132 : checkWitBlk 2121 wC_132 = true := by decide +kernel
private theorem checkC_133 : checkWitBlk 2137 wC_133 = true := by decide +kernel
private theorem checkC_134 : checkWitBlk 2153 wC_134 = true := by decide +kernel
private theorem checkC_135 : checkWitBlk 2169 wC_135 = true := by decide +kernel
private theorem checkC_136 : checkWitBlk 2185 wC_136 = true := by decide +kernel
private theorem checkC_137 : checkWitBlk 2201 wC_137 = true := by decide +kernel
private theorem checkC_138 : checkWitBlk 2217 wC_138 = true := by decide +kernel
private theorem checkC_139 : checkWitBlk 2233 wC_139 = true := by decide +kernel
private theorem checkC_140 : checkWitBlk 2249 wC_140 = true := by decide +kernel
private theorem checkC_141 : checkWitBlk 2265 wC_141 = true := by decide +kernel
private theorem checkC_142 : checkWitBlk 2281 wC_142 = true := by decide +kernel
private theorem checkC_143 : checkWitBlk 2297 wC_143 = true := by decide +kernel
private theorem checkC_144 : checkWitBlk 2313 wC_144 = true := by decide +kernel
private theorem checkC_145 : checkWitBlk 2329 wC_145 = true := by decide +kernel
private theorem checkC_146 : checkWitBlk 2345 wC_146 = true := by decide +kernel
private theorem checkC_147 : checkWitBlk 2361 wC_147 = true := by decide +kernel
private theorem checkC_148 : checkWitBlk 2377 wC_148 = true := by decide +kernel
private theorem checkC_149 : checkWitBlk 2393 wC_149 = true := by decide +kernel
private theorem checkC_150 : checkWitBlk 2409 wC_150 = true := by decide +kernel
private theorem checkC_151 : checkWitBlk 2425 wC_151 = true := by decide +kernel
private theorem checkC_152 : checkWitBlk 2441 wC_152 = true := by decide +kernel
private theorem checkC_153 : checkWitBlk 2457 wC_153 = true := by decide +kernel
private theorem checkC_154 : checkWitBlk 2473 wC_154 = true := by decide +kernel
private theorem checkC_155 : checkWitBlk 2489 wC_155 = true := by decide +kernel
private theorem checkC_156 : checkWitBlk 2505 wC_156 = true := by decide +kernel
private theorem checkC_157 : checkWitBlk 2521 wC_157 = true := by decide +kernel
private theorem checkC_158 : checkWitBlk 2537 wC_158 = true := by decide +kernel
private theorem checkC_159 : checkWitBlk 2553 wC_159 = true := by decide +kernel
private theorem checkC_160 : checkWitBlk 2569 wC_160 = true := by decide +kernel
private theorem checkC_161 : checkWitBlk 2585 wC_161 = true := by decide +kernel
private theorem checkC_162 : checkWitBlk 2601 wC_162 = true := by decide +kernel
private theorem checkC_163 : checkWitBlk 2617 wC_163 = true := by decide +kernel
private theorem checkC_164 : checkWitBlk 2633 wC_164 = true := by decide +kernel
private theorem checkC_165 : checkWitBlk 2649 wC_165 = true := by decide +kernel
private theorem checkC_166 : checkWitBlk 2665 wC_166 = true := by decide +kernel
private theorem checkC_167 : checkWitBlk 2681 wC_167 = true := by decide +kernel
private theorem checkC_168 : checkWitBlk 2697 wC_168 = true := by decide +kernel
private theorem checkC_169 : checkWitBlk 2713 wC_169 = true := by decide +kernel
private theorem checkC_170 : checkWitBlk 2729 wC_170 = true := by decide +kernel
private theorem checkC_171 : checkWitBlk 2745 wC_171 = true := by decide +kernel
private theorem checkC_172 : checkWitBlk 2761 wC_172 = true := by decide +kernel
private theorem checkC_173 : checkWitBlk 2777 wC_173 = true := by decide +kernel
private theorem checkC_174 : checkWitBlk 2793 wC_174 = true := by decide +kernel
private theorem checkC_175 : checkWitBlk 2809 wC_175 = true := by decide +kernel
private theorem checkC_176 : checkWitBlk 2825 wC_176 = true := by decide +kernel
private theorem checkC_177 : checkWitBlk 2841 wC_177 = true := by decide +kernel
private theorem checkC_178 : checkWitBlk 2857 wC_178 = true := by decide +kernel
private theorem checkC_179 : checkWitBlk 2873 wC_179 = true := by decide +kernel
private theorem checkC_180 : checkWitBlk 2889 wC_180 = true := by decide +kernel
private theorem checkC_181 : checkWitBlk 2905 wC_181 = true := by decide +kernel
private theorem checkC_182 : checkWitBlk 2921 wC_182 = true := by decide +kernel
private theorem checkC_183 : checkWitBlk 2937 wC_183 = true := by decide +kernel
private theorem checkC_184 : checkWitBlk 2953 wC_184 = true := by decide +kernel
private theorem checkC_185 : checkWitBlk 2969 wC_185 = true := by decide +kernel
private theorem checkC_186 : checkWitBlk 2985 wC_186 = true := by decide +kernel

end OEIS_A208246_H1

theorem OMA.solution : OMA.R_oeis_a208246_R1.H1 := by
  intro n hn1 hn2
  by_cases h_0_186 : n ≤ 1512
  · by_cases h_0_93 : n ≤ 760
    · by_cases h_0_46 : n ≤ 392
      · by_cases h_0_23 : n ≤ 200
        · by_cases h_0_11 : n ≤ 104
          · by_cases h_0_5 : n ≤ 56
            · by_cases h_0_2 : n ≤ 40
              · by_cases h_0_1 : n ≤ 24
                · have hlen : n - 9 < OEIS_A208246_H1.wC_0.length := by
                    change n - 9 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 9 _ OEIS_A208246_H1.checkC_0 (n - 9) hlen
                  rw [show 9 + (n - 9) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
                · have hlen : n - 25 < OEIS_A208246_H1.wC_1.length := by
                    change n - 25 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 25 _ OEIS_A208246_H1.checkC_1 (n - 25) hlen
                  rw [show 25 + (n - 25) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 41 < OEIS_A208246_H1.wC_2.length := by
                  change n - 41 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 41 _ OEIS_A208246_H1.checkC_2 (n - 41) hlen
                rw [show 41 + (n - 41) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
            · by_cases h_3_5 : n ≤ 88
              · by_cases h_3_4 : n ≤ 72
                · have hlen : n - 57 < OEIS_A208246_H1.wC_3.length := by
                    change n - 57 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 57 _ OEIS_A208246_H1.checkC_3 (n - 57) hlen
                  rw [show 57 + (n - 57) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
                · have hlen : n - 73 < OEIS_A208246_H1.wC_4.length := by
                    change n - 73 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 73 _ OEIS_A208246_H1.checkC_4 (n - 73) hlen
                  rw [show 73 + (n - 73) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 89 < OEIS_A208246_H1.wC_5.length := by
                  change n - 89 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 89 _ OEIS_A208246_H1.checkC_5 (n - 89) hlen
                rw [show 89 + (n - 89) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
          · by_cases h_6_11 : n ≤ 152
            · by_cases h_6_8 : n ≤ 136
              · by_cases h_6_7 : n ≤ 120
                · have hlen : n - 105 < OEIS_A208246_H1.wC_6.length := by
                    change n - 105 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 105 _ OEIS_A208246_H1.checkC_6 (n - 105) hlen
                  rw [show 105 + (n - 105) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
                · have hlen : n - 121 < OEIS_A208246_H1.wC_7.length := by
                    change n - 121 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 121 _ OEIS_A208246_H1.checkC_7 (n - 121) hlen
                  rw [show 121 + (n - 121) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 137 < OEIS_A208246_H1.wC_8.length := by
                  change n - 137 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 137 _ OEIS_A208246_H1.checkC_8 (n - 137) hlen
                rw [show 137 + (n - 137) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
            · by_cases h_9_11 : n ≤ 184
              · by_cases h_9_10 : n ≤ 168
                · have hlen : n - 153 < OEIS_A208246_H1.wC_9.length := by
                    change n - 153 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 153 _ OEIS_A208246_H1.checkC_9 (n - 153) hlen
                  rw [show 153 + (n - 153) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
                · have hlen : n - 169 < OEIS_A208246_H1.wC_10.length := by
                    change n - 169 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 169 _ OEIS_A208246_H1.checkC_10 (n - 169) hlen
                  rw [show 169 + (n - 169) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 185 < OEIS_A208246_H1.wC_11.length := by
                  change n - 185 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 185 _ OEIS_A208246_H1.checkC_11 (n - 185) hlen
                rw [show 185 + (n - 185) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
        · by_cases h_12_23 : n ≤ 296
          · by_cases h_12_17 : n ≤ 248
            · by_cases h_12_14 : n ≤ 232
              · by_cases h_12_13 : n ≤ 216
                · have hlen : n - 201 < OEIS_A208246_H1.wC_12.length := by
                    change n - 201 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 201 _ OEIS_A208246_H1.checkC_12 (n - 201) hlen
                  rw [show 201 + (n - 201) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
                · have hlen : n - 217 < OEIS_A208246_H1.wC_13.length := by
                    change n - 217 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 217 _ OEIS_A208246_H1.checkC_13 (n - 217) hlen
                  rw [show 217 + (n - 217) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 233 < OEIS_A208246_H1.wC_14.length := by
                  change n - 233 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 233 _ OEIS_A208246_H1.checkC_14 (n - 233) hlen
                rw [show 233 + (n - 233) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
            · by_cases h_15_17 : n ≤ 280
              · by_cases h_15_16 : n ≤ 264
                · have hlen : n - 249 < OEIS_A208246_H1.wC_15.length := by
                    change n - 249 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 249 _ OEIS_A208246_H1.checkC_15 (n - 249) hlen
                  rw [show 249 + (n - 249) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
                · have hlen : n - 265 < OEIS_A208246_H1.wC_16.length := by
                    change n - 265 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 265 _ OEIS_A208246_H1.checkC_16 (n - 265) hlen
                  rw [show 265 + (n - 265) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 281 < OEIS_A208246_H1.wC_17.length := by
                  change n - 281 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 281 _ OEIS_A208246_H1.checkC_17 (n - 281) hlen
                rw [show 281 + (n - 281) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
          · by_cases h_18_23 : n ≤ 344
            · by_cases h_18_20 : n ≤ 328
              · by_cases h_18_19 : n ≤ 312
                · have hlen : n - 297 < OEIS_A208246_H1.wC_18.length := by
                    change n - 297 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 297 _ OEIS_A208246_H1.checkC_18 (n - 297) hlen
                  rw [show 297 + (n - 297) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
                · have hlen : n - 313 < OEIS_A208246_H1.wC_19.length := by
                    change n - 313 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 313 _ OEIS_A208246_H1.checkC_19 (n - 313) hlen
                  rw [show 313 + (n - 313) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 329 < OEIS_A208246_H1.wC_20.length := by
                  change n - 329 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 329 _ OEIS_A208246_H1.checkC_20 (n - 329) hlen
                rw [show 329 + (n - 329) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
            · by_cases h_21_23 : n ≤ 376
              · by_cases h_21_22 : n ≤ 360
                · have hlen : n - 345 < OEIS_A208246_H1.wC_21.length := by
                    change n - 345 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 345 _ OEIS_A208246_H1.checkC_21 (n - 345) hlen
                  rw [show 345 + (n - 345) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
                · have hlen : n - 361 < OEIS_A208246_H1.wC_22.length := by
                    change n - 361 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 361 _ OEIS_A208246_H1.checkC_22 (n - 361) hlen
                  rw [show 361 + (n - 361) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 377 < OEIS_A208246_H1.wC_23.length := by
                  change n - 377 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 377 _ OEIS_A208246_H1.checkC_23 (n - 377) hlen
                rw [show 377 + (n - 377) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
      · by_cases h_24_46 : n ≤ 584
        · by_cases h_24_35 : n ≤ 488
          · by_cases h_24_29 : n ≤ 440
            · by_cases h_24_26 : n ≤ 424
              · by_cases h_24_25 : n ≤ 408
                · have hlen : n - 393 < OEIS_A208246_H1.wC_24.length := by
                    change n - 393 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 393 _ OEIS_A208246_H1.checkC_24 (n - 393) hlen
                  rw [show 393 + (n - 393) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
                · have hlen : n - 409 < OEIS_A208246_H1.wC_25.length := by
                    change n - 409 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 409 _ OEIS_A208246_H1.checkC_25 (n - 409) hlen
                  rw [show 409 + (n - 409) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 425 < OEIS_A208246_H1.wC_26.length := by
                  change n - 425 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 425 _ OEIS_A208246_H1.checkC_26 (n - 425) hlen
                rw [show 425 + (n - 425) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
            · by_cases h_27_29 : n ≤ 472
              · by_cases h_27_28 : n ≤ 456
                · have hlen : n - 441 < OEIS_A208246_H1.wC_27.length := by
                    change n - 441 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 441 _ OEIS_A208246_H1.checkC_27 (n - 441) hlen
                  rw [show 441 + (n - 441) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
                · have hlen : n - 457 < OEIS_A208246_H1.wC_28.length := by
                    change n - 457 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 457 _ OEIS_A208246_H1.checkC_28 (n - 457) hlen
                  rw [show 457 + (n - 457) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 473 < OEIS_A208246_H1.wC_29.length := by
                  change n - 473 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 473 _ OEIS_A208246_H1.checkC_29 (n - 473) hlen
                rw [show 473 + (n - 473) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
          · by_cases h_30_35 : n ≤ 536
            · by_cases h_30_32 : n ≤ 520
              · by_cases h_30_31 : n ≤ 504
                · have hlen : n - 489 < OEIS_A208246_H1.wC_30.length := by
                    change n - 489 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 489 _ OEIS_A208246_H1.checkC_30 (n - 489) hlen
                  rw [show 489 + (n - 489) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
                · have hlen : n - 505 < OEIS_A208246_H1.wC_31.length := by
                    change n - 505 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 505 _ OEIS_A208246_H1.checkC_31 (n - 505) hlen
                  rw [show 505 + (n - 505) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 521 < OEIS_A208246_H1.wC_32.length := by
                  change n - 521 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 521 _ OEIS_A208246_H1.checkC_32 (n - 521) hlen
                rw [show 521 + (n - 521) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
            · by_cases h_33_35 : n ≤ 568
              · by_cases h_33_34 : n ≤ 552
                · have hlen : n - 537 < OEIS_A208246_H1.wC_33.length := by
                    change n - 537 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 537 _ OEIS_A208246_H1.checkC_33 (n - 537) hlen
                  rw [show 537 + (n - 537) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
                · have hlen : n - 553 < OEIS_A208246_H1.wC_34.length := by
                    change n - 553 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 553 _ OEIS_A208246_H1.checkC_34 (n - 553) hlen
                  rw [show 553 + (n - 553) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 569 < OEIS_A208246_H1.wC_35.length := by
                  change n - 569 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 569 _ OEIS_A208246_H1.checkC_35 (n - 569) hlen
                rw [show 569 + (n - 569) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
        · by_cases h_36_46 : n ≤ 680
          · by_cases h_36_41 : n ≤ 632
            · by_cases h_36_38 : n ≤ 616
              · by_cases h_36_37 : n ≤ 600
                · have hlen : n - 585 < OEIS_A208246_H1.wC_36.length := by
                    change n - 585 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 585 _ OEIS_A208246_H1.checkC_36 (n - 585) hlen
                  rw [show 585 + (n - 585) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
                · have hlen : n - 601 < OEIS_A208246_H1.wC_37.length := by
                    change n - 601 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 601 _ OEIS_A208246_H1.checkC_37 (n - 601) hlen
                  rw [show 601 + (n - 601) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 617 < OEIS_A208246_H1.wC_38.length := by
                  change n - 617 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 617 _ OEIS_A208246_H1.checkC_38 (n - 617) hlen
                rw [show 617 + (n - 617) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
            · by_cases h_39_41 : n ≤ 664
              · by_cases h_39_40 : n ≤ 648
                · have hlen : n - 633 < OEIS_A208246_H1.wC_39.length := by
                    change n - 633 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 633 _ OEIS_A208246_H1.checkC_39 (n - 633) hlen
                  rw [show 633 + (n - 633) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
                · have hlen : n - 649 < OEIS_A208246_H1.wC_40.length := by
                    change n - 649 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 649 _ OEIS_A208246_H1.checkC_40 (n - 649) hlen
                  rw [show 649 + (n - 649) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 665 < OEIS_A208246_H1.wC_41.length := by
                  change n - 665 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 665 _ OEIS_A208246_H1.checkC_41 (n - 665) hlen
                rw [show 665 + (n - 665) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
          · by_cases h_42_46 : n ≤ 728
            · by_cases h_42_44 : n ≤ 712
              · by_cases h_42_43 : n ≤ 696
                · have hlen : n - 681 < OEIS_A208246_H1.wC_42.length := by
                    change n - 681 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 681 _ OEIS_A208246_H1.checkC_42 (n - 681) hlen
                  rw [show 681 + (n - 681) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
                · have hlen : n - 697 < OEIS_A208246_H1.wC_43.length := by
                    change n - 697 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 697 _ OEIS_A208246_H1.checkC_43 (n - 697) hlen
                  rw [show 697 + (n - 697) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 713 < OEIS_A208246_H1.wC_44.length := by
                  change n - 713 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 713 _ OEIS_A208246_H1.checkC_44 (n - 713) hlen
                rw [show 713 + (n - 713) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
            · by_cases h_45_46 : n ≤ 744
              · have hlen : n - 729 < OEIS_A208246_H1.wC_45.length := by
                  change n - 729 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 729 _ OEIS_A208246_H1.checkC_45 (n - 729) hlen
                rw [show 729 + (n - 729) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 745 < OEIS_A208246_H1.wC_46.length := by
                  change n - 745 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 745 _ OEIS_A208246_H1.checkC_46 (n - 745) hlen
                rw [show 745 + (n - 745) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
    · by_cases h_47_93 : n ≤ 1144
      · by_cases h_47_70 : n ≤ 952
        · by_cases h_47_58 : n ≤ 856
          · by_cases h_47_52 : n ≤ 808
            · by_cases h_47_49 : n ≤ 792
              · by_cases h_47_48 : n ≤ 776
                · have hlen : n - 761 < OEIS_A208246_H1.wC_47.length := by
                    change n - 761 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 761 _ OEIS_A208246_H1.checkC_47 (n - 761) hlen
                  rw [show 761 + (n - 761) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
                · have hlen : n - 777 < OEIS_A208246_H1.wC_48.length := by
                    change n - 777 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 777 _ OEIS_A208246_H1.checkC_48 (n - 777) hlen
                  rw [show 777 + (n - 777) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 793 < OEIS_A208246_H1.wC_49.length := by
                  change n - 793 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 793 _ OEIS_A208246_H1.checkC_49 (n - 793) hlen
                rw [show 793 + (n - 793) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
            · by_cases h_50_52 : n ≤ 840
              · by_cases h_50_51 : n ≤ 824
                · have hlen : n - 809 < OEIS_A208246_H1.wC_50.length := by
                    change n - 809 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 809 _ OEIS_A208246_H1.checkC_50 (n - 809) hlen
                  rw [show 809 + (n - 809) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
                · have hlen : n - 825 < OEIS_A208246_H1.wC_51.length := by
                    change n - 825 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 825 _ OEIS_A208246_H1.checkC_51 (n - 825) hlen
                  rw [show 825 + (n - 825) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 841 < OEIS_A208246_H1.wC_52.length := by
                  change n - 841 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 841 _ OEIS_A208246_H1.checkC_52 (n - 841) hlen
                rw [show 841 + (n - 841) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
          · by_cases h_53_58 : n ≤ 904
            · by_cases h_53_55 : n ≤ 888
              · by_cases h_53_54 : n ≤ 872
                · have hlen : n - 857 < OEIS_A208246_H1.wC_53.length := by
                    change n - 857 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 857 _ OEIS_A208246_H1.checkC_53 (n - 857) hlen
                  rw [show 857 + (n - 857) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
                · have hlen : n - 873 < OEIS_A208246_H1.wC_54.length := by
                    change n - 873 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 873 _ OEIS_A208246_H1.checkC_54 (n - 873) hlen
                  rw [show 873 + (n - 873) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 889 < OEIS_A208246_H1.wC_55.length := by
                  change n - 889 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 889 _ OEIS_A208246_H1.checkC_55 (n - 889) hlen
                rw [show 889 + (n - 889) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
            · by_cases h_56_58 : n ≤ 936
              · by_cases h_56_57 : n ≤ 920
                · have hlen : n - 905 < OEIS_A208246_H1.wC_56.length := by
                    change n - 905 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 905 _ OEIS_A208246_H1.checkC_56 (n - 905) hlen
                  rw [show 905 + (n - 905) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
                · have hlen : n - 921 < OEIS_A208246_H1.wC_57.length := by
                    change n - 921 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 921 _ OEIS_A208246_H1.checkC_57 (n - 921) hlen
                  rw [show 921 + (n - 921) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 937 < OEIS_A208246_H1.wC_58.length := by
                  change n - 937 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 937 _ OEIS_A208246_H1.checkC_58 (n - 937) hlen
                rw [show 937 + (n - 937) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
        · by_cases h_59_70 : n ≤ 1048
          · by_cases h_59_64 : n ≤ 1000
            · by_cases h_59_61 : n ≤ 984
              · by_cases h_59_60 : n ≤ 968
                · have hlen : n - 953 < OEIS_A208246_H1.wC_59.length := by
                    change n - 953 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 953 _ OEIS_A208246_H1.checkC_59 (n - 953) hlen
                  rw [show 953 + (n - 953) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
                · have hlen : n - 969 < OEIS_A208246_H1.wC_60.length := by
                    change n - 969 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 969 _ OEIS_A208246_H1.checkC_60 (n - 969) hlen
                  rw [show 969 + (n - 969) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 985 < OEIS_A208246_H1.wC_61.length := by
                  change n - 985 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 985 _ OEIS_A208246_H1.checkC_61 (n - 985) hlen
                rw [show 985 + (n - 985) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
            · by_cases h_62_64 : n ≤ 1032
              · by_cases h_62_63 : n ≤ 1016
                · have hlen : n - 1001 < OEIS_A208246_H1.wC_62.length := by
                    change n - 1001 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 1001 _ OEIS_A208246_H1.checkC_62 (n - 1001) hlen
                  rw [show 1001 + (n - 1001) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
                · have hlen : n - 1017 < OEIS_A208246_H1.wC_63.length := by
                    change n - 1017 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 1017 _ OEIS_A208246_H1.checkC_63 (n - 1017) hlen
                  rw [show 1017 + (n - 1017) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 1033 < OEIS_A208246_H1.wC_64.length := by
                  change n - 1033 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 1033 _ OEIS_A208246_H1.checkC_64 (n - 1033) hlen
                rw [show 1033 + (n - 1033) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
          · by_cases h_65_70 : n ≤ 1096
            · by_cases h_65_67 : n ≤ 1080
              · by_cases h_65_66 : n ≤ 1064
                · have hlen : n - 1049 < OEIS_A208246_H1.wC_65.length := by
                    change n - 1049 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 1049 _ OEIS_A208246_H1.checkC_65 (n - 1049) hlen
                  rw [show 1049 + (n - 1049) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
                · have hlen : n - 1065 < OEIS_A208246_H1.wC_66.length := by
                    change n - 1065 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 1065 _ OEIS_A208246_H1.checkC_66 (n - 1065) hlen
                  rw [show 1065 + (n - 1065) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 1081 < OEIS_A208246_H1.wC_67.length := by
                  change n - 1081 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 1081 _ OEIS_A208246_H1.checkC_67 (n - 1081) hlen
                rw [show 1081 + (n - 1081) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
            · by_cases h_68_70 : n ≤ 1128
              · by_cases h_68_69 : n ≤ 1112
                · have hlen : n - 1097 < OEIS_A208246_H1.wC_68.length := by
                    change n - 1097 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 1097 _ OEIS_A208246_H1.checkC_68 (n - 1097) hlen
                  rw [show 1097 + (n - 1097) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
                · have hlen : n - 1113 < OEIS_A208246_H1.wC_69.length := by
                    change n - 1113 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 1113 _ OEIS_A208246_H1.checkC_69 (n - 1113) hlen
                  rw [show 1113 + (n - 1113) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 1129 < OEIS_A208246_H1.wC_70.length := by
                  change n - 1129 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 1129 _ OEIS_A208246_H1.checkC_70 (n - 1129) hlen
                rw [show 1129 + (n - 1129) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
      · by_cases h_71_93 : n ≤ 1336
        · by_cases h_71_82 : n ≤ 1240
          · by_cases h_71_76 : n ≤ 1192
            · by_cases h_71_73 : n ≤ 1176
              · by_cases h_71_72 : n ≤ 1160
                · have hlen : n - 1145 < OEIS_A208246_H1.wC_71.length := by
                    change n - 1145 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 1145 _ OEIS_A208246_H1.checkC_71 (n - 1145) hlen
                  rw [show 1145 + (n - 1145) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
                · have hlen : n - 1161 < OEIS_A208246_H1.wC_72.length := by
                    change n - 1161 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 1161 _ OEIS_A208246_H1.checkC_72 (n - 1161) hlen
                  rw [show 1161 + (n - 1161) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 1177 < OEIS_A208246_H1.wC_73.length := by
                  change n - 1177 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 1177 _ OEIS_A208246_H1.checkC_73 (n - 1177) hlen
                rw [show 1177 + (n - 1177) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
            · by_cases h_74_76 : n ≤ 1224
              · by_cases h_74_75 : n ≤ 1208
                · have hlen : n - 1193 < OEIS_A208246_H1.wC_74.length := by
                    change n - 1193 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 1193 _ OEIS_A208246_H1.checkC_74 (n - 1193) hlen
                  rw [show 1193 + (n - 1193) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
                · have hlen : n - 1209 < OEIS_A208246_H1.wC_75.length := by
                    change n - 1209 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 1209 _ OEIS_A208246_H1.checkC_75 (n - 1209) hlen
                  rw [show 1209 + (n - 1209) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 1225 < OEIS_A208246_H1.wC_76.length := by
                  change n - 1225 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 1225 _ OEIS_A208246_H1.checkC_76 (n - 1225) hlen
                rw [show 1225 + (n - 1225) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
          · by_cases h_77_82 : n ≤ 1288
            · by_cases h_77_79 : n ≤ 1272
              · by_cases h_77_78 : n ≤ 1256
                · have hlen : n - 1241 < OEIS_A208246_H1.wC_77.length := by
                    change n - 1241 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 1241 _ OEIS_A208246_H1.checkC_77 (n - 1241) hlen
                  rw [show 1241 + (n - 1241) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
                · have hlen : n - 1257 < OEIS_A208246_H1.wC_78.length := by
                    change n - 1257 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 1257 _ OEIS_A208246_H1.checkC_78 (n - 1257) hlen
                  rw [show 1257 + (n - 1257) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 1273 < OEIS_A208246_H1.wC_79.length := by
                  change n - 1273 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 1273 _ OEIS_A208246_H1.checkC_79 (n - 1273) hlen
                rw [show 1273 + (n - 1273) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
            · by_cases h_80_82 : n ≤ 1320
              · by_cases h_80_81 : n ≤ 1304
                · have hlen : n - 1289 < OEIS_A208246_H1.wC_80.length := by
                    change n - 1289 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 1289 _ OEIS_A208246_H1.checkC_80 (n - 1289) hlen
                  rw [show 1289 + (n - 1289) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
                · have hlen : n - 1305 < OEIS_A208246_H1.wC_81.length := by
                    change n - 1305 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 1305 _ OEIS_A208246_H1.checkC_81 (n - 1305) hlen
                  rw [show 1305 + (n - 1305) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 1321 < OEIS_A208246_H1.wC_82.length := by
                  change n - 1321 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 1321 _ OEIS_A208246_H1.checkC_82 (n - 1321) hlen
                rw [show 1321 + (n - 1321) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
        · by_cases h_83_93 : n ≤ 1432
          · by_cases h_83_88 : n ≤ 1384
            · by_cases h_83_85 : n ≤ 1368
              · by_cases h_83_84 : n ≤ 1352
                · have hlen : n - 1337 < OEIS_A208246_H1.wC_83.length := by
                    change n - 1337 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 1337 _ OEIS_A208246_H1.checkC_83 (n - 1337) hlen
                  rw [show 1337 + (n - 1337) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
                · have hlen : n - 1353 < OEIS_A208246_H1.wC_84.length := by
                    change n - 1353 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 1353 _ OEIS_A208246_H1.checkC_84 (n - 1353) hlen
                  rw [show 1353 + (n - 1353) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 1369 < OEIS_A208246_H1.wC_85.length := by
                  change n - 1369 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 1369 _ OEIS_A208246_H1.checkC_85 (n - 1369) hlen
                rw [show 1369 + (n - 1369) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
            · by_cases h_86_88 : n ≤ 1416
              · by_cases h_86_87 : n ≤ 1400
                · have hlen : n - 1385 < OEIS_A208246_H1.wC_86.length := by
                    change n - 1385 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 1385 _ OEIS_A208246_H1.checkC_86 (n - 1385) hlen
                  rw [show 1385 + (n - 1385) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
                · have hlen : n - 1401 < OEIS_A208246_H1.wC_87.length := by
                    change n - 1401 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 1401 _ OEIS_A208246_H1.checkC_87 (n - 1401) hlen
                  rw [show 1401 + (n - 1401) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 1417 < OEIS_A208246_H1.wC_88.length := by
                  change n - 1417 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 1417 _ OEIS_A208246_H1.checkC_88 (n - 1417) hlen
                rw [show 1417 + (n - 1417) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
          · by_cases h_89_93 : n ≤ 1480
            · by_cases h_89_91 : n ≤ 1464
              · by_cases h_89_90 : n ≤ 1448
                · have hlen : n - 1433 < OEIS_A208246_H1.wC_89.length := by
                    change n - 1433 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 1433 _ OEIS_A208246_H1.checkC_89 (n - 1433) hlen
                  rw [show 1433 + (n - 1433) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
                · have hlen : n - 1449 < OEIS_A208246_H1.wC_90.length := by
                    change n - 1449 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 1449 _ OEIS_A208246_H1.checkC_90 (n - 1449) hlen
                  rw [show 1449 + (n - 1449) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 1465 < OEIS_A208246_H1.wC_91.length := by
                  change n - 1465 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 1465 _ OEIS_A208246_H1.checkC_91 (n - 1465) hlen
                rw [show 1465 + (n - 1465) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
            · by_cases h_92_93 : n ≤ 1496
              · have hlen : n - 1481 < OEIS_A208246_H1.wC_92.length := by
                  change n - 1481 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 1481 _ OEIS_A208246_H1.checkC_92 (n - 1481) hlen
                rw [show 1481 + (n - 1481) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 1497 < OEIS_A208246_H1.wC_93.length := by
                  change n - 1497 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 1497 _ OEIS_A208246_H1.checkC_93 (n - 1497) hlen
                rw [show 1497 + (n - 1497) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
  · by_cases h_94_186 : n ≤ 2264
    · by_cases h_94_140 : n ≤ 1896
      · by_cases h_94_117 : n ≤ 1704
        · by_cases h_94_105 : n ≤ 1608
          · by_cases h_94_99 : n ≤ 1560
            · by_cases h_94_96 : n ≤ 1544
              · by_cases h_94_95 : n ≤ 1528
                · have hlen : n - 1513 < OEIS_A208246_H1.wC_94.length := by
                    change n - 1513 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 1513 _ OEIS_A208246_H1.checkC_94 (n - 1513) hlen
                  rw [show 1513 + (n - 1513) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
                · have hlen : n - 1529 < OEIS_A208246_H1.wC_95.length := by
                    change n - 1529 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 1529 _ OEIS_A208246_H1.checkC_95 (n - 1529) hlen
                  rw [show 1529 + (n - 1529) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 1545 < OEIS_A208246_H1.wC_96.length := by
                  change n - 1545 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 1545 _ OEIS_A208246_H1.checkC_96 (n - 1545) hlen
                rw [show 1545 + (n - 1545) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
            · by_cases h_97_99 : n ≤ 1592
              · by_cases h_97_98 : n ≤ 1576
                · have hlen : n - 1561 < OEIS_A208246_H1.wC_97.length := by
                    change n - 1561 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 1561 _ OEIS_A208246_H1.checkC_97 (n - 1561) hlen
                  rw [show 1561 + (n - 1561) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
                · have hlen : n - 1577 < OEIS_A208246_H1.wC_98.length := by
                    change n - 1577 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 1577 _ OEIS_A208246_H1.checkC_98 (n - 1577) hlen
                  rw [show 1577 + (n - 1577) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 1593 < OEIS_A208246_H1.wC_99.length := by
                  change n - 1593 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 1593 _ OEIS_A208246_H1.checkC_99 (n - 1593) hlen
                rw [show 1593 + (n - 1593) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
          · by_cases h_100_105 : n ≤ 1656
            · by_cases h_100_102 : n ≤ 1640
              · by_cases h_100_101 : n ≤ 1624
                · have hlen : n - 1609 < OEIS_A208246_H1.wC_100.length := by
                    change n - 1609 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 1609 _ OEIS_A208246_H1.checkC_100 (n - 1609) hlen
                  rw [show 1609 + (n - 1609) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
                · have hlen : n - 1625 < OEIS_A208246_H1.wC_101.length := by
                    change n - 1625 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 1625 _ OEIS_A208246_H1.checkC_101 (n - 1625) hlen
                  rw [show 1625 + (n - 1625) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 1641 < OEIS_A208246_H1.wC_102.length := by
                  change n - 1641 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 1641 _ OEIS_A208246_H1.checkC_102 (n - 1641) hlen
                rw [show 1641 + (n - 1641) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
            · by_cases h_103_105 : n ≤ 1688
              · by_cases h_103_104 : n ≤ 1672
                · have hlen : n - 1657 < OEIS_A208246_H1.wC_103.length := by
                    change n - 1657 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 1657 _ OEIS_A208246_H1.checkC_103 (n - 1657) hlen
                  rw [show 1657 + (n - 1657) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
                · have hlen : n - 1673 < OEIS_A208246_H1.wC_104.length := by
                    change n - 1673 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 1673 _ OEIS_A208246_H1.checkC_104 (n - 1673) hlen
                  rw [show 1673 + (n - 1673) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 1689 < OEIS_A208246_H1.wC_105.length := by
                  change n - 1689 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 1689 _ OEIS_A208246_H1.checkC_105 (n - 1689) hlen
                rw [show 1689 + (n - 1689) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
        · by_cases h_106_117 : n ≤ 1800
          · by_cases h_106_111 : n ≤ 1752
            · by_cases h_106_108 : n ≤ 1736
              · by_cases h_106_107 : n ≤ 1720
                · have hlen : n - 1705 < OEIS_A208246_H1.wC_106.length := by
                    change n - 1705 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 1705 _ OEIS_A208246_H1.checkC_106 (n - 1705) hlen
                  rw [show 1705 + (n - 1705) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
                · have hlen : n - 1721 < OEIS_A208246_H1.wC_107.length := by
                    change n - 1721 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 1721 _ OEIS_A208246_H1.checkC_107 (n - 1721) hlen
                  rw [show 1721 + (n - 1721) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 1737 < OEIS_A208246_H1.wC_108.length := by
                  change n - 1737 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 1737 _ OEIS_A208246_H1.checkC_108 (n - 1737) hlen
                rw [show 1737 + (n - 1737) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
            · by_cases h_109_111 : n ≤ 1784
              · by_cases h_109_110 : n ≤ 1768
                · have hlen : n - 1753 < OEIS_A208246_H1.wC_109.length := by
                    change n - 1753 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 1753 _ OEIS_A208246_H1.checkC_109 (n - 1753) hlen
                  rw [show 1753 + (n - 1753) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
                · have hlen : n - 1769 < OEIS_A208246_H1.wC_110.length := by
                    change n - 1769 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 1769 _ OEIS_A208246_H1.checkC_110 (n - 1769) hlen
                  rw [show 1769 + (n - 1769) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 1785 < OEIS_A208246_H1.wC_111.length := by
                  change n - 1785 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 1785 _ OEIS_A208246_H1.checkC_111 (n - 1785) hlen
                rw [show 1785 + (n - 1785) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
          · by_cases h_112_117 : n ≤ 1848
            · by_cases h_112_114 : n ≤ 1832
              · by_cases h_112_113 : n ≤ 1816
                · have hlen : n - 1801 < OEIS_A208246_H1.wC_112.length := by
                    change n - 1801 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 1801 _ OEIS_A208246_H1.checkC_112 (n - 1801) hlen
                  rw [show 1801 + (n - 1801) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
                · have hlen : n - 1817 < OEIS_A208246_H1.wC_113.length := by
                    change n - 1817 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 1817 _ OEIS_A208246_H1.checkC_113 (n - 1817) hlen
                  rw [show 1817 + (n - 1817) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 1833 < OEIS_A208246_H1.wC_114.length := by
                  change n - 1833 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 1833 _ OEIS_A208246_H1.checkC_114 (n - 1833) hlen
                rw [show 1833 + (n - 1833) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
            · by_cases h_115_117 : n ≤ 1880
              · by_cases h_115_116 : n ≤ 1864
                · have hlen : n - 1849 < OEIS_A208246_H1.wC_115.length := by
                    change n - 1849 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 1849 _ OEIS_A208246_H1.checkC_115 (n - 1849) hlen
                  rw [show 1849 + (n - 1849) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
                · have hlen : n - 1865 < OEIS_A208246_H1.wC_116.length := by
                    change n - 1865 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 1865 _ OEIS_A208246_H1.checkC_116 (n - 1865) hlen
                  rw [show 1865 + (n - 1865) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 1881 < OEIS_A208246_H1.wC_117.length := by
                  change n - 1881 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 1881 _ OEIS_A208246_H1.checkC_117 (n - 1881) hlen
                rw [show 1881 + (n - 1881) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
      · by_cases h_118_140 : n ≤ 2088
        · by_cases h_118_129 : n ≤ 1992
          · by_cases h_118_123 : n ≤ 1944
            · by_cases h_118_120 : n ≤ 1928
              · by_cases h_118_119 : n ≤ 1912
                · have hlen : n - 1897 < OEIS_A208246_H1.wC_118.length := by
                    change n - 1897 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 1897 _ OEIS_A208246_H1.checkC_118 (n - 1897) hlen
                  rw [show 1897 + (n - 1897) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
                · have hlen : n - 1913 < OEIS_A208246_H1.wC_119.length := by
                    change n - 1913 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 1913 _ OEIS_A208246_H1.checkC_119 (n - 1913) hlen
                  rw [show 1913 + (n - 1913) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 1929 < OEIS_A208246_H1.wC_120.length := by
                  change n - 1929 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 1929 _ OEIS_A208246_H1.checkC_120 (n - 1929) hlen
                rw [show 1929 + (n - 1929) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
            · by_cases h_121_123 : n ≤ 1976
              · by_cases h_121_122 : n ≤ 1960
                · have hlen : n - 1945 < OEIS_A208246_H1.wC_121.length := by
                    change n - 1945 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 1945 _ OEIS_A208246_H1.checkC_121 (n - 1945) hlen
                  rw [show 1945 + (n - 1945) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
                · have hlen : n - 1961 < OEIS_A208246_H1.wC_122.length := by
                    change n - 1961 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 1961 _ OEIS_A208246_H1.checkC_122 (n - 1961) hlen
                  rw [show 1961 + (n - 1961) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 1977 < OEIS_A208246_H1.wC_123.length := by
                  change n - 1977 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 1977 _ OEIS_A208246_H1.checkC_123 (n - 1977) hlen
                rw [show 1977 + (n - 1977) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
          · by_cases h_124_129 : n ≤ 2040
            · by_cases h_124_126 : n ≤ 2024
              · by_cases h_124_125 : n ≤ 2008
                · have hlen : n - 1993 < OEIS_A208246_H1.wC_124.length := by
                    change n - 1993 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 1993 _ OEIS_A208246_H1.checkC_124 (n - 1993) hlen
                  rw [show 1993 + (n - 1993) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
                · have hlen : n - 2009 < OEIS_A208246_H1.wC_125.length := by
                    change n - 2009 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 2009 _ OEIS_A208246_H1.checkC_125 (n - 2009) hlen
                  rw [show 2009 + (n - 2009) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 2025 < OEIS_A208246_H1.wC_126.length := by
                  change n - 2025 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 2025 _ OEIS_A208246_H1.checkC_126 (n - 2025) hlen
                rw [show 2025 + (n - 2025) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
            · by_cases h_127_129 : n ≤ 2072
              · by_cases h_127_128 : n ≤ 2056
                · have hlen : n - 2041 < OEIS_A208246_H1.wC_127.length := by
                    change n - 2041 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 2041 _ OEIS_A208246_H1.checkC_127 (n - 2041) hlen
                  rw [show 2041 + (n - 2041) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
                · have hlen : n - 2057 < OEIS_A208246_H1.wC_128.length := by
                    change n - 2057 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 2057 _ OEIS_A208246_H1.checkC_128 (n - 2057) hlen
                  rw [show 2057 + (n - 2057) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 2073 < OEIS_A208246_H1.wC_129.length := by
                  change n - 2073 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 2073 _ OEIS_A208246_H1.checkC_129 (n - 2073) hlen
                rw [show 2073 + (n - 2073) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
        · by_cases h_130_140 : n ≤ 2184
          · by_cases h_130_135 : n ≤ 2136
            · by_cases h_130_132 : n ≤ 2120
              · by_cases h_130_131 : n ≤ 2104
                · have hlen : n - 2089 < OEIS_A208246_H1.wC_130.length := by
                    change n - 2089 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 2089 _ OEIS_A208246_H1.checkC_130 (n - 2089) hlen
                  rw [show 2089 + (n - 2089) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
                · have hlen : n - 2105 < OEIS_A208246_H1.wC_131.length := by
                    change n - 2105 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 2105 _ OEIS_A208246_H1.checkC_131 (n - 2105) hlen
                  rw [show 2105 + (n - 2105) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 2121 < OEIS_A208246_H1.wC_132.length := by
                  change n - 2121 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 2121 _ OEIS_A208246_H1.checkC_132 (n - 2121) hlen
                rw [show 2121 + (n - 2121) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
            · by_cases h_133_135 : n ≤ 2168
              · by_cases h_133_134 : n ≤ 2152
                · have hlen : n - 2137 < OEIS_A208246_H1.wC_133.length := by
                    change n - 2137 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 2137 _ OEIS_A208246_H1.checkC_133 (n - 2137) hlen
                  rw [show 2137 + (n - 2137) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
                · have hlen : n - 2153 < OEIS_A208246_H1.wC_134.length := by
                    change n - 2153 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 2153 _ OEIS_A208246_H1.checkC_134 (n - 2153) hlen
                  rw [show 2153 + (n - 2153) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 2169 < OEIS_A208246_H1.wC_135.length := by
                  change n - 2169 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 2169 _ OEIS_A208246_H1.checkC_135 (n - 2169) hlen
                rw [show 2169 + (n - 2169) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
          · by_cases h_136_140 : n ≤ 2232
            · by_cases h_136_138 : n ≤ 2216
              · by_cases h_136_137 : n ≤ 2200
                · have hlen : n - 2185 < OEIS_A208246_H1.wC_136.length := by
                    change n - 2185 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 2185 _ OEIS_A208246_H1.checkC_136 (n - 2185) hlen
                  rw [show 2185 + (n - 2185) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
                · have hlen : n - 2201 < OEIS_A208246_H1.wC_137.length := by
                    change n - 2201 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 2201 _ OEIS_A208246_H1.checkC_137 (n - 2201) hlen
                  rw [show 2201 + (n - 2201) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 2217 < OEIS_A208246_H1.wC_138.length := by
                  change n - 2217 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 2217 _ OEIS_A208246_H1.checkC_138 (n - 2217) hlen
                rw [show 2217 + (n - 2217) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
            · by_cases h_139_140 : n ≤ 2248
              · have hlen : n - 2233 < OEIS_A208246_H1.wC_139.length := by
                  change n - 2233 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 2233 _ OEIS_A208246_H1.checkC_139 (n - 2233) hlen
                rw [show 2233 + (n - 2233) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 2249 < OEIS_A208246_H1.wC_140.length := by
                  change n - 2249 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 2249 _ OEIS_A208246_H1.checkC_140 (n - 2249) hlen
                rw [show 2249 + (n - 2249) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
    · by_cases h_141_186 : n ≤ 2632
      · by_cases h_141_163 : n ≤ 2456
        · by_cases h_141_152 : n ≤ 2360
          · by_cases h_141_146 : n ≤ 2312
            · by_cases h_141_143 : n ≤ 2296
              · by_cases h_141_142 : n ≤ 2280
                · have hlen : n - 2265 < OEIS_A208246_H1.wC_141.length := by
                    change n - 2265 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 2265 _ OEIS_A208246_H1.checkC_141 (n - 2265) hlen
                  rw [show 2265 + (n - 2265) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
                · have hlen : n - 2281 < OEIS_A208246_H1.wC_142.length := by
                    change n - 2281 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 2281 _ OEIS_A208246_H1.checkC_142 (n - 2281) hlen
                  rw [show 2281 + (n - 2281) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 2297 < OEIS_A208246_H1.wC_143.length := by
                  change n - 2297 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 2297 _ OEIS_A208246_H1.checkC_143 (n - 2297) hlen
                rw [show 2297 + (n - 2297) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
            · by_cases h_144_146 : n ≤ 2344
              · by_cases h_144_145 : n ≤ 2328
                · have hlen : n - 2313 < OEIS_A208246_H1.wC_144.length := by
                    change n - 2313 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 2313 _ OEIS_A208246_H1.checkC_144 (n - 2313) hlen
                  rw [show 2313 + (n - 2313) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
                · have hlen : n - 2329 < OEIS_A208246_H1.wC_145.length := by
                    change n - 2329 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 2329 _ OEIS_A208246_H1.checkC_145 (n - 2329) hlen
                  rw [show 2329 + (n - 2329) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 2345 < OEIS_A208246_H1.wC_146.length := by
                  change n - 2345 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 2345 _ OEIS_A208246_H1.checkC_146 (n - 2345) hlen
                rw [show 2345 + (n - 2345) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
          · by_cases h_147_152 : n ≤ 2408
            · by_cases h_147_149 : n ≤ 2392
              · by_cases h_147_148 : n ≤ 2376
                · have hlen : n - 2361 < OEIS_A208246_H1.wC_147.length := by
                    change n - 2361 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 2361 _ OEIS_A208246_H1.checkC_147 (n - 2361) hlen
                  rw [show 2361 + (n - 2361) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
                · have hlen : n - 2377 < OEIS_A208246_H1.wC_148.length := by
                    change n - 2377 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 2377 _ OEIS_A208246_H1.checkC_148 (n - 2377) hlen
                  rw [show 2377 + (n - 2377) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 2393 < OEIS_A208246_H1.wC_149.length := by
                  change n - 2393 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 2393 _ OEIS_A208246_H1.checkC_149 (n - 2393) hlen
                rw [show 2393 + (n - 2393) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
            · by_cases h_150_152 : n ≤ 2440
              · by_cases h_150_151 : n ≤ 2424
                · have hlen : n - 2409 < OEIS_A208246_H1.wC_150.length := by
                    change n - 2409 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 2409 _ OEIS_A208246_H1.checkC_150 (n - 2409) hlen
                  rw [show 2409 + (n - 2409) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
                · have hlen : n - 2425 < OEIS_A208246_H1.wC_151.length := by
                    change n - 2425 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 2425 _ OEIS_A208246_H1.checkC_151 (n - 2425) hlen
                  rw [show 2425 + (n - 2425) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 2441 < OEIS_A208246_H1.wC_152.length := by
                  change n - 2441 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 2441 _ OEIS_A208246_H1.checkC_152 (n - 2441) hlen
                rw [show 2441 + (n - 2441) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
        · by_cases h_153_163 : n ≤ 2552
          · by_cases h_153_158 : n ≤ 2504
            · by_cases h_153_155 : n ≤ 2488
              · by_cases h_153_154 : n ≤ 2472
                · have hlen : n - 2457 < OEIS_A208246_H1.wC_153.length := by
                    change n - 2457 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 2457 _ OEIS_A208246_H1.checkC_153 (n - 2457) hlen
                  rw [show 2457 + (n - 2457) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
                · have hlen : n - 2473 < OEIS_A208246_H1.wC_154.length := by
                    change n - 2473 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 2473 _ OEIS_A208246_H1.checkC_154 (n - 2473) hlen
                  rw [show 2473 + (n - 2473) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 2489 < OEIS_A208246_H1.wC_155.length := by
                  change n - 2489 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 2489 _ OEIS_A208246_H1.checkC_155 (n - 2489) hlen
                rw [show 2489 + (n - 2489) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
            · by_cases h_156_158 : n ≤ 2536
              · by_cases h_156_157 : n ≤ 2520
                · have hlen : n - 2505 < OEIS_A208246_H1.wC_156.length := by
                    change n - 2505 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 2505 _ OEIS_A208246_H1.checkC_156 (n - 2505) hlen
                  rw [show 2505 + (n - 2505) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
                · have hlen : n - 2521 < OEIS_A208246_H1.wC_157.length := by
                    change n - 2521 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 2521 _ OEIS_A208246_H1.checkC_157 (n - 2521) hlen
                  rw [show 2521 + (n - 2521) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 2537 < OEIS_A208246_H1.wC_158.length := by
                  change n - 2537 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 2537 _ OEIS_A208246_H1.checkC_158 (n - 2537) hlen
                rw [show 2537 + (n - 2537) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
          · by_cases h_159_163 : n ≤ 2600
            · by_cases h_159_161 : n ≤ 2584
              · by_cases h_159_160 : n ≤ 2568
                · have hlen : n - 2553 < OEIS_A208246_H1.wC_159.length := by
                    change n - 2553 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 2553 _ OEIS_A208246_H1.checkC_159 (n - 2553) hlen
                  rw [show 2553 + (n - 2553) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
                · have hlen : n - 2569 < OEIS_A208246_H1.wC_160.length := by
                    change n - 2569 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 2569 _ OEIS_A208246_H1.checkC_160 (n - 2569) hlen
                  rw [show 2569 + (n - 2569) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 2585 < OEIS_A208246_H1.wC_161.length := by
                  change n - 2585 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 2585 _ OEIS_A208246_H1.checkC_161 (n - 2585) hlen
                rw [show 2585 + (n - 2585) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
            · by_cases h_162_163 : n ≤ 2616
              · have hlen : n - 2601 < OEIS_A208246_H1.wC_162.length := by
                  change n - 2601 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 2601 _ OEIS_A208246_H1.checkC_162 (n - 2601) hlen
                rw [show 2601 + (n - 2601) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 2617 < OEIS_A208246_H1.wC_163.length := by
                  change n - 2617 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 2617 _ OEIS_A208246_H1.checkC_163 (n - 2617) hlen
                rw [show 2617 + (n - 2617) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
      · by_cases h_164_186 : n ≤ 2824
        · by_cases h_164_175 : n ≤ 2728
          · by_cases h_164_169 : n ≤ 2680
            · by_cases h_164_166 : n ≤ 2664
              · by_cases h_164_165 : n ≤ 2648
                · have hlen : n - 2633 < OEIS_A208246_H1.wC_164.length := by
                    change n - 2633 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 2633 _ OEIS_A208246_H1.checkC_164 (n - 2633) hlen
                  rw [show 2633 + (n - 2633) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
                · have hlen : n - 2649 < OEIS_A208246_H1.wC_165.length := by
                    change n - 2649 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 2649 _ OEIS_A208246_H1.checkC_165 (n - 2649) hlen
                  rw [show 2649 + (n - 2649) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 2665 < OEIS_A208246_H1.wC_166.length := by
                  change n - 2665 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 2665 _ OEIS_A208246_H1.checkC_166 (n - 2665) hlen
                rw [show 2665 + (n - 2665) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
            · by_cases h_167_169 : n ≤ 2712
              · by_cases h_167_168 : n ≤ 2696
                · have hlen : n - 2681 < OEIS_A208246_H1.wC_167.length := by
                    change n - 2681 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 2681 _ OEIS_A208246_H1.checkC_167 (n - 2681) hlen
                  rw [show 2681 + (n - 2681) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
                · have hlen : n - 2697 < OEIS_A208246_H1.wC_168.length := by
                    change n - 2697 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 2697 _ OEIS_A208246_H1.checkC_168 (n - 2697) hlen
                  rw [show 2697 + (n - 2697) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 2713 < OEIS_A208246_H1.wC_169.length := by
                  change n - 2713 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 2713 _ OEIS_A208246_H1.checkC_169 (n - 2713) hlen
                rw [show 2713 + (n - 2713) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
          · by_cases h_170_175 : n ≤ 2776
            · by_cases h_170_172 : n ≤ 2760
              · by_cases h_170_171 : n ≤ 2744
                · have hlen : n - 2729 < OEIS_A208246_H1.wC_170.length := by
                    change n - 2729 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 2729 _ OEIS_A208246_H1.checkC_170 (n - 2729) hlen
                  rw [show 2729 + (n - 2729) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
                · have hlen : n - 2745 < OEIS_A208246_H1.wC_171.length := by
                    change n - 2745 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 2745 _ OEIS_A208246_H1.checkC_171 (n - 2745) hlen
                  rw [show 2745 + (n - 2745) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 2761 < OEIS_A208246_H1.wC_172.length := by
                  change n - 2761 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 2761 _ OEIS_A208246_H1.checkC_172 (n - 2761) hlen
                rw [show 2761 + (n - 2761) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
            · by_cases h_173_175 : n ≤ 2808
              · by_cases h_173_174 : n ≤ 2792
                · have hlen : n - 2777 < OEIS_A208246_H1.wC_173.length := by
                    change n - 2777 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 2777 _ OEIS_A208246_H1.checkC_173 (n - 2777) hlen
                  rw [show 2777 + (n - 2777) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
                · have hlen : n - 2793 < OEIS_A208246_H1.wC_174.length := by
                    change n - 2793 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 2793 _ OEIS_A208246_H1.checkC_174 (n - 2793) hlen
                  rw [show 2793 + (n - 2793) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 2809 < OEIS_A208246_H1.wC_175.length := by
                  change n - 2809 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 2809 _ OEIS_A208246_H1.checkC_175 (n - 2809) hlen
                rw [show 2809 + (n - 2809) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
        · by_cases h_176_186 : n ≤ 2920
          · by_cases h_176_181 : n ≤ 2872
            · by_cases h_176_178 : n ≤ 2856
              · by_cases h_176_177 : n ≤ 2840
                · have hlen : n - 2825 < OEIS_A208246_H1.wC_176.length := by
                    change n - 2825 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 2825 _ OEIS_A208246_H1.checkC_176 (n - 2825) hlen
                  rw [show 2825 + (n - 2825) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
                · have hlen : n - 2841 < OEIS_A208246_H1.wC_177.length := by
                    change n - 2841 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 2841 _ OEIS_A208246_H1.checkC_177 (n - 2841) hlen
                  rw [show 2841 + (n - 2841) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 2857 < OEIS_A208246_H1.wC_178.length := by
                  change n - 2857 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 2857 _ OEIS_A208246_H1.checkC_178 (n - 2857) hlen
                rw [show 2857 + (n - 2857) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
            · by_cases h_179_181 : n ≤ 2904
              · by_cases h_179_180 : n ≤ 2888
                · have hlen : n - 2873 < OEIS_A208246_H1.wC_179.length := by
                    change n - 2873 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 2873 _ OEIS_A208246_H1.checkC_179 (n - 2873) hlen
                  rw [show 2873 + (n - 2873) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
                · have hlen : n - 2889 < OEIS_A208246_H1.wC_180.length := by
                    change n - 2889 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 2889 _ OEIS_A208246_H1.checkC_180 (n - 2889) hlen
                  rw [show 2889 + (n - 2889) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 2905 < OEIS_A208246_H1.wC_181.length := by
                  change n - 2905 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 2905 _ OEIS_A208246_H1.checkC_181 (n - 2905) hlen
                rw [show 2905 + (n - 2905) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
          · by_cases h_182_186 : n ≤ 2968
            · by_cases h_182_184 : n ≤ 2952
              · by_cases h_182_183 : n ≤ 2936
                · have hlen : n - 2921 < OEIS_A208246_H1.wC_182.length := by
                    change n - 2921 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 2921 _ OEIS_A208246_H1.checkC_182 (n - 2921) hlen
                  rw [show 2921 + (n - 2921) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
                · have hlen : n - 2937 < OEIS_A208246_H1.wC_183.length := by
                    change n - 2937 < 16; omega
                  have hchk := OEIS_A208246_H1.checkWitBlk_sound 2937 _ OEIS_A208246_H1.checkC_183 (n - 2937) hlen
                  rw [show 2937 + (n - 2937) = n by omega] at hchk
                  exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 2953 < OEIS_A208246_H1.wC_184.length := by
                  change n - 2953 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 2953 _ OEIS_A208246_H1.checkC_184 (n - 2953) hlen
                rw [show 2953 + (n - 2953) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
            · by_cases h_185_186 : n ≤ 2984
              · have hlen : n - 2969 < OEIS_A208246_H1.wC_185.length := by
                  change n - 2969 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 2969 _ OEIS_A208246_H1.checkC_185 (n - 2969) hlen
                rw [show 2969 + (n - 2969) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
              · have hlen : n - 2985 < OEIS_A208246_H1.wC_186.length := by
                  change n - 2985 < 16; omega
                have hchk := OEIS_A208246_H1.checkWitBlk_sound 2985 _ OEIS_A208246_H1.checkC_186 (n - 2985) hlen
                rw [show 2985 + (n - 2985) = n by omega] at hchk
                exact OEIS_A208246_H1.checkWit_sound hchk
