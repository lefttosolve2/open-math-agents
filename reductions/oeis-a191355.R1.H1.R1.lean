import OMAReductions.R_oeis_a191355_R1
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Card

namespace A191355Rank

open OMA.S_oeis_a191355

private def P (k : ℕ) : Prop := IsPal k ∧ IsPal (k ^ 3)

private instance (k : ℕ) : Decidable (P k) := by
  unfold P IsPal
  infer_instance

private def Selected (i : ℕ) : Prop := 1 ≤ i ∧ TwoOnes (A069748 i)

private def root (i : ℕ) : ℕ := 10 ^ (i + 1) + 1

private theorem root_digits (i : ℕ) : Nat.digits 10 (root i) = [1] ++ List.replicate i 0 ++ [1] := by
  let l := [1] ++ List.replicate i 0 ++ [1]
  have hv : Nat.ofDigits 10 l = root i := by
    simp only [l, root, Nat.ofDigits_append, Nat.ofDigits_replicate_zero, Nat.ofDigits_singleton,
      List.length_append, List.length_singleton, List.length_replicate, pow_add, pow_one]
    ring
  rw [← hv]
  apply Nat.digits_ofDigits 10 (by decide)
  · intro j hj
    simp only [l, List.mem_append, List.mem_singleton, List.mem_replicate] at hj
    omega
  · intro hn
    simp [l]

private theorem root_cube_digits (i : ℕ) : Nat.digits 10 (root i ^ 3) =
    [1] ++ List.replicate i 0 ++ [3] ++ List.replicate i 0 ++ [3] ++ List.replicate i 0 ++ [1] := by
  let l := [1] ++ List.replicate i 0 ++ [3] ++ List.replicate i 0 ++ [3] ++ List.replicate i 0 ++ [1]
  have hv : Nat.ofDigits 10 l = root i ^ 3 := by
    simp only [l, root, Nat.ofDigits_append, Nat.ofDigits_replicate_zero, Nat.ofDigits_singleton,
      List.length_append, List.length_singleton, List.length_replicate, pow_add, pow_one]
    ring
  rw [← hv]
  apply Nat.digits_ofDigits 10 (by decide)
  · intro j hj
    simp only [l, List.mem_append, List.mem_singleton, List.mem_replicate] at hj
    omega
  · intro hn
    simp [l]

private theorem pattern_exact (k : ℕ) : P k ∧ TwoOnes k ↔ ∃ i : ℕ, k = root i := by
  constructor
  · rintro ⟨⟨hpal, _⟩, htwo⟩
    obtain ⟨hc, hm⟩ := htwo
    have hk : k ≠ 0 := by rintro rfl; simp at hc
    have hne : Nat.digits 10 k ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hk
    have hl := Nat.getLast_digit_ne_zero 10 hk
    have he : (Nat.digits 10 k).getLast hne = 1 :=
      (hm _ (List.getLast_mem hne)).resolve_left hl
    let xs := (Nat.digits 10 k).dropLast
    have hx : xs ++ [1] = Nat.digits 10 k := by
      simpa only [xs, he] using List.dropLast_append_getLast hne
    have hxne : xs ≠ [] := by
      intro hz
      rw [← hx, hz] at hc
      simp at hc
    have hhead : (Nat.digits 10 k).head! = 1 := by
      have h := congrArg (·.head!) hpal
      simpa only [← hx, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.head!_cons] using h.symm
    cases hxs : xs with
    | nil => exact (hxne hxs).elim
    | cons hd mid =>
      have hd' : hd = 1 := by simpa [← hx, hxs] using hhead
      have hl' : Nat.digits 10 k = [1] ++ mid ++ [1] := by simpa [hxs, hd'] using hx.symm
      have hcount : mid.count 1 = 0 := by
        rw [hl'] at hc
        simp [List.count_append] at hc
        omega
      have hmids : mid = List.replicate mid.length 0 := by
        apply List.eq_replicate_length.mpr
        intro j hj
        apply (hm j (by rw [hl']; simp [hj])).resolve_right
        rintro rfl
        exact (List.count_eq_zero.mp hcount) hj
      have he : Nat.digits 10 k = Nat.digits 10 (root mid.length) := by
        rw [hl', root_digits]
        exact congrArg (fun l => [1] ++ l ++ [1]) hmids
      exact ⟨mid.length, by rw [← Nat.ofDigits_digits 10 k, he, Nat.ofDigits_digits]⟩
  · rintro ⟨i, rfl⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · unfold IsPal
      rw [root_digits]
      simp [List.reverse_append]
    · unfold IsPal
      rw [root_cube_digits]
      simp [List.reverse_append, List.append_assoc]
    · unfold TwoOnes
      rw [root_digits]
      constructor
      · simp [List.count_append, List.count_replicate]
      · intro j hj
        simp only [List.mem_append, List.mem_singleton, List.mem_replicate] at hj
        omega

private theorem root_strict : StrictMono root := by
  intro i j hij
  unfold root
  have h := Nat.pow_lt_pow_right (by decide : 1 < 10) (Nat.succ_lt_succ hij)
  omega

private def rank (i : ℕ) : ℕ := Nat.count P (root i) + 1

private theorem rank_eq_a
    (pattern : ∀ k : ℕ, P k ∧ TwoOnes k ↔ ∃ i : ℕ, k = root i) (i : ℕ) :
    a (i + 1) = rank i := by
  classical
  have root_ok (j : ℕ) := (pattern (root j)).2 ⟨j, rfl⟩
  have hp : (Set.ofPred P).Infinite :=
    (Set.infinite_range_of_injective root_strict.injective).mono (by
      rintro _ ⟨j, rfl⟩
      exact (root_ok j).1)
  have rank_strict : StrictMono rank := by
    intro j k hjk
    exact Nat.succ_lt_succ (Nat.count_strict_mono (root_ok j).1 (root_strict hjk))
  have rank_selected (j : ℕ) : Selected (rank j) := by
    refine ⟨by unfold rank; omega, ?_⟩
    change TwoOnes (Nat.nth P (Nat.count P (root j) + 1 - 1))
    rw [Nat.add_sub_cancel, Nat.nth_count (root_ok j).1]
    exact (root_ok j).2
  have rank_surj (m : ℕ) (hm : Selected m) : ∃ j, rank j = m := by
    have hPm : P (Nat.nth P (m - 1)) := Nat.nth_mem_of_infinite hp _
    obtain ⟨j, hj⟩ := (pattern _).1 ⟨hPm, hm.2⟩
    have hcount := Nat.count_nth_of_infinite hp (m - 1)
    rw [hj] at hcount
    refine ⟨j, ?_⟩
    unfold rank
    have hpos := hm.1
    omega
  have hsets : ((Finset.range (rank i)).filter Selected) = (Finset.range i).image rank := by
    ext m
    constructor
    · intro hm
      obtain ⟨hlt, hs⟩ := Finset.mem_filter.mp hm
      obtain ⟨j, rfl⟩ := rank_surj m hs
      exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr
        (rank_strict.lt_iff_lt.mp (Finset.mem_range.mp hlt)), rfl⟩
    · intro hm
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (rank_strict (Finset.mem_range.mp hj)),
        rank_selected j⟩
  have hcount : Nat.count Selected (rank i) = i := by
    rw [Nat.count_eq_card_filter_range, hsets, Finset.card_image_of_injective _ rank_strict.injective,
      Finset.card_range]
  have h := Nat.nth_count (rank_selected i)
  rw [hcount] at h
  change Nat.nth Selected (i + 1 - 1) = rank i
  simpa only [Nat.add_sub_cancel] using h

private theorem not_pal_pow_ten {s : ℕ} (hs : 1 ≤ s) : ¬ IsPal (10 ^ s) := by
  have h := Nat.digits_base_pow_mul (by decide : 1 < 10) (by decide : 0 < 1) (k := s)
  have hd : Nat.digits 10 (10 ^ s) = List.replicate s 0 ++ [1] := by
    simpa using h
  unfold IsPal
  rw [hd, List.reverse_append, List.reverse_singleton, List.reverse_replicate]
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
  intro he
  have hfirst := congrArg (·.head!) he
  simp [List.replicate_succ] at hfirst

private theorem count_gap {span : ℕ} (hs : 1 ≤ span) :
    Nat.count P (10 ^ (span + 1) + 1) = Nat.count P (10 ^ span + 1) +
      ((Finset.Ico (10 ^ span) (10 ^ (span + 1))).filter P).card := by
  let lo := 10 ^ span
  let hi := 10 ^ (span + 1)
  have hPow : lo ≤ hi := Nat.pow_le_pow_right (by decide) (by omega)
  have lower : ¬ P lo := fun h => not_pal_pow_ten hs h.1
  have upper : ¬ P hi := fun h => not_pal_pow_ten (by omega : 1 ≤ span + 1) h.1
  change Nat.count P (hi + 1) = Nat.count P (lo + 1) + _
  rw [Nat.count_succ, Nat.count_succ, if_neg upper, if_neg lower, add_zero, add_zero]
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  have hs : ((Finset.range hi).filter P) = (Finset.range lo).filter P ∪ (Finset.Ico lo hi).filter P := by
    ext k
    by_cases hk : P k
    · simp [Finset.mem_Ico, hk]
      omega
    · simp [hk]
  rw [hs, Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr (by simp; omega)

theorem rank_criteria
    (core : ∀ span : ℕ, 1 ≤ span →
      ((Finset.Ico (10 ^ span) (10 ^ (span + 1))).filter
        (fun k => P k ∧ ¬ (k % 10 = 7 ∨ k % 10 = 9))).card =
          1 + span / 2 - (if span % 3 = 0 then 1 else 0)) : OMA.R_oeis_a191355_R1.H1 := by
  classical
  have eq_rank := rank_eq_a pattern_exact
  constructor
  · have h : Nat.count P 11 = 4 := by decide +kernel
    rw [show (1 : ℕ) = 0 + 1 by rfl, eq_rank]
    exact congrArg (· + 1) h
  · intro span hspan
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show span ≠ 0 by omega)
    let slice := (Finset.Ico (10 ^ (i + 1)) (10 ^ (i + 1 + 1))).filter P
    let overflow := fun k : ℕ => k % 10 = 7 ∨ k % 10 = 9
    let gap := 1 + (i + 1) / 2 - (if (i + 1) % 3 = 0 then 1 else 0)
    have hfil : slice.filter overflow =
        (Finset.Ico (10 ^ (i + 1)) (10 ^ (i + 1 + 1))).filter
          (fun k => IsPal k ∧ IsPal (k ^ 3) ∧ (k % 10 = 7 ∨ k % 10 = 9)) := by
      ext k
      simp only [slice, overflow, Finset.mem_filter, P, and_assoc]
    rw [← hfil]
    change a ((i + 1) + 1) = a (i + 1) + gap + (slice.filter overflow).card
    rw [eq_rank (i + 1), eq_rank i]
    simp only [rank, root]
    rw [count_gap hspan]
    have hsplit := Finset.card_filter_add_card_filter_not (s := slice) (p := overflow)
    have hcore : (slice.filter (fun k => ¬ overflow k)).card = gap := by
      simpa only [slice, overflow, gap, Finset.filter_filter] using core (i + 1) hspan
    rw [hcore] at hsplit
    change Nat.count P (10 ^ (i + 1) + 1) + slice.card + 1 = _
    omega

end A191355Rank

namespace A191355Patterns

private def two (s : ℕ) : ℕ := 10 ^ s + 1
private def three (s : ℕ) : ℕ := 10 ^ s + 10 ^ (s / 2) + 1
private def four (s u : ℕ) : ℕ := 10 ^ s + 10 ^ (s - u) + 10 ^ u + 1

private def inner (s : ℕ) : Finset ℕ :=
  (Finset.Ico 1 ((s + 1) / 2)).filter (fun u => s ≠ 3 * u)

private def candidates (s : ℕ) : Finset ℕ :=
  ({two s} ∪ (if s % 2 = 0 then {three s} else ∅)) ∪ (inner s).image (four s)

theorem mem_candidates {s k : ℕ} : k ∈ candidates s ↔
    k = 10 ^ s + 1 ∨
      (s % 2 = 0 ∧ k = 10 ^ s + 10 ^ (s / 2) + 1) ∨
      ∃ u : ℕ, 1 ≤ u ∧ 2 * u < s ∧ s ≠ 3 * u ∧
        k = 10 ^ s + 10 ^ (s - u) + 10 ^ u + 1 := by
  by_cases hs : s % 2 = 0
  all_goals
    simp [candidates, hs, inner, two, three, four]
    constructor
    all_goals grind

private theorem inner_card (s : ℕ) (hs : 1 ≤ s) : (inner s).card =
    (s + 1) / 2 - 1 - (if s % 3 = 0 then 1 else 0) := by
  let interval := Finset.Ico 1 ((s + 1) / 2)
  by_cases hm : s % 3 = 0
  · have hset : inner s = interval.erase (s / 3) := by
      ext u
      simp only [inner, interval, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase]
      omega
    have hmem : s / 3 ∈ interval := by
      simp only [interval, Finset.mem_Ico]
      omega
    rw [hset, Finset.card_erase_of_mem hmem]
    simp [interval, hm]
  · have hset : inner s = interval := by
      ext u
      simp only [inner, interval, Finset.mem_filter, Finset.mem_Ico]
      omega
    simp [hset, interval, hm]

private theorem four_strict_anti (s : ℕ) : StrictAntiOn (four s) ↑(inner s) := by
  intro u hu v hv huv
  have h_u := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).1).2
  have h_v := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).1).2
  have h1 : 10 ^ (s - v) ≤ 10 ^ (s - u - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 10 ^ v ≤ 10 ^ (s - u - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : 10 ^ (s - u) = (10 ^ (s - u - 1)) * 10 := by
    conv_lhs => rw [show s - u = (s - u - 1) + 1 by omega, pow_succ]
  have hp : 0 < 10 ^ (s - u - 1) := Nat.pow_pos (by decide)
  have hu0 : 0 ≤ 10 ^ u := Nat.zero_le _
  unfold four
  omega

private theorem two_ne_three (s : ℕ) : two s ≠ three s := by
  have hp : 0 < 10 ^ (s / 2) := Nat.pow_pos (by decide)
  unfold two three
  omega

private theorem two_ne_four (s u : ℕ) : two s ≠ four s u := by
  have hp : 0 < 10 ^ u := Nat.pow_pos (by decide)
  have hp' : 0 ≤ 10 ^ (s - u) := Nat.zero_le _
  unfold two four
  omega

private theorem three_ne_four {s u : ℕ} (hu : u ∈ inner s) : three s ≠ four s u := by
  have h_u := (Finset.mem_Ico.mp (Finset.mem_filter.mp hu).1).2
  have h : 10 ^ (s / 2) < 10 ^ (s - u) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hp : 0 ≤ 10 ^ u := Nat.zero_le _
  unfold three four
  omega

theorem card_candidates (s : ℕ) (hs : 1 ≤ s) : (candidates s).card =
    1 + s / 2 - (if s % 3 = 0 then 1 else 0) := by
  let tail := (if s % 2 = 0 then {three s} else ∅ : Finset ℕ)
  have htail : tail.card = if s % 2 = 0 then 1 else 0 := by split_ifs <;> simp [tail, *]
  have h0 : Disjoint ({two s} : Finset ℕ) tail := by
    by_cases hm : s % 2 = 0 <;> simp [tail, hm, two_ne_three]
  have h1 : Disjoint (({two s} : Finset ℕ) ∪ tail) ((inner s).image (four s)) := by
    apply Finset.disjoint_left.mpr
    intro k hk hk'
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hk'
    rcases Finset.mem_union.mp hk with ht | ht
    · exact two_ne_four s u (Finset.mem_singleton.mp ht).symm
    · by_cases hm : s % 2 = 0
      · have ht' : four s u = three s := by simpa [tail, hm] using ht
        exact three_ne_four hu ht'.symm
      · simp [tail, hm] at ht
  change ((({two s} : Finset ℕ) ∪ tail) ∪ (inner s).image (four s)).card = _
  rw [Finset.card_union_of_disjoint h1, Finset.card_union_of_disjoint h0, Finset.card_singleton,
    Finset.card_image_of_injOn (four_strict_anti s).injOn, htail, inner_card s hs]
  split_ifs <;> omega

theorem range_and_units {s k : ℕ} (hs : 1 ≤ s) (hk : k ∈ candidates s) :
    k ∈ Finset.Ico (10 ^ s) (10 ^ (s + 1)) ∧ k % 10 = 1 := by
  have hd (j : ℕ) (hj : 0 < j) : 10 ∣ (10 : ℕ) ^ j := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    exact ⟨10 ^ t, by rw [pow_succ, Nat.mul_comm]⟩
  have hm (j : ℕ) (hj : 10 ∣ j) : (j + 1) % 10 = 1 := by
    rw [Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hj]
  have hp : 0 < 10 ^ s := Nat.pow_pos (by decide)
  have hnext : 10 ^ (s + 1) = 10 ^ s * 10 := pow_succ _ _
  rcases mem_candidates.mp hk with rfl | ⟨heven, rfl⟩ | ⟨u, hu, hsmall, _, rfl⟩
  · refine ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hm _ (hd s hs)⟩
  · have hb : 10 ^ (s / 2) ≤ 10 ^ s := Nat.pow_le_pow_right (by decide) (by omega)
    have hb0 : 0 ≤ 10 ^ (s / 2) := Nat.zero_le _
    refine ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    exact hm _ (dvd_add (hd s hs) (hd (s / 2) (by omega)))
  · have hb : 10 ^ u ≤ 10 ^ s := Nat.pow_le_pow_right (by decide) (by omega)
    have hc : 10 ^ (s - u) ≤ 10 ^ s := Nat.pow_le_pow_right (by decide) (by omega)
    have hb0 : 0 ≤ 10 ^ u := Nat.zero_le _
    have hc0 : 0 ≤ 10 ^ (s - u) := Nat.zero_le _
    refine ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    exact hm _ (dvd_add (dvd_add (hd s hs) (hd (s - u) (by omega))) (hd u hu))

end A191355Patterns

namespace OMA.R_oeis_a191355_R1_H1_R1

open OMA.S_oeis_a191355

private def Core (span k : ℕ) : Prop :=
  k ∈ Finset.Ico (10 ^ span) (10 ^ (span + 1)) ∧
    (IsPal k ∧ IsPal (k ^ 3)) ∧ ¬ (k % 10 = 7 ∨ k % 10 = 9)

theorem core_iff {span k : ℕ} : Core span k ↔
    k ∈ Finset.Ico (10 ^ span) (10 ^ (span + 1)) ∧
      (IsPal k ∧ IsPal (k ^ 3)) ∧ ¬ (k % 10 = 7 ∨ k % 10 = 9) := Iff.rfl

/-- Every non-overflow palindrome with palindromic cube has one of the counted patterns. -/
def H1 : Prop := ∀ span : ℕ, 1 ≤ span → ∀ k, Core span k → k ∈ A191355Patterns.candidates span

/-- Each counted pattern gives a palindrome with palindromic cube. -/
def H2 : Prop := ∀ span : ℕ, 1 ≤ span → ∀ k ∈ A191355Patterns.candidates span,
  IsPal k ∧ IsPal (k ^ 3)

theorem main : H1 → H2 → OMA.R_oeis_a191355_R1.H1 := by
  classical
  intro forward backward
  apply A191355Rank.rank_criteria
  intro span hs
  have hset : ((Finset.Ico (10 ^ span) (10 ^ (span + 1))).filter
        (fun k => A191355Rank.P k ∧ ¬ (k % 10 = 7 ∨ k % 10 = 9))) =
      A191355Patterns.candidates span := by
    ext k
    rw [Finset.mem_filter]
    change Core span k ↔ k ∈ A191355Patterns.candidates span
    refine ⟨forward span hs k, ?_⟩
    intro hk
    obtain ⟨hin, hmod⟩ := A191355Patterns.range_and_units hs hk
    exact ⟨hin, backward span hs k hk, by omega⟩
  rw [hset, A191355Patterns.card_candidates span hs]

end OMA.R_oeis_a191355_R1_H1_R1
