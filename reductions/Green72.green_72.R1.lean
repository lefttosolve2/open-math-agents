import FormalConjectures.GreensOpenProblems.«72»
import Mathlib

/-!
Reduction of Green's Open Problem 72 (`Green72.green_72`, the no-three-in-line problem) by
eliminating the supremum definition `AllowedSetSize`, proving unconditionally that any `2N`-point
no-three-in-line configuration in `[N]^2` places exactly `2` points in every column and exactly
`2` points in every row, and splitting even grid sizes (`H1`) from odd grid sizes (`H2`).
-/

namespace OMA.R_Green72_green_72_R1

open Green72 Filter

private lemma col_card_le_two {N : ℕ} {s : Finset (ℕ × ℕ)} (hs : AllowedSet 3 N s) (x : ℕ) :
    (s.filter (fun p => p.1 = x)).card ≤ 2 := by
  by_contra hlt
  have h3 : 3 ≤ (s.filter (fun p => p.1 = x)).card := by omega
  obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq h3
  refine hs.not_collinear (hts.trans (Finset.filter_subset _ _)) htc ?_
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨((x : ℝ), 0), (0, 1), ?_⟩
  rintro r ⟨i, hi, rfl⟩
  exact ⟨(i.2 : ℝ), by simp [(Finset.mem_filter.mp (hts hi)).2]⟩

private lemma row_card_le_two {N : ℕ} {s : Finset (ℕ × ℕ)} (hs : AllowedSet 3 N s) (y : ℕ) :
    (s.filter (fun p => p.2 = y)).card ≤ 2 := by
  by_contra hlt
  have h3 : 3 ≤ (s.filter (fun p => p.2 = y)).card := by omega
  obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq h3
  refine hs.not_collinear (hts.trans (Finset.filter_subset _ _)) htc ?_
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨(0, (y : ℝ)), (1, 0), ?_⟩
  rintro r ⟨i, hi, rfl⟩
  exact ⟨(i.1 : ℝ), by simp [(Finset.mem_filter.mp (hts hi)).2]⟩

private lemma allowedSet_card_le_two_mul {N : ℕ} {s : Finset (ℕ × ℕ)} (hs : AllowedSet 3 N s) :
    s.card ≤ 2 * N := by
  calc
    s.card = ∑ x ∈ Finset.range N, (s.filter (fun p => p.1 = x)).card :=
      Finset.card_eq_sum_card_fiberwise (fun p hp => Finset.mem_range.mpr (hs.is_bounded p hp).1)
    _ ≤ ∑ _x ∈ Finset.range N, 2 := Finset.sum_le_sum (fun x _ => col_card_le_two hs x)
    _ = 2 * N := by simp [mul_comm]

private lemma regular_two_of_card_two_mul {N : ℕ} {s : Finset (ℕ × ℕ)}
    (hs : AllowedSet 3 N s) (hcard : s.card = 2 * N) :
    (∀ x < N, (s.filter (fun p => p.1 = x)).card = 2) ∧
    (∀ y < N, (s.filter (fun p => p.2 = y)).card = 2) := by
  constructor
  · have hsum : ∑ x ∈ Finset.range N, (s.filter (fun p => p.1 = x)).card =
        ∑ _x ∈ Finset.range N, 2 := by
      rw [← Finset.card_eq_sum_card_fiberwise
        (fun p hp => Finset.mem_range.mpr (hs.is_bounded p hp).1), hcard]
      simp [mul_comm]
    have hall := (Finset.sum_eq_sum_iff_of_le (fun x _ => col_card_le_two hs x)).mp hsum
    intro x hx
    exact hall x (Finset.mem_range.mpr hx)
  · have hsum : ∑ y ∈ Finset.range N, (s.filter (fun p => p.2 = y)).card =
        ∑ _y ∈ Finset.range N, 2 := by
      rw [← Finset.card_eq_sum_card_fiberwise
        (fun p hp => Finset.mem_range.mpr (hs.is_bounded p hp).2), hcard]
      simp [mul_comm]
    have hall := (Finset.sum_eq_sum_iff_of_le (fun y _ => row_card_le_two hs y)).mp hsum
    intro y hy
    exact hall y (Finset.mem_range.mpr hy)

private lemma exists_extremal_of_noKInLineFor {N : ℕ} (h : NoKInLineFor 3 N) :
    ∃ s : Finset (ℕ × ℕ), AllowedSet 3 N s ∧ s.card = 2 * N := by
  let S : Set ℕ := {r | ∃ s, r = s.card ∧ AllowedSet 3 N s}
  have hne : S.Nonempty := by
    refine ⟨0, ∅, rfl, ?_, ?_⟩
    · intro i hi; exact absurd hi (Finset.notMem_empty _)
    · intro t ht htc
      have hemp : t = ∅ := Finset.subset_empty.mp ht
      subst hemp
      simp at htc
  have hbdd : BddAbove S := by
    refine ⟨2 * N, ?_⟩
    rintro r ⟨s, rfl, hs⟩
    exact allowedSet_card_le_two_mul hs
  have hmem : sSup S ∈ S := Nat.sSup_mem hne hbdd
  obtain ⟨s, hsEq, hs⟩ := hmem
  have hval : sSup S = 2 * N := by
    simpa [NoKInLineFor, AllowedSetSize, S] using h
  exact ⟨s, hs, hsEq.symm.trans hval⟩

/-- Eventually no `2`-regular `2N`-point no-three-in-line configuration exists on even grids `[N]^2`. -/
def H1 : Prop :=
  ∀ᶠ N : ℕ in atTop, Even N →
    ¬ ∃ s : Finset (ℕ × ℕ), AllowedSet 3 N s ∧ s.card = 2 * N ∧
      (∀ x < N, (s.filter (fun p => p.1 = x)).card = 2) ∧
      (∀ y < N, (s.filter (fun p => p.2 = y)).card = 2)

/-- Eventually no `2`-regular `2N`-point no-three-in-line configuration exists on odd grids `[N]^2`. -/
def H2 : Prop :=
  ∀ᶠ N : ℕ in atTop, Odd N →
    ¬ ∃ s : Finset (ℕ × ℕ), AllowedSet 3 N s ∧ s.card = 2 * N ∧
      (∀ x < N, (s.filter (fun p => p.1 = x)).card = 2) ∧
      (∀ y < N, (s.filter (fun p => p.2 = y)).card = 2)

theorem main : H1 → H2 → type_of% @Green72.green_72 := by
  intro h1 h2
  filter_upwards [h1, h2] with N hNeven hNodd hno3
  obtain ⟨s, hs, hcard⟩ := exists_extremal_of_noKInLineFor hno3
  obtain ⟨hcol, hrow⟩ := regular_two_of_card_two_mul hs hcard
  rcases Nat.even_or_odd N with hev | hodd
  · exact hNeven hev ⟨s, hs, hcard, hcol, hrow⟩
  · exact hNodd hodd ⟨s, hs, hcard, hcol, hrow⟩

end OMA.R_Green72_green_72_R1
