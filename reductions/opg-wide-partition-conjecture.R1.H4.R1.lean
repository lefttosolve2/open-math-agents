import OMAReductions.R_opg_wide_partition_conjecture_R1
import Mathlib

/-!
A gap between the upper and lower rows allows independent cyclic fillings.
If the lower rows are squarish and have length at most b, fill the upper rows
with starting shifts b, b + 1, and so on. Their entries in the first b columns
then exceed every entry of a lower row. The construction works for arbitrary
numbers of rows and permits a singleton short last row below long upper rows.
-/

namespace OMA.R_opg_wide_partition_conjecture_R1_H4_R1

open OMA.S_opg_wide_partition_conjecture

private lemma mod_eq_self_or_sub {a L : ℕ} (ha : a < 2 * L) :
    (a < L ∧ a % L = a) ∨ (L ≤ a ∧ a % L = a - L) := by
  by_cases h : a < L
  · exact Or.inl ⟨h, Nat.mod_eq_of_lt h⟩
  · right
    have hle : L ≤ a := Nat.le_of_not_lt h
    refine ⟨hle, ?_⟩
    rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by omega)]

private lemma cyclic_row {s L : ℕ} :
    (∀ j < L, (s + j) % L + 1 ∈ Finset.Icc 1 L) ∧
      Set.InjOn (fun j => (s + j) % L + 1) (Set.Iio L) := by
  constructor
  · intro j hj
    rw [Finset.mem_Icc]
    have := Nat.mod_lt (s + j) (by omega : 0 < L)
    omega
  · intro j hj k hk heq
    change j < L at hj
    change k < L at hk
    have hs := Nat.mod_lt s (by omega : 0 < L)
    have hjmod : (s + j) % L = (s % L + j) % L := by rw [Nat.add_mod, Nat.mod_eq_of_lt hj]
    have hkmod : (s + k) % L = (s % L + k) % L := by rw [Nat.add_mod, Nat.mod_eq_of_lt hk]
    change (s + j) % L + 1 = (s + k) % L + 1 at heq
    rw [hjmod, hkmod] at heq
    rcases mod_eq_self_or_sub (a := s % L + j) (by omega : s % L + j < 2 * L) with ⟨_, h₁⟩ | ⟨_, h₁⟩ <;>
      rcases mod_eq_self_or_sub (a := s % L + k) (by omega : s % L + k < 2 * L) with ⟨_, h₂⟩ | ⟨_, h₂⟩ <;>
      omega

private lemma cyclic_column {s t L M j : ℕ} (hst : s < t) (htM : t < M)
    (hML : M ≤ L) (hj : j < M) : (s + j) % L + 1 ≠ (t + j) % M + 1 := by
  intro h
  rcases mod_eq_self_or_sub (a := s + j) (by omega : s + j < 2 * L) with ⟨_, h₁⟩ | ⟨_, h₁⟩ <;>
    rcases mod_eq_self_or_sub (a := t + j) (by omega : t + j < 2 * M) with ⟨_, h₂⟩ | ⟨_, h₂⟩ <;>
    omega

private lemma rowLen_eq_zero_of_ge {m : Multiset ℕ} {i : ℕ} (hi : m.card ≤ i) :
    rowLen m i = 0 := by
  have hl : (sortedParts m).length ≤ i := by simpa [sortedParts] using hi
  simp [rowLen, List.getD_eq_getElem?_getD, List.getElem?_eq_none hl]

private lemma rowLen_antitone {m : Multiset ℕ} {i k : ℕ} (hik : i < k)
    (hk : k < m.card) : rowLen m k ≤ rowLen m i := by
  have hk' : k < (sortedParts m).length := by simpa [sortedParts] using hk
  have hi' : i < (sortedParts m).length := hik.trans hk'
  have hs : (sortedParts m).Pairwise (· ≥ ·) := Multiset.pairwise_sort m (· ≥ ·)
  have h := List.pairwise_iff_getElem.mp hs i k hi' hk' hik
  simpa [rowLen, hi', hk'] using h

private lemma shifted_cyclic_filling {m : Multiset ℕ} {t b : ℕ}
    (hupper : ∀ i < t, 2 * b + t ≤ rowLen m i)
    (hlower : ∀ i, t ≤ i → i < m.card → m.card - t ≤ rowLen m i ∧ rowLen m i ≤ b) :
    IsLatin m := by
  let s (i : ℕ) := if i < t then b + i else i - t
  refine ⟨fun i j => (s i + j) % rowLen m i + 1, fun i => cyclic_row, ?_⟩
  have hlt {i k j : ℕ} (hik : i < k) (hj : j < rowLen m k) :
      (s i + j) % rowLen m i + 1 ≠ (s k + j) % rowLen m k + 1 := by
    have hk : k < m.card := by
      by_contra h
      rw [rowLen_eq_zero_of_ge (by omega)] at hj
      omega
    have hmon := rowLen_antitone hik hk
    by_cases htopk : k < t
    · have htopi : i < t := hik.trans htopk
      have hL := hupper k htopk
      have hshift : b + k < rowLen m k := by omega
      simpa [s, htopi, htopk] using
        (cyclic_column (s := b + i) (t := b + k) (Nat.add_lt_add_left hik b) hshift hmon hj)
    · have htk : t ≤ k := by omega
      obtain ⟨hmin, hmax⟩ := hlower k htk hk
      by_cases htopi : i < t
      · have hL := hupper i htopi
        have hnowrap : b + i + j < rowLen m i := by omega
        have hm := Nat.mod_lt (s k + j) (by omega : 0 < rowLen m k)
        simp only [s, if_pos htopi, Nat.mod_eq_of_lt hnowrap]
        change b + i + j + 1 ≠ (s k + j) % rowLen m k + 1
        omega
      · have hshift : k - t < rowLen m k := by omega
        simpa [s, htopi, htopk] using
          (cyclic_column (s := i - t) (t := k - t) (by omega) hshift hmon hj)
  intro i k j hik hji hjk
  rcases lt_or_gt_of_ne hik with h | h
  · exact hlt h hjk
  · exact (hlt h hji).symm

/-- The residual shapes with exactly four distinct row lengths. -/
def H1 : Prop :=
  ∀ (n : ℕ) (lam : Nat.Partition n), IsWide lam.parts → lam.parts.toFinset.card = 4 →
    (∃ p ∈ lam.parts, p < lam.parts.card) →
    (¬ ∃ t b : ℕ, (∀ i < t, 2 * b + t ≤ rowLen lam.parts i) ∧
      (∀ i, t ≤ i → i < lam.parts.card →
        lam.parts.card - t ≤ rowLen lam.parts i ∧ rowLen lam.parts i ≤ b)) →
    IsLatin lam.parts

/-- The residual shapes with at least five distinct row lengths. -/
def H2 : Prop :=
  ∀ (n : ℕ) (lam : Nat.Partition n), IsWide lam.parts → 5 ≤ lam.parts.toFinset.card →
    (∃ p ∈ lam.parts, p < lam.parts.card) →
    (¬ ∃ t b : ℕ, (∀ i < t, 2 * b + t ≤ rowLen lam.parts i) ∧
      (∀ i, t ≤ i → i < lam.parts.card →
        lam.parts.card - t ≤ rowLen lam.parts i ∧ rowLen lam.parts i ≤ b)) →
    IsLatin lam.parts

theorem main : H1 → H2 → OMA.R_opg_wide_partition_conjecture_R1.H4 := by
  intro h1 h2 n lam hw hfour hshort
  by_cases hgap : ∃ t b : ℕ, (∀ i < t, 2 * b + t ≤ rowLen lam.parts i) ∧
      (∀ i, t ≤ i → i < lam.parts.card →
        lam.parts.card - t ≤ rowLen lam.parts i ∧ rowLen lam.parts i ≤ b)
  · obtain ⟨t, b, hu, hl⟩ := hgap
    exact shifted_cyclic_filling hu hl
  · by_cases h : lam.parts.toFinset.card = 4
    · exact h1 n lam hw h hshort hgap
    · exact h2 n lam hw (by omega) hshort hgap

end OMA.R_opg_wide_partition_conjecture_R1_H4_R1
