import OMAStatements.S_oeis_a003679
import Mathlib

/-!
# Reduction of A003679: the finite window split off from the open tail

`NotSum3` is the set of numbers that are *not* a sum of three pentagonal numbers
`pent k = k(3k-1)/2` (`k ≥ 0`, repeats and `0` allowed).  Guy's conjecture, as recorded in the
OEIS entry, is that this set has exactly 210 elements and that its largest element is 33066.

`pent 149 = 33227 > 33066`, so a representation of a number `n ≤ 33066` as a sum of three
pentagonal numbers can only use the 149 values `pent 0, …, pent 148`: this is what makes the
window `[0, 33066]` a **finite** object, checked by computer and not by mathematics.  That is `H1`.

`H2` is the remaining **open** assertion of Guy (every `n > 33066` is a sum of three pentagonal
numbers), stated so that `H1` and `H2` together give the platform statement verbatim.

Neither half is taken as an axiom: `main` is the (proved) bridge `H1 → H2 → main`.

Credit: @cappuch
-/

namespace OMA.R_oeis_a003679_R1

open OMA.S_oeis_a003679

/-- The numbers below 33067 that are **not** a sum of three pentagonal numbers, as computed by
brute force over the 149 pentagonal numbers `pent 0, …, pent 148`. -/
private def window : Finset ℕ :=
  (Finset.range 33067).filter fun n =>
    ¬ ∃ a ∈ Finset.range 149, ∃ b ∈ Finset.range 149, ∃ c ∈ Finset.range 149,
      n = pent a + pent b + pent c

/-- **Finite half (decidable).** In the window the exception set has 210 members, contains 33066,
and every one of its members is at most 33066. -/
def H1 : Prop :=
  window.card = 210 ∧ 33066 ∈ window ∧ ∀ n ∈ window, n ≤ 33066

/-- **Open half (Guy).** Every `n > 33066` is a sum of three pentagonal numbers. -/
def H2 : Prop := ∀ n : ℕ, 33066 < n → ∃ a b c : ℕ, n = pent a + pent b + pent c

/-- `pent` is monotone on `ℕ`. -/
private lemma pent_mono : Monotone pent := by
  intro k l hkl
  unfold pent
  exact Nat.div_le_div_right (Nat.mul_le_mul hkl (by omega))

/-- `pent 149` already exceeds the top of the window. -/
private lemma pent_149 : pent 149 = 33227 := by unfold pent; norm_num

/-- Inside the window, a representation as three pentagonal numbers uses indices below 149. -/
private lemma idx_lt {n a b c : ℕ} (hn : n ≤ 33066) (h : n = pent a + pent b + pent c) :
    a < 149 ∧ b < 149 ∧ c < 149 := by
  have ha : pent a ≤ n := by omega
  have hb : pent b ≤ n := by omega
  have hc : pent c ≤ n := by omega
  refine ⟨?_, ?_, ?_⟩ <;> by_contra hlt <;> push Not at hlt
  · have h1 : pent 149 ≤ pent a := pent_mono hlt
    rw [pent_149] at h1; omega
  · have h1 : pent 149 ≤ pent b := pent_mono hlt
    rw [pent_149] at h1; omega
  · have h1 : pent 149 ≤ pent c := pent_mono hlt
    rw [pent_149] at h1; omega

/-- The window agrees with `NotSum3` on `[0, 33066]`. -/
private lemma mem_window {n : ℕ} (hn : n ≤ 33066) : n ∈ window ↔ n ∈ NotSum3 := by
  have hw : (n ∈ window) ↔ (n < 33067 ∧ ¬ ∃ a ∈ Finset.range 149, ∃ b ∈ Finset.range 149,
      ∃ c ∈ Finset.range 149, n = pent a + pent b + pent c) := by
    unfold window
    simp only [Finset.mem_filter, Finset.mem_range]
  have hn3 : (n ∈ NotSum3) ↔ ¬ ∃ a b c : ℕ, n = pent a + pent b + pent c := Iff.rfl
  rw [hw, hn3]
  constructor
  · rintro ⟨-, h⟩ ⟨a, b, c, habc⟩
    obtain ⟨ha, hb, hc⟩ := idx_lt hn habc
    exact h ⟨a, Finset.mem_range.mpr ha, b, Finset.mem_range.mpr hb,
      c, Finset.mem_range.mpr hc, habc⟩
  · intro h
    refine ⟨by omega, ?_⟩
    rintro ⟨a, ha, b, hb, c, hc, habc⟩
    exact h ⟨a, b, c, habc⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a003679.main := by
  intro ⟨hcard, hmem, hmax⟩ h2
  have hle_of : ∀ n, n ∈ NotSum3 → n ≤ 33066 := by
    intro n hn
    by_contra h
    exact hn (h2 n (by omega))
  have hset : NotSum3 = (window : Set ℕ) := by
    ext n
    rw [Finset.mem_coe]
    exact ⟨fun hn => (mem_window (hle_of n hn)).mpr hn,
      fun hn => (mem_window (hmax n hn)).mp hn⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hset, Set.ncard_coe_finset]; exact hcard
  · rw [hset]; exact window.finite_toSet
  · rw [hset, Finset.mem_coe]; exact hmem
  · intro n hn
    rw [hset, Finset.mem_coe] at hn
    exact hmax n hn

end OMA.R_oeis_a003679_R1
