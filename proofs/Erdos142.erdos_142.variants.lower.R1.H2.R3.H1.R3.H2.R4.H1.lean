import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R4
import Mathlib

/-!
# A popular nonzero difference in `ZMod p` (step `H1`)

For a prime `p ≥ 5` and `A ⊆ ZMod p` with `|A| ≥ 2` there is `d₁ ≠ 0` with
`|A| (|A| - 1) ≤ p r(d₁)`, `r(d) = |{x ∈ A : x + d ∈ A}|`, and
`(|A| (|A| - 1))² ≤ p |A| ∑_h |{x ∈ A : x + d₁ ∈ A, x + h ∈ A}|`.

Proof. `∑_d r(d) = |A|²` and `r(0) = |A|`, so the `p - 1` nonzero `d` have `∑ r(d) = |A| (|A| - 1)`; take
`d₁ ≠ 0` with `r(d₁)` maximal. The sum over `h` equals `r(d₁) |A|` (for fixed `x`, `h ↦ x + h` is a bijection),
so the second inequality follows from the first.
-/

namespace E142PopDiff

open Finset

variable {p : ℕ} [Fact p.Prime]

lemma card_shift (A : Finset (ZMod p)) (x : ZMod p) :
    (univ.filter (fun h : ZMod p => x + h ∈ A)).card = A.card := by
  refine card_bij (fun h _ => x + h) ?_ ?_ ?_
  · intro h hh
    exact (mem_filter.mp hh).2
  · intro h₁ _ h₂ _ heq
    exact add_left_cancel heq
  · intro a ha
    have e : x + (a - x) = a := by ring
    exact ⟨a - x, mem_filter.mpr ⟨mem_univ _, e.symm ▸ ha⟩, e⟩

/-- The number of representations of `d` as a difference of two elements of `A`. -/
def rep (A : Finset (ZMod p)) (d : ZMod p) : ℕ := (A.filter (fun x => x + d ∈ A)).card

lemma sum_rep (A : Finset (ZMod p)) : ∑ d : ZMod p, rep A d = A.card * A.card := by
  simp only [rep, card_filter]
  rw [sum_comm]
  calc ∑ x ∈ A, ∑ d : ZMod p, (if x + d ∈ A then 1 else 0) = ∑ _x ∈ A, A.card := by
        refine sum_congr rfl fun x _ => ?_
        rw [← card_filter, card_shift]
    _ = A.card * A.card := by rw [sum_const, smul_eq_mul]

lemma sum_tri (A : Finset (ZMod p)) (d : ZMod p) :
    ∑ h : ZMod p, (A.filter (fun x => x + d ∈ A ∧ x + h ∈ A)).card = rep A d * A.card := by
  simp only [rep, card_filter]
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x + d ∈ A
  · simp only [hx, true_and, ↓reduceIte, one_mul]
    rw [← card_filter, card_shift]
  · simp [hx]

theorem h1_main : ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ A : Finset (ZMod p), 2 ≤ A.card →
    ∃ d₁ : ZMod p, d₁ ≠ 0 ∧
      A.card * (A.card - 1) ≤ p * (A.filter (fun x => x + d₁ ∈ A)).card ∧
      (A.card * (A.card - 1)) ^ 2 ≤
        p * A.card * ∑ h : ZMod p, (A.filter (fun x => x + d₁ ∈ A ∧ x + h ∈ A)).card := by
  intro p _ _ A _
  have hne : ((univ : Finset (ZMod p)).erase 0).Nonempty :=
    ⟨1, mem_erase.mpr ⟨one_ne_zero, mem_univ _⟩⟩
  obtain ⟨d₁, hd₁, hmax⟩ := ((univ : Finset (ZMod p)).erase 0).exists_max_image (rep A) hne
  have hd₁0 : d₁ ≠ 0 := (mem_erase.mp hd₁).1
  have hcard : ((univ : Finset (ZMod p)).erase 0).card = p - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
  have hsum0 : rep A 0 + ∑ d ∈ (univ : Finset (ZMod p)).erase 0, rep A d = A.card * A.card := by
    rw [add_sum_erase _ _ (mem_univ _), sum_rep]
  have hrep0 : rep A 0 = A.card := by simp [rep]
  have hle : ∑ d ∈ (univ : Finset (ZMod p)).erase 0, rep A d ≤ (p - 1) * rep A d₁ := by
    calc ∑ d ∈ (univ : Finset (ZMod p)).erase 0, rep A d
        ≤ ∑ _d ∈ (univ : Finset (ZMod p)).erase 0, rep A d₁ := sum_le_sum hmax
      _ = (p - 1) * rep A d₁ := by rw [sum_const, smul_eq_mul, hcard]
  have hfirst : A.card * (A.card - 1) ≤ p * rep A d₁ := by
    have h1 : A.card * (A.card - 1) = A.card * A.card - A.card := by
      rw [Nat.mul_sub, mul_one]
    have h2 : (p - 1) * rep A d₁ ≤ p * rep A d₁ := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    omega
  refine ⟨d₁, hd₁0, hfirst, ?_⟩
  rw [sum_tri]
  have h3 : A.card - 1 ≤ A.card := Nat.sub_le _ _
  calc (A.card * (A.card - 1)) ^ 2 = (A.card * (A.card - 1)) * (A.card * (A.card - 1)) := sq _
    _ ≤ (A.card * A.card) * (p * rep A d₁) := Nat.mul_le_mul (Nat.mul_le_mul_left _ h3) hfirst
    _ = p * A.card * (rep A d₁ * A.card) := by ring

end E142PopDiff

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R4.H1 :=
  E142PopDiff.h1_main
