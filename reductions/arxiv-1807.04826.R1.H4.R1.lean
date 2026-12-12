import OMAReductions.R_arxiv_1807_04826_R1
import Mathlib

/-!
# A matching reduction to the sharp intersecting segment conjecture

Credit: @tyagishubham177
Reference: https://arxiv.org/abs/1807.04826 (Conjectures 1.2 and 4.1).

Reserve k units of matching number by covering all points on a
submatching of size nu E - k. Taking k = 1, the conjectured sharp
intersecting bound pays for this whenever twice nu E is at most r.
-/

namespace OMA.R_arxiv_1807_04826_R1_H4_R1

open OMA.S_arxiv_1807_04826

/-- The reduction in matching number works for arbitrary nonempty
edges of size at most r. -/
def H1 : Prop :=
  ∀ (r k : ℕ) (E : Finset (Finset (ℤ × ℤ))), k ≤ nu E →
    (∀ e ∈ E, e.Nonempty ∧ e.card ≤ r) →
    ∃ F ⊆ E, nu F ≤ k ∧ tau E ≤ r * (nu E - k) + tau F

/-- The intersecting estimate, allowing repeated supports. -/
def H2 : Prop :=
  ∀ (r : ℕ) (F : Finset (Finset (ℤ × ℤ))), 5 ≤ r →
    (∀ e ∈ F, IsSeg r e) → nu F ≤ 1 → tau F ≤ (r + 1) / 2

/-- Large matchings and the small segment lengths. -/
def H3 : Prop :=
  ∀ (r : ℕ) (E : Finset (Finset (ℤ × ℤ))), 3 ≤ r →
    (∀ e ∈ E, IsSeg r e) → 2 ≤ nu E →
    (r ≤ 4 ∨ r < 2 * nu E) → tau E ≤ (r - 1) * nu E

theorem main : H1 → H2 → H3 → OMA.R_arxiv_1807_04826_R1.H4 := by
  intro peel sharp rest r E hr seg hnu _
  by_cases large : r ≤ 4 ∨ r < 2 * nu E
  · exact rest r E hr seg hnu large
  have bounds : ∀ e ∈ E, e.Nonempty ∧ e.card ≤ r := by
    intro e he
    obtain ⟨p, d, hd, rfl⟩ := seg e he
    constructor
    · exact ⟨p, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩⟩
    · exact le_trans Finset.card_image_le (by simp)
  obtain ⟨F, sub, few, bound⟩ := peel r 1 E (by omega) bounds
  have small := sharp r F (by omega) (fun e he => seg e (sub he)) few
  have hrle : r ≤ r * nu E := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left r (show 1 ≤ nu E by omega)
  rw [Nat.mul_sub_left_distrib, Nat.mul_one] at bound
  rw [Nat.sub_mul, Nat.one_mul]
  omega

end OMA.R_arxiv_1807_04826_R1_H4_R1
