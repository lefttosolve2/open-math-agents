import OMAReductions.R_arxiv_2604_14639_R1_H3_R3_H2_R1
import Mathlib

/-!
# Two candidates and the arithmetic of a tie

Credit: @tyagishubham177
Source: https://arxiv.org/abs/2604.14639, Conjecture 1.1(c)
Related: https://isitsolved.com/journal/2611.00225/a-tie-congruence-and-all-exponent-peak-certificates-for

Let k be the floor of a(m+1)/(2a+1). The proposed two-candidate
localization leaves only a tie between k and k+1. The full
denominator divisibility gives a separate finite arithmetic test.
-/

namespace OMA.R_arxiv_2604_14639_R1_H3_R3_H2_R1_H2_R1

open Finset OMA.S_arxiv_2604_14639

/-- The denominator increment absorbs the entire new weight power. -/
def H1 : Prop :=
  ∀ m l a k : ℕ, x m l a k = x m l a (k+1) →
    (a^l)^(k+1) ∣
      (∑ i ∈ range (k+1+1), ((k+1).choose i * a^i)^l) -
      (∑ i ∈ range (k+1), (k.choose i * a^i)^l)

/-- Strict localization and the narrower transition for powers at least two. -/
def H2 : Prop :=
  ∀ l a m : ℕ, 0 < l → 0 < a → 5 ≤ m →
    let k := (a * (m+1)) / (2*a+1)
    0 < k ∧ k+1 < m ∧
    (∀ s : ℕ, s < k → x m l a s < x m l a k) ∧
    (∀ s : ℕ, k+1 < s → s < m → x m l a s < x m l a (k+1)) ∧
    (x m l a k = x m l a (k+1) → 2*(k+1) ≤ m ∧
      (2 ≤ l → (2*a+1)*(k+1) ≤ a*(m+1)+a))

/-- Small transition indices, small powers, even weights and high powers. -/
def H3 : Prop :=
  ∀ l a m k : ℕ, 0 < l → 0 < a → 5 ≤ m → k = (a*(m+1))/(2*a+1) →
    2*(k+1) ≤ m → (2 ≤ l → (2*a+1)*(k+1) ≤ a*(m+1)+a) →
    (k+1 ≤ 5000 ∨ l ≤ 2 ∨ Even a ∨ 8*(k+1) ≤ l ∨ (1 < a ∧ 2*(k+1) ≤ l)) →
    (a^l)^(k+1) ∣
      (∑ i ∈ range (k+1+1), ((k+1).choose i * a^i)^l) -
      (∑ i ∈ range (k+1), (k.choose i * a^i)^l) →
    x m l a k ≠ x m l a (k+1)

/-- One comparison per row in the remaining odd-weight range. -/
def H4 : Prop :=
  ∀ l a m k : ℕ, 2 < l → 0 < a → Odd a → 5000 < k+1 →
    l < 8*(k+1) → (1 < a → l < 2*(k+1)) →
    k = (a*(m+1))/(2*a+1) → 2*(k+1) ≤ m → (2*a+1)*(k+1) ≤ a*(m+1)+a →
    (a^l)^(k+1) ∣
      (∑ i ∈ range (k+1+1), ((k+1).choose i * a^i)^l) -
      (∑ i ∈ range (k+1), (k.choose i * a^i)^l) →
    x m l a k ≠ x m l a (k+1)

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2604_14639_R1_H3_R3_H2_R1.H2 := by
  intro forced locate checked tailCase l a m hl ha hm
  let k := (a*(m+1))/(2*a+1)
  obtain ⟨pos, room, left, right, window⟩ := locate l a m hl ha hm
  have noTie : x m l a k ≠ x m l a (k+1) := by
    intro tie
    obtain ⟨size, shift⟩ := window tie
    have div := forced m l a k tie
    by_cases doneCase : k+1 ≤ 5000 ∨ l ≤ 2 ∨ Even a ∨ 8*(k+1) ≤ l ∨ (1 < a ∧ 2*(k+1) ≤ l)
    · exact checked l a m k hl ha hm rfl size shift doneCase div tie
    have big : 5000 < k+1 := lt_of_not_ge (fun h => doneCase (Or.inl h))
    have power : 2 < l := lt_of_not_ge (fun h => doneCase (.inr (.inl h)))
    have odd : Odd a := Nat.not_even_iff_odd.mp (fun h => doneCase (.inr (.inr (.inl h))))
    have cap : l < 8*(k+1) := lt_of_not_ge (fun h => doneCase (.inr (.inr (.inr (.inl h)))))
    have cap' : 1 < a → l < 2*(k+1) := fun p =>
      lt_of_not_ge (fun h => doneCase (.inr (.inr (.inr (.inr ⟨p, h⟩)))))
    exact tailCase l a m k power ha odd big cap cap' rfl size (shift power.le) div tie
  have lo : k ≤ (a*m+a+2)/(2*a+1) := by
    dsimp only [k]
    apply Nat.div_le_div_right
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hi : (a*m+a+2)/(2*a+1) ≤ k+1 := by
    have h : a*(m+1) < (k+1)*(2*a+1) := by
      apply (Nat.div_lt_iff_lt_mul (by omega : 0 < 2*a+1)).mp
      exact Nat.lt_succ_self k
    rw [Nat.mul_add a m, Nat.mul_one] at h
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < 2*a+1)).mpr
    change a*m+a+2 < (k+1+1)*(2*a+1)
    rw [Nat.add_mul (k+1), Nat.one_mul]
    omega
  change 0 < k at pos
  change k+1 < m at room
  change ∀ s : ℕ, s < k → x m l a s < x m l a k at left
  change ∀ s : ℕ, k+1 < s → s < m → x m l a s < x m l a (k+1) at right
  rcases lt_or_gt_of_ne noTie with h | h
  · refine ⟨k+1, by omega, room, ?_, by omega, by omega⟩
    intro s _ hs ne
    rcases lt_trichotomy s (k+1) with lt | eq | gt
    · by_cases e : s = k
      · subst s
        exact h
      · exact lt_trans (left s (by omega)) h
    · exact (ne eq).elim
    · exact right s gt hs
  · refine ⟨k, pos, by omega, ?_, hi, by omega⟩
    intro s _ hs ne
    rcases lt_trichotomy s k with lt | eq | gt
    · exact left s lt
    · exact (ne eq).elim
    · by_cases e : s = k+1
      · subst s
        exact h
      · exact lt_trans (right s (by omega) hs) h

end OMA.R_arxiv_2604_14639_R1_H3_R3_H2_R1_H2_R1
