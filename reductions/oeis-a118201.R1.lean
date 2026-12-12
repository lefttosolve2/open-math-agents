import OMAStatements.S_oeis_a118201
import Mathlib

/-!
# Inversions of the jump order in A118201

Source: https://oeis.org/A118201
Credit: @tyagishubham177

This develops the comparison of visit times with jump times suggested
by @bravehon8690 in the desk notes. A strict inversion d before e with
d > e certifies a visit to the positive label a(t d) - e. Indeed, e was
still unused, so the greedy choice of d must have ruled out that landing.
The label need not have been reached by a jump of size e.
-/

namespace OMA.R_oeis_a118201_R1

open OMA.S_oeis_a118201

/-- Every positive length has a time of use. Time zero denotes the first jump. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsA118201 a → ∃ t : ℕ → ℕ, ∀ d : ℕ, 0 < d →
    Nat.dist (a (t d + 1)) (a (t d)) = d

/-- The positive labels of strict inversions in the jump order cover every positive integer. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsA118201 a → ∀ t : ℕ → ℕ,
    (∀ d : ℕ, 0 < d → Nat.dist (a (t d + 1)) (a (t d)) = d) →
    ∀ k : ℕ, 0 < k → ∃ d e : ℕ, 0 < e ∧ e < d ∧ t d < t e ∧ a (t d) = k + e

lemma jump_spec {a : ℕ → ℕ} (ha : IsA118201 a) (n : ℕ) :
    IsLeast {e : ℕ | Admissible a n e} (Nat.dist (a (n + 1)) (a n)) ∧
    Fresh a n (a (n + 1)) := by
  obtain ⟨d, hd, move⟩ := ha.2 n
  have had : Admissible a n d := hd.1
  rcases move with ⟨down, h⟩ | ⟨up, h⟩
  · have hlt := down.1
    have heq : Nat.dist (a (n + 1)) (a n) = d := by unfold Nat.dist; omega
    rw [heq, h]
    exact ⟨hd, down.2⟩
  · have heq : Nat.dist (a (n + 1)) (a n) = d := by unfold Nat.dist; omega
    rw [heq, h]
    exact ⟨hd, had.2.2.resolve_left up⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a118201.main := by
  intro times labels a ha k
  by_cases hk : k = 0
  · exact ⟨0, ha.1.trans hk.symm⟩
  obtain ⟨t, ht⟩ := times a ha
  obtain ⟨d, e, he, hed, htime, hx⟩ := labels a ha t ht k (by omega)
  have hd := (jump_spec ha (t d)).1
  rw [ht d (by omega)] at hd
  have had : Admissible a (t e) e := by
    have hj := (jump_spec ha (t e)).1
    rw [ht e he] at hj
    exact hj.1
  by_contra hmiss
  have earlier : Admissible a (t d) e := by
    refine ⟨he, ?_, Or.inl ⟨by omega, ?_⟩⟩
    · rintro ⟨i, hi, hlen⟩
      exact had.2.1 ⟨i, lt_trans hi htime, hlen⟩
    · rw [show a (t d) - e = k by omega]
      intro i _ hi
      exact hmiss ⟨i, hi⟩
  exact (not_le_of_gt hed) (hd.2 earlier)

end OMA.R_oeis_a118201_R1
