import OMAStatements.S_oeis_a303603
import Mathlib

namespace OeisA303603Proof

open OMA.S_oeis_a303603

theorem bdd (n : ℕ) : BddAbove (distances n) := by
  refine ⟨2 * n, ?_⟩
  rintro d ⟨p, q, ⟨_, _, _, h⟩, rfl⟩
  omega

theorem key (n : ℕ) (hn : 2 ≤ n) :
    (a n = 0 ↔ (IsGoldbachPartition n n n ∧
      ∀ p q : ℕ, IsGoldbachPartition n p q → p = n ∧ q = n)) := by
  unfold a
  constructor
  · intro h
    split_ifs at h with hex
    · have h0 : ∀ p q : ℕ, IsGoldbachPartition n p q → p = n ∧ q = n := by
        intro p q hpq
        have hle : q - p ≤ sSup (distances n) := le_csSup (bdd n) ⟨p, q, hpq, rfl⟩
        obtain ⟨_, _, h1, h2⟩ := hpq
        omega
      obtain ⟨p, q, hpq⟩ := hex
      obtain ⟨rfl, rfl⟩ := h0 p q hpq
      exact ⟨hpq, h0⟩
    · omega
  · rintro ⟨hnn, h0⟩
    rw [if_pos ⟨n, n, hnn⟩]
    have hle : sSup (distances n) ≤ 0 := by
      refine csSup_le (s := distances n) (⟨0, n, n, hnn, by simp⟩ : (distances n).Nonempty) ?_
      rintro d ⟨p, q, hpq, rfl⟩
      obtain ⟨rfl, rfl⟩ := h0 p q hpq
      simp
    omega

end OeisA303603Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a303603.main := fun n hn => OeisA303603Proof.key n hn
