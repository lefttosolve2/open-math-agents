import OMAStatements.S_mo_379558
import Mathlib

/-!
Primes pass the Miller–Rabin test. In the field `ZMod N`, Fermat gives `a^(2^k r) = a^(N-1) = 1`.
By induction on `j`, if `a^(2^j r) = 1` then `a^r = 1` or `a^(2^m r) = -1` for some `m < j`,
because `x² = 1` forces `x = ±1` in a field.
-/

open OMA.S_mo_379558

theorem OMA.solution : type_of% @OMA.S_mo_379558.main := by
  intro S N hN hS a ha k r hNkr _
  haveI := Fact.mk hN
  have ha0 : (a : ZMod N) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hS a ha
  have hdvd : ∀ x : ℤ, (N : ℤ) ∣ x ↔ (x : ZMod N) = 0 := fun x =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd x N).symm
  have hferm : (a : ZMod N) ^ (2 ^ k * r) = 1 := by
    have h := ZMod.pow_card_sub_one_eq_one ha0
    rwa [show N - 1 = 2 ^ k * r by omega] at h
  have key : ∀ j, (a : ZMod N) ^ (2 ^ j * r) = 1 →
      (a : ZMod N) ^ r = 1 ∨ ∃ m < j, (a : ZMod N) ^ (2 ^ m * r) = -1 := by
    intro j
    induction j with
    | zero => intro h; left; simpa using h
    | succ j ih =>
      intro h
      have hsq : ((a : ZMod N) ^ (2 ^ j * r)) * ((a : ZMod N) ^ (2 ^ j * r)) = 1 := by
        rw [← pow_add, ← h]
        ring_nf
      rcases mul_self_eq_one_iff.1 hsq with h1 | h1
      · rcases ih h1 with h2 | ⟨m, hm, h2⟩
        · exact Or.inl h2
        · exact Or.inr ⟨m, by omega, h2⟩
      · exact Or.inr ⟨j, by omega, h1⟩
  rcases key k hferm with h | ⟨m, hm, h⟩
  · left
    rw [hdvd]
    push_cast
    rw [h, sub_self]
  · right
    refine ⟨m, hm, ?_⟩
    rw [hdvd]
    push_cast
    rw [h, neg_add_cancel]
