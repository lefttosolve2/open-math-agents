import OMAStatements.S_mo_379558
import Mathlib

theorem OMA.S_mo_379558.two_pow_root {F : Type*} [Field F] (y : F) :
    ∀ k : ℕ, y ^ (2 ^ k) = 1 → y = 1 ∨ ∃ m < k, y ^ (2 ^ m) = -1 := by
  intro k
  induction k with
  | zero => intro h; left; simpa using h
  | succ k ih =>
    intro h
    have h' : (y ^ (2 ^ k)) ^ 2 = 1 := by rw [← pow_mul, ← pow_succ]; exact h
    rw [sq] at h'
    rcases mul_self_eq_one_iff.mp h' with h1 | h1
    · rcases ih h1 with h2 | ⟨m, hm, h2⟩
      · left; exact h2
      · right; exact ⟨m, by omega, h2⟩
    · right; exact ⟨k, by omega, h1⟩

theorem OMA.solution : type_of% @OMA.S_mo_379558.main := by
  intro S N hN hS a ha k r hkr _
  have := Fact.mk hN
  have ha0 : ((a : ℤ) : ZMod N) ≠ 0 := by
    rw [Int.cast_natCast]
    intro h
    exact hS a ha ((ZMod.natCast_eq_zero_iff a N).mp h)
  have hf := ZMod.pow_card_sub_one_eq_one ha0
  have hN1 : N - 1 = 2 ^ k * r := by omega
  rw [hN1, mul_comm, pow_mul] at hf
  rw [Int.cast_natCast] at hf
  rcases OMA.S_mo_379558.two_pow_root _ k hf with h | ⟨m, hm, h⟩
  · left
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [h, sub_self]
  · right
    refine ⟨m, hm, ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [mul_comm, pow_mul]
    rw [h, neg_add_cancel]

