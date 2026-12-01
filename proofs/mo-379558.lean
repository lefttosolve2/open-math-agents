import OMAStatements.S_mo_379558
import Mathlib

namespace OMA.Aux_mo_379558

lemma key (p : ℕ) [Fact p.Prime] (x : ZMod p) (k : ℕ) (hx : x ^ (2 ^ k) = 1) :
    x = 1 ∨ ∃ m < k, x ^ (2 ^ m) = -1 := by
  induction k with
  | zero => left; simpa using hx
  | succ k ih =>
    have h2 : (x ^ (2 ^ k)) * (x ^ (2 ^ k)) = 1 := by
      rw [← pow_two, ← pow_mul, ← pow_succ]; exact hx
    rcases mul_self_eq_one_iff.mp h2 with h | h
    · rcases ih h with h' | ⟨m, hm, h'⟩
      · exact Or.inl h'
      · exact Or.inr ⟨m, by omega, h'⟩
    · exact Or.inr ⟨k, by omega, h⟩

end OMA.Aux_mo_379558

theorem OMA.solution : type_of% @OMA.S_mo_379558.main := by
  intro S N hN hS a ha k r hNr hr
  have : Fact N.Prime := ⟨hN⟩
  have hne : (a : ZMod N) ≠ 0 := by
    intro h
    exact hS a ha ((ZMod.natCast_eq_zero_iff a N).mp h)
  have hf := ZMod.pow_card_sub_one_eq_one hne
  have hk : N - 1 = 2 ^ k * r := by omega
  have hx : ((a : ZMod N) ^ r) ^ (2 ^ k) = 1 := by
    rw [← pow_mul, mul_comm, ← hk]; exact hf
  rcases OMA.Aux_mo_379558.key N _ k hx with h | ⟨m, hm, h⟩
  · left
    have : (((a : ℤ) ^ r - 1 : ℤ) : ZMod N) = 0 := by push_cast; rw [h]; simp
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp this
  · right
    refine ⟨m, hm, ?_⟩
    have : (((a : ℤ) ^ (2 ^ m * r) + 1 : ℤ) : ZMod N) = 0 := by
      push_cast; rw [mul_comm, pow_mul, h]; simp
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp this
