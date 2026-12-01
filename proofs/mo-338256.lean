import OMAStatements.S_mo_338256
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_338256.main := by
  intro m n hn
  constructor
  · intro h
    haveI : NeZero n := ⟨by omega⟩
    have h1 := h (Multiplicative (ZMod n)) (by simp) (Multiplicative.ofAdd 1)
    rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one] at h1
    have h2 : ((m : ℕ) : ZMod n) = 0 := by
      have := congrArg Multiplicative.toAdd h1
      simpa using this
    exact (ZMod.natCast_eq_zero_iff m n).mp h2
  · rintro ⟨c, rfl⟩ G _ _ hG g
    rw [pow_mul, ← hG, pow_card_eq_one, one_pow]
