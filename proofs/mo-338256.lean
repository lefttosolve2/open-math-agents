import OMAStatements.S_mo_338256
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_338256.main := by
  intro m n hn
  constructor
  · intro h
    have : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hn⟩
    have hc : Fintype.card (Multiplicative (ZMod n)) = n := by
      simp [ZMod.card]
    have h1 := h (Multiplicative (ZMod n)) hc (Multiplicative.ofAdd 1)
    rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one] at h1
    have h2 : ((m : ℕ) : ZMod n) = 0 := by
      have := congrArg Multiplicative.toAdd h1
      simpa using this
    exact (ZMod.natCast_eq_zero_iff m n).mp h2
  · intro hdvd G _ _ hcard g
    apply orderOf_dvd_iff_pow_eq_one.mp
    exact dvd_trans (hcard ▸ orderOf_dvd_card) hdvd
