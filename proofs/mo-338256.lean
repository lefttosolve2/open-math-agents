import OMAStatements.S_mo_338256

open OMA.S_mo_338256

theorem OMA.solution : type_of% @OMA.S_mo_338256.main := by
  intro m n hn
  constructor
  · intro h
    letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
    have hcard : Fintype.card (Multiplicative (ZMod n)) = n :=
      (Fintype.card_congr Multiplicative.toAdd).trans (ZMod.card n)
    have hpow := h (Multiplicative (ZMod n)) hcard
      (Multiplicative.ofAdd (1 : ZMod n))
    have hz : (m : ZMod n) = 0 := by
      have ht := congrArg Multiplicative.toAdd hpow
      change m • (1 : ZMod n) = 0 at ht
      simpa only [nsmul_eq_mul, mul_one] using ht
    exact (ZMod.natCast_eq_zero_iff m n).mp hz
  · rintro ⟨k, rfl⟩ G _ _ hcard g
    rw [pow_mul, ← hcard, pow_card_eq_one, one_pow]
