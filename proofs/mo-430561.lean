import OMAStatements.S_mo_430561

/-!
# No injective additive homomorphism from `ZMod (p ^ n)` to `ZMod p` for `1 < n` (MO 430561)

Proves `OMA.S_mo_430561.main` by comparing finite cardinalities: for prime `p` and `n > 1`,
`ZMod (p ^ n)` has `p ^ n > p` elements whereas `ZMod p` has `p` elements, so no injective
function (in particular no injective `AddMonoidHom`) `ZMod (p ^ n) →+ ZMod p` can exist.
-/

theorem OMA.solution : type_of% @OMA.S_mo_430561.main := by
  rintro p n hp hn ⟨f, hf⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  have hle : Fintype.card (ZMod (p ^ n)) ≤ Fintype.card (ZMod p) :=
    Fintype.card_le_of_injective f hf
  rw [ZMod.card, ZMod.card] at hle
  have hpn : p * p ≤ p ^ n := by
    calc p * p = p ^ 2 := (sq p).symm
      _ ≤ p ^ n := Nat.pow_le_pow_right hp.pos hn
  have hpp : p < p * p := lt_mul_of_one_lt_right hp.pos hp.one_lt
  omega
