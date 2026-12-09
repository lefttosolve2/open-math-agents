import OMAStatements.S_mo_251258
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_251258.main := by
  intro p hp h5
  have hp2 : 2 ≤ p := hp.out.two_le
  obtain ⟨e, m, he⟩ : ∃ e m : ℕ, 5 * e = 1 + m * (p - 1) := by
    rcases h5 with h | h
    · exact ⟨(4 * p - 3) / 5, 4, by omega⟩
    · exact ⟨(2 * p - 1) / 5, 2, by omega⟩
  have hpow : ∀ x : ZMod p, x ^ (5 * e) = x := by
    intro x
    by_cases hx : x = 0
    · rw [hx, zero_pow (by omega)]
    · rw [he, pow_add, pow_one, mul_comm m, pow_mul, ZMod.pow_card_sub_one_eq_one hx,
        one_pow, mul_one]
  have e1 : {q : ZMod p × ZMod p // q.2 ^ 2 = q.1 ^ 5 - 1} ≃ ZMod p :=
    { toFun := fun q => q.1.2
      invFun := fun y => ⟨((y ^ 2 + 1) ^ e, y), by
        show y ^ 2 = ((y ^ 2 + 1) ^ e) ^ 5 - 1
        rw [← pow_mul, mul_comm e 5, hpow]
        ring⟩
      left_inv := fun q => by
        obtain ⟨⟨x, y⟩, hq⟩ := q
        have hq' : y ^ 2 = x ^ 5 - 1 := hq
        have h1 : y ^ 2 + 1 = x ^ 5 := by rw [hq']; ring
        apply Subtype.ext
        show ((y ^ 2 + 1) ^ e, y) = (x, y)
        rw [h1, ← pow_mul, hpow]
      right_inv := fun y => rfl }
  rw [Fintype.card_congr e1, ZMod.card]
