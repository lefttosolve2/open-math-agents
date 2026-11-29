import OMAStatements.S_mo_358583
import Mathlib

open OMA.S_mo_358583

theorem OMA.solution : type_of% @OMA.S_mo_358583.main := by
  intro p a b hp hab
  let _ : Fact p.Prime := ⟨hp⟩
  have hn : (a : ZMod p) * (b : ZMod p) ≠ 0 := by
    simpa [← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd] using hab
  have ha : (a : ZMod p) ≠ 0 := fun h => hn (by rw [h, zero_mul])
  have hb : (b : ZMod p) ≠ 0 := fun h => hn (by rw [h, mul_zero])
  let t := b * a ^ (p - 2)
  have ht : (a : ZMod p) * (t : ZMod p) = (b : ZMod p) := by
    dsimp [t]
    push_cast
    rw [mul_left_comm, ← pow_succ', show p - 2 + 1 = p - 1 by have := hp.two_le; omega,
      ZMod.pow_card_sub_one_eq_one ha, mul_one]
  have hm : (↑(t % (p : ℤ)) : ZMod p) = (t : ZMod p) :=
    (ZMod.intCast_eq_intCast_iff' _ _ _).2 (Int.emod_emod _ _)
  have hpos : (0 : ℤ) < p := by exact_mod_cast hp.pos
  change IsLeast {x : ℤ | 0 < x ∧ a * x ≡ b [ZMOD p]} (t % (p : ℤ))
  constructor
  · constructor
    · have h := Int.emod_nonneg t (ne_of_gt hpos)
      by_contra! he
      have hz : t % (p : ℤ) = 0 := by omega
      rw [← hm, hz, Int.cast_zero, mul_zero] at ht
      exact hb ht.symm
    · apply (ZMod.intCast_eq_intCast_iff _ _ _).1
      simpa only [Int.cast_mul, hm] using ht
  · intro x hx
    obtain ⟨hx, he⟩ := hx
    have he' := (ZMod.intCast_eq_intCast_iff _ _ _).2 he
    rw [Int.cast_mul] at he'
    have hxt := mul_left_cancel₀ ha (he'.trans ht.symm)
    have hres := (ZMod.intCast_eq_intCast_iff' _ _ _).1 hxt
    change t % (p : ℤ) ≤ x
    rw [← hres]
    by_cases hxp : x < p
    · exact (Int.emod_eq_of_lt hx.le hxp).le
    · exact (Int.emod_lt_of_pos _ hpos).le.trans (le_of_not_gt hxp)
