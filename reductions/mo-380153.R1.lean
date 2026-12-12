import OMAStatements.S_mo_380153

-- Reduction mo-380153.R1 of Generalizing Mersenne prime search to cyclotomic primes
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_380153_R1

open Polynomial

/-- At arbitrarily large orders of two, a prime with that order reaches the
central cyclotomic scale. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ p : ℕ, p.Prime ∧ (2 : ZMod p) ≠ 0 ∧
    B < orderOf (2 : ZMod p) ∧
    (2 : ℤ) ^ (orderOf (2 : ZMod p)).totient ≤ (p : ℤ)

/-- The upper cyclotomic estimate in Pomerance, *Cyclotomic primes*, Eq. (2).
See https://arxiv.org/abs/2411.04213. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → (cyclotomic m ℤ).eval 2 < (2 : ℤ) ^ (m.totient + 1)

theorem main : H1 → H2 → type_of% @OMA.S_mo_380153.main := by
  intro largePrime upper
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨p, hp, htwo, horder, hlarge⟩ := largePrime B
  let _ : Fact p.Prime := ⟨hp⟩
  let m := orderOf (2 : ZMod p)
  have hm : 0 < m := Nat.zero_le B |>.trans_lt horder
  have hmp : m ≤ p - 1 :=
    Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) (ZMod.orderOf_dvd_card_sub_one htwo)
  have hroot : IsRoot (cyclotomic m (ZMod p)) 2 :=
    (IsPrimitiveRoot.orderOf (2 : ZMod p)).isRoot_cyclotomic hm
  have hcast : (Int.castRingHom (ZMod p)) 2 = 2 := by simp
  rw [IsRoot.def, ← map_cyclotomic_int, ← hcast, eval_map_apply, Int.coe_castRingHom] at hroot
  obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hroot
  have hpInt : 0 < (p : ℤ) := by exact_mod_cast hp.pos
  have hpos := cyclotomic_pos' m (by norm_num : (1 : ℤ) < 2)
  have hsmall : (cyclotomic m ℤ).eval 2 < (p : ℤ) * 2 := by
    have h := upper m hm
    rw [pow_succ] at h
    exact h.trans_le (mul_le_mul_of_nonneg_right hlarge (by norm_num))
  rw [hq] at hpos hsmall
  have hqpos : 0 < q := pos_of_mul_pos_right hpos hpInt.le
  have hqlt : q < 2 := lt_of_mul_lt_mul_left hsmall hpInt.le
  have hqone : q = 1 := by omega
  exact ⟨p, ⟨hp, m, hm, by simpa [hqone] using hq⟩, by omega⟩

end OMA.R_mo_380153_R1
