import OMAReductions.R_oeis_a275386_R1_H1_R1

-- Credit: @MacChan1203
-- Cancel two equal powers modulo x to get a positive period of 10.
-- At a multiple of the period the modulus is congruent to 2 modulo x.

theorem OMA.solution : OMA.R_oeis_a275386_R1_H1_R1.H2 := by
  intro x ho hf
  have hx : 0 < x := by omega
  have htwo : Nat.Coprime 2 x := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr ho)
  have hfive : Nat.Coprime 5 x :=
    (show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr (by omega)
  have hten : Nat.Coprime x 10 := (htwo.mul_left hfive).symm
  let f : ℕ → Fin x := fun i => ⟨10 ^ i % x, Nat.mod_lt _ hx⟩
  obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite f
  have pair : ∃ i j : ℕ, i < j ∧ f i = f j := by
    rcases Nat.lt_or_gt_of_ne hab with h | h
    · exact ⟨a, b, h, he⟩
    · exact ⟨b, a, h, he.symm⟩
  obtain ⟨i, j, hij, eq⟩ := pair
  have heq : 10 ^ j ≡ 10 ^ i [MOD x] := congrArg Fin.val eq.symm
  have hperiod : 10 ^ (j - i) ≡ 1 [MOD x] := by
    apply Nat.ModEq.cancel_left_of_coprime (hten.pow_right i)
    rwa [← pow_add, Nat.add_sub_of_le hij.le, mul_one]
  refine ⟨j - i, by omega, fun k => ?_⟩
  have h := ((hperiod.pow k).add_right 1).gcd_eq
  rw [← pow_mul, one_pow] at h
  exact (show Nat.Coprime (10 ^ ((j-i)*k) + 1) x from h.trans htwo).symm
