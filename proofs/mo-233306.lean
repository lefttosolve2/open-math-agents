import OMAStatements.S_mo_233306
open OMA.S_mo_233306
-- Every h in H is killed by 2 times the odd number card A, so 2 kills y h in ZMod 4 and red (y h) = 0.
theorem OMA.solution : type_of% @OMA.S_mo_233306.main := by
  intro r _ A H K _ _ _ _ _ ⟨k, hk⟩ e _ _ hex hs x hx hz
  obtain ⟨y, rfl⟩ := (hex x).1 ((hs x).symm.trans hz)
  refine hx (AddMonoidHom.ext fun h => ?_)
  have := congrArg y (e.map_eq_zero_iff.1 (by simp [mul_nsmul, Prod.ext_iff, funext_iff, CharP.ofNat_eq_zero] : e ((Fintype.card A * 2) • h) = 0))
  rw [map_nsmul, map_zero, nsmul_eq_mul, ← ZMod.natCast_mod, show Fintype.card A * 2 % 4 = 2 by omega] at this
  exact (by decide : ∀ z : ZMod 4, ((2 : ℕ) : ZMod 4) * z = 0 → red z = 0) _ this
