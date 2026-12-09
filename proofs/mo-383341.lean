import OMAStatements.S_mo_383341
-- Credit: @lennyRug

theorem OMA.solution : type_of% @OMA.S_mo_383341.main := by
  intro p hp
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have hx' : ((p * x.val : ℕ) : ZMod (p ^ 2)) = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]
      exact hx
    rw [ZMod.natCast_eq_zero_iff] at hx'
    have hdvd : p ∣ x.val := by
      have hx2 : p * p ∣ p * x.val := (pow_two p) ▸ hx'
      exact Nat.dvd_of_mul_dvd_mul_left hp.pos hx2
    obtain ⟨k, hk⟩ := hdvd
    have hxv : x = ((p * k : ℕ) : ZMod (p ^ 2)) := by
      rw [← hk, ZMod.natCast_zmod_val]
    rw [AddSubgroup.mem_zmultiples_iff]
    refine ⟨(k : ℤ), ?_⟩
    rw [hxv, zsmul_eq_mul]
    push_cast
    ring
  · intro f x hx
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    rw [map_zsmul]
    have h0 : f (p : ZMod (p ^ 2)) = 0 := by
      rw [← nsmul_one p, map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rw [h0, smul_zero]
  · refine ⟨(ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)).toAddMonoidHom, fun h => ?_⟩
    have h1 := DFunLike.congr_fun h 1
    simp at h1
