import OMAStatements.S_mo_292734

open scoped IsMulCommutative

theorem OMA.solution : type_of% @OMA.S_mo_292734.main := by
  intro p G _ _ hp hG H _ hH
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := hG.index H
  have ht (g : G) : ((MonoidHom.transfer (MonoidHom.id H) g : H) : G) = g ^ (p ^ k) := by
    have h := MonoidHom.transfer_eq_pow (MonoidHom.id H) g fun j a hj => by
      have hc := hH hj
      rw [← mul_right_inj, ← hc.comm, mul_inv_cancel_right]
    simpa [hk] using congrArg Subtype.val h
  refine ⟨k, hk, ht, congrArg Set.range (funext ht), ?_⟩
  intro hd
  ext g
  rw [ht, Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hd]
  rfl
