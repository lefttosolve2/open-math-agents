import OMAReductions.R_mo_303516_R2_H3_R1

theorem OMA.solution : OMA.R_mo_303516_R2_H3_R1.H2 := by
  intro a t k x q cp h p pr _ _
  have pos := pow_pos pr.pos 2
  have dv : p ∣ p^2 := dvd_pow_self _ (by decide : 2 ≠ 0)
  have ha := Nat.mod_modEq a (p^2)
  have ht := Nat.mod_modEq t (p^2)
  refine ⟨a%(p^2),t%(p^2),Nat.mod_lt _ pos,Nat.mod_lt _ pos,?_,?_⟩
  · rintro ⟨da,dt⟩
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p,pr,(ha.dvd_iff dv).mp da,(ht.dvd_iff dv).mp dt⟩) cp
  intro i
  have row := ha.add (ht.mul_left (2^(9-i.val)))
  obtain ⟨eq,di,sm⟩ := h i
  refine ⟨fun e => (row.dvd_iff dv).mpr (e ▸ di),
    fun d => sm _ pr ((row.dvd_iff dv).mp d), x i % (p^2), Nat.mod_lt _ pos,?_⟩
  apply row.trans
  rw [eq]
  exact ((Nat.mod_modEq (x i) (p^2)).pow 2).symm.mul_left _
