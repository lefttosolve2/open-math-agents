import OMAStatements.S_mo_379909

open OMA.S_mo_379909

lemma mo379909_obstruction (K k : Type) [Field K] [Field k] [CharZero K]
    (p : ℕ) (hp : p ≠ 0) (hk : (p : k) = 0) :
    (¬ Nonempty (K →+* k)) ∧ (¬ Nonempty (Module K k)) := by
  have hK : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp
  constructor
  · rintro ⟨f⟩
    apply hK
    apply f.injective
    simpa using hk
  · rintro ⟨h⟩
    let : Module K k := h
    have hz : (p : K) • (1 : k) = 0 := by
      rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, hk, zero_mul]
    exact (smul_eq_zero.mp hz).elim hK one_ne_zero

theorem OMA.solution : type_of% @OMA.S_mo_379909.main := by
  constructor
  · intro K k _ _ _ p _ hp
    exact mo379909_obstruction K k p hp (CharP.cast_eq_zero k p)
  · intro p hp
    apply mo379909_obstruction (Padic p) (IsLocalRing.ResidueField (PadicInt p)) p hp.out.ne_zero
    apply (PadicInt.residueField (p := p)).injective
    rw [map_natCast, map_zero]
    exact CharP.cast_eq_zero (ZMod p) p
