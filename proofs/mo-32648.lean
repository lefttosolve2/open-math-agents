import OMAStatements.S_mo_32648

open OMA.S_mo_32648

theorem OMA.solution : type_of% @OMA.S_mo_32648.main := by
  intro G _ p _ χ _ f F hcomp hmap g
  let ψ := Abelianization.lift χ
  have hp : Powers G p ≤ ψ.ker := by
    rintro _ ⟨y,rfl⟩
    change ψ (y^p) = 1
    rw [map_pow]
    apply Multiplicative.toAdd.injective
    change p • (ψ y).toAdd = 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  let φ := QuotientGroup.lift (Powers G p) ψ hp
  have hφ (a : G) : φ (q G p a) = χ a := by
    change QuotientGroup.lift (Powers G p) ψ hp (QuotientGroup.mk' _ (Abelianization.of a)) = _
    exact Abelianization.lift_apply_of χ a
  let K := χ.ker.map (q G p)
  have hK (a : G) : a ∈ χ.ker ↔ q G p a ∈ K := by
    constructor
    · intro ha
      exact ⟨a,ha,rfl⟩
    · rintro ⟨b,hb,he⟩
      change χ a = 1
      rw [← hφ a,← he,hφ]
      exact hb
  change K.map F.toMonoidHom = K at hmap
  rw [hK (f g),hK g,hcomp]
  constructor
  · intro h
    have hh : F (q G p g) ∈ K.map F.toMonoidHom := hmap.symm ▸ h
    obtain ⟨x,hx,he⟩ := hh
    exact F.injective he ▸ hx
  · intro h
    have hh : F (q G p g) ∈ K.map F.toMonoidHom := ⟨q G p g,h,rfl⟩
    rwa [hmap] at hh
