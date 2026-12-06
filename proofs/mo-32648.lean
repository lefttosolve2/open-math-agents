import OMAStatements.S_mo_32648
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_32648.main := by
  intro G _ p _ χ _ f F hcomm hmap g
  let χ_ab : Abelianization G →* Multiplicative (ZMod p) := Abelianization.lift χ
  have hpow_ker : OMA.S_mo_32648.Powers G p ≤ χ_ab.ker := by
    rintro _ ⟨z, rfl⟩
    rw [MonoidHom.mem_ker, powMonoidHom_apply, map_pow]
    change Multiplicative.ofAdd (p • Multiplicative.toAdd (χ_ab z)) = 1
    have hp0 : (p : ZMod p) = 0 := CharP.cast_eq_zero (ZMod p) p
    have hsmul : p • Multiplicative.toAdd (χ_ab z) = 0 := by
      rw [nsmul_eq_mul, hp0, zero_mul]
    rw [hsmul]
    rfl
  let χ_H : OMA.S_mo_32648.H₁ G p →* Multiplicative (ZMod p) :=
    QuotientGroup.lift (OMA.S_mo_32648.Powers G p) χ_ab hpow_ker
  have hfactor : ∀ x : G, χ_H (OMA.S_mo_32648.q G p x) = χ x := by
    intro x
    change QuotientGroup.lift (OMA.S_mo_32648.Powers G p) χ_ab hpow_ker
      (QuotientGroup.mk (Abelianization.of x)) = χ x
    rw [QuotientGroup.lift_mk]
    simp [χ_ab]
  have hker_iff : ∀ x : G, x ∈ χ.ker ↔ OMA.S_mo_32648.q G p x ∈ χ.ker.map (OMA.S_mo_32648.q G p) := by
    intro x
    constructor
    · intro hx
      exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker] at hy
      rw [MonoidHom.mem_ker]
      rw [← hfactor x, ← hyx, hfactor y, hy]
  rw [hker_iff (f g), hcomm g, ← hmap]
  constructor
  · rintro ⟨y, hy, hyF⟩
    have hy_eq : y = OMA.S_mo_32648.q G p g := F.injective hyF
    rw [hy_eq] at hy
    exact (hker_iff g).mpr hy
  · intro hg
    exact ⟨OMA.S_mo_32648.q G p g, (hker_iff g).mp hg, rfl⟩
