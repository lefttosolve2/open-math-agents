import OMAStatements.S_mo_32648
import Mathlib

/-!
# Proof for mo-32648: Mod-p homology invariance implies lifting invariance for cyclic p-covers

Let `χ : G →* Multiplicative (ZMod p)` be a homomorphism onto the abelian group
`Multiplicative (ZMod p)` of exponent `p`. Since `Multiplicative (ZMod p)` is abelian, `χ` factors
through `Abelianization G`; since every element of `Multiplicative (ZMod p)` has `p`th power `1`,
`Powers G p` lies in the kernel, so `χ` factors as `χbar.comp (q G p)`.
Consequently `x ∈ χ.ker ↔ q G p x ∈ χ.ker.map (q G p)`, and `F`-invariance of
`χ.ker.map (q G p)` together with `q G p (f g) = F (q G p g)` gives `f g ∈ χ.ker ↔ g ∈ χ.ker`.
-/

namespace OMA.P_mo_32648

open OMA.S_mo_32648

end OMA.P_mo_32648

/-- Complete proof of `OMA.S_mo_32648.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_32648.main := by
  intro G _ p _hp χ _hsurj f F hqF hFimg g
  open OMA.S_mo_32648 in
  let ψ : Abelianization G →* Multiplicative (ZMod p) := Abelianization.lift χ
  have hψ_of : ∀ x : G, ψ (Abelianization.of x) = χ x := by
    intro x
    simp [ψ]
  have hpow_le : Powers G p ≤ ψ.ker := by
    rintro y ⟨z, rfl⟩
    rw [MonoidHom.mem_ker]
    change ψ (z ^ p) = 1
    rw [map_pow]
    change Multiplicative.ofAdd (p • Multiplicative.toAdd (ψ z)) = 1
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rfl
  let χbar : H₁ G p →* Multiplicative (ZMod p) := QuotientGroup.lift (Powers G p) ψ hpow_le
  have hχbar : ∀ x : G, χbar (q G p x) = χ x := by
    intro x
    change QuotientGroup.lift (Powers G p) ψ hpow_le
      (QuotientGroup.mk' (Powers G p) (Abelianization.of x)) = χ x
    rw [QuotientGroup.mk'_apply, QuotientGroup.lift_mk, hψ_of]
  have hchar : ∀ x : G, x ∈ χ.ker ↔ q G p x ∈ χ.ker.map (q G p) := by
    intro x
    constructor
    · intro hx
      exact Subgroup.mem_map_of_mem (q G p) hx
    · rintro ⟨y, hy, hxy⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker] at hy
      rw [MonoidHom.mem_ker]
      have h1 : χbar (q G p y) = χbar (q G p x) := congrArg χbar hxy
      rw [hχbar, hχbar] at h1
      rw [← h1, hy]
  rw [hchar (f g), hqF, hchar g]
  constructor
  · intro hfg
    have hmem : F (q G p g) ∈ (χ.ker.map (q G p)).map F.toMonoidHom := by
      rw [hFimg]
      exact hfg
    rcases hmem with ⟨y, hy, hyF⟩
    have heq : y = q G p g := F.injective hyF
    rwa [← heq]
  · intro hg
    rw [← hFimg]
    exact Subgroup.mem_map_of_mem F.toMonoidHom hg
