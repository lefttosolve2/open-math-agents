import OMAStatements.S_mo_354728
import Mathlib

/-!
Example: `G = (ℤˣ)³ ⋊ S₃` (`S₃` permuting the coordinates), `K = (ℤˣ)³`, and `D` the character
`a ↦ a₀` on `ℂ`. Twisting by `σ ∈ S₃` gives the character `a ↦ a_{σ 0}`, so the isotropy group
contains every `σ` fixing `0`. With `w = (0 1)`, `w' = (0 2) = (1 2) · (0 1) · τ` where
`τ = (0 1)(1 2)(0 2)` fixes `0`, the twists are the characters `a ↦ a₁` and `a ↦ a₂`, which differ.
-/

open OMA.S_mo_354728

namespace PF12_mo_354728

abbrev N := Fin 3 → ℤˣ

def φ : Equiv.Perm (Fin 3) →* MulAut N where
  toFun σ :=
    { toFun := fun z i => z (σ⁻¹ i)
      invFun := fun z i => z (σ i)
      left_inv := fun z => by ext i; simp
      right_inv := fun z => by ext i; simp
      map_mul' := fun z y => by ext i; simp }
  map_one' := by ext z i; simp
  map_mul' := fun σ τ => by
    ext z i
    simp [MulAut.mul_apply, Equiv.Perm.mul_apply]

abbrev G := N ⋊[φ] Equiv.Perm (Fin 3)

abbrev K : Subgroup G := SemidirectProduct.rightHom.ker

theorem right_eq_one (k : K) : k.1.right = 1 := k.2

noncomputable def D : Representation ℂ K ℂ where
  toFun k := ((k.1.left 0 : ℤ) : ℂ) • LinearMap.id
  map_one' := by ext; simp
  map_mul' a b := by
    ext
    simp [right_eq_one a, mul_comm]

theorem twist_apply (g : G) (k : K) (v : ℂ) :
    twist K D g k v = (((g⁻¹ * k.1 * g).left 0 : ℤ) : ℂ) * v := by
  simp [twist, D, MulAut.conjNormal_apply]

theorem twist_inr (σ : Equiv.Perm (Fin 3)) (k : K) (v : ℂ) :
    twist K D (SemidirectProduct.inr σ) k v = ((k.1.left (σ 0) : ℤ) : ℂ) * v := by
  rw [twist_apply]
  have hk : k.1 = SemidirectProduct.inl k.1.left := by
    ext <;> simp [right_eq_one k]
  have e : (SemidirectProduct.inr σ : G)⁻¹ * SemidirectProduct.inl k.1.left *
      SemidirectProduct.inr σ = SemidirectProduct.inl (φ σ⁻¹ k.1.left) := by
    rw [SemidirectProduct.inl_aut, inv_inv, map_inv]
  rw [hk, e, SemidirectProduct.left_inl, SemidirectProduct.left_inl]
  rfl

theorem mem_iso (τ : Equiv.Perm (Fin 3)) (h : τ 0 = 0) :
    SemidirectProduct.inr τ ∈ isotropy K D := by
  refine ⟨Representation.Equiv.mk (LinearEquiv.refl ℂ ℂ) fun k => ?_⟩
  ext
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.refl_apply, twist_inr, h]
  simp [D]

end PF12_mo_354728

open PF12_mo_354728

theorem OMA.solution : type_of% @OMA.S_mo_354728.main := by
  have hirr : D.IsIrreducible := by
    haveI : Nontrivial (Subrepresentation D) := ⟨⟨⊥, ⊤, fun h => by
      have := congrArg Subrepresentation.toSubmodule h
      exact bot_ne_top this⟩⟩
    refine { eq_bot_or_eq_top := ?_ }
    intro S
    rcases Ideal.eq_bot_or_top S.toSubmodule with h | h
    · exact Or.inl (Subrepresentation.toSubmodule_injective h)
    · exact Or.inr (Subrepresentation.toSubmodule_injective h)
  haveI : Finite G := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  refine ⟨G, inferInstance, inferInstance, K, inferInstance, ℂ, inferInstance, inferInstance,
    inferInstance, D, hirr, SemidirectProduct.inr (Equiv.swap 0 1),
    SemidirectProduct.inr (Equiv.swap 0 2),
    ⟨SemidirectProduct.inr (Equiv.swap 1 2), mem_iso _ (by decide),
      SemidirectProduct.inr (Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 2),
      mem_iso _ (by decide), ?_⟩, ⟨fun e => ?_⟩⟩
  · rw [← map_mul, ← map_mul]
    congr 1
    decide
  · let a : N := fun i => if i = 1 then -1 else 1
    let k : K := ⟨SemidirectProduct.inl a, by simp⟩
    have h1 := LinearMap.congr_fun (e.isIntertwining' k) 1
    simp only [LinearMap.coe_comp, Function.comp_apply, twist_inr] at h1
    have hne : e.toLinearEquiv (1 : ℂ) ≠ 0 := e.toLinearEquiv.map_ne_zero_iff.2 one_ne_zero
    simp [k, a] at h1
    exact hne (self_eq_neg.1 h1)
