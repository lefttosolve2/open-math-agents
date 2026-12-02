import OMAStatements.S_mo_346025
import Mathlib
open OMA.S_mo_346025
private abbrev K := ZMod 2
private abbrev G := Multiplicative (Fin 2 → K)
private abbrev r : Representation K G K := 1
private theorem ac (g : G) (f : E K K) : act r g f = f := by ext; rfl
private theorem bd : boundaries r = ⊥ := by
  apply le_antisymm _ bot_le
  apply Submodule.span_le.mpr
  rintro f ⟨b,h⟩
  change f = 0
  ext g x
  rw [h, ac, sub_self]; rfl
private def chars : (Fin 2 → K) →ₗ[K] (G → E K K) where
  toFun v g := (v 0 * g.toAdd 0 + v 1 * g.toAdd 1) • LinearMap.id
  map_add' := by intro x y; funext g; apply LinearMap.ext; intro z; simp [smul_eq_mul]; ring
  map_smul' := by intro c x; funext g; apply LinearMap.ext; intro z; simp [smul_eq_mul]; ring
private noncomputable def liftChars : (Fin 2 → K) →ₗ[K] extOne r := ((boundaries r).mkQ.comp chars).codRestrict _ (by
  intro v
  refine ⟨chars v, Submodule.subset_span ?_, rfl⟩
  intro a b; rw [ac]; apply LinearMap.ext; intro z
  change (v 0*(a.toAdd 0+b.toAdd 0)+v 1*(a.toAdd 1+b.toAdd 1))*z = _
  simp [chars]; ring)

theorem OMA.solution : type_of% @OMA.S_mo_346025.main := by
  refine ⟨K,G,K,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,r,?_⟩
  have inj : Function.Injective liftChars := by
    intro x y e
    have eq : (boundaries r).mkQ (chars x) = (boundaries r).mkQ (chars y) := congrArg Subtype.val e
    have m := (Submodule.Quotient.eq _).mp eq
    rw [bd] at m
    have p : chars x = chars y := sub_eq_zero.mp m
    have f := congrArg (fun z : G → E K K => z (Multiplicative.ofAdd ![1,0]) 1) p
    have g := congrArg (fun z : G → E K K => z (Multiplicative.ofAdd ![0,1]) 1) p
    funext i; fin_cases i
    · simpa [chars] using f
    · simpa [chars] using g
  have lo := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_fin_fun] at lo
  have h1 := Submodule.finrank_le (tateZero r)
  have h2 := Submodule.finrank_quotient_le (Submodule.span K {f | ∃ b, f = ∑ g : G, act r g b})
  have h3 : Module.finrank K (E K K) = 1 := by simp [E, Module.finrank_linearMap]
  exact lt_of_le_of_lt h1 (lt_of_le_of_lt h2 (by rw [h3]; omega))
