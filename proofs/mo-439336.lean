import OMAStatements.S_mo_439336
import Mathlib

/-!
Homomorphisms between finite graphs form a finite set (they inject into functions). Composing
with an injective homomorphism f : G -> H is an injective map from homomorphisms F -> G to
homomorphisms F -> H, which gives the first implication. For the second, take F = G: the
identity shows hom(G, G) >= 1, so hom(G, H) >= 1 and a homomorphism G -> H exists.
-/

namespace OMA.Q439336

theorem fin {W V : Type} [Finite W] [Finite V] (F : SimpleGraph W) (G : SimpleGraph V) :
    Finite (F →g G) :=
  Finite.of_injective (fun φ : F →g G => (φ : W → V)) DFunLike.coe_injective

end OMA.Q439336

theorem OMA.Q439336.nonrev : ∃ (G : SimpleGraph (Fin 2)) (H : SimpleGraph (Fin 1)),
    Nonempty (G →g H) ∧ ¬ OMA.S_mo_439336.HomLE G H := by
  refine ⟨⊥, ⊥, ⟨⟨fun _ => 0, fun h => absurd h (by simp)⟩⟩, ?_⟩
  intro h
  have h1 := h (Fin 1) ⊥
  have : Finite ((⊥ : SimpleGraph (Fin 1)) →g (⊥ : SimpleGraph (Fin 2))) := OMA.Q439336.fin _ _
  let φ0 : (⊥ : SimpleGraph (Fin 1)) →g (⊥ : SimpleGraph (Fin 2)) :=
    ⟨fun _ => 0, fun h => absurd h (by simp)⟩
  let φ1 : (⊥ : SimpleGraph (Fin 1)) →g (⊥ : SimpleGraph (Fin 2)) :=
    ⟨fun _ => 1, fun h => absurd h (by simp)⟩
  have hne : φ0 ≠ φ1 := by
    intro e
    have := congrArg (fun χ : (⊥ : SimpleGraph (Fin 1)) →g (⊥ : SimpleGraph (Fin 2)) => χ 0) e
    simp [φ0, φ1] at this
  have : Nontrivial ((⊥ : SimpleGraph (Fin 1)) →g (⊥ : SimpleGraph (Fin 2))) := ⟨⟨φ0, φ1, hne⟩⟩
  have h2 := Finite.one_lt_card_iff_nontrivial.mpr this
  have : Subsingleton ((⊥ : SimpleGraph (Fin 1)) →g (⊥ : SimpleGraph (Fin 1))) := by
    constructor
    intro a b
    apply DFunLike.coe_injective
    funext w
    exact Subsingleton.elim _ _
  have h3 := Nat.card_of_subsingleton (SimpleGraph.Hom.id : (⊥ : SimpleGraph (Fin 1)) →g ⊥)
  omega

theorem OMA.solution : type_of% @OMA.S_mo_439336.main := by
  intro V V' _ _ G H
  refine ⟨?_, ?_, OMA.Q439336.nonrev⟩
  · rintro ⟨f, hf⟩ W _ F
    have := OMA.Q439336.fin F H
    apply Nat.card_le_card_of_injective (fun φ : F →g G => f.comp φ)
    intro φ ψ h
    apply DFunLike.coe_injective
    funext w
    have := congrArg (fun χ : F →g H => χ w) h
    exact hf this
  · intro h
    have h1 := h V G
    have := OMA.Q439336.fin G H
    have := OMA.Q439336.fin G G
    have h2 : 0 < Nat.card (G →g G) := Nat.card_pos_iff.mpr ⟨⟨SimpleGraph.Hom.id⟩, inferInstance⟩
    exact (Nat.card_pos_iff.mp (lt_of_lt_of_le h2 h1)).1
