import OMAStatements.S_mo_95337

-- Reduction mo-95337.R1 of Subgroups of M-groups
-- Credit: @para1lel

namespace OMA.R_mo_95337_R1

open OMA.S_mo_95337 (IsMGroup inducedClassFun)

private theorem induce_top {G : Type} [Group G] [Finite G] (χ : G →* ℂˣ) (g : G) :
    inducedClassFun (⊤ : Subgroup G) (fun h => (χ h : ℂ)) g = (χ g : ℂ) := by
  classical
  let _ := Fintype.ofFinite G
  have hConj (x : G) : χ (x * g * x⁻¹) = χ g := by
    simp only [map_mul, map_inv]
    rw [mul_comm (χ x) (χ g), mul_assoc, mul_inv_cancel, mul_one]
  have hCard : (Fintype.card G : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [inducedClassFun, Subgroup.card_top]
  simp only [Subgroup.mem_top, dite_true, hConj,
    finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Nat.card_eq_fintype_card]
  exact inv_mul_cancel_left₀ hCard _

/-- One descent step for a nonlinear irreducible character. The inducing character
on the proper M-subgroup may have any degree. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], IsMGroup G →
    ∀ V : FDRep ℂ G, CategoryTheory.Simple V →
      (¬ ∃ χ : G →* ℂˣ, ∀ g : G, (χ g : ℂ) = V.character g) →
      ∃ (K : Subgroup G) (_ : K ≠ ⊤), IsMGroup K ∧
        ∃ W : FDRep ℂ K, CategoryTheory.Simple W ∧
          ∀ g : G, inducedClassFun K W.character g = V.character g

/-- Transitivity of induction for the finite-sum formula, including the change
from a subgroup of a subgroup to its image in the ambient group. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (K : Subgroup G) (H : Subgroup K)
    (ψ : H → ℂ) (g : G),
    inducedClassFun K (inducedClassFun H ψ) g =
      inducedClassFun (H.map K.subtype)
        (fun h => ψ ((H.equivMapOfInjective K.subtype Subtype.val_injective).symm h)) g

/-- An isomorphism transports the M-group property. -/
def H3 : Prop :=
  ∀ (G K : Type) [Group G] [Group K] [Finite G] [Finite K],
    (G ≃* K) → IsMGroup G → IsMGroup K

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_95337.main := by
  intro hDescent hTrans hIso
  classical
  let P (n : ℕ) := ∀ (G : Type) [Group G] [Finite G], Nat.card G = n →
    IsMGroup G → ∀ V : FDRep ℂ G, CategoryTheory.Simple V →
      ∃ H : Subgroup G, IsMGroup H ∧ ∃ θ : H →* ℂˣ,
        ∀ g : G, inducedClassFun H (fun h => (θ h : ℂ)) g = V.character g
  have hP (n : ℕ) : P n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro G _ _ hCard hMG V hSimple
        by_cases hLinear : ∃ χ : G →* ℂˣ, ∀ g : G, (χ g : ℂ) = V.character g
        · obtain ⟨χ, hχ⟩ := hLinear
          exact ⟨⊤, hIso G _ Subgroup.topEquiv.symm hMG, χ.comp (⊤ : Subgroup G).subtype,
            fun g => (induce_top χ g).trans (hχ g)⟩
        · obtain ⟨K, hProper, hMK, W, hWSimple, hW⟩ := hDescent G hMG V hSimple hLinear
          have hLt : Nat.card K < n := by
            rw [← hCard]
            exact lt_of_not_ge fun h => hProper (K.eq_top_of_le_card h)
          obtain ⟨H, hMH, θ, hθ⟩ := ih (Nat.card K) hLt K rfl hMK W hWSimple
          let e := H.equivMapOfInjective K.subtype Subtype.val_injective
          refine ⟨H.map K.subtype, hIso H _ e hMH, θ.comp e.symm.toMonoidHom, ?_⟩
          intro g
          calc
            _ = inducedClassFun K (inducedClassFun H (fun h => (θ h : ℂ))) g :=
              (hTrans G K H (fun h => (θ h : ℂ)) g).symm
            _ = inducedClassFun K W.character g := by rw [funext hθ]
            _ = V.character g := hW g
  intro G _ _
  exact hP (Nat.card G) G rfl

end OMA.R_mo_95337_R1
