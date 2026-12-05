import OMAStatements.S_mo_219896
import Mathlib

open groupHomology in
theorem OMA.aux219896 {G : Type} [Group G] [Finite G] (A : Rep.{0} ℤ G) [Finite A] :
    Finite (H1 A) ∧ Nat.card (H1 A) ≤ Nat.card A ^ (Nat.card G - 1) := by
  classical
  have : Finite (G →₀ A) := Finite.of_equiv (G → A) Finsupp.equivFunOnFinite.symm
  have hsurj : Function.Surjective (H1π A) :=
    (ModuleCat.epi_iff_surjective (H1π A)).1 inferInstance
  have : Finite (H1 A) := Finite.of_surjective _ hsurj
  refine ⟨inferInstance, ?_⟩
  let σ : H1 A → cycles₁ A := Function.surjInv hsurj
  have hσ : ∀ h, H1π A (σ h) = h := Function.surjInv_eq hsurj
  let Φ : H1 A × A → (G →₀ A) := fun q => (σ q.1).1 + Finsupp.single 1 q.2
  have hΦ : Function.Injective Φ := by
    rintro ⟨h, a⟩ ⟨h', a'⟩ e
    have e' : (σ h).1 + Finsupp.single 1 a = (σ h').1 + Finsupp.single 1 a' := e
    have e2 : (σ h).1 - (σ h').1 = Finsupp.single 1 (a' - a) := by
      rw [Finsupp.single_sub, sub_eq_sub_iff_add_eq_add]; exact e'.trans (add_comm _ _)
    have e3 : h = h' := by
      rw [← hσ h, ← hσ h', H1π_eq_iff, e2]
      exact single_one_mem_boundaries₁ _
    subst e3
    have e4 : Finsupp.single (1 : G) a = Finsupp.single 1 a' := add_left_cancel e'
    have e5 : a = a' := Finsupp.single_injective 1 e4
    rw [e5]
  have hc := Nat.card_le_card_of_injective Φ hΦ
  rw [Nat.card_prod, Nat.card_congr (Finsupp.equivFunOnFinite (α := G) (M := A)), Nat.card_fun] at hc
  have hG : 0 < Nat.card G := Nat.card_pos
  have hA : 0 < Nat.card A := Nat.card_pos
  have : Nat.card A ^ Nat.card G = Nat.card A ^ (Nat.card G - 1) * Nat.card A := by
    rw [← pow_succ, Nat.sub_add_cancel hG]
  rw [this] at hc
  exact Nat.le_of_mul_le_mul_right hc hA

theorem OMA.solution : type_of% @OMA.S_mo_219896.main := by
  intro G _ _ p hp hG N _
  have : Finite (Abelianization N) := inferInstance
  have : Finite (Additive (Abelianization N)) := inferInstanceAs (Finite (Abelianization N))
  obtain ⟨h1, h2⟩ := OMA.aux219896 (Rep.of (OMA.S_mo_219896.conjRep N))
  obtain ⟨h3, h4⟩ := OMA.aux219896 (Rep.of (OMA.S_mo_219896.quotientConjRep N))
  exact ⟨h1, h3, h2, h4⟩
