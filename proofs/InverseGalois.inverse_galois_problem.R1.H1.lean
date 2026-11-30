import OMAReductions.R_InverseGalois_inverse_galois_problem_R1
import Mathlib

/-!
A nontrivial finite group embeds, by its regular representation, as a nontrivial subgroup of
the permutations of Fin n with n its order; the hypothesis gives a separable polynomial whose
Galois group is that subgroup, and its splitting field is a Galois extension. The trivial group
is the Galois group of the polynomial X.
-/

namespace InverseGaloisBridge

open Polynomial

theorem realize_of_poly (G : Type) [Group G] (f : Polynomial ℚ) (hf : f.Separable)
    (e : G ≃* f.Gal) : InverseGalois.IsRealizable ℚ G := by
  have hG : IsGalois ℚ f.SplittingField := by
    haveI : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    exact IsGalois.of_separable_splitting_field hf
  exact ⟨⟨{ L := f.SplittingField
            to_field := inferInstance
            to_algebra := inferInstance
            to_isGalois := hG
            iso := e }⟩⟩

theorem exists_poly
    (h : ∀ (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n))), 2 ≤ n → Nontrivial H →
      ∃ f : Polynomial ℚ, f.Separable ∧ Nonempty (H ≃* f.Gal))
    (G : Type) [Fintype G] [Group G] :
    ∃ f : Polynomial ℚ, f.Separable ∧ Nonempty (G ≃* f.Gal) := by
  rcases subsingleton_or_nontrivial G with hs | hn
  · let _ : Unique G := uniqueOfSubsingleton 1
    exact ⟨X, separable_X, ⟨MulEquiv.ofUnique⟩⟩
  · let θ : G →* Equiv.Perm (Fin (Fintype.card G)) :=
      ((Fintype.equivFin G).permCongrHom.toMonoidHom).comp (MulAction.toPermHom G G)
    have hinj : Function.Injective θ := by
      intro a b hab
      have h1 : MulAction.toPermHom G G a = MulAction.toPermHom G G b :=
        (Fintype.equivFin G).permCongrHom.injective hab
      exact MulAction.toPerm_injective h1
    have hnt : Nontrivial θ.range := (MonoidHom.ofInjective hinj).symm.toEquiv.nontrivial
    obtain ⟨f, hf, ⟨iso⟩⟩ := h (Fintype.card G) θ.range Fintype.one_lt_card hnt
    exact ⟨f, hf, ⟨(MonoidHom.ofInjective hinj).trans iso⟩⟩

end InverseGaloisBridge

theorem OMA.solution : OMA.R_InverseGalois_inverse_galois_problem_R1.H1 := by
  intro h G _ _
  obtain ⟨f, hf, ⟨e⟩⟩ := InverseGaloisBridge.exists_poly h G
  exact InverseGaloisBridge.realize_of_poly G f hf e
