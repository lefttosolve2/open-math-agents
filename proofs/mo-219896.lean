import OMAStatements.S_mo_219896
import Mathlib

namespace OMA.P_mo_219896

open groupHomology

theorem key {H : Type} [Group H] [Finite H] {V : Type} [AddCommGroup V] [Finite V]
    (ρ : Representation ℤ H V) :
    Finite (H1 (Rep.of ρ)) ∧ Nat.card (H1 (Rep.of ρ)) ≤ Nat.card V ^ (Nat.card H - 1) := by
  classical
  have hs : Function.Surjective (H1π (Rep.of ρ)) :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance
  let s := Function.surjInv hs
  let F : H1 (Rep.of ρ) → ({g : H // g ≠ 1} → V) := fun h g => (s h).1 g.1
  have hF : Function.Injective F := by
    intro h1 h2 hEq
    have e : (s h1).1 - (s h2).1 = Finsupp.single 1 ((s h1).1 1 - (s h2).1 1) := by
      ext g
      by_cases hg : g = 1
      · subst hg; simp
      · have := congrFun hEq ⟨g, hg⟩
        simp only [F] at this
        simp [Finsupp.single_apply, Ne.symm hg, this]
    have hb : (s h1).1 - (s h2).1 ∈ boundaries₁ (Rep.of ρ) := by
      rw [e]; exact single_one_mem_boundaries₁ _
    have := (H1π_eq_iff (s h1) (s h2)).2 hb
    rwa [Function.surjInv_eq hs, Function.surjInv_eq hs] at this
  haveI : Finite ({g : H // g ≠ 1} → V) := Pi.finite
  refine ⟨Finite.of_injective F hF, ?_⟩
  calc Nat.card (H1 (Rep.of ρ)) ≤ Nat.card ({g : H // g ≠ 1} → V) :=
        Nat.card_le_card_of_injective F hF
    _ = Nat.card V ^ Nat.card {g : H // g ≠ 1} := Nat.card_fun
    _ = Nat.card V ^ (Nat.card H - 1) := by
        congr 1
        haveI := Fintype.ofFinite H
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
          Fintype.card_subtype_eq]

end OMA.P_mo_219896

open OMA.P_mo_219896 in
theorem OMA.solution : type_of% @OMA.S_mo_219896.main := by
  intro G _ _ p hp hpg N _
  haveI : Finite (Abelianization N) := by
    first
      | exact inferInstance
      | exact Finite.of_surjective (Abelianization.of : N →* Abelianization N)
          (fun x => QuotientGroup.mk_surjective x)
  haveI : Finite (Additive (Abelianization N)) := by
    first
      | exact inferInstance
      | exact (inferInstance : Finite (Abelianization N))
  obtain ⟨h1, h2⟩ := key (OMA.S_mo_219896.conjRep N)
  obtain ⟨h3, h4⟩ := key (OMA.S_mo_219896.quotientConjRep N)
  exact ⟨h1, h3, h2, h4⟩
