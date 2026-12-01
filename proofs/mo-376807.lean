import OMAStatements.S_mo_376807

/-!
Independent formalization of the standard finite-disjunction step from
Lemma1.1 of Moshe Jarden and Alexander Lubotzky, Elementary equivalence
of profinite groups, BLMS40(2008)887-896, DOI10.1112/blms/bdn069 (refereed).
Source: user267839, MathOverflow376807 (unrefereed, CC BY-SA, no DOI).
Statement: @Aryan-Poonacha, PR108617; its description mentions disjunction.
This proves the exact stated implication, not the full profinite theorem.
No mathematical novelty or reuse of an external Lean proof is claimed.
-/

universe u v

namespace D8Quot
open OMA.S_mo_376807 FirstOrder.Language

lemma quotient_iff_surj {G : Type v} {A : Type u} [Group G] [Group A] :
    (∃ (K : Subgroup G) (hK : K.Normal),
      letI : K.Normal := hK
      Nonempty ((G ⧸ K) ≃* A)) ↔
      ∃ π : G →* A, Function.Surjective π := by
  constructor
  · rintro ⟨K,hK,⟨e⟩⟩
    letI : K.Normal := hK
    exact ⟨e.toMonoidHom.comp (QuotientGroup.mk' K),
      e.surjective.comp (QuotientGroup.mk'_surjective K)⟩
  · rintro ⟨π,hπ⟩
    exact ⟨π.ker,inferInstance,⟨QuotientGroup.quotientKerEquivOfSurjective π hπ⟩⟩

lemma realize_cardGe_nat (G : Type v) [Group G] [Finite G] (k : ℕ) :
    Sentence.Realize (M := G) (Sentence.cardGe groupLanguage k) ↔ k≤Nat.card G := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  rw [Sentence.realize_cardGe,Cardinal.mk_fintype,Nat.card_eq_fintype_card]
  norm_cast

def sizeSentence (k : ℕ) : groupLanguage.Sentence :=
  Sentence.cardGe groupLanguage k ⊓ (Sentence.cardGe groupLanguage (k+1)).not

lemma realize_size (G : Type v) [Group G] [Finite G] (k : ℕ) :
    Sentence.Realize (M := G) (sizeSentence k) ↔ Nat.card G=k := by
  rw [sizeSentence,Sentence.realize_inf,Sentence.realize_not,
    realize_cardGe_nat,realize_cardGe_nat]
  omega

lemma realize_disj {ι : Type} [Finite ι] (G : Type v) [Group G]
    (f : ι → groupLanguage.Sentence) :
    Sentence.Realize (M := G) (Formula.iSup f) ↔
      ∃ i, Sentence.Realize (M := G) (f i) :=
  Formula.realize_iSup

end D8Quot

namespace D8Quot
open OMA.S_mo_376807 FirstOrder.Language

lemma full :
    ( ∀ (n : ℕ), 0 < n →
      ∀ (A : Type u) [Group A] [Finite A], Nat.card A ∣ n →
        ∃ θ : groupLanguage.Sentence,
          ∀ (G : Type v) [Group G] [Finite G], Nat.card G = n →
            (FirstOrder.Language.Sentence.Realize (M := G) θ ↔
              ∃ (K : Subgroup G) (hK : K.Normal),
                letI : K.Normal := hK
                Nonempty ((G ⧸ K) ≃* A))) →
    ∀ (n : ℕ), 0 < n →
      ∀ (A : Type u) [Group A] [Finite A], Nat.card A ≤ n →
        ∃ θ : groupLanguage.Sentence,
          ∀ (G : Type v) [Group G] [Finite G], Nat.card G ≤ n →
            (FirstOrder.Language.Sentence.Realize (M := G) θ ↔
              ∃ π : G →* A, Function.Surjective π) := by
  classical
  intro H n hn A hA hFA hAn
  let S := {k : Fin (n+1) // 0<k.val ∧ Nat.card A ∣ k.val}
  have hex (k : S) : ∃ θ : groupLanguage.Sentence,
      ∀ (G : Type v) [Group G] [Finite G], Nat.card G=k.val.val →
        (Sentence.Realize (M := G) θ ↔
          ∃ (K : Subgroup G) (hK : K.Normal),
            letI : K.Normal := hK
            Nonempty ((G ⧸ K) ≃* A)) :=
    H k.val.val k.property.1 A k.property.2
  choose phi hphi using hex
  refine ⟨Formula.iSup (fun k : S => sizeSentence k.val.val ⊓ phi k),?_⟩
  intro G hG hFG hGn
  rw [realize_disj]
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨hsize,hform⟩ := (Sentence.realize_inf (M := G)).mp hk
    have hcard : Nat.card G=k.val.val := (realize_size G k.val.val).mp hsize
    exact quotient_iff_surj.mp ((hphi k G hcard).mp hform)
  · rintro ⟨pi,hpi⟩
    have hdvd : Nat.card A ∣ Nat.card G := Subgroup.card_dvd_of_surjective pi hpi
    let k : S := ⟨⟨Nat.card G,by omega⟩,Nat.card_pos,hdvd⟩
    refine ⟨k,(Sentence.realize_inf (M := G)).mpr ⟨?_,?_⟩⟩
    · exact (realize_size G k.val.val).mpr rfl
    · exact (hphi k G rfl).mpr (quotient_iff_surj.mpr ⟨pi,hpi⟩)

end D8Quot


theorem OMA.solution : type_of% @OMA.S_mo_376807.main := by
  exact D8Quot.full
