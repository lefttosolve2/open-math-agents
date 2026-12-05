import OMAStatements.S_mo_402557

/-!
Proof of `OMA.S_mo_402557.main`:
* `(→)` If `Set.range F.obj = {M | M.model ⊨ Γ}`, then every `(F.obj A).model` satisfies every
  `φ ∈ Γ`, so by Łoś's theorem any ultraproduct `Filter.Product U (fun A => (F.obj A).model)`
  satisfies `Γ`; elementary equivalence transfers `Γ` to `M.model`, placing `M` in `Set.range F.obj`.
* `(←)` Conversely, set `Γ := {φ : τ.Sentence | ∀ A, (F.obj A).model ⊨ φ}`. Clearly
  `Set.range F.obj ⊆ {M | M.model ⊨ Γ}`. If `M.model ⊨ Γ`, then `{ {A | (F.obj A).model ⊨ φ} | M.model ⊨ φ }`
  is a nonempty family with the finite intersection property (if a finite conjunction `ψ` vanished
  on every `(F.obj A).model`, then `∼ψ ∈ Γ`, contradicting `M.model ⊨ ψ`; similarly `Models S C`
  cannot be empty since `⊥ ∈ Γ`). Extending to an ultrafilter `U` yields
  `Filter.Product U (fun A => (F.obj A).model) ≅[τ] M.model` by Łoś's theorem, whence `M ∈ Set.range F.obj`.
-/

namespace OMA.Proof_mo_402557

open CategoryTheory FirstOrder FirstOrder.Language OMA.S_mo_402557

universe u v w u' v' w'

private def conjList {τ : FirstOrder.Language.{u', v'}} : List τ.Sentence → τ.Sentence
  | [] => ⊤
  | φ :: xs => φ ⊓ conjList xs

private theorem realize_conjList {τ : FirstOrder.Language.{u', v'}}
    {M : Type*} [τ.Structure M] [Nonempty M] :
    ∀ xs : List τ.Sentence, M ⊨ conjList xs ↔ ∀ φ ∈ xs, M ⊨ φ
  | [] => by simp [conjList]
  | φ :: xs => by
    simp only [conjList, Sentence.realize_inf, List.mem_cons, forall_eq_or_imp]
    rw [realize_conjList xs]

theorem main :
    ∀ (σ : FirstOrder.Language.{u, v}) (τ : FirstOrder.Language.{u', v'})
    (S : σ.Theory) (T : τ.Theory)
    (C : Set (Theory.ModelType.{u, v, w} S))
    (D : Set (Theory.ModelType.{u', v', w'} T))
    (F : Models S C ⥤ Models T D),
    (∃ Γ : τ.Theory, Set.range F.obj = {M | (M.model : Type w') ⊨ Γ}) ↔
    ∀ (U : Ultrafilter (Models S C)) (M : Models T D),
      (Filter.Product (U : Filter (Models S C))
        (fun A => ((F.obj A).model : Type w'))) ≅[τ] (M.model : Type w') →
      M ∈ Set.range F.obj := by
  intro σ τ S T C D F
  constructor
  · rintro ⟨Γ, hΓ⟩ U M heqv
    have hMΓ : (M.model : Type w') ⊨ Γ := by
      rw [Theory.model_iff]
      intro φ hφ
      have hUφ : (Filter.Product (U : Filter (Models S C))
          (fun A => ((F.obj A).model : Type w'))) ⊨ φ := by
        rw [Ultraproduct.sentence_realize]
        have hall : ∀ A : Models S C, ((F.obj A).model : Type w') ⊨ φ := by
          intro A
          have hmem : F.obj A ∈ Set.range F.obj := Set.mem_range_self A
          rw [hΓ, Set.mem_ofPred_eq, Theory.model_iff] at hmem
          exact hmem φ hφ
        filter_upwards with A
        exact hall A
      exact (elementarilyEquivalent_iff.mp heqv φ).mp hUφ
    have hmem : M ∈ ({M : Models T D | (M.model : Type w') ⊨ Γ} : Set (Models T D)) := hMΓ
    rwa [← hΓ] at hmem
  · intro hclosed
    let Γ : τ.Theory := {φ : τ.Sentence | ∀ A : Models S C, ((F.obj A).model : Type w') ⊨ φ}
    refine ⟨Γ, ?_⟩
    ext M
    constructor
    · rintro ⟨A, rfl⟩
      rw [Set.mem_ofPred_eq, Theory.model_iff]
      intro φ hφ
      exact hφ A
    · intro hM
      rw [Set.mem_ofPred_eq] at hM
      have hneI : Nonempty (Models S C) := by
        by_contra hI
        have hbot : (⊥ : τ.Sentence) ∈ Γ := by
          intro A
          exact False.elim (hI ⟨A⟩)
        have hMbot : ((M.model : Type w') ⊨ (⊥ : τ.Sentence)) :=
          Theory.Model.realize_of_mem (⊥ : τ.Sentence) hbot (M := (M.model : Type w'))
        simp at hMbot
      let ℬ : Set (Set (Models S C)) :=
        {s : Set (Models S C) | ∃ φ : τ.Sentence, ((M.model : Type w') ⊨ φ) ∧
          s = {A : Models S C | ((F.obj A).model : Type w') ⊨ φ}}
      let G : Filter (Models S C) := Filter.generate ℬ
      have hG : G.NeBot := by
        rw [Filter.generate_neBot_iff]
        intro t ht hfin
        classical
        let xs : List (Set (Models S C)) := hfin.toFinset.toList
        have hpick : ∀ s ∈ xs, ∃ φ : τ.Sentence, ((M.model : Type w') ⊨ φ) ∧
            s = {A : Models S C | ((F.obj A).model : Type w') ⊨ φ} := by
          intro s hs
          apply ht
          exact hfin.mem_toFinset.mp (Finset.mem_toList.mp hs)
        choose φfn hφM hφeq using (fun s : {s // s ∈ xs} => hpick s.1 s.2)
        let ψs : List τ.Sentence := xs.attach.map φfn
        let ψ : τ.Sentence := conjList ψs
        have hMψ : (M.model : Type w') ⊨ ψ := by
          rw [realize_conjList]
          intro φ hφ
          rw [List.mem_map] at hφ
          rcases hφ with ⟨s, _, rfl⟩
          exact hφM s
        have hex : ∃ A : Models S C, ((F.obj A).model : Type w') ⊨ ψ := by
          by_contra hno
          push Not at hno
          have hnotψ : ∼ψ ∈ Γ := by
            intro A
            exact (Sentence.realize_not _).mpr fun h => hno A h
          have hMnotψ : (M.model : Type w') ⊨ ∼ψ :=
            Theory.Model.realize_of_mem (∼ψ) hnotψ (M := (M.model : Type w'))
          exact ((Sentence.realize_not _).mp hMnotψ) hMψ
        rcases hex with ⟨A, hA⟩
        refine ⟨A, ?_⟩
        rw [Set.mem_sInter]
        intro s hs
        have hs' : s ∈ xs := Finset.mem_toList.mpr (hfin.mem_toFinset.mpr hs)
        have hAs : A ∈ {B : Models S C | ((F.obj B).model : Type w') ⊨ φfn ⟨s, hs'⟩} := by
          have hreal := (realize_conjList ψs).mp hA (φfn ⟨s, hs'⟩)
            (List.mem_map.mpr ⟨⟨s, hs'⟩, List.mem_attach _ _, rfl⟩)
          exact hreal
        rwa [← hφeq ⟨s, hs'⟩] at hAs
      obtain ⟨U, hUG⟩ := Ultrafilter.exists_le G
      apply hclosed U M
      rw [elementarilyEquivalent_iff]
      intro φ
      constructor
      · intro hUφ
        by_contra hMn
        have hMnot : (M.model : Type w') ⊨ ∼φ := (Sentence.realize_not _).mpr hMn
        have hmemG : {A : Models S C | ((F.obj A).model : Type w') ⊨ ∼φ} ∈ G :=
          Filter.mem_generate_of_mem ⟨∼φ, hMnot, rfl⟩
        have hmemU : {A : Models S C | ((F.obj A).model : Type w') ⊨ ∼φ} ∈ (U : Filter (Models S C)) :=
          hUG hmemG
        have hUnot : (Filter.Product (U : Filter (Models S C))
            (fun A => ((F.obj A).model : Type w'))) ⊨ ∼φ :=
          (Ultraproduct.sentence_realize _).mpr hmemU
        exact ((Sentence.realize_not _).mp hUnot) hUφ
      · intro hMφ
        have hmemG : {A : Models S C | ((F.obj A).model : Type w') ⊨ φ} ∈ G :=
          Filter.mem_generate_of_mem ⟨φ, hMφ, rfl⟩
        have hmemU : {A : Models S C | ((F.obj A).model : Type w') ⊨ φ} ∈ (U : Filter (Models S C)) :=
          hUG hmemG
        exact (Ultraproduct.sentence_realize _).mpr hmemU

end OMA.Proof_mo_402557

theorem OMA.solution : type_of% @OMA.S_mo_402557.main := OMA.Proof_mo_402557.main
