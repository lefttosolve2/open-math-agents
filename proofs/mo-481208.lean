import OMAStatements.S_mo_481208

namespace OMA481208Proof

open OMA.S_mo_481208

private lemma main_proof : type_of% @OMA.S_mo_481208.main := by
  classical
  intro m n DX DY DG hUniv hDom hComp hUnion P W Q V M hClosed A f U T hDG hUfin hU hTfin hT
  have hDXA : DX A := hDom A f hDG
  let f' : Space m → Space n := fun x => if x ∈ A then f x else 0
  have hGraphEq : GraphOn f' Set.univ = GraphOn f A ∪ (Aᶜ ×ˢ ({0} : Set (Space n))) := by
    ext ⟨x, y⟩
    simp only [GraphOn, Set.mem_ofPred_eq, Set.mem_univ, true_and, Set.mem_union,
      Set.mem_prod, Set.mem_compl_iff, Set.mem_singleton_iff, f']
    by_cases hx : x ∈ A
    · simp [hx]
    · simp [hx]
  have hDG' : DG (GraphOn f' Set.univ) := by
    rw [hGraphEq]
    exact hUnion _ _ hDG (hComp A hDXA)
  have hU'fin : (insert A U).Finite := hUfin.insert A
  have hU' : ∀ a ∈ insert A U, DX a := by
    intro a ha
    rcases Set.mem_insert_iff.mp ha with rfl | haU
    · exact hDXA
    · exact hU a haU
  obtain ⟨C, D, hStratC, hStratD, hMap⟩ :=
    hClosed Set.univ f' (insert A U) T isClosed_univ hUniv hDG' hU'fin hU' hTfin hT
  rcases hStratC with ⟨hCfin, hCunion, hCneP, hCdisjW, hCadapt⟩
  let CA : Set (Set (Space m)) := {s ∈ C | s ⊆ A}
  refine ⟨CA, D, ?_, hStratD, ?_⟩
  · refine ⟨hCfin.subset (fun s hs => hs.1), ?_, ?_, ?_, ?_⟩
    · ext x
      simp only [Set.mem_sUnion, Set.mem_ofPred_eq, CA]
      constructor
      · rintro ⟨s, ⟨_, hsA⟩, hxs⟩
        exact hsA hxs
      · intro hxA
        have hxU : x ∈ ⋃₀ C := by rw [hCunion]; trivial
        obtain ⟨s, hsC, hxs⟩ := Set.mem_sUnion.mp hxU
        rcases hCadapt s hsC A (Set.mem_insert A U) with hsA | hdisj
        · exact ⟨s, ⟨hsC, hsA⟩, hxs⟩
        · exact False.elim (Set.disjoint_left.mp hdisj hxs hxA)
    · intro s hs
      exact hCneP s hs.1
    · intro s hs t ht hst
      exact hCdisjW s hs.1 t ht.1 hst
    · intro s hs a ha
      exact hCadapt s hs.1 a (Set.mem_insert_of_mem A ha)
  · intro s hs
    obtain ⟨t, htD, hMt⟩ := hMap s hs.1
    refine ⟨t, htD, ?_⟩
    have hEq : GraphOn f s = GraphOn f' s := by
      ext ⟨x, y⟩
      simp only [GraphOn, Set.mem_ofPred_eq, f']
      constructor
      · rintro ⟨hxs, rfl⟩
        exact ⟨hxs, by simp [hs.2 hxs]⟩
      · rintro ⟨hxs, rfl⟩
        exact ⟨hxs, by simp [hs.2 hxs]⟩
    rwa [hEq]

end OMA481208Proof

theorem OMA.solution : type_of% @OMA.S_mo_481208.main :=
  OMA481208Proof.main_proof
