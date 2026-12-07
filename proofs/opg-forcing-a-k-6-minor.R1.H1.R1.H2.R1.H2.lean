import OMAReductions.R_opg_forcing_a_k_6_minor_R1_H1_R1_H2_R1

open OMA.S_opg_forcing_a_k_6_minor
namespace LowTriangle

/-- Three common neighbors of one triangle, matched into a disjoint triangle, give a K₆ minor. -/
theorem matched {T : Type} (J : SimpleGraph T) (f : Fin 3 × Fin 3 ↪ T)
    (h0 : ∀ i j, i≠j → J.Adj (f (0,i)) (f (0,j)))
    (h2 : ∀ i j, i≠j → J.Adj (f (2,i)) (f (2,j)))
    (h01 : ∀ i j, J.Adj (f (0,i)) (f (1,j)))
    (h12 : ∀ i, J.Adj (f (1,i)) (f (2,i))) : HasCompleteMinor J 6 := by
  let B : Fin 3 ⊕ Fin 3 → Set T := Sum.elim (fun i => {f (0,i)}) (fun i => {f (1,i),f (2,i)})
  have con (i : Fin 3 ⊕ Fin 3) : (J.induce (B i)).Connected := by
    cases i with
    | inl i => change (J.induce {f (0,i)}).Connected; exact SimpleGraph.Connected.of_subsingleton
    | inr i => exact SimpleGraph.induce_pair_connected_of_adj (h12 i)
  have dis : Pairwise fun i j => Disjoint (B i) (B j) := by
    intro i j hij
    cases i <;> cases j <;> simp_all [B,Set.disjoint_left, f.injective.eq_iff]
  have cross : ∀ i j, i≠j → ∃ x ∈ B i, ∃ y ∈ B j, J.Adj x y := by
    rintro (i|i) (j|j) hn
    · exact ⟨_,rfl,_,rfl,h0 i j (by simpa using hn)⟩
    · exact ⟨_,rfl,_,Set.mem_insert _ _,h01 i j⟩
    · exact ⟨_,Set.mem_insert _ _,_,rfl,(h01 j i).symm⟩
    · exact ⟨_,Set.mem_insert_of_mem _ rfl,_,Set.mem_insert_of_mem _ rfl,h2 i j (by simpa using hn)⟩
  let e : (Fin 3 ⊕ Fin 3) ≃ Fin 6 := finSumFinEquiv
  exact ⟨fun i => B (e.symm i), fun i => con _,fun _ _ hij => dis (e.symm.injective.ne hij),
    fun _ _ hij => cross _ _ (e.symm.injective.ne hij)⟩

end LowTriangle

theorem OMA.solution : OMA.R_opg_forcing_a_k_6_minor_R1_H1_R1_H2_R1.H2 := by
  rintro T J ⟨f,h0,h2,h01,h12⟩
  exact LowTriangle.matched J f h0 h2 h01 h12
