import OMAStatements.S_mo_95329

open OMA.S_mo_95329

theorem OMA.solution : type_of% @OMA.S_mo_95329.main := by
  classical
  intro n P
  let H := Subgroup.closure (P : Set (Equiv.Perm (Fin n)))
  let T := Finset.univ.filter fun g : Equiv.Perm (Fin n) => g ∈ H
  have hT (g) : g ∈ T ↔ g ∈ H := by simp [T]
  have hC : isCandidate P T := by
    refine ⟨(hT 1).mpr H.one_mem, ?_, ?_, ?_⟩
    · intro g hg
      exact (hT g).mpr (Subgroup.subset_closure hg)
    · intro a ha
      exact (hT _).mpr (H.inv_mem ((hT a).mp ha))
    · intro a ha b hb
      exact (hT _).mpr (H.mul_mem ((hT a).mp ha) ((hT b).mp hb))
  have hgenerated :
      (Finset.univ.filter fun g =>
        ∀ S ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).powerset,
          isCandidate P S → g ∈ S) = T := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hg
      exact hg T (Finset.mem_powerset.mpr (Finset.subset_univ _)) hC
    · intro hg S _ hS
      let K : Subgroup (Equiv.Perm (Fin n)) :=
        { carrier := S
          one_mem' := hS.1
          inv_mem' := hS.2.2.1 _
          mul_mem' := fun {a b} ha hb => hS.2.2.2 a ha b hb }
      exact ((Subgroup.closure_le K).mpr hS.2.1 : H ≤ K) ((hT g).mp hg)
  have htcard : T.card = Nat.card H := by
    have hs : (T : Set (Equiv.Perm (Fin n))) = (H : Set _) := Set.ext hT
    rw [← Set.ncard_coe_finset, hs]
    rfl
  unfold generatedOrder
  rw [hgenerated, htcard]
