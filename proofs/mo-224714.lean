import OMAStatements.S_mo_224714

/-!
# Proof of MathOverflow 224714

In `completeBipartiteGraph A B`, the induced subgraph on `treePart a = {Sum.inl a} ∪ {Sum.inr b}`
is a star centered at `Sum.inl a` (hence a tree), while its complement `{v | v ∉ treePart a}`
consists solely of left vertices `Sum.inl a'` (`a' ≠ a`), which have no edges between them.
-/

namespace OMA.S_mo_224714_proof

open OMA.S_mo_224714 SimpleGraph

private lemma star_isAcyclic {V : Type*} {G : SimpleGraph V} (r : V)
    (hstar : ∀ u v : V, G.Adj u v → u = r ∨ v = r) : G.IsAcyclic := by
  intro u c hc
  rw [Walk.isCycle_def] at hc
  rcases hc with ⟨htrail, hne, hnod⟩
  cases c with
  | nil => exact hne rfl
  | @cons _ v _ huv rest =>
    cases rest with
    | nil => exact huv.ne rfl
    | @cons _ w _ hvw rest2 =>
      cases rest2 with
      | nil =>
        have hed := htrail.edges_nodup
        simp [Sym2.eq_swap] at hed
      | @cons _ x _ hwx rest3 =>
        simp only [Walk.support_cons, List.tail_cons, List.nodup_cons] at hnod
        by_cases hur : u = r
        · have hvne : v ≠ r := hur ▸ huv.ne.symm
          have hwr : w = r := (hstar v w hvw).resolve_left hvne
          have hw_mem : w ∈ rest3.support := by
            rw [hwr, ← hur]
            exact Walk.end_mem_support rest3
          exact hnod.2.1 hw_mem
        · have hvr : v = r := (hstar u v huv).resolve_left hur
          have hwne : w ≠ r := hvr ▸ hvw.ne.symm
          have hxr : x = r := (hstar w x hwx).resolve_left hwne
          have hv_mem : v ∈ w :: rest3.support := by
            rw [hvr, ← hxr]
            exact List.mem_cons_of_mem _ (Walk.start_mem_support rest3)
          exact hnod.1 hv_mem

private lemma main_proof : type_of% @OMA.S_mo_224714.main := by
  intro A B a
  let T := (completeBipartiteGraph A B).induce (treePart (B := B) a)
  let root : (treePart (B := B) a) := ⟨Sum.inl a, Or.inl rfl⟩
  refine ⟨?_, ?_⟩
  · rw [isTree_iff]
    refine ⟨?_, ?_⟩
    · rw [connected_iff_exists_forall_reachable]
      refine ⟨root, fun v => ?_⟩
      rcases v with ⟨a₀ | b, hv⟩
      · have hEq : a₀ = a := by
          rcases hv with h | h
          · exact Sum.inl.inj h
          · simp at h
        subst hEq
        exact Reachable.refl _
      · have hadj : T.Adj root ⟨Sum.inr b, hv⟩ := by
          simp [T, root, completeBipartiteGraph]
        exact hadj.reachable
    · refine star_isAcyclic root (fun u v huv => ?_)
      rcases u with ⟨u₀ | b₁, hu⟩ <;> rcases v with ⟨v₀ | b₂, hv⟩
      · simp [T, completeBipartiteGraph] at huv
      · left
        rcases hu with h | h
        · exact Subtype.ext h
        · simp at h
      · right
        rcases hv with h | h
        · exact Subtype.ext h
        · simp at h
      · simp [T, completeBipartiteGraph] at huv
  · intro x hx y hy hadj
    rcases x with x₀ | b₁ <;> rcases y with y₀ | b₂
    · simp [completeBipartiteGraph] at hadj
    · exact hy (Or.inr rfl)
    · exact hx (Or.inr rfl)
    · simp [completeBipartiteGraph] at hadj

end OMA.S_mo_224714_proof

open OMA.S_mo_224714_proof in
theorem OMA.solution : type_of% @OMA.S_mo_224714.main := main_proof
