import OMAStatements.S_mo_224714

namespace OMA.P_mo_224714

open OMA.S_mo_224714

theorem solution : type_of% @OMA.S_mo_224714.main := by
  intro A B a
  let H := (completeBipartiteGraph A B).induce (treePart (B := B) a)
  let root : ↥(treePart (B := B) a) := ⟨Sum.inl a, Or.inl rfl⟩
  have hadj_iff : ∀ u v : ↥(treePart (B := B) a), H.Adj u v ↔
      (u = root ∧ v.1.isRight) ∨ (v = root ∧ u.1.isRight) := by
    intro u v
    constructor
    · intro huv
      rcases u with ⟨u, hu⟩
      rcases v with ⟨v, hv⟩
      change (completeBipartiteGraph A B).Adj u v at huv
      rcases hu with rfl | huR <;> rcases hv with rfl | hvR
      · simp [completeBipartiteGraph] at huv
      · left; exact ⟨rfl, hvR⟩
      · right; exact ⟨rfl, huR⟩
      · cases u <;> cases v <;> simp [completeBipartiteGraph] at huR hvR huv
    · rintro (⟨rfl, hvR⟩ | ⟨rfl, huR⟩)
      · rcases v with ⟨v, _⟩
        cases v with
        | inl _ => simp at hvR
        | inr b => exact Or.inl ⟨rfl, rfl⟩
      · rcases u with ⟨u, _⟩
        cases u with
        | inl _ => simp at huR
        | inr b => exact Or.inr ⟨rfl, rfl⟩
  have hreach_root : ∀ u : treePart a, H.Reachable root u := by
    intro u
    rcases u.2 with hu | huR
    · have : u = root := Subtype.ext hu
      subst this; exact SimpleGraph.Reachable.refl root
    · exact ((hadj_iff root u).mpr (Or.inl ⟨rfl, huR⟩)).reachable
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have : Nonempty ↥(treePart (B := B) a) := ⟨root⟩
    exact ⟨fun u v => (hreach_root u).symm.trans (hreach_root v)⟩
  · intro u p hp
    -- In a star graph, any cycle has length ≥ 3, so it visits a leaf, enters and leaves via root, repeating an edge!
    have hlen : 3 ≤ p.length := hp.three_le_length
    have hno_two_leaves : ∀ {x y : treePart a}, H.Adj x y → x = root ∨ y = root := by
      intro x y hxy
      rcases (hadj_iff x y).mp hxy with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    -- Case split on first two steps of p
    cases p with
    | nil => simp at hlen
    | cons h₁ p₁ =>
      rename_i v₁
      cases p₁ with
      | nil => simp at hlen
      | cons h₂ p₂ =>
        rename_i v₂
        cases p₂ with
        | nil => simp at hlen
        | cons h₃ p₃ =>
          rename_i v₃
          have hnodup : (SimpleGraph.Walk.cons h₁ (SimpleGraph.Walk.cons h₂ (SimpleGraph.Walk.cons h₃ p₃))).support.tail.Nodup :=
            hp.support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at hnodup
          have hne_v1_v2 : v₁ ≠ v₂ := h₂.ne
          have hne_v1_v3 : v₁ ≠ v₃ := by
            intro h
            subst h
            have hmem : v₁ ∈ v₂ :: v₁ :: p₃.support.tail := by simp
            have hnd := List.nodup_cons.mp hnodup
            have : v₁ ∈ (v₂ :: (SimpleGraph.Walk.cons h₃ p₃).support.tail) := by
              simp [SimpleGraph.Walk.support_cons]
            exact hnd.1 this
          rcases hno_two_leaves h₁ with rfl | rfl
          · -- u = root, so v₁ is a leaf, hence v₂ = root (by h₂), hence u = v₂, wait: v₁ ≠ root and v₃ ≠ root!
            rcases hno_two_leaves h₂ with h_v1 | rfl
            · exact h₁.ne h_v1.symm
            · -- v₂ = root = u! But root is in tail of support of p: wait, u = root is the endpoint,
              -- so p₃ starts at v₃ and ends at root; wait: v₂ = root appears at position 2 of support.tail,
              -- AND the last element of support.tail is also root (the endpoint of p)!
              have hend : root ∈ (SimpleGraph.Walk.cons h₃ p₃).support.tail := by
                have hlast : (SimpleGraph.Walk.cons h₃ p₃).support.getLast (SimpleGraph.Walk.support_ne_nil _) = root :=
                  SimpleGraph.Walk.getLast_support _
                have hne_tail : (SimpleGraph.Walk.cons h₃ p₃).support.tail ≠ [] := by
                  simp [SimpleGraph.Walk.support_cons]
                have hlast_eq : (SimpleGraph.Walk.cons h₃ p₃).support.tail.getLast hne_tail = root :=
                  (List.getLast_tail hne_tail).trans hlast
                let L := (SimpleGraph.Walk.cons h₃ p₃).support.tail
                have hmem_last : L.getLast hne_tail ∈ L := List.getLast_mem hne_tail
                have hlast_L : L.getLast hne_tail = root := hlast_eq
                rwa [hlast_L] at hmem_last
              have hnd2 := (List.nodup_cons.mp hnodup).2
              exact (List.nodup_cons.mp hnd2).1 hend
          · -- v₁ = root, so u is a leaf, v₂ is a leaf, so v₃ = root = v₁, contradicting hne_v1_v3!
            rcases hno_two_leaves h₃ with h_v2 | rfl
            · exact h₂.ne h_v2.symm
            · exact hne_v1_v3 rfl
  · intro x hx y hy hadj
    cases x with
    | inl a₁ =>
      cases y with
      | inl a₂ => simp [completeBipartiteGraph] at hadj
      | inr b => exact hy (Or.inr rfl)
    | inr b => exact hx (Or.inr rfl)

end OMA.P_mo_224714

theorem OMA.solution : type_of% @OMA.S_mo_224714.main :=
  OMA.P_mo_224714.solution
