import OMAReductions.R_opg_decomposing_a_connected_graph_into_paths_R1_H2_R1

open OMA.S_opg_decomposing_a_connected_graph_into_paths
open scoped Sym2

namespace GallaiCyclic

theorem of_indexed {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (d : Fin m → ℕ) (v : ∀ i, Fin (d i + 1) → V)
    (hi : ∀ i, Function.Injective (v i))
    (ha : ∀ i (k : Fin (d i)), G.Adj (v i k.castSucc) (v i k.succ))
    (he : ∀ e ∈ G.edgeSet, ∃! i, ∃ k : Fin (d i), e = s(v i k.castSucc, v i k.succ)) :
    HasPathDecomposition G m := by
  let l (i : Fin m) := List.ofFn (v i)
  have hne (i : Fin m) : l i ≠ [] := by
    intro h
    simpa [l] using congrArg List.length h
  have hchain (i : Fin m) : (l i).IsChain G.Adj := by
    apply List.isChain_ofFn.mpr
    intro k hk
    exact ha i ⟨k, Nat.lt_of_succ_lt_succ hk⟩
  let P (i : Fin m) : Σ u w : V, G.Walk u w :=
    ⟨(l i).head (hne i), (l i).getLast (hne i), .ofSupport (l i) (hne i) (hchain i)⟩
  have hlength (i : Fin m) : (P i).2.2.length = d i := by
    simp [P, l]
  have hvert (i : Fin m) (k : Fin (d i + 1)) : (P i).2.2.getVert k = v i k := by
    have hk : k.val ≤ (P i).2.2.length := by
      rw [hlength]
      exact Nat.le_of_lt_succ k.isLt
    rw [SimpleGraph.Walk.getVert_eq_support_getElem _ hk]
    simp only [P, SimpleGraph.Walk.support_ofSupport, l, List.getElem_ofFn]
  have hedgeLength (i : Fin m) : (P i).2.2.edges.length = d i :=
    (P i).2.2.length_edges.trans (hlength i)
  have hindex (i : Fin m) (k : Fin (d i)) : k.val < (P i).2.2.edges.length := by
    rw [hedgeLength]
    exact k.isLt
  have hedge (i : Fin m) (k : Fin (d i)) :
      (P i).2.2.edges[k.val]'(hindex i k) = s(v i k.castSucc, v i k.succ) := by
    rw [SimpleGraph.Walk.getElem_edges]
    exact congrArg₂ (fun a b => s(a, b)) (hvert i k.castSucc) (hvert i k.succ)
  have hmem (i : Fin m) (e : Sym2 V) :
      e ∈ (P i).2.2.edges ↔ ∃ k : Fin (d i), e = s(v i k.castSucc, v i k.succ) := by
    rw [List.mem_iff_getElem]
    constructor
    · rintro ⟨k, hk, h⟩
      let j : Fin (d i) := ⟨k, hedgeLength i ▸ hk⟩
      exact ⟨j, h.symm.trans (hedge i j)⟩
    · rintro ⟨k, h⟩
      exact ⟨k.val, hindex i k, (hedge i k).trans h.symm⟩
  refine ⟨P, fun i => .mk' ?_, ?_⟩
  · simpa [P, l] using List.nodup_ofFn_ofInjective (hi i)
  · intro e hg
    obtain ⟨i, hw, hu⟩ := he e hg
    exact ⟨i, (hmem i e).mpr hw, fun j hj => hu j ((hmem j e).mp hj)⟩

end GallaiCyclic

namespace GallaiCyclic
open SimpleGraph
variable {r h : ℕ} [NeZero (2*h)]

private def base (j : Fin h) : Fin (2*h) := ⟨2*j.val, by omega⟩
private def offset (hr : r<2*h) (a : Fin r) (t : Fin 2) : Fin (2*h) :=
  ⟨a.val+t.val, by omega⟩

def vertex (hr : r<2*h) (j : Fin h) (k : Fin (2*r+1)) : Fin r ⊕ Fin (2*h) :=
  if hk : k.val%2=0 then .inr (base j + ⟨k.val/2, by omega⟩)
  else .inl ⟨k.val/2, by omega⟩

theorem vertex_inj (hr : r<2*h) (j : Fin h) : Function.Injective (vertex hr j) := by
  intro k l he
  simp only [vertex] at he
  split_ifs at he with hk hl hl
  · have hh := congrArg Fin.val (add_left_cancel (Sum.inr.inj he)); apply Fin.ext; dsimp at hh; omega
  · have hh := congrArg Fin.val (Sum.inl.inj he); apply Fin.ext; dsimp at hh; omega

private def leftAt (k : Fin (2*r)) : Fin r := ⟨k.val/2,by omega⟩
private def bit (k : Fin (2*r)) : Fin 2 := ⟨k.val%2,by omega⟩

theorem edge_at (hr : r<2*h) (j : Fin h) (k : Fin (2*r)) :
    s(vertex hr j k.castSucc, vertex hr j k.succ) =
    s(Sum.inl (leftAt k), Sum.inr (base j + offset hr (leftAt k) (bit k))) := by
  by_cases hk : k.val%2=0
  · have hs : (k.val+1)%2≠0 := by omega
    apply Sym2.eq_iff.mpr; right
    simp only [vertex, Fin.val_castSucc, Fin.val_succ, hk, hs, dif_pos, dite_false]
    constructor
    · congr 2; apply Fin.ext; dsimp [offset,leftAt,bit]; omega
    · congr 1; apply Fin.ext; dsimp [leftAt]; omega
  · have hs : (k.val+1)%2=0 := by omega
    apply Sym2.eq_iff.mpr; left
    simp only [vertex, Fin.val_castSucc, Fin.val_succ, hk, hs, dif_pos, dite_false]
    constructor
    · rfl
    · congr 2; apply Fin.ext; dsimp [offset,leftAt,bit]; omega

theorem consecutive_adj (hr : r<2*h) (j : Fin h) (k : Fin (2*r)) :
    (completeBipartiteGraph (Fin r) (Fin (2*h))).Adj (vertex hr j k.castSucc) (vertex hr j k.succ) := by
  change s(vertex hr j k.castSucc, vertex hr j k.succ) ∈ (completeBipartiteGraph (Fin r) (Fin (2*h))).edgeSet
  rw [edge_at]; simp

private theorem offset_split (hr : r<2*h) (a : Fin r) (t : Fin 2) :
    offset hr a t = (⟨a.val,by omega⟩ : Fin (2*h)) + ⟨t.val,by omega⟩ := by
  apply Fin.ext; simp only [Fin.val_add,offset]; exact (Nat.mod_eq_of_lt (by omega)).symm

private theorem pair_unique (hr : r<2*h) (a : Fin r) (b : Fin (2*h)) :
    ∃! j : Fin h, ∃ t : Fin 2, b = base j + offset hr a t := by
  let a' : Fin (2*h) := ⟨a.val,by omega⟩
  let z := b-a'
  let j : Fin h := ⟨z.val/2,by have := z.isLt; omega⟩
  let t : Fin 2 := ⟨z.val%2,by omega⟩
  have eqv (i : Fin h) (u : Fin 2) : b = base i + offset hr a u ↔ z.val=2*i.val+u.val := by
    let u' : Fin (2*h) := ⟨u.val,by omega⟩
    have hoff : offset hr a u = a'+u' := offset_split hr a u
    rw [hoff,← add_assoc,add_right_comm,← sub_eq_iff_eq_add,Fin.ext_iff,Fin.val_add,Nat.mod_eq_of_lt]
    · rfl
    · dsimp [base,u']; omega
  refine ⟨j,⟨t,(eqv j t).mpr (by dsimp [j,t]; omega)⟩,?_⟩
  rintro i ⟨u,hu⟩; have := (eqv i u).mp hu; apply Fin.ext; dsimp [j]; omega

theorem partition (hr : r<2*h) (e : Sym2 (Fin r ⊕ Fin (2*h)))
    (he : e ∈ (completeBipartiteGraph (Fin r) (Fin (2*h))).edgeSet) :
    ∃! j : Fin h, ∃ k : Fin (2*r), e = s(vertex hr j k.castSucc, vertex hr j k.succ) := by
  rw [edgeSet_completeBipartiteGraph] at he
  obtain ⟨⟨x,y⟩,rfl⟩ := he
  have cross (a : Fin r) (b : Fin (2*h)) :
      ∃! j : Fin h, ∃ k : Fin (2*r), s(Sum.inl a, Sum.inr b) = s(vertex hr j k.castSucc, vertex hr j k.succ) := by
    obtain ⟨j,⟨t,ht⟩,hj⟩ := pair_unique hr a b
    let k : Fin (2*r) := ⟨2*a.val+t.val,by omega⟩
    have ha : leftAt k = a := by apply Fin.ext; dsimp [leftAt,k]; omega
    have hb : bit k = t := by apply Fin.ext; dsimp [bit,k]; omega
    refine ⟨j,⟨k,by rw [edge_at,ha,hb,ht]⟩,?_⟩
    rintro i ⟨l,hl⟩
    rw [edge_at,Sym2.eq_iff] at hl
    rcases hl with ⟨ha',hb'⟩ | ⟨hh,_⟩
    · have ha'' := Sum.inl.inj ha'; apply hj; refine ⟨bit l,?_⟩; rw [ha'']; exact Sum.inr.inj hb'
    · contradiction
  exact cross x y

theorem even_shore (hr : r<2*h) :
    OMA.S_opg_decomposing_a_connected_graph_into_paths.HasPathDecomposition
      (completeBipartiteGraph (Fin r) (Fin (2*h))) h :=
  of_indexed (fun _ => 2*r) (vertex hr) (vertex_inj hr) (consecutive_adj hr) (partition hr)


end GallaiCyclic
theorem OMA.solution : OMA.R_opg_decomposing_a_connected_graph_into_paths_R1_H2_R1.H2 := by
  intro r h hr; letI : NeZero (2*h) := ⟨by omega⟩; exact GallaiCyclic.even_shore hr
