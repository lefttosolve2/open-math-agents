import OMAReductions.R_opg_degenerate_colorings_of_planar_graphs_R1

-- Reduction opg-degenerate-colorings-of-planar-graphs.R1.H1.R1
-- Credit: @para1lel

/-!
For a fixed vertex order, join every pair of later neighbors of each vertex.
If this augmented graph is 4-degenerate, a greedy proper five-coloring works:
the earliest vertex of any test set sees distinct colors on all its neighbors
in the set. A second construction assigns distinct colors to a vertex cover
of size at most four and one color to its independent complement.
-/

namespace OMA.R_opg_degenerate_colorings_of_planar_graphs_R1_H1_R1

open Finset SimpleGraph OMA.S_opg_degenerate_colorings_of_planar_graphs

private def Good {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ C : G.Coloring (Fin 5), ∀ K : Finset (Fin 5), 1 ≤ K.card → K.card ≤ 4 →
    DegenerateOn G {v | C v ∈ K} (K.card - 1)

private def OrderedSquare {n : ℕ} (G : SimpleGraph (Fin n)) (r : Equiv.Perm (Fin n)) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ (G.Adj x y ∨ ∃ z, r z < r x ∧ r z < r y ∧ G.Adj z x ∧ G.Adj z y)
  symm := ⟨by
    rintro x y ⟨ne, h | ⟨z,hx,hy,zx,zy⟩⟩
    · exact ⟨ne.symm, Or.inl h.symm⟩
    · exact ⟨ne.symm, Or.inr ⟨z,hy,hx,zy,zx⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private def HasSparseOrderedSquare {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ r : Equiv.Perm (Fin n), DegenerateOn (OrderedSquare G r) Set.univ 4

private theorem greedy5 {n : ℕ} (G : SimpleGraph (Fin n)) (h : DegenerateOn G Set.univ 4) :
    G.Colorable 5 := by
  classical
  have col (S : Finset (Fin n)) : ∃ c : Fin n → Fin 5, ∀ v ∈ S, ∀ w ∈ S, G.Adj v w → c v ≠ c w := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases hs : S.Nonempty
      · obtain ⟨v, hv, low⟩ := h S (fun _ _ => Set.mem_univ _) hs
        obtain ⟨c, hc⟩ := ih _ (erase_ssubset hv)
        let used := (S.filter (G.Adj v)).image c
        have few : used.card < (univ : Finset (Fin 5)).card := by
          simpa only [card_univ, Fintype.card_fin] using Nat.lt_succ_of_le (card_image_le.trans low : used.card ≤ 4)
        obtain ⟨a, _, fresh⟩ := exists_mem_notMem_of_card_lt_card few
        have avail (u) (hu : u ∈ S) (e : G.Adj v u) : a ≠ c u := by
          intro eq
          exact fresh (mem_image.mpr ⟨u, mem_filter.mpr ⟨hu,e⟩, eq.symm⟩)
        refine ⟨fun u => if u = v then a else c u, ?_⟩
        intro x hx y hy e
        by_cases xv : x = v
        · subst x
          simpa [e.ne.symm] using avail y hy e
        by_cases yv : y = v
        · subst y
          simpa [e.ne] using (avail x hx e.symm).symm
        simpa [xv,yv] using hc x (mem_erase.mpr ⟨xv,hx⟩) y (mem_erase.mpr ⟨yv,hy⟩) e
      · rw [not_nonempty_iff_eq_empty.mp hs]
        exact ⟨fun _ => 0, by simp⟩
  obtain ⟨c, hc⟩ := col univ
  exact ⟨Coloring.mk c fun {v w} e => hc v (mem_univ _) w (mem_univ _) e⟩

open scoped Classical in
private theorem color_bound {n : ℕ} (G : SimpleGraph (Fin n)) (C : G.Coloring (Fin 5))
    (K : Finset (Fin 5)) (T : Finset (Fin n)) (inK : ∀ v ∈ T, C v ∈ K) (v : Fin n) (hv : v ∈ T)
    (injectiveNeighbors : ∀ x ∈ T, ∀ y ∈ T, G.Adj v x → G.Adj v y → C x = C y → x = y) :
    ∃ u ∈ T, (T.filter (G.Adj u)).card ≤ K.card - 1 := by
  classical
  refine ⟨v, hv, ?_⟩
  let N := T.filter (G.Adj v)
  have inj : Set.InjOn C (N : Set (Fin n)) := by
    intro x hx y hy eq
    obtain ⟨hxT,hxA⟩ := mem_filter.mp hx
    obtain ⟨hyT,hyA⟩ := mem_filter.mp hy
    exact injectiveNeighbors x hxT y hyT hxA hyA eq
  have sub : N.image C ⊆ K.erase (C v) := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨hxT,hxA⟩ := mem_filter.mp hx
    exact mem_erase.mpr ⟨(C.valid hxA).symm, inK x hxT⟩
  change N.card ≤ K.card - 1
  rw [← card_image_of_injOn inj, ← card_erase_of_mem (inK v hv)]
  exact card_le_card sub

private theorem ordered_case {n : ℕ} (G : SimpleGraph (Fin n)) (h : HasSparseOrderedSquare G) : Good G := by
  classical
  obtain ⟨r,hr⟩ := h
  obtain ⟨D⟩ := greedy5 (OrderedSquare G r) hr
  let C : G.Coloring (Fin 5) := Coloring.mk D (fun h => D.valid ⟨h.ne, Or.inl h⟩)
  refine ⟨C, fun K _ _ T inK ne => ?_⟩
  obtain ⟨v,hv,least⟩ := exists_min_image T r ne
  refine color_bound G C K T inK v hv fun x hx y hy vx vy eq => ?_
  by_contra nexy
  have earlier (w) (hw : w ∈ T) (e : G.Adj v w) : r v < r w :=
    lt_of_le_of_ne (least w hw) (fun eq => e.ne (r.injective eq))
  exact D.valid (v := x) (w := y) ⟨nexy, Or.inr ⟨v, earlier x hx vx, earlier y hy vy, vx, vy⟩⟩ eq

private def HasSmallCover {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ S : Finset (Fin n), S.card ≤ 4 ∧ ∀ v w, G.Adj v w → v ∈ S ∨ w ∈ S

private theorem small_cover_case {n : ℕ} (G : SimpleGraph (Fin n)) (h : HasSmallCover G) : Good G := by
  classical
  obtain ⟨S,hs,cover⟩ := h
  have hcard : Fintype.card {v // v ∈ S} ≤ Fintype.card (Fin 4) := by simpa using hs
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let color : Fin n → Fin 5 := fun v => if h : v ∈ S then (e ⟨v,h⟩).castSucc else 4
  have sc (v) (hv : v ∈ S) : (color v).val < 4 := by
    simp [color,hv]
  have off (v) (hv : v ∉ S) : (color v).val = 4 := by simp [color,hv]
  have inj (v) (hv : v ∈ S) (w) (hw : w ∈ S) (eq : color v = color w) : v = w := by
    have he : (e ⟨v,hv⟩).castSucc = (e ⟨w,hw⟩).castSucc := by simpa only [color,dif_pos hv,dif_pos hw] using eq
    exact congrArg Subtype.val (e.injective (Fin.castSucc_injective 4 he))
  let C : G.Coloring (Fin 5) := Coloring.mk color (by
    intro v w adj eq
    by_cases hv : v ∈ S <;> by_cases hw : w ∈ S
    · exact adj.ne (inj v hv w hw eq)
    · exact (ne_of_lt (sc v hv)) ((congrArg Fin.val eq).trans (off w hw))
    · exact (ne_of_lt (sc w hw)) ((congrArg Fin.val eq).symm.trans (off v hv))
    · exact (cover v w adj).elim hv hw)
  refine ⟨C, fun K _ _ T hK ne => ?_⟩
  by_cases ext : ∃ v ∈ T, v ∉ S
  · obtain ⟨v,hv,hout⟩ := ext
    exact color_bound G C K T hK v hv fun x _ y _ vx vy eq =>
      inj x ((cover v x vx).resolve_left hout) y ((cover v y vy).resolve_left hout) eq
  · obtain ⟨v,hv⟩ := ne
    have sub : T ⊆ S := fun x hx => by_contra fun hy => ext ⟨x,hx,hy⟩
    exact color_bound G C K T hK v hv fun x hx y hy _ _ eq => inj x (sub hx) y (sub hy) eq


/-- The remaining bipartite planar graphs. -/
def H1 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
  6 ≤ n → ¬ G.IsAcyclic → G.CliqueFree 3 → Planar G → G.Colorable 2 →
  ¬ HasSparseOrderedSquare G → ¬ HasSmallCover G → Good G

/-- The remaining nonbipartite triangle-free planar graphs. -/
def H2 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
  6 ≤ n → ¬ G.IsAcyclic → G.CliqueFree 3 → Planar G → ¬ G.Colorable 2 →
  ¬ HasSparseOrderedSquare G → ¬ HasSmallCover G → Good G

theorem main : H1 → H2 → OMA.R_opg_degenerate_colorings_of_planar_graphs_R1.H1 := by
  classical
  intro h₁ h₂ n G hn cyclic tri planar
  change Good G
  by_cases ordered : HasSparseOrderedSquare G
  · exact ordered_case G ordered
  by_cases cover : HasSmallCover G
  · exact small_cover_case G cover
  by_cases bip : G.Colorable 2
  · exact h₁ n G hn cyclic tri planar bip ordered cover
  · exact h₂ n G hn cyclic tri planar bip ordered cover

end OMA.R_opg_degenerate_colorings_of_planar_graphs_R1_H1_R1
