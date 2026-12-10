import OMAReductions.R_opg_coloring_the_union_of_degenerate_graphs_R2

-- Reduction opg-coloring-the-union-of-degenerate-graphs.R2.H2.R1
-- Credit: @para1lel

/-!
Peel vertices of degree at most four from the union. Their colors can be assigned
in reverse order using five colors. On the remaining core, a vertex cover of
the forest gives a five-coloring whenever its induced union is bipartite. Use
two colors on the cover and three on its complement, where only edges of the
2-degenerate graph occur.
-/

namespace OMA.R_opg_coloring_the_union_of_degenerate_graphs_R2_H2_R1

open Finset SimpleGraph OMA.S_opg_coloring_the_union_of_degenerate_graphs

private def ColoredOn {V : Type} (G : SimpleGraph V) (S : Finset V) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → c a ≠ c b

private theorem extend_low_degree {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {S : Finset V} {v : V} {k : ℕ}
    (deg : (S.filter (G.Adj v)).card < k) (rest : ColoredOn G (S.erase v) k) : ColoredOn G S k := by
  obtain ⟨c, hc⟩ := rest
  let used := (S.filter (G.Adj v)).image c
  have few : used.card < (univ : Finset (Fin k)).card := by
    simpa using (card_image_le (s := S.filter (G.Adj v)) (f := c)).trans_lt deg
  obtain ⟨a, _, unused⟩ := exists_mem_notMem_of_card_lt_card few
  have avail (u : V) (hu : u ∈ S) (hadj : G.Adj v u) : a ≠ c u := by
    intro eq
    exact unused (mem_image.mpr ⟨u, mem_filter.mpr ⟨hu, hadj⟩, eq.symm⟩)
  refine ⟨fun u => if u = v then a else c u, ?_⟩
  intro x hx y hy e
  by_cases xv : x = v
  · subst x
    have yv : ¬ y = v := fun h => e.ne h.symm
    simpa [yv] using avail y hy e
  by_cases yv : y = v
  · subst y
    simpa [xv] using (avail x hx e.symm).symm
  simpa [xv, yv] using hc x (mem_erase.mpr ⟨xv,hx⟩) y (mem_erase.mpr ⟨yv,hy⟩) e

private theorem core_coloring {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 0 < k) (S : Finset V)
    (core : ∀ T ⊆ S, T.Nonempty → (∀ v ∈ T, k ≤ (T.filter (G.Adj v)).card) → ColoredOn G T k) :
    ColoredOn G S k := by
  refine Finset.strongInductionOn (p := fun T => T ⊆ S → ColoredOn G T k) S ?_ Subset.rfl
  intro T ih hsub
  by_cases ne : T.Nonempty
  · by_cases low : ∃ v ∈ T, (T.filter (G.Adj v)).card < k
    · obtain ⟨v, hv, deg⟩ := low
      have erase := erase_subset v T
      exact extend_low_degree G deg (ih _ (erase_ssubset hv) (erase.trans hsub))
    · exact core T hsub ne (fun v hv => Nat.le_of_not_gt fun h => low ⟨v, hv, h⟩)
  · rw [Finset.not_nonempty_iff_eq_empty.mp ne]
    exact ⟨fun _ => ⟨0, hk⟩, by simp⟩

private theorem localized_iff {V : Type} (G : SimpleGraph V) (S : Finset V) {k : ℕ} (hk : 0 < k) :
    ColoredOn G S k ↔ (G.induce (S : Set V)).Colorable k := by
  classical
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨Coloring.mk (fun v => c v.val) (fun {v w} e => hc v.val v.property w.val w.property e)⟩
  · rintro ⟨c⟩
    refine ⟨fun v => if h : v ∈ S then c ⟨v,h⟩ else ⟨0,hk⟩, ?_⟩
    intro v hv w hw e
    simpa only [dif_pos hv, dif_pos hw] using c.valid (v := ⟨v,hv⟩) (w := ⟨w,hw⟩) e

private theorem degenerate_colors {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (h : IsDegenerate G k) (S : Finset V) : ColoredOn G S (k + 1) := by
  apply core_coloring G (Nat.zero_lt_succ _) S
  intro T _ ne big
  obtain ⟨v, hv, low⟩ := h T ne
  exact (Nat.not_succ_le_self k ((big v hv).trans low)).elim

private theorem induce_deg {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (h : IsDegenerate G k) (S : Finset V) :
    IsDegenerate (G.induce (S : Set V)) k := by
  let emb : {v // v ∈ (S : Set V)} ↪ V := Function.Embedding.subtype _
  intro T hT
  obtain ⟨v, hv, deg⟩ := h (T.map emb) hT.map
  obtain ⟨vv, hvv, rfl⟩ := mem_map.mp hv
  refine ⟨vv, hvv, ?_⟩
  have eq : (T.map emb).filter (G.Adj (emb vv)) = (T.filter ((G.induce (S : Set V)).Adj vv)).map emb := by
    rw [filter_map]
    rfl
  rwa [eq, card_map] at deg

private theorem union_cover_colors {V : Type} [Fintype V] [DecidableEq V] (F G : SimpleGraph V)
    [DecidableRel G.Adj] (deg : IsDegenerate G 2) (S : Finset V)
    (cover : ∀ a b, F.Adj a b → a ∈ S ∨ b ∈ S)
    (bip : ((F ⊔ G).induce (S : Set V)).Colorable 2) : (F ⊔ G).Colorable 5 := by
  obtain ⟨c, hc⟩ := (localized_iff (F ⊔ G) S (by decide)).mpr bip
  obtain ⟨d, hd⟩ := degenerate_colors G deg Sᶜ
  let color : V → Fin 5 := fun v =>
    if v ∈ S then ⟨(c v).val, by have := (c v).isLt; omega⟩
    else ⟨(d v).val + 2, by have := (d v).isLt; omega⟩
  refine ⟨Coloring.mk color ?_⟩
  intro a b e eq
  have eqv := congrArg Fin.val eq
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
  · simp only [color, if_pos ha, if_pos hb] at eqv
    exact hc a ha b hb e (Fin.ext eqv)
  · simp only [color, if_pos ha, if_neg hb] at eqv
    have := (c a).isLt
    omega
  · simp only [color, if_neg ha, if_pos hb] at eqv
    have := (c b).isLt
    omega
  · simp only [color, if_neg ha, if_neg hb] at eqv
    refine hd a (mem_compl.mpr ha) b (mem_compl.mpr hb) ?_ (Fin.ext (by omega))
    exact (sup_adj F G a b).mp e |>.resolve_left (fun hf => (cover a b hf).elim ha hb)

private def HasBipartiteCover {V : Type} (F G : SimpleGraph V) : Prop :=
  ∃ S : Finset V, (∀ a b, F.Adj a b → a ∈ S ∨ b ∈ S) ∧
    ((F ⊔ G).induce (S : Set V)).Colorable 2

private def UnionMinDegree {V : Type} [Fintype V] (F G : SimpleGraph V)
    [DecidableRel F.Adj] [DecidableRel G.Adj] : Prop :=
  ∀ v, 5 ≤ (univ.filter ((F ⊔ G).Adj v)).card

private def Subcubic {V : Type} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj] : Prop :=
  ∀ v, (univ.filter (F.Adj v)).card ≤ 3

private theorem min_degree_induce {V : Type} [DecidableEq V] (F G : SimpleGraph V)
    [DecidableRel F.Adj] [DecidableRel G.Adj] (S : Finset V)
    (minD : ∀ v ∈ S, 5 ≤ (S.filter ((F ⊔ G).Adj v)).card) :
    UnionMinDegree (F.induce (S : Set V)) (G.induce (S : Set V)) := by
  intro v
  let emb : {v // v ∈ (S : Set V)} ↪ V := Function.Embedding.subtype _
  have uni : (univ : Finset {v // v ∈ (S : Set V)}).map emb = S := by
    ext x
    simp only [mem_map, mem_univ, true_and]
    exact ⟨fun ⟨a, h⟩ => h ▸ a.property, fun h => ⟨⟨x,h⟩, rfl⟩⟩
  have eq : (S.filter ((F ⊔ G).Adj v.val)) =
      (univ.filter (((F.induce (S : Set V)) ⊔ (G.induce (S : Set V))).Adj v)).map emb := by
    calc
      _ = ((univ : Finset {v // v ∈ (S : Set V)}).map emb).filter ((F ⊔ G).Adj v.val) :=
        congrArg (Finset.filter ((F ⊔ G).Adj v.val)) uni.symm
      _ = _ := by rw [filter_map]; rfl
  simpa only [eq, card_map] using minD v.val v.property

/-- Minimum-degree-five cores with a subcubic forest. -/
def H1 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (F G : SimpleGraph V) [DecidableRel F.Adj] [DecidableRel G.Adj],
    IsDegenerate F 1 → IsDegenerate G 2 → UnionMinDegree F G →
    ¬ HasBipartiteCover F G → Subcubic F → (F ⊔ G).Colorable 5

/-- Minimum-degree-five cores with a forest vertex of degree at least four. -/
def H2 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (F G : SimpleGraph V) [DecidableRel F.Adj] [DecidableRel G.Adj],
    IsDegenerate F 1 → IsDegenerate G 2 → UnionMinDegree F G →
    ¬ HasBipartiteCover F G → ¬ Subcubic F → (F ⊔ G).Colorable 5

theorem main : H1 → H2 → OMA.R_opg_coloring_the_union_of_degenerate_graphs_R2.H2 := by
  intro h₁ h₂ V _ _ F G _ _ dF dG _
  have localColor : ColoredOn (F ⊔ G) univ 5 := by
    apply core_coloring (F ⊔ G) (by decide)
    intro S _ ne minD
    apply (localized_iff (F ⊔ G) S (by decide)).mpr
    obtain ⟨x, hx⟩ := ne
    let U := {v // v ∈ (S : Set V)}
    let : Nonempty U := ⟨⟨x, hx⟩⟩
    let X := F.induce (S : Set V)
    let Y := G.induce (S : Set V)
    change (X ⊔ Y).Colorable 5
    have degX : IsDegenerate X 1 := induce_deg F dF S
    have degY : IsDegenerate Y 2 := induce_deg G dG S
    by_cases cover : HasBipartiteCover X Y
    · obtain ⟨C, hc, hb⟩ := cover
      exact union_cover_colors X Y degY C hc hb
    have big := min_degree_induce F G S minD
    by_cases sub : Subcubic X
    · exact h₁ U X Y degX degY big cover sub
    · exact h₂ U X Y degX degY big cover sub
  obtain ⟨c, hc⟩ := localColor
  exact ⟨Coloring.mk c (fun {a b} e => hc a (mem_univ _) b (mem_univ _) e)⟩

end OMA.R_opg_coloring_the_union_of_degenerate_graphs_R2_H2_R1
