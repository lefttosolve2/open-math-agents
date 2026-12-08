import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2_H2_R1

-- Step Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R2.H2.R1.H2: hypothesis H2 of reduction Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R2.H2.R1
-- Credit: @zepedroc

open SimpleGraph

namespace FanCycleProjection

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {B : SimpleGraph (V ⊕ ↥G.edgeFinset)}

private def edgeLabel : V ⊕ ↥G.edgeFinset → Option (Sym2 V)
  | .inl _ => none
  | .inr e => some e.val

private theorem suppressTrail
    (hB : ∀ x y, B.Adj x y ↔ match x, y with
      | .inl v, .inr e | .inr e, .inl v => v ∈ (e : Sym2 V)
      | _, _ => False)
    (n : ℕ) {u v : V} (p : B.Walk (Sum.inl u) (Sum.inl v)) (hn : p.length ≤ n)
    (hp : p.IsTrail) :
    ∃ q : G.Walk u v, 2 * q.length = p.length ∧
      q.support.map Sum.inl = p.support.filter Sum.isLeft ∧
      q.edges = p.support.filterMap edgeLabel := by
  induction n using Nat.strong_induction_on generalizing u v with
  | h n ih =>
    cases p with
    | nil => exact ⟨.nil, rfl, rfl, rfl⟩
    | @cons _ x _ h p =>
      cases x with
      | inl w => exact ((hB _ _).mp h).elim
      | inr e =>
        cases p with
        | @cons _ x _ h' p =>
          cases x with
          | inr f => exact ((hB _ _).mp h').elim
          | inl w =>
            have hne : u ≠ w := by
              rintro rfl
              have hnd := hp.edges_nodup
              rw [Walk.edges_cons, List.nodup_cons] at hnd
              apply hnd.1
              rw [Walk.edges_cons, List.mem_cons]
              exact Or.inl Sym2.eq_swap
            have he : (e : Sym2 V) = s(u, w) :=
              (Sym2.mem_and_mem_iff hne).mp ⟨(hB _ _).mp h, (hB _ _).mp h'⟩
            have hAdj : G.Adj u w := by
              have hem := mem_edgeFinset.mp e.property
              rw [he] at hem
              exact hem
            have hlt : p.length < n := by
              simp only [Walk.length_cons] at hn
              omega
            obtain ⟨q, hlen, hs, hes⟩ := ih p.length hlt p le_rfl hp.of_cons.of_cons
            refine ⟨q.cons hAdj, ?_, ?_, ?_⟩
            · simp only [Walk.length_cons]
              omega
            · change Sum.inl u :: q.support.map Sum.inl = Sum.inl u :: p.support.filter Sum.isLeft
              rw [hs]
            · change s(u, w) :: q.edges = (e : Sym2 V) :: p.support.filterMap edgeLabel
              rw [he, hes]

/-- Cycle projection in the incidence graph, the cycle correspondence used in
Kang, Lu, Wu, and Zhang, Graphs Combin. 34 (2018), Theorem 4.2. -/
theorem cycle_projection (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : SimpleGraph (V ⊕ ↥G.edgeFinset))
    (hB : ∀ x y, B.Adj x y ↔ match x, y with
      | .inl v, .inr e | .inr e, .inl v => v ∈ (e : Sym2 V)
      | _, _ => False) (c : Cycle B) :
    ∃ d : Cycle G, 2 * d.length = c.length ∧
      ∀ e : ↥G.edgeFinset, Sum.inr e ∈ c.walk.support → (e : Sym2 V) ∈ d.edges := by
  have hleft : ∃ u : V, Sum.inl u ∈ c.walk.support := by
    obtain ⟨base, w, hw⟩ := c
    cases base with
    | inl u => exact ⟨u, w.start_mem_support⟩
    | inr e =>
      have ha := w.adj_snd hw.not_nil
      cases hs : w.snd with
      | inl u => exact ⟨u, hs ▸ w.getVert_mem_support 1⟩
      | inr f =>
        rw [hs] at ha
        exact ((hB _ _).mp ha).elim
  obtain ⟨u, hu⟩ := hleft
  let p := c.walk.rotate (.inl u) hu
  have hp : p.IsCycle := c.isCycle.rotate hu
  obtain ⟨q, hlen, hs, he⟩ := suppressTrail hB p.length p le_rfl hp.isTrail
  have htail : q.support.tail.map Sum.inl = p.support.tail.filter Sum.isLeft := by
    rw [← p.cons_tail_support, ← q.cons_tail_support] at hs
    exact List.cons.inj hs |>.2
  have heTail : q.edges = p.support.tail.filterMap edgeLabel := by
    conv at he => rhs; rw [← p.cons_tail_support]
    exact he
  have hq : q.IsCycle := by
    refine (Walk.isCycle_def q).mpr ⟨⟨?_⟩, ?_, ?_⟩
    · rw [heTail]
      apply hp.support_nodup.filterMap
      intro a b f ha hb
      cases a with
      | inl a => simp [edgeLabel] at ha
      | inr a =>
        cases b with
        | inl b => simp [edgeLabel] at hb
        | inr b =>
          simp only [edgeLabel, Option.mem_some_iff] at ha hb
          exact congrArg Sum.inr (Subtype.ext (ha.trans hb.symm))
    · intro hnil
      rw [hnil, Walk.length_nil] at hlen
      have hpos := hp.three_le_length
      omega
    · apply (List.nodup_map_iff Sum.inl_injective).mp
      rw [htail]
      exact List.filter_sublist.nodup hp.support_nodup
  refine ⟨⟨u, q, hq⟩, ?_, ?_⟩
  · exact hlen.trans (c.walk.length_rotate _ _)
  · intro e hmem
    change (e : Sym2 V) ∈ q.edges
    rw [he]
    exact List.mem_filterMap.mpr ⟨Sum.inr e, (c.walk.mem_support_rotate_iff _ _).mpr hmem, rfl⟩

end FanCycleProjection

theorem OMA.solution : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2_H2_R1.H2 :=
  FanCycleProjection.cycle_projection
