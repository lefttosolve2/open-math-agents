import OMAReductions.R_opg_unfriendly_partitions_R2_H2_R1
import Mathlib

/-!
Unfriendly colorings glue across connected components. Compactness imposes the
condition at every finite-degree vertex, even if the ambient graph has vertices
of infinite degree. An infinite-degree vertex with infinitely many pendant
neighbors is then automatically satisfied, since all those neighbors have the
opposite color. Bipartite components are also handled directly.
-/

namespace OMA.R_opg_unfriendly_partitions_R2_H2_R1_H1_R1

open OMA.S_opg_unfriendly_partitions
open scoped Topology

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e417bab2a65634dc3d542e590cc7fede23dc2fe2/reductions/opg-unfriendly-partitions.R1.H2.R1.lean#L22-L115 (via LTS Wiki, adapted there from #78242)
private theorem finiteEdgeUnfriendly (V : Type)
    (G : SimpleGraph V) (hE : G.edgeSet.Finite) : ∃ c : V → Bool, IsUnfriendly G c := by
  classical
  have hS : {x : V | ∃ e ∈ G.edgeSet, x ∈ e}.Finite := by
    have h : {x : V | ∃ e ∈ G.edgeSet, x ∈ e} = ⋃ e ∈ G.edgeSet, {x | x ∈ e} := by
      ext x
      simp
    rw [h]
    refine hE.biUnion fun e _ => ?_
    induction e using Sym2.ind with
    | h a b => exact (Set.toFinite ({a, b} : Set V)).subset (fun x hx => by simpa [Sym2.mem_iff] using hx)
  have hP : {p : V × V | G.Adj p.1 p.2}.Finite := by
    refine (hS.prod hS).subset ?_
    rintro ⟨a, b⟩ hab
    exact ⟨⟨s(a, b), hab, Sym2.mem_mk_left a b⟩, ⟨s(a, b), hab, Sym2.mem_mk_right a b⟩⟩
  set P : Finset (V × V) := hP.toFinset with hPdef
  have hmemP : ∀ p : V × V, p ∈ P ↔ G.Adj p.1 p.2 := fun p => by simp [P]
  let ind : (V → Bool) → V × V → ℕ := fun c p => if c p.1 = c p.2 then 1 else 0
  let mono : (V → Bool) → ℕ := fun c => ∑ p ∈ P, ind c p
  have hex : ∃ k : ℕ, ∃ c : V → Bool, mono c = k := ⟨_, fun _ => true, rfl⟩
  obtain ⟨c, hc⟩ := Nat.find_spec hex
  have hmin : ∀ c', mono c ≤ mono c' := fun c' => hc ▸ Nat.find_min' hex ⟨c', rfl⟩
  refine ⟨c, fun v => ?_⟩
  set Nv : Finset V := (P.filter (fun p => p.1 = v)).image Prod.snd with hNvdef
  have hNv : ∀ w, w ∈ Nv ↔ G.Adj v w := by
    intro w
    simp only [Nv, Finset.mem_image, Finset.mem_filter, hmemP, Prod.exists]
    constructor
    · rintro ⟨a, b, ⟨hab, rfl⟩, rfl⟩
      exact hab
    · intro h
      exact ⟨v, w, ⟨h, rfl⟩, rfl⟩
  have e1 : Cardinal.mk {w // G.Adj v w ∧ c w = c v} = ((Nv.filter (fun w => c w = c v)).card : Cardinal) := by
    rw [← Cardinal.mk_coe_finset]
    exact Cardinal.mk_congr (Equiv.subtypeEquivRight (fun w => by simp [Finset.mem_filter, hNv]))
  have e2 : Cardinal.mk {w // G.Adj v w ∧ c w ≠ c v} = ((Nv.filter (fun w => c w ≠ c v)).card : Cardinal) := by
    rw [← Cardinal.mk_coe_finset]
    exact Cardinal.mk_congr (Equiv.subtypeEquivRight (fun w => by simp [Finset.mem_filter, hNv]))
  rw [e1, e2]
  have hle : (Nv.filter (fun w => c w = c v)).card ≤ (Nv.filter (fun w => c w ≠ c v)).card := by
    by_contra hlt
    push Not at hlt
    let c' : V → Bool := Function.update c v (!c v)
    let g : V → ℤ := fun w => (if c w ≠ c v then 1 else 0) - (if c w = c v then 1 else 0)
    have hgsum : ∑ w ∈ Nv, g w =
        ((Nv.filter (fun w => c w ≠ c v)).card : ℤ) - (Nv.filter (fun w => c w = c v)).card := by
      simp only [g, Finset.sum_sub_distrib, Finset.sum_boole]
    have hdiff : ∀ p ∈ P, ((ind c' p : ℕ) : ℤ) - ind c p =
        (if p.1 = v then g p.2 else 0) + (if p.2 = v then g p.1 else 0) := by
      rintro ⟨a, b⟩ hp
      have hab : G.Adj a b := (hmemP _).1 hp
      have hne : a ≠ b := G.ne_of_adj hab
      simp only [ind, c', g, Function.update_apply]
      by_cases ha : a = v
      · subst ha
        have hb : b ≠ a := hne.symm
        simp only [hb, if_true, if_false]
        cases c a <;> cases c b <;> simp
      · by_cases hb : b = v
        · subst hb
          simp only [ha, if_true, if_false]
          cases c a <;> cases c b <;> simp
        · simp [ha, hb]
    have hsum1 : ∑ p ∈ P, (if p.1 = v then g p.2 else 0) = ∑ w ∈ Nv, g w := by
      rw [← Finset.sum_filter, hNvdef, Finset.sum_image]
      rintro ⟨a, b⟩ ha ⟨a', b'⟩ ha' h
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ha ha'
      simp only at h
      rw [ha.2, ha'.2, h]
    have hsum2 : ∑ p ∈ P, (if p.2 = v then g p.1 else 0) = ∑ w ∈ Nv, g w := by
      rw [← Finset.sum_filter]
      have himg : Nv = (P.filter (fun p => p.2 = v)).image Prod.fst := by
        ext w
        rw [hNv]
        simp only [Finset.mem_image, Finset.mem_filter, hmemP, Prod.exists]
        constructor
        · intro h
          exact ⟨w, v, ⟨h.symm, rfl⟩, rfl⟩
        · rintro ⟨a, b, ⟨hab, rfl⟩, rfl⟩
          exact hab.symm
      rw [himg, Finset.sum_image]
      rintro ⟨a, b⟩ ha ⟨a', b'⟩ ha' h
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ha ha'
      simp only at h
      rw [ha.2, ha'.2, h]
    have key : ((mono c' : ℕ) : ℤ) - mono c = 2 * ∑ w ∈ Nv, g w := by
      simp only [mono]
      push_cast
      rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl hdiff, Finset.sum_add_distrib, hsum1, hsum2]
      ring
    have := hmin c'
    rw [hgsum] at key
    omega
  exact_mod_cast hle

private def balancedAt {V : Type} (G : SimpleGraph V) (c : V → Bool) (v : V) : Prop :=
  Cardinal.mk {w : V // G.Adj v w ∧ c w = c v} ≤
    Cardinal.mk {w : V // G.Adj v w ∧ c w ≠ c v}

private lemma balancedAtCongr {V : Type} (G : SimpleGraph V) (v : V) (c d : V → Bool)
    (hv : c v = d v) (hN : ∀ w, G.Adj v w → c w = d w) :
    balancedAt G c v ↔ balancedAt G d v := by
  have he : ∀ w, G.Adj v w ∧ c w = c v ↔ G.Adj v w ∧ d w = d v := fun w =>
    and_congr_right fun hw => by rw [hN w hw, hv]
  have hn : ∀ w, G.Adj v w ∧ c w ≠ c v ↔ G.Adj v w ∧ d w ≠ d v := fun w =>
    and_congr_right fun hw => by rw [hN w hw, hv]
  simp only [balancedAt, Cardinal.mk_congr (Equiv.subtypeEquivRight he),
    Cardinal.mk_congr (Equiv.subtypeEquivRight hn)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e417bab2a65634dc3d542e590cc7fede23dc2fe2/reductions/opg-unfriendly-partitions.R1.H2.R1.lean#L118-L190 (via LTS Wiki)
private lemma finiteDegreeConstraints {V : Type} (G : SimpleGraph V) :
    ∃ c : V → Bool, ∀ v, (G.neighborSet v).Finite → balancedAt G c v := by
  classical
  let F := {v : V // (G.neighborSet v).Finite}
  let good (v : F) : Set (V → Bool) := {c | balancedAt G c v}
  have hclosed (v : F) : IsClosed (good v) := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro c hc
    let N := insert v.val v.property.toFinset
    have hevent : ∀ᶠ d : V → Bool in 𝓝 c, ∀ w ∈ N, d w = c w := by
      apply (Filter.eventually_all_finset N).mpr
      intro w _
      exact (IsOpen.preimage (continuous_apply w) (isOpen_discrete _)).mem_nhds
        (show c w ∈ ({c w} : Set Bool) from rfl)
    filter_upwards [hevent] with d hd
    have hv : d v = c v := hd v (Finset.mem_insert_self _ _)
    have hN (w : V) (hw : G.Adj v w) : d w = c w :=
      hd w (Finset.mem_insert_of_mem (v.property.mem_toFinset.mpr hw))
    exact fun hh => hc ((balancedAtCongr G v d c hv hN).mp hh)
  have hfinite (S : Finset F) : (⋂ v ∈ S, good v).Nonempty := by
    let T := S.image Subtype.val ∪ S.biUnion fun v => v.property.toFinset
    let H : SimpleGraph V :=
      { Adj := fun a b => G.Adj a b ∧ a ∈ T ∧ b ∈ T
        symm := ⟨by rintro a b ⟨hab, ha, hb⟩; exact ⟨hab.symm, hb, ha⟩⟩
        loopless := ⟨by intro a ha; exact (G.ne_of_adj ha.1) rfl⟩ }
    let edge : T × T → Sym2 V := fun p => s((p.1 : V), (p.2 : V))
    have hE : H.edgeSet.Finite := by
      apply (Set.finite_range edge).subset
      intro e he
      induction e using Sym2.ind with
      | h a b =>
        change G.Adj a b ∧ a ∈ T ∧ b ∈ T at he
        exact ⟨(⟨a, he.2.1⟩, ⟨b, he.2.2⟩), rfl⟩
    obtain ⟨c, hc⟩ := finiteEdgeUnfriendly V H hE
    refine ⟨c, Set.mem_iInter₂.mpr fun v hv => ?_⟩
    have hAdj (w : V) : H.Adj v w ↔ G.Adj v w := by
      constructor
      · exact fun hh => hh.1
      · intro hw
        exact ⟨hw, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv),
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, hv, v.property.mem_toFinset.mpr hw⟩)⟩
    simpa only [good, Set.mem_ofPred_eq, balancedAt, IsUnfriendly, hAdj] using hc v
  obtain ⟨c, hc⟩ := CompactSpace.iInter_nonempty hclosed hfinite
  exact ⟨c, fun v hv => Set.mem_iInter.mp hc ⟨v,hv⟩⟩

private def pendantNeighbors {V : Type} (G : SimpleGraph V) (v : V) : Set V :=
  {w | G.Adj v w ∧ G.neighborSet w ⊆ {v}}

private def exceptionalVertices {V : Type} (G : SimpleGraph V) : Set V :=
  {v | (G.neighborSet v).Infinite ∧ (pendantNeighbors G v).Finite}

private lemma pendantOpposite {V : Type} {G : SimpleGraph V} {c : V → Bool} {v w : V}
    (hw : w ∈ pendantNeighbors G v) (hbal : balancedAt G c w) : c v ≠ c w := by
  intro he
  let : IsEmpty {x : V // G.Adj w x ∧ c x ≠ c w} := ⟨fun x => by
    have hx : x.val = v := hw.2 x.property.1
    exact x.property.2 (hx ▸ he)⟩
  unfold balancedAt at hbal
  rw [Cardinal.mk_eq_zero {x : V // G.Adj w x ∧ c x ≠ c w}] at hbal
  have hempty := Cardinal.mk_eq_zero_iff.mp (le_antisymm hbal zero_le)
  exact hempty.false ⟨v, hw.1.symm, he⟩

private lemma noExceptionsUnfriendly {V : Type} [Countable V] {G : SimpleGraph V}
    (h : exceptionalVertices G = ∅) : ∃ c : V → Bool, IsUnfriendly G c := by
  obtain ⟨c, hc⟩ := finiteDegreeConstraints G
  refine ⟨c, fun v => ?_⟩
  by_cases hv : (G.neighborSet v).Finite
  · exact hc v hv
  have hl : (pendantNeighbors G v).Infinite := by
    intro hf
    have hm : v ∈ exceptionalVertices G := ⟨hv,hf⟩
    rw [h] at hm
    exact hm
  have hsub : pendantNeighbors G v ⊆ {w | G.Adj v w ∧ c w ≠ c v} := by
    intro w hw
    exact ⟨hw.1, (pendantOpposite hw (hc w ((Set.finite_singleton v).subset hw.2))).symm⟩
  let : Infinite {w : V // G.Adj v w ∧ c w ≠ c v} := (hl.mono hsub).to_subtype
  exact Cardinal.mk_le_aleph0.trans (Cardinal.aleph0_le_mk _)

private lemma bipartiteUnfriendly {V : Type} {G : SimpleGraph V} (h : G.IsBipartite) :
    ∃ c : V → Bool, IsUnfriendly G c := by
  obtain ⟨a, ha⟩ := h
  let e := Fintype.equivOfCardEq (α := Fin 2) (β := Bool) (by simp)
  refine ⟨e ∘ a, fun v => ?_⟩
  let : IsEmpty {w : V // G.Adj v w ∧ (e ∘ a) w = (e ∘ a) v} :=
    ⟨fun w => (ha w.property.1) ((e.injective w.property.2).symm)⟩
  rw [Cardinal.mk_eq_zero]
  exact zero_le

private def NoInfiniteCore {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ S : Set V, S.Nonempty → ∃ v ∈ S, (G.neighborSet v ∩ S).Finite

private lemma noCoreInduce {V : Type} {G : SimpleGraph V} (hG : NoInfiniteCore G) (C : Set V) :
    NoInfiniteCore (G.induce C) := by
  intro S hS
  obtain ⟨v, ⟨v', hv', rfl⟩, hf⟩ := hG (Subtype.val '' S) (hS.image _)
  refine ⟨v', hv', ?_⟩
  exact (hf.preimage Subtype.val_injective.injOn).subset fun w hw =>
    ⟨hw.1, ⟨w,hw.2,rfl⟩⟩

private lemma glueComponents {V : Type} (G : SimpleGraph V)
    (h : ∀ C : G.ConnectedComponent, ∃ c : C → Bool, IsUnfriendly C.toSimpleGraph c) :
    ∃ c : V → Bool, IsUnfriendly G c := by
  classical
  choose c hc using h
  let g (v : V) : Bool := c (G.connectedComponentMk v) ⟨v,rfl⟩
  have g_eq (C : G.ConnectedComponent) (v : V) (hv : v ∈ C.supp) :
      g v = c C ⟨v,hv⟩ := by
    change G.connectedComponentMk v = C at hv
    subst C
    rfl
  refine ⟨g, fun v => ?_⟩
  let C := G.connectedComponentMk v
  let x : C := ⟨v,rfl⟩
  have hwC (w : V) (hw : G.Adj v w) : w ∈ C.supp :=
    SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hw.symm
  have hs : Cardinal.mk {w : V // G.Adj v w ∧ g w = g v} ≤
      Cardinal.mk {w : C // C.toSimpleGraph.Adj x w ∧ c C w = c C x} := by
    let f : {w : V // G.Adj v w ∧ g w = g v} →
        {w : C // C.toSimpleGraph.Adj x w ∧ c C w = c C x} := fun w =>
      ⟨⟨w.val, hwC w.val w.property.1⟩, w.property.1,
        (g_eq C w.val _).symm.trans w.property.2⟩
    exact Cardinal.mk_le_of_injective (f := f) fun a b hab =>
      Subtype.ext (congrArg (fun z => z.val.val) hab)
  have hd : Cardinal.mk {w : C // C.toSimpleGraph.Adj x w ∧ c C w ≠ c C x} ≤
      Cardinal.mk {w : V // G.Adj v w ∧ g w ≠ g v} := by
    let f : {w : C // C.toSimpleGraph.Adj x w ∧ c C w ≠ c C x} →
        {w : V // G.Adj v w ∧ g w ≠ g v} := fun w =>
      ⟨w.val.val, w.property.1, fun he => w.property.2 ((g_eq C w.val.val w.val.property).symm.trans he)⟩
    exact Cardinal.mk_le_of_injective (f := f) fun a b hab =>
      Subtype.ext (Subtype.ext (congrArg (fun z : {w : V // G.Adj v w ∧ g w ≠ g v} => z.val) hab))
  exact hs.trans ((hc C x).trans hd)

/-- The connected nonbipartite case with finitely many exceptional vertices, at least one. -/
def H1 : Prop :=
  ∀ (V : Type) [Countable V] (G : SimpleGraph V), NoInfiniteCore G → G.Connected →
    ¬ G.IsBipartite → (exceptionalVertices G).Nonempty → (exceptionalVertices G).Finite →
    ∃ c : V → Bool, IsUnfriendly G c

/-- The connected nonbipartite case with infinitely many exceptional vertices. -/
def H2 : Prop :=
  ∀ (V : Type) [Countable V] (G : SimpleGraph V), NoInfiniteCore G → G.Connected →
    ¬ G.IsBipartite → (exceptionalVertices G).Infinite →
    ∃ c : V → Bool, IsUnfriendly G c

theorem main : H1 → H2 → OMA.R_opg_unfriendly_partitions_R2_H2_R1.H1 := by
  intro h1 h2 V _ G hG
  classical
  apply glueComponents G
  intro C
  let J := C.toSimpleGraph
  have hJ : NoInfiniteCore J := noCoreInduce hG C.supp
  by_cases hb : J.IsBipartite
  · exact bipartiteUnfriendly hb
  by_cases he : (exceptionalVertices J).Nonempty
  · by_cases hf : (exceptionalVertices J).Finite
    · exact h1 C J hJ C.connected_toSimpleGraph hb he hf
    · exact h2 C J hJ C.connected_toSimpleGraph hb hf
  · exact noExceptionsUnfriendly (Set.not_nonempty_iff_eq_empty.mp he)

end OMA.R_opg_unfriendly_partitions_R2_H2_R1_H1_R1
