import OMAReductions.R_Erdos60_erdos_60_variants_two_copies_R5

/-! # One-vertex extensions and four-cycles

Credit: @para1lel. -/

namespace FourExtend
variable {V : Type*}
abbrev Witness (F : SimpleGraph V) (T S : Set V) :=
  Σ t : V, {p : Sym2 V // t ∈ T ∧ ¬p.IsDiag ∧ ∀ x ∈ p, x ∈ S ∧ F.Adj t x}


end FourExtend

namespace FourExtend

open SimpleGraph

variable {V : Type*}

/-- A four-cycle subgraph with a specified vertex. -/
abbrev RootedC4 (G : SimpleGraph V) (z : V) :=
  {H : G.Subgraph // z ∈ H.verts ∧ Nonempty (H.coe ≃g cycleGraph 4)}

/-- The vertex opposite the root and their two common neighbors in the cycle. -/
abbrev RootedWitness (G : SimpleGraph V) (z : V) :=
  Σ y : V, {p : Sym2 V // y ≠ z ∧ ¬p.IsDiag ∧ ∀ x ∈ p, G.Adj z x ∧ G.Adj y x}

private theorem cycleFour_adj (i j : Fin 4) :
    (cycleGraph 4).Adj i j ↔
      ((i = 0 ∨ i = 2) ∧ (j = 1 ∨ j = 3)) ∨
      ((j = 0 ∨ j = 2) ∧ (i = 1 ∨ i = 3)) := by
  revert i j
  decide

private theorem finFour_cases (i : Fin 4) : i = 0 ∨ i = 2 ∨ i = 1 ∨ i = 3 := by
  revert i
  decide

private def cycleFourRotate (i : Fin 4) : cycleGraph 4 ≃g cycleGraph 4 where
  toEquiv := Equiv.addRight i
  map_rel_iff' := by
    intro j k
    change (cycleGraph 4).Adj (j + i) (k + i) ↔ (cycleGraph 4).Adj j k
    simp only [cycleGraph_adj, add_sub_add_right_eq_sub]

private def witnessSubgraph {G : SimpleGraph V} {z : V} (w : RootedWitness G z) :
    G.Subgraph where
  verts := {x | x = z ∨ x = w.1 ∨ x ∈ (w.2 : Sym2 V)}
  Adj a b := ((a = z ∨ a = w.1) ∧ b ∈ (w.2 : Sym2 V)) ∨
    ((b = z ∨ b = w.1) ∧ a ∈ (w.2 : Sym2 V))
  adj_sub := by
    rintro a b (⟨rfl | rfl, hb⟩ | ⟨rfl | rfl, ha⟩)
    · exact (w.2.2.2.2 b hb).1
    · exact (w.2.2.2.2 b hb).2
    · exact (w.2.2.2.2 a ha).1.symm
    · exact (w.2.2.2.2 a ha).2.symm
  edge_vert := by
    rintro a b (⟨ha | ha, _⟩ | ⟨_, ha⟩)
    · exact Or.inl ha
    · exact Or.inr (Or.inl ha)
    · exact Or.inr (Or.inr ha)
  symm := by
    constructor
    intro a b h
    exact Or.symm h

private theorem witnessSubgraph_iso {G : SimpleGraph V} {z : V} (w : RootedWitness G z) :
    Nonempty ((witnessSubgraph w).coe ≃g cycleGraph 4) := by
  obtain ⟨y, p, hy, hp, hAdj⟩ := w
  obtain ⟨a, b, rfl⟩ : ∃ a b, p = s(a, b) := p.ind (fun a b ↦ ⟨a, b, rfl⟩)
  let w : RootedWitness G z := ⟨y, s(a, b), hy, hp, hAdj⟩
  let f : Fin 4 → V := ![z, a, y, b]
  have hza : z ≠ a := (hAdj a (Sym2.mem_mk_left a b)).1.ne
  have hzb : z ≠ b := (hAdj b (Sym2.mem_mk_right a b)).1.ne
  have hya : y ≠ a := (hAdj a (Sym2.mem_mk_left a b)).2.ne
  have hyb : y ≠ b := (hAdj b (Sym2.mem_mk_right a b)).2.ne
  have hab : a ≠ b := mt Sym2.mk_isDiag_iff.mpr hp
  have hzy : z ≠ y := hy.symm
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f]
  let g (i : Fin 4) : (witnessSubgraph w).verts := ⟨f i, by
    fin_cases i <;> simp [f, w, witnessSubgraph, Sym2.mem_iff]⟩
  have hg : Function.Surjective g := by
    rintro ⟨x, hx⟩
    change x = z ∨ x = y ∨ x ∈ s(a, b) at hx
    rw [Sym2.mem_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨3, rfl⟩
  let e : cycleGraph 4 ≃g (witnessSubgraph w).coe :=
    { toEquiv := Equiv.ofBijective g ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), hg⟩
      map_rel_iff' := by
        intro i j
        change ((f i = z ∨ f i = y) ∧ f j ∈ s(a, b)) ∨
          ((f j = z ∨ f j = y) ∧ f i ∈ s(a, b)) ↔ (cycleGraph 4).Adj i j
        rw [cycleFour_adj]
        simp only [Sym2.mem_iff, ← show f 0 = z from rfl, ← show f 1 = a from rfl,
          ← show f 2 = y from rfl, ← show f 3 = b from rfl, hf.eq_iff] }
  exact ⟨e.symm⟩

private def witnessToRooted {G : SimpleGraph V} {z : V} (w : RootedWitness G z) :
    RootedC4 G z :=
  ⟨witnessSubgraph w, Or.inl rfl, witnessSubgraph_iso w⟩

private theorem witnessSubgraph_root_adj {G : SimpleGraph V} {z x : V}
    (w : RootedWitness G z) : (witnessSubgraph w).Adj z x ↔ x ∈ (w.2 : Sym2 V) := by
  have hz : z ∉ (w.2 : Sym2 V) := fun h ↦ G.irrefl ((w.2.2.2.2 z h).1)
  change ((z = z ∨ z = w.1) ∧ x ∈ (w.2 : Sym2 V)) ∨
    ((x = z ∨ x = w.1) ∧ z ∈ (w.2 : Sym2 V)) ↔ _
  simp [hz]

private theorem witnessToRooted_injective {G : SimpleGraph V} {z : V} :
    Function.Injective (witnessToRooted (G := G) (z := z)) := by
  rintro ⟨y, p, hy, hp, hAdj⟩ ⟨y', p', hy', hp', hAdj'⟩ h
  let w : RootedWitness G z := ⟨y, p, hy, hp, hAdj⟩
  let w' : RootedWitness G z := ⟨y', p', hy', hp', hAdj'⟩
  have hH : witnessSubgraph w = witnessSubgraph w' := congrArg Subtype.val h
  have hpp : p = p' := Sym2.ext fun x ↦ by
    change x ∈ (w.2 : Sym2 V) ↔ x ∈ (w'.2 : Sym2 V)
    rw [← witnessSubgraph_root_adj w, ← witnessSubgraph_root_adj w', hH]
  have hyMem : y ∈ (witnessSubgraph w').verts := hH ▸ Or.inr (Or.inl rfl)
  change y = z ∨ y = y' ∨ y ∈ p' at hyMem
  have hyy : y = y' := by
    rcases hyMem with heq | heq | hm
    · exact (hy heq).elim
    · exact heq
    · exact (G.irrefl ((hAdj y (hpp ▸ hm)).2)).elim
  subst y'
  subst p'
  rfl

private theorem witnessToRooted_surjective {G : SimpleGraph V} {z : V} :
    Function.Surjective (witnessToRooted (G := G) (z := z)) := by
  rintro ⟨H, hz, ⟨iso⟩⟩
  let root : H.verts := ⟨z, hz⟩
  let e := iso.symm.comp (cycleFourRotate (iso root))
  let f (i : Fin 4) : V := e i
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  have hf₀ : f 0 = z := by
    change (iso.symm (0 + iso root) : V) = z
    simp [root]
  have hAdj (i j : Fin 4) : H.Adj (f i) (f j) ↔ (cycleGraph 4).Adj i j := e.map_adj_iff
  let w : RootedWitness G z := ⟨f 2, s(f 1, f 3), by
    rw [← hf₀]
    exact hf.ne (by decide), mt Sym2.mk_isDiag_iff.mpr (hf.ne (by decide)), by
    intro x hx
    rw [Sym2.mem_iff] at hx
    rw [← hf₀]
    rcases hx with rfl | rfl
    · exact ⟨H.adj_sub ((hAdj 0 1).mpr (by decide)), H.adj_sub ((hAdj 2 1).mpr (by decide))⟩
    · exact ⟨H.adj_sub ((hAdj 0 3).mpr (by decide)), H.adj_sub ((hAdj 2 3).mpr (by decide))⟩⟩
  have image (v : V) (hv : v ∈ H.verts) : ∃ i, f i = v :=
    ⟨e.symm ⟨v, hv⟩, congrArg Subtype.val (e.apply_symm_apply ⟨v, hv⟩)⟩
  have hverts : (witnessSubgraph w).verts = H.verts := by
    ext x
    change x = z ∨ x = f 2 ∨ x ∈ s(f 1, f 3) ↔ x ∈ H.verts
    rw [← hf₀, Sym2.mem_iff]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact (e 0).2
      · exact (e 2).2
      · exact (e 1).2
      · exact (e 3).2
    · intro hx
      obtain ⟨i, rfl⟩ := image x hx
      simp only [hf.eq_iff]
      exact finFour_cases i
  refine ⟨w, Subtype.ext (Subgraph.ext hverts ?_)⟩
  funext x y
  apply propext
  have compare (i j : Fin 4) :
      (witnessSubgraph w).Adj (f i) (f j) ↔ H.Adj (f i) (f j) := by
    change ((f i = z ∨ f i = f 2) ∧ f j ∈ s(f 1, f 3)) ∨
      ((f j = z ∨ f j = f 2) ∧ f i ∈ s(f 1, f 3)) ↔ H.Adj (f i) (f j)
    rw [hAdj, cycleFour_adj]
    simp only [← hf₀, Sym2.mem_iff, hf.eq_iff]
  constructor
  · intro h
    obtain ⟨i, rfl⟩ := image x (hverts ▸ h.fst_mem)
    obtain ⟨j, rfl⟩ := image y (hverts ▸ h.snd_mem)
    exact (compare i j).mp h
  · intro h
    obtain ⟨i, rfl⟩ := image x h.fst_mem
    obtain ⟨j, rfl⟩ := image y h.snd_mem
    exact (compare i j).mpr h

/-- A rooted four-cycle is determined by its opposite vertex and unordered neighbor pair. -/
noncomputable def rootedC4Equiv (G : SimpleGraph V) (z : V) :
    RootedC4 G z ≃ RootedWitness G z :=
  (Equiv.ofBijective witnessToRooted ⟨witnessToRooted_injective, witnessToRooted_surjective⟩).symm


end FourExtend

namespace FourExtend

variable {V : Type*}

/-- Add a vertex with neighborhood `S` to `F`. -/
def extend (F : SimpleGraph V) (S : Set V) : SimpleGraph (Option V) where
  Adj
    | none, none => False
    | none, some y => y ∈ S
    | some x, none => x ∈ S
    | some x, some y => F.Adj x y
  symm.symm := by
    intro x y h
    cases x <;> cases y <;> first | exact h | exact F.adj_symm h
  loopless.irrefl := by
    intro x
    cases x with
    | none => exact id
    | some x => exact F.loopless.irrefl x

@[simp] theorem extend_adj_none_none (F : SimpleGraph V) (S : Set V) :
    ¬ (extend F S).Adj none none := id

@[simp] theorem extend_adj_none_some (F : SimpleGraph V) (S : Set V) (x : V) :
    (extend F S).Adj none (some x) ↔ x ∈ S := Iff.rfl

@[simp] theorem extend_adj_some_none (F : SimpleGraph V) (S : Set V) (x : V) :
    (extend F S).Adj (some x) none ↔ x ∈ S := Iff.rfl

@[simp] theorem extend_adj_some_some (F : SimpleGraph V) (S : Set V) (x y : V) :
    (extend F S).Adj (some x) (some y) ↔ F.Adj x y := Iff.rfl

/-- The extension has one additional edge for each vertex in its attachment set. -/
theorem card_edgeSet_extend [Finite V] (F : SimpleGraph V) (S : Set V) :
    Nat.card (extend F S).edgeSet = Nat.card F.edgeSet + Nat.card S := by
  classical
  let H := extend F S
  have hdelete : H.deleteIncidenceSet none = F.map (Function.Embedding.some : V ↪ Option V) := by
    ext x y
    rw [SimpleGraph.map_adj Function.Embedding.some F x y]
    cases x <;> cases y <;>
      simp [H, SimpleGraph.deleteIncidenceSet_adj]
  have hneighbors : H.neighborSet none = Option.some '' S := by
    ext x
    cases x <;> simp [H, SimpleGraph.mem_neighborSet]
  have hold : Nat.card (H.edgeSet \ H.incidenceSet none : Set (Sym2 (Option V))) =
      Nat.card F.edgeSet := by
    rw [← H.edgeSet_deleteIncidenceSet, hdelete, SimpleGraph.edgeSet_map Function.Embedding.some]
    exact Nat.card_image_of_injective Function.Embedding.some.sym2Map.injective _
  have hnew : Nat.card (H.incidenceSet none) = Nat.card S := by
    rw [Nat.card_congr (H.incidenceSetEquivNeighborSet none), hneighbors]
    exact Nat.card_image_of_injective (Option.some_injective V) S
  calc
    Nat.card H.edgeSet = Nat.card (H.edgeSet \ H.incidenceSet none : Set (Sym2 (Option V))) +
        Nat.card (H.incidenceSet none) :=
      (Set.ncard_sdiff_add_ncard_of_subset (H.incidenceSet_subset none)).symm
    _ = Nat.card F.edgeSet + Nat.card S := by rw [hold, hnew]

theorem card_edgeFinset_extend [Finite V] (F : SimpleGraph V) (S : Set V)
    [Fintype F.edgeSet] [Fintype (extend F S).edgeSet] [Fintype S] :
    (extend F S).edgeFinset.card = F.edgeFinset.card + Fintype.card S := by
  simpa only [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card] using
    card_edgeSet_extend F S

/-- Deleting `a` and adjoining a vertex with the original neighborhood recovers `G`. -/
noncomputable def iso_extend_induce_compl_singleton (G : SimpleGraph V) (a : V) :
    G ≃g extend (G.induce ({a}ᶜ : Set V)) {x | G.Adj a (x : V)} := by
  classical
  let e : extend (G.induce ({a}ᶜ : Set V)) {x | G.Adj a (x : V)} ≃g G :=
    { toEquiv := Equiv.optionSubtypeNe a
      map_rel_iff' := by
        intro x y
        cases x <;> cases y
        · simp
        · rfl
        · exact G.adj_comm _ _
        · rfl }
  exact e.symm

end FourExtend

namespace FourExtend

open SimpleGraph

variable {V : Type*}

/-- The copies avoiding `a` are exactly the copies that can occur in the vertex deletion. -/
theorem c4_contained_induce_compl_singleton_iff (G : SimpleGraph V) (a : V) :
    cycleGraph 4 ⊑ G.induce ({a}ᶜ : Set V) ↔
      ∃ H : G.Subgraph, Nonempty (H.coe ≃g cycleGraph 4) ∧ a ∉ H.verts := by
  constructor
  · rintro ⟨f⟩
    let c := (Copy.induce G ({a}ᶜ : Set V)).comp f
    refine ⟨c.toSubgraph, ⟨c.isoToSubgraph.symm⟩, ?_⟩
    rw [Subgraph.map_verts]
    rintro ⟨x, -, hx⟩
    exact (f x).property hx
  · rintro ⟨H, ⟨e⟩, ha⟩
    let c : H.coe.Copy (G.induce ({a}ᶜ : Set V)) :=
      { toHom :=
          { toFun := fun x => ⟨x.val, fun h => ha (h ▸ x.property)⟩
            map_rel' := fun h => H.adj_sub h }
        injective' := fun _ _ h => Subtype.ext (congrArg (fun y : ({a}ᶜ : Set V) => y.val) h) }
    exact ⟨c.comp e.symm.toCopy⟩

/-- The deletion is C4-free exactly when every C4 in `G` contains the deleted vertex. -/
theorem c4_free_induce_compl_singleton_iff (G : SimpleGraph V) (a : V) :
    (cycleGraph 4).Free (G.induce ({a}ᶜ : Set V)) ↔
      ∀ H : G.Subgraph, Nonempty (H.coe ≃g cycleGraph 4) → a ∈ H.verts := by
  classical
  rw [SimpleGraph.Free, c4_contained_induce_compl_singleton_iff G a]
  constructor
  · intro h H hH
    by_contra ha
    exact h ⟨H, hH, ha⟩
  · rintro h ⟨H, hH, ha⟩
    exact ha (h H hH)

/-- Removing a vertex on the unique C4 leaves a C4-free graph. -/
theorem c4_free_induce_compl_singleton_of_unique (G : SimpleGraph V) (a : V)
    (hcard : Nat.card {H : G.Subgraph // Nonempty (H.coe ≃g cycleGraph 4)} = 1)
    {H : G.Subgraph} (hH : Nonempty (H.coe ≃g cycleGraph 4)) (ha : a ∈ H.verts) :
    (cycleGraph 4).Free (G.induce ({a}ᶜ : Set V)) := by
  have hsub := (Nat.card_eq_one_iff_unique.mp hcard).1
  apply (c4_free_induce_compl_singleton_iff G a).2
  intro K hK
  have h : K = H := congrArg (fun L : {L : G.Subgraph // Nonempty (L.coe ≃g cycleGraph 4)} => L.val)
    (hsub.elim ⟨K, hK⟩ ⟨H, hH⟩)
  exact h.symm ▸ ha

end FourExtend

namespace FourExtend

open SimpleGraph

variable {V : Type*}

private def liftWitness {F : SimpleGraph V} {S : Set V} (w : Witness F Set.univ S) :
    RootedWitness (extend F S) none := by
  obtain ⟨y, p, _, hp, hAdj⟩ := w
  refine ⟨some y, Sym2.map Option.some p, Option.some_ne_none _, ?_, ?_⟩
  · exact fun h ↦ hp ((Sym2.isDiag_map (Option.some_injective V)).mp h)
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.mp hx
    exact hAdj a ha

private theorem liftWitness_injective {F : SimpleGraph V} {S : Set V} :
    Function.Injective (liftWitness (F := F) (S := S)) := by
  rintro ⟨y, p, hy, hp, hAdj⟩ ⟨y', p', hy', hp', hAdj'⟩ h
  have hyEq : y = y' := (Option.some_injective V) (congrArg Sigma.fst h)
  have hpEq : p = p' :=
    Sym2.map.injective (Option.some_injective V)
      (congrArg (fun w : RootedWitness (extend F S) none ↦ w.2.val) h)
  subst y'
  subst p'
  rfl

private theorem liftWitness_surjective {F : SimpleGraph V} {S : Set V} :
    Function.Surjective (liftWitness (F := F) (S := S)) := by
  rintro ⟨y, p, hy, hp, hAdj⟩
  cases y with
  | none => exact (hy rfl).elim
  | some y =>
    have hnone : none ∉ p := fun h ↦ extend_adj_none_none F S (hAdj none h).1
    obtain ⟨a, b, rfl⟩ : ∃ a b, p = s(a, b) := p.ind (fun a b ↦ ⟨a, b, rfl⟩)
    cases a with
    | none => exact (hnone (Sym2.mem_mk_left _ _)).elim
    | some a =>
      cases b with
      | none => exact (hnone (Sym2.mem_mk_right _ _)).elim
      | some b =>
        let w : Witness F Set.univ S := ⟨y, s(a, b), Set.mem_univ _,
          fun h ↦ hp ((Sym2.isDiag_map (Option.some_injective V)).mpr h), by
            intro x hx
            have hx' : some x ∈ Sym2.map Option.some s(a, b) :=
              Sym2.mem_map.mpr ⟨x, hx, rfl⟩
            exact hAdj (some x) hx'⟩
        exact ⟨w, rfl⟩

/-- Rooted witnesses in the extension correspond to witnesses on its original vertices. -/
noncomputable def rootedWitnessExtendEquiv (F : SimpleGraph V) (S : Set V) :
    RootedWitness (extend F S) none ≃ Witness F Set.univ S :=
  (Equiv.ofBijective liftWitness ⟨liftWitness_injective, liftWitness_surjective⟩).symm


end FourExtend

namespace FourExtend

open SimpleGraph

variable {V W : Type*}

private noncomputable def mapRootedC4 {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') {a : V} {b : W} (hab : e a = b) (c : RootedC4 G a) : RootedC4 G' b :=
  ⟨c.val.map e.toHom, ⟨a, c.property.1, hab⟩, c.property.2.map fun i =>
    i.comp (e.toCopy.isoSubgraphMap c.val).symm⟩

private noncomputable def rootedC4Congr {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') {a : V} {b : W} (hab : e a = b) : RootedC4 G a ≃ RootedC4 G' b where
  toFun := mapRootedC4 e hab
  invFun := mapRootedC4 e.symm (e.symm_apply_eq.mpr hab.symm)
  left_inv c := by
    apply Subtype.ext
    change (c.val.map e.toHom).map e.symm.toHom = c.val
    rw [← Subgraph.map_comp, e.symm_toHom_comp_toHom, Subgraph.map_id]
  right_inv c := by
    apply Subtype.ext
    change (c.val.map e.symm.toHom).map e.toHom = c.val
    rw [← Subgraph.map_comp, e.toHom_comp_symm_toHom, Subgraph.map_id]

/-- A graph with exactly one C4 comes from adjoining a vertex to a C4-free graph whose attachment
set admits exactly one witness. -/
theorem extract (G : SimpleGraph V) [Finite V]
    (hc : Nat.card {H : G.Subgraph // Nonempty (H.coe ≃g cycleGraph 4)} = 1) :
    ∃ a : V, let U := ({a}ᶜ : Set V); let F := G.induce U; let S : Set U := {x | G.Adj a (x : V)};
      (cycleGraph 4).Free F ∧ Nat.card (Witness F Set.univ S) = 1 ∧
        Nat.card G.edgeSet = Nat.card F.edgeSet + Nat.card S := by
  classical
  obtain ⟨⟨H, hH⟩⟩ := (Nat.card_eq_one_iff_unique.mp hc).2
  let a : V := hH.some.symm 0
  have ha : a ∈ H.verts := (hH.some.symm 0).property
  let U := ({a}ᶜ : Set V)
  let F := G.induce U
  let S : Set U := {x | G.Adj a (x : V)}
  have hF : (cycleGraph 4).Free F := c4_free_induce_compl_singleton_of_unique G a hc hH ha
  let e : G ≃g extend F S := iso_extend_induce_compl_singleton G a
  have he : e a = none := e.apply_symm_apply none
  let rooted : {K : G.Subgraph // Nonempty (K.coe ≃g cycleGraph 4)} ≃ RootedC4 G a :=
    { toFun := fun K => ⟨K.val, (c4_free_induce_compl_singleton_iff G a).mp hF K.val K.property,
        K.property⟩
      invFun := fun K => ⟨K.val, K.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let witnessEquiv := rooted.trans (((rootedC4Congr e he).trans (rootedC4Equiv (extend F S) none)).trans
    (rootedWitnessExtendEquiv F S))
  refine ⟨a, hF, (Nat.card_congr witnessEquiv).symm.trans hc, ?_⟩
  exact (Nat.card_congr e.mapEdgeSet).trans (card_edgeSet_extend F S)

end FourExtend

open FourExtend SimpleGraph

theorem OMA.solution : OMA.R_Erdos60_erdos_60_variants_two_copies_R5.H1 := by
  classical
  intro n G hc
  obtain ⟨a,hf,hw,he⟩ := extract G hc
  let U := ({a}ᶜ : Set (Fin n))
  let F := G.induce U
  let S : Set U := {x | G.Adj a (x : Fin n)}
  refine ⟨U,inferInstance,F,S.toFinset,?_,hf,?_,?_⟩
  · have eq : Nat.card (Option U) = Nat.card (Fin n) := Nat.card_congr (Equiv.optionSubtypeNe a)
    simpa only [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin] using eq.symm
  · simpa [S,F,U,Set.toFinset_card,Nat.card_eq_fintype_card] using he
  · simpa [Witness,S,F,U] using hw

