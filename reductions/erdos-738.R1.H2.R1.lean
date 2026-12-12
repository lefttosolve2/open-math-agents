import OMAReductions.R_erdos_738_R1

-- Reduction erdos-738.R1.H2.R1 of step erdos-738.R1.H2
-- Credit: @bravehon8690

namespace OMA.R_erdos_738_R1_H2_R1


open SimpleGraph Finset

-- Compactness argument adapted from the merged star proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/erdos-738.R1.H1.lean
lemma finite_obstruction {V : Type} (G : SimpleGraph V) (hchi : G.chromaticNumber = ⊤)
    (s : ℕ) (hs : 0 < s) :
    ∃ S : Finset V, ¬ (G.induce (S : Set V)).Colorable s := by
  classical
  by_contra! h
  have finite_coloring (S : Finset V) :
      ∃ c : V → Fin s, ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v := by
    obtain ⟨c⟩ := h S
    refine ⟨fun x => if hx : x ∈ S then c ⟨x,hx⟩ else ⟨0,hs⟩,?_⟩
    intro x hx y hy adj
    simp only [dif_pos hx,dif_pos hy]
    exact c.valid adj
  let C : {p : V × V // G.Adj p.1 p.2} → Set (V → Fin s) := fun e => {c | c e.1.1 ≠ c e.1.2}
  have hclosed : ∀ e, IsClosed (C e) := by
    intro e
    have hcont : Continuous fun c : V → Fin s => (c e.1.1, c e.1.2) :=
      (continuous_apply _).prodMk (continuous_apply _)
    exact (isClosed_discrete {p : Fin s × Fin s | p.1 ≠ p.2}).preimage hcont
  have hfip : ∀ u : Finset {p : V × V // G.Adj p.1 p.2}, (Set.univ ∩ ⋂ e ∈ u, C e).Nonempty := by
    intro u
    obtain ⟨c, hc⟩ := finite_coloring (u.image (fun e => e.1.1) ∪ u.image (fun e => e.1.2))
    refine ⟨c, Set.mem_univ _, ?_⟩
    simp only [Set.mem_iInter]
    intro e he
    exact hc _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)) _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)) e.2
  obtain ⟨c, -, hc⟩ := isCompact_univ.inter_iInter_nonempty C hclosed hfip
  have col : G.Colorable s := ⟨SimpleGraph.Coloring.mk c (fun {u v} h => Set.mem_iInter.1 hc ⟨(u, v), h⟩)⟩

  exact (ENat.natCast_lt_top s).not_ge (hchi ▸ col.chromaticNumber_le)

/-- On a minimal obstruction, every pair of distinct vertices has a
neighbor of the first which is not a neighbor of the second. -/
lemma extract {V : Type} (G : SimpleGraph V) (b : ℕ) (U : Finset V) :
    let ok := fun (S : Finset V) =>
      ∃ c : V → Fin b, ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → c x ≠ c y
    ¬ ok U → ∃ S ⊆ U, ¬ ok S ∧ (∀ R ⊂ S, ok R) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ z ∈ S, G.Adj x z ∧ ¬ G.Adj y z := by
  classical
  intro ok bad
  let F := U.powerset.filter fun S => ¬ ok S
  obtain ⟨S,hS,minS⟩ := exists_min_image F Finset.card
    ⟨U,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl U),bad⟩⟩
  obtain ⟨sub,no⟩ := mem_filter.mp hS
  have inc := mem_powerset.mp sub
  have crit (R : Finset V) (hR : R ⊂ S) : ok R := by
    by_contra h
    exact (card_lt_card hR).not_ge (minS R
      (mem_filter.mpr ⟨mem_powerset.mpr (Subset.trans hR.1 inc),h⟩))
  refine ⟨S,inc,no,crit,?_⟩
  intro x hx y hy ne
  by_contra! block
  obtain ⟨c,hc⟩ := crit _ (erase_ssubset hx)
  let f := fun z => if z=x then y else z
  have into (z : V) (hz : z ∈ S) : f z ∈ S.erase x := by
    dsimp [f]
    split_ifs with e
    · exact mem_erase.mpr ⟨Ne.symm ne,hy⟩
    exact mem_erase.mpr ⟨e,hz⟩
  apply no
  refine ⟨fun z => c (f z),?_⟩
  intro i hi j hj a
  apply hc _ (into i hi) _ (into j hj)
  dsimp only [f]
  split_ifs with ei ej
  · exact False.elim (a.ne (ei.trans ej.symm))
  · subst i
    exact block j hj a
  · subst j
    exact (block i hi a.symm).symm
  exact a

/-- Prune a neighborhood cover until every remaining member has a
private neighbor in the core. The cover is independent and disjoint. -/
lemma prune {V : Type} [Fintype V] (G : SimpleGraph V) (tri : G.CliqueFree 3)
    (r : V) (S : Finset V)
    (two : ∀ x ∈ S, x ≠ r ∧ ∃ y, G.Adj r y ∧ G.Adj y x) :
    ∃ C : Finset V, (∀ y ∈ C, G.Adj r y) ∧ (∀ x ∈ S, ∃ y ∈ C, G.Adj y x) ∧
      Disjoint S C ∧ (∀ i ∈ C, ∀ j ∈ C, ¬G.Adj i j) ∧
      ∀ y ∈ C, ∃ x ∈ S, G.Adj y x ∧ ∀ z ∈ C, G.Adj z x → z = y := by
  classical
  let N := univ.filter (G.Adj r)
  let covers (C : Finset V) := ∀ x ∈ S, ∃ y ∈ C, G.Adj y x
  have allN : covers N := by
    intro x hx
    obtain ⟨y,ry,yx⟩ := (two x hx).2
    exact ⟨y,mem_filter.mpr ⟨mem_univ _,ry⟩,yx⟩
  obtain ⟨C,m,least⟩ := exists_min_image (N.powerset.filter covers) Finset.card
    ⟨N,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl N),allN⟩⟩
  obtain ⟨sub,cov⟩ := mem_filter.mp m
  have inc := mem_powerset.mp sub
  have nbr (y : V) (h : y ∈ C) := (mem_filter.mp (inc h)).2
  have ind (i : V) (hi : i ∈ C) (j : V) (hj : j ∈ C) (a : G.Adj i j) :=
    tri {r,i,j} (is3Clique_triple_iff.mpr ⟨nbr i hi,nbr j hj,a⟩)
  refine ⟨C,nbr,cov,?_,ind,?_⟩
  · apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨y,hm,a⟩ := cov x hx
    exact ind y hm x hy a
  intro y hy
  by_contra! h
  apply (card_erase_lt_of_mem hy).not_ge
  apply least
  refine mem_filter.mpr ⟨mem_powerset.mpr (Subset.trans (erase_subset _ _) inc),?_⟩
  intro x hx
  obtain ⟨z,hz,a⟩ := cov x hx
  by_cases zy : z=y
  · subst z
    obtain ⟨z,hz,a',ne⟩ := h x hx a
    exact ⟨z,mem_erase.mpr ⟨ne,hz⟩,a'⟩
  exact ⟨z,mem_erase.mpr ⟨zy,hz⟩,a⟩

lemma cover_large {V : Type} (G : SimpleGraph V) (tri : G.CliqueFree 3)
    (b : ℕ) (hb : 0 < b) (S C : Finset V)
    (cov : ∀ x ∈ S, ∃ i ∈ C, G.Adj i x)
    (nc : ¬ ∃ c : V → Fin b, ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → c x ≠ c y) :
    b < C.card := by
  classical
  by_contra! le
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥C ≤ Fintype.card (Fin b) by simpa using le)
  have exists_i (x : V) (hx : x ∈ S) : ∃ i : ↥C, G.Adj i.val x := by
    obtain ⟨i,hi,a⟩ := cov x hx
    exact ⟨⟨i,hi⟩,a⟩
  choose i hi using exists_i
  apply nc
  refine ⟨fun x => if hx : x ∈ S then f (i x hx) else ⟨0,hb⟩,?_⟩
  intro x hx y hy a
  simp only [dif_pos hx,dif_pos hy]
  intro he
  have e := f.injective he
  have h := hi x hx
  rw [e] at h
  exact tri {↑(i y hy),x,y} (is3Clique_triple_iff.mpr ⟨h,hi y hy,a⟩)

/-- Bounded chromatic number of each second layer. -/
def H1 : Prop := ∀ {W : Type} [Fintype W] (T : SimpleGraph W), T.IsTree →
    (∀ c : W, ∃ w, w ≠ c ∧ ¬ T.Adj c w) →
    ∀ b : ℕ, 0 < b → ∃ d : ℕ, 0 < d ∧
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    let ok := fun (b : ℕ) (S : Finset V) =>
      ∃ c : V → Fin b, ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → c x ≠ c y
    let two := fun (r x : V) => x ≠ r ∧ ∃ y, G.Adj r y ∧ G.Adj y x
    (∀ r : V, ∃ c : V → Fin b, ∀ x y, two r x → two r y → G.Adj x y → c x ≠ c y) →
    ∀ S : Finset V, ¬ok d S → (∀ R ⊂ S, ok d R) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ z ∈ S, G.Adj x z ∧ ¬G.Adj y z) →
      T.IsIndContained (G.induce (S : Set V))

/-- A high-chromatic critical core at distance two, with a minimal
independent cover and one private witness for every covering vertex. -/
def H2 : Prop := ∀ {W : Type} [Fintype W] (T : SimpleGraph W), T.IsTree →
    (∀ c : W, ∃ w, w ≠ c ∧ ¬ T.Adj c w) →
    ∃ b : ℕ, 0 < b ∧
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    let ok := fun (b : ℕ) (S : Finset V) =>
      ∃ c : V → Fin b, ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → c x ≠ c y
    ∀ (r : V) (S C : Finset V), ¬ok b S → (∀ R ⊂ S, ok b R) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ z ∈ S, G.Adj x z ∧ ¬G.Adj y z) →
      r ∉ S → (∀ y ∈ C, G.Adj r y) → (∀ x ∈ S, ∃ y ∈ C, G.Adj y x) →
      Disjoint S C → (∀ i ∈ C, ∀ j ∈ C, ¬G.Adj i j) → b < C.card →
      (∀ y ∈ C, ∃ x ∈ S, G.Adj y x ∧ ∀ z ∈ C, G.Adj z x → z = y) →
      T.IsIndContained (G.induce (insert r ((S : Set V) ∪ (C : Set V))))

theorem main : H1 → H2 → OMA.R_erdos_738_R1.H2 := by
  intro sparse dense V G hchi tri W _ T tree ns
  classical
  obtain ⟨b,hb,at_two⟩ := dense T tree ns
  obtain ⟨d,hd,local_case⟩ := sparse T tree ns b hb
  obtain ⟨U,bad⟩ := finite_obstruction G hchi d hd
  let H := G.induce (U : Set V)
  have emb : H ↪g G := SimpleGraph.Embedding.induce _
  have tf := tri.comap emb.isContained
  let two := fun (r x : ↥U) => x ≠ r ∧ ∃ y, H.Adj r y ∧ H.Adj y x
  have lift (s : Set ↥U) (h : T.IsIndContained (H.induce s)) : T.IsIndContained G :=
    (h.trans (SimpleGraph.Embedding.induce s).isIndContained).trans emb.isIndContained
  by_cases few : ∀ r : ↥U, ∃ c : ↥U → Fin b, ∀ x y, two r x → two r y → H.Adj x y → c x ≠ c y
  · have no : ¬ ∃ c : ↥U → Fin d, ∀ x ∈ (univ : Finset ↥U), ∀ y ∈ (univ : Finset ↥U),
        H.Adj x y → c x ≠ c y := by
      rintro ⟨c,hc⟩
      exact bad ⟨Coloring.mk c (fun {x y} a => hc x (mem_univ _) y (mem_univ _) a)⟩
    obtain ⟨S,_,nc,crit,sep⟩ := extract H d univ no
    exact lift _ (local_case H tf few S nc crit sep)
  obtain ⟨r,hr⟩ := not_forall.mp few
  let B := univ.filter (two r)
  have no : ¬ ∃ c : ↥U → Fin b, ∀ x ∈ B, ∀ y ∈ B, H.Adj x y → c x ≠ c y := by
    rintro ⟨c,hc⟩
    apply hr
    exact ⟨c,fun x y hx hy => hc x (mem_filter.mpr ⟨mem_univ _,hx⟩) y
      (mem_filter.mpr ⟨mem_univ _,hy⟩)⟩
  obtain ⟨S,sub,nc,crit,sep⟩ := extract H b B no
  have inside : ∀ x ∈ S, two r x := fun x h => (mem_filter.mp (sub h)).2
  obtain ⟨C,nbr,cov,dis,ind,priv⟩ := prune H tf r S inside
  have big := cover_large H tf b hb S C cov nc
  exact lift _ (at_two H tf r S C nc crit sep (fun h => (inside _ h).1 rfl)
    nbr cov dis ind big priv)

end OMA.R_erdos_738_R1_H2_R1
