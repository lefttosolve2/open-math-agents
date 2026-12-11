import OMAStatements.S_mo_466361

open OMA.S_mo_466361

private theorem edge_sets_eq_iff_reachable
    {X Y : Type*} (edge : X → Y → Prop) (x : X) (y : Y)
    (I : Set X) (J : Set Y)
    (hI : I ⊆ {u | ¬ edge u y}) (hJ : J ⊆ {v | ¬ edge x v}) :
    leftEdgeSet edge x I = rightEdgeSet edge y J ↔
      ∀ u v, (remainingGraph edge x y).Reachable u v →
        (selected (edge := edge) (x := x) (y := y) I J u ↔
          selected (edge := edge) (x := x) (y := y) I J v) := by
  constructor
  · intro hE
    have hLR : ∀ (a : X) (b : Y),
        edge a b → a ∈ I → ¬ edge x b → b ∈ J := by
      intro a b hab haI hxb
      have hp : (a, b) ∈ leftEdgeSet edge x I := ⟨hab, haI, hxb⟩
      rw [hE] at hp
      exact hp.2.2
    have hRL : ∀ (a : X) (b : Y),
        edge a b → b ∈ J → ¬ edge a y → a ∈ I := by
      intro a b hab hbJ hay
      have hp : (a, b) ∈ rightEdgeSet edge y J := ⟨hab, hay, hbJ⟩
      rw [← hE] at hp
      exact hp.2.1
    have hAdj : ∀ {u v}, (remainingGraph edge x y).Adj u v →
        (selected (edge := edge) (x := x) (y := y) I J u ↔
          selected (edge := edge) (x := x) (y := y) I J v) := by
      intro u v huv
      cases u with
      | inl a =>
        cases v with
        | inl b =>
          change False at huv
          exact False.elim huv
        | inr b =>
          change edge (a : X) (b : Y) at huv
          change (a : X) ∈ I ↔ (b : Y) ∈ J
          constructor
          · intro haI
            exact hLR (a : X) (b : Y) huv haI b.property
          · intro hbJ
            exact hRL (a : X) (b : Y) huv hbJ a.property
      | inr b =>
        cases v with
        | inl a =>
          change edge (a : X) (b : Y) at huv
          change (b : Y) ∈ J ↔ (a : X) ∈ I
          constructor
          · intro hbJ
            exact hRL (a : X) (b : Y) huv hbJ a.property
          · intro haI
            exact hLR (a : X) (b : Y) huv haI b.property
        | inr c =>
          change False at huv
          exact False.elim huv
    intro u v huv
    rcases huv with ⟨w⟩
    induction w with
    | nil => exact Iff.rfl
    | cons hadj _ ih => exact (hAdj hadj).trans ih
  · intro hR
    ext p
    rcases p with ⟨a, b⟩
    constructor
    · intro hp
      change edge a b ∧ a ∈ I ∧ ¬ edge x b at hp
      have hay : ¬ edge a y := hI hp.2.1
      let u : {u : X // ¬ edge u y} ⊕ {v : Y // ¬ edge x v} :=
        .inl ⟨a, hay⟩
      let v : {u : X // ¬ edge u y} ⊕ {v : Y // ¬ edge x v} :=
        .inr ⟨b, hp.2.2⟩
      have huv : (remainingGraph edge x y).Adj u v := hp.1
      have hr : (remainingGraph edge x y).Reachable u v :=
        ⟨SimpleGraph.Walk.cons huv SimpleGraph.Walk.nil⟩
      have hs := hR u v hr
      change a ∈ I ↔ b ∈ J at hs
      change edge a b ∧ ¬ edge a y ∧ b ∈ J
      exact ⟨hp.1, hay, hs.mp hp.2.1⟩
    · intro hp
      change edge a b ∧ ¬ edge a y ∧ b ∈ J at hp
      have hxb : ¬ edge x b := hJ hp.2.2
      let u : {u : X // ¬ edge u y} ⊕ {v : Y // ¬ edge x v} :=
        .inl ⟨a, hp.2.1⟩
      let v : {u : X // ¬ edge u y} ⊕ {v : Y // ¬ edge x v} :=
        .inr ⟨b, hxb⟩
      have huv : (remainingGraph edge x y).Adj u v := hp.1
      have hr : (remainingGraph edge x y).Reachable u v :=
        ⟨SimpleGraph.Walk.cons huv SimpleGraph.Walk.nil⟩
      have hs := hR u v hr
      change a ∈ I ↔ b ∈ J at hs
      change edge a b ∧ a ∈ I ∧ ¬ edge x b
      exact ⟨hp.1, hs.mpr hp.2.2, hxb⟩

private theorem incidence_characterization
    {X Y : Type*} (edge : X → Y → Prop) (I : Set X) :
    (∃ J, incidenceProduct edge I = restrictedIncidences edge J) ↔
      incidenceProduct edge I = ∅ ∨ distinguishedNeighborhoodClass edge I := by
  constructor
  · rintro ⟨J, hE⟩
    by_cases hzero : incidenceProduct edge I = ∅
    · exact Or.inl hzero
    · right
      have hne : (incidenceProduct edge I).Nonempty :=
        Set.nonempty_iff_ne_empty.mpr hzero
      have hforward : ∀ p, p ∈ incidenceProduct edge I →
          p ∈ restrictedIncidences edge J := by
        intro p hp
        rwa [← hE]
      have hback : ∀ p, p ∈ restrictedIncidences edge J →
          p ∈ incidenceProduct edge I := by
        intro p hp
        rwa [hE]
      rcases hne with ⟨⟨⟨x, y⟩, z⟩, hp⟩
      change x ∈ I ∧ ¬ edge x y ∧ ∃ u ∈ I, edge u z at hp
      rcases hp with ⟨hxI, hxy, w, hwI, hwz⟩
      have hp0 : ((x, y), z) ∈ incidenceProduct edge I :=
        ⟨hxI, hxy, w, hwI, hwz⟩
      have hr0 := hforward _ hp0
      change (y, z) ∈ J ∧ ¬ edge x y ∧ edge x z at hr0
      have hyzJ : (y, z) ∈ J := hr0.1
      have hxz : edge x z := hr0.2.2
      have hnon : ∀ u ∈ I, ∃ t, ¬ edge u t := by
        intro u huI
        by_contra h
        have hu : ∀ t, edge u t := by
          intro t
          by_contra hut
          exact h ⟨t, hut⟩
        have hp' : ((x, y), y) ∈ incidenceProduct edge I :=
          ⟨hxI, hxy, u, huI, hu y⟩
        have hr' := hforward _ hp'
        change (y, y) ∈ J ∧ ¬ edge x y ∧ edge x y at hr'
        exact hxy hr'.2.2
      have hnb : ∀ u, u ∈ I → ∀ t, edge u t ↔ edge x t := by
        intro u huI t
        constructor
        · intro hut
          have hp' : ((x, y), t) ∈ incidenceProduct edge I :=
            ⟨hxI, hxy, u, huI, hut⟩
          have hr' := hforward _ hp'
          change (y, t) ∈ J ∧ ¬ edge x y ∧ edge x t at hr'
          exact hr'.2.2
        · intro hxt
          obtain ⟨s, hus⟩ := hnon u huI
          have hp' : ((u, s), t) ∈ incidenceProduct edge I :=
            ⟨huI, hus, x, hxI, hxt⟩
          have hr' := hforward _ hp'
          change (s, t) ∈ J ∧ ¬ edge u s ∧ edge u t at hr'
          exact hr'.2.2
      have hIeq : I = {u | ∀ t, edge u t ↔ edge x t} := by
        ext u
        constructor
        · intro huI
          change ∀ t, edge u t ↔ edge x t
          exact hnb u huI
        · intro hu
          change ∀ t, edge u t ↔ edge x t at hu
          have huy : ¬ edge u y := by
            intro huy
            exact hxy ((hu y).mp huy)
          have huz : edge u z := (hu z).mpr hxz
          have hr' : ((u, y), z) ∈ restrictedIncidences edge J :=
            ⟨hyzJ, huy, huz⟩
          have hp' := hback _ hr'
          change u ∈ I ∧ ¬ edge u y ∧ ∃ w ∈ I, edge w z at hp'
          exact hp'.1
      refine ⟨x, hIeq, ⟨y, hxy⟩, ⟨z, hxz⟩, ?_⟩
      intro u s t hxs hxt hus hut
      have hp' : ((x, s), t) ∈ incidenceProduct edge I :=
        ⟨hxI, hxs, x, hxI, hxt⟩
      have hr' := hforward _ hp'
      change (s, t) ∈ J ∧ ¬ edge x s ∧ edge x t at hr'
      have hru : ((u, s), t) ∈ restrictedIncidences edge J :=
        ⟨hr'.1, hus, hut⟩
      have hpu := hback _ hru
      change u ∈ I ∧ ¬ edge u s ∧ ∃ w ∈ I, edge w t at hpu
      exact hpu.1
  · intro h
    rcases h with hzero | hd
    · refine ⟨∅, ?_⟩
      rw [hzero]
      ext p
      simp [restrictedIncidences]
    · rcases hd with ⟨x, hI, _hxnon, _hxedge, hclose⟩
      refine ⟨{q | ¬ edge x q.1 ∧ edge x q.2}, ?_⟩
      ext p
      rcases p with ⟨⟨u, y⟩, z⟩
      constructor
      · intro hp
        change u ∈ I ∧ ¬ edge u y ∧ ∃ w ∈ I, edge w z at hp
        rcases hp with ⟨huI, huy, w, hwI, hwz⟩
        have hu : ∀ t, edge u t ↔ edge x t := by
          have hu' : u ∈ {u | ∀ t, edge u t ↔ edge x t} := by
            rwa [← hI]
          exact hu'
        have hw : ∀ t, edge w t ↔ edge x t := by
          have hw' : w ∈ {u | ∀ t, edge u t ↔ edge x t} := by
            rwa [← hI]
          exact hw'
        have hnxy : ¬ edge x y := by
          intro hxy
          exact huy ((hu y).mpr hxy)
        have hxz : edge x z := (hw z).mp hwz
        change (¬ edge x y ∧ edge x z) ∧ ¬ edge u y ∧ edge u z
        exact ⟨⟨hnxy, hxz⟩, huy, (hu z).mpr hxz⟩
      · intro hr
        change (¬ edge x y ∧ edge x z) ∧ ¬ edge u y ∧ edge u z at hr
        rcases hr with ⟨⟨hnxy, hxz⟩, huy, huz⟩
        have huI : u ∈ I := hclose u y z hnxy hxz huy huz
        change u ∈ I ∧ ¬ edge u y ∧ ∃ w ∈ I, edge w z
        exact ⟨huI, huy, u, huI, huz⟩

theorem OMA.solution : type_of% @OMA.S_mo_466361.main := by
  intro X Y edge
  constructor
  · intro x y I J hI hJ
    exact edge_sets_eq_iff_reachable edge x y I J hI hJ
  · intro I
    exact incidence_characterization edge I
