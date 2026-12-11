import OMAStatements.S_mo_466361

open OMA.S_mo_466361

theorem OMA.solution : type_of% @OMA.S_mo_466361.main := by
  intro X Y edge
  classical
  refine ⟨?_, ?_⟩
  · intro x y I J hI hJ
    constructor
    · intro hEq
      have step : ∀ u v, (remainingGraph edge x y).Adj u v →
          (selected (edge := edge) (x := x) (y := y) I J u ↔ selected I J v) := by
        rintro (a | a) (b | b) hadj
        · exact (hadj : False).elim
        · have hadj' : edge a.1 b.1 := hadj
          have this := Set.ext_iff.1 hEq (a.1, b.1)
          show a.1 ∈ I ↔ b.1 ∈ J
          constructor
          · intro h
            have hr : edge a.1 b.1 ∧ ¬ edge a.1 y ∧ b.1 ∈ J := this.1 ⟨hadj', h, b.2⟩
            exact hr.2.2
          · intro h
            have hl : edge a.1 b.1 ∧ a.1 ∈ I ∧ ¬ edge x b.1 := this.2 ⟨hadj', a.2, h⟩
            exact hl.2.1
        · have hadj' : edge b.1 a.1 := hadj
          have this := Set.ext_iff.1 hEq (b.1, a.1)
          show a.1 ∈ J ↔ b.1 ∈ I
          constructor
          · intro h
            have hl : edge b.1 a.1 ∧ b.1 ∈ I ∧ ¬ edge x a.1 := this.2 ⟨hadj', b.2, h⟩
            exact hl.2.1
          · intro h
            have hr : edge b.1 a.1 ∧ ¬ edge b.1 y ∧ a.1 ∈ J := this.1 ⟨hadj', h, a.2⟩
            exact hr.2.2
        · exact (hadj : False).elim
      intro u v huv
      obtain ⟨p⟩ := huv
      induction p with
      | nil => exact Iff.rfl
      | cons hadj p ih => exact (step _ _ hadj).trans ih
    · intro H
      ext ⟨a, b⟩
      constructor
      · rintro ⟨hab, haI, hxb⟩
        have hay : ¬ edge a y := hI haI
        have hadj : (remainingGraph edge x y).Adj (.inl ⟨a, hay⟩) (.inr ⟨b, hxb⟩) := hab
        have hh := H _ _ hadj.reachable
        have hbJ : b ∈ J := hh.1 haI
        exact ⟨hab, hay, hbJ⟩
      · rintro ⟨hab, hay, hbJ⟩
        have hxb : ¬ edge x b := hJ hbJ
        have hadj : (remainingGraph edge x y).Adj (.inl ⟨a, hay⟩) (.inr ⟨b, hxb⟩) := hab
        have hh := H _ _ hadj.reachable
        have haI : a ∈ I := hh.2 hbJ
        exact ⟨hab, haI, hxb⟩
  · intro I
    constructor
    · rintro ⟨J, hJ⟩
      by_cases h0 : incidenceProduct edge I = ∅
      · exact Or.inl h0
      right
      obtain ⟨⟨⟨a0, b0⟩, c0⟩, ha0I, hab0, u0, hu0I, hu0c0⟩ := Set.nonempty_iff_ne_empty.2 h0
      have mem : ∀ p, p ∈ incidenceProduct edge I ↔ p ∈ restrictedIncidences edge J :=
        fun p => by rw [hJ]
      have key1 : ∀ a ∈ I, ∀ b, ¬ edge a b → ∀ u ∈ I, ∀ c, edge u c → edge a c := by
        intro a ha b hb u hu c hc
        have hr : (b, c) ∈ J ∧ ¬ edge a b ∧ edge a c := (mem ((a, b), c)).1 ⟨ha, hb, u, hu, hc⟩
        exact hr.2.2
      have key2 : ∀ a ∈ I, ∀ b c, ¬ edge a b → edge a c → (b, c) ∈ J := by
        intro a ha b c hb hc
        have hr : (b, c) ∈ J ∧ ¬ edge a b ∧ edge a c := (mem ((a, b), c)).1 ⟨ha, hb, a, ha, hc⟩
        exact hr.1
      have key3 : ∀ u b c, (b, c) ∈ J → ¬ edge u b → edge u c → u ∈ I := by
        intro u b c hbc hb hc
        have hl : u ∈ I ∧ ¬ edge u b ∧ ∃ w ∈ I, edge w c := (mem ((u, b), c)).2 ⟨hbc, hb, hc⟩
        exact hl.1
      have hN : ∀ a ∈ I, ∀ y, edge a y ↔ edge a0 y := by
        intro a ha y
        constructor
        · intro hay
          exact key1 a0 ha0I b0 hab0 a ha y hay
        · intro h0y
          by_cases hfull : ∃ b, ¬ edge a b
          · obtain ⟨b, hb⟩ := hfull
            exact key1 a ha b hb a0 ha0I y h0y
          · push_neg at hfull
            exact hfull y
      have hc0 : edge a0 c0 := key1 a0 ha0I b0 hab0 u0 hu0I c0 hu0c0
      refine ⟨a0, ?_, ⟨b0, hab0⟩, ⟨c0, hc0⟩, ?_⟩
      · ext u
        constructor
        · intro hu
          exact hN u hu
        · intro hu
          have hu' : ∀ y, edge u y ↔ edge a0 y := hu
          exact key3 u b0 c0 (key2 a0 ha0I b0 c0 hab0 hc0)
            (fun h => hab0 ((hu' b0).1 h)) ((hu' c0).2 hc0)
      · intro u y z hy hz huy huz
        exact key3 u y z (key2 a0 ha0I y z hy hz) huy huz
    · rintro (h0 | ⟨x, hIx, ⟨b, hb⟩, ⟨c, hc⟩, hcl⟩)
      · refine ⟨∅, ?_⟩
        rw [h0]
        ext p
        simp [restrictedIncidences]
      · subst hIx
        refine ⟨{p | ¬ edge x p.1 ∧ edge x p.2}, ?_⟩
        ext ⟨⟨a, b'⟩, c'⟩
        constructor
        · rintro ⟨ha, hab, u, hu, huc⟩
          have ha' : ∀ y, edge a y ↔ edge x y := ha
          have hu' : ∀ y, edge u y ↔ edge x y := hu
          have hxc : edge x c' := (hu' c').1 huc
          exact ⟨⟨fun h => hab ((ha' b').2 h), hxc⟩, hab, (ha' c').2 hxc⟩
        · rintro ⟨⟨hxb, hxc⟩, hab, hac⟩
          have ha := hcl a b' c' hxb hxc hab hac
          have hxI : x ∈ {u | ∀ y, edge u y ↔ edge x y} := fun y => Iff.rfl
          exact ⟨ha, hab, x, hxI, hxc⟩
