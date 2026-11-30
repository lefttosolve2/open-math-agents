import OMAStatements.S_mo_472243

open OMA.S_mo_472243

theorem OMA.solution : type_of% @OMA.S_mo_472243.main := by
  intro htrans hbetween _habove S hinhabited hbounded hcompact
  classical
  let loS : ℚ → Prop := fun q => ∃ x : Cut, S x ∧ x.lo q
  let hiS : ℚ → Prop := fun q => ∃ r : ℚ, r < q ∧ ∀ x : Cut, S x → x.hi r
  let s : Cut := {
    lo := loS
    hi := hiS
    hasLo := by
      obtain ⟨x0, hx0⟩ := hinhabited
      obtain ⟨p, hp⟩ := x0.hasLo
      exact ⟨p, x0, hx0, hp⟩
    hasHi := by
      obtain ⟨b, hb⟩ := hbounded
      obtain ⟨q, hq⟩ := b.hasHi
      obtain ⟨r, hrq, hr⟩ := b.roundHi hq
      refine ⟨q, r, hrq, ?_⟩
      intro x hx
      exact (hb x hx).2 r hr
    down := by
      intro p q hpq hq
      obtain ⟨x, hxS, hxq⟩ := hq
      exact ⟨x, hxS, x.down hpq hxq⟩
    up := by
      intro p q hpq hp
      obtain ⟨r, hrp, hall⟩ := hp
      refine ⟨p, hpq, ?_⟩
      intro x hx
      exact x.up hrp (hall x hx)
    roundLo := by
      intro p hp
      obtain ⟨x, hxS, hxp⟩ := hp
      obtain ⟨r, hpr, hxr⟩ := x.roundLo hxp
      exact ⟨r, hpr, x, hxS, hxr⟩
    roundHi := by
      intro q hq
      obtain ⟨r, hrq, hall⟩ := hq
      obtain ⟨u, hru, huq⟩ := hbetween hrq
      exact ⟨u, huq, r, hru, hall⟩
    sep := by
      intro p q hp hq
      obtain ⟨x, hxS, hxp⟩ := hp
      obtain ⟨r, hrq, hall⟩ := hq
      have hxr : x.hi r := hall x hxS
      have hpr : p < r := x.sep hxp hxr
      exact htrans hpr hrq
    located := by
      intro p q hpq
      by_cases hex : ∃ x : Cut, S x ∧ x.lo p
      · left
        exact hex
      · right
        let I : Type := {r : ℚ // r < q}
        let U : I → Cut → Prop := fun i x => x.hi i.1
        have hopen : ∀ i, OpenSet (U i) := by
          intro i y hy
          obtain ⟨a, ha⟩ := y.hasLo
          refine ⟨a, i.1, ha, hy, ?_⟩
          intro z _hzlo hzhi
          exact hzhi
        have hcover : ∀ x, S x → ∃ i, U i x := by
          intro x hx
          have hloc := x.located hpq
          rcases hloc with hlp | hhq
          · exfalso
            exact hex ⟨x, hx, hlp⟩
          · obtain ⟨r, hrq, hxr⟩ := x.roundHi hhq
            exact ⟨⟨r, hrq⟩, hxr⟩
        obtain ⟨indices, hindices⟩ := hcompact I U hopen hcover
        have hindices_ne : indices ≠ [] := by
          intro hnil
          obtain ⟨x0, hx0⟩ := hinhabited
          obtain ⟨i, hi_mem, _hui⟩ := hindices x0 hx0
          rw [hnil] at hi_mem
          simp at hi_mem
        cases hmax : indices.argmax (fun i : I => i.1) with
        | none =>
            exfalso
            exact hindices_ne ((List.argmax_eq_none).mp hmax)
        | some m =>
            refine ⟨m.1, m.2, ?_⟩
            intro x hx
            obtain ⟨i, hi_mem, hxi⟩ := hindices x hx
            change x.hi i.1 at hxi
            have hm_mem : m ∈ indices.argmax (fun i : I => i.1) := by
              simpa [hmax]
            have hle : i.1 ≤ m.1 :=
              List.le_of_mem_argmax (f := fun j : I => j.1) hi_mem hm_mem
            rcases eq_or_lt_of_le hle with heq | hlt
            · rwa [heq] at hxi
            · exact x.up hlt hxi
  }
  refine ⟨s, ?_, ?_⟩
  · intro x hx
    constructor
    · intro q hq
      exact ⟨x, hx, hq⟩
    · intro q hq
      obtain ⟨r, hrq, hall⟩ := hq
      exact x.up hrq (hall x hx)
  · intro q hq
    exact hq
