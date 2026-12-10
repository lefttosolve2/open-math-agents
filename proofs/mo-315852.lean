import OMAStatements.S_mo_315852

open OMA.S_mo_315852

namespace OMA.P_mo_315852

theorem cone_ext {J C : SmallCat} {D : Functor1 J C} {X : C.Obj}
    {a b : Cone1 D X} (h : a.leg = b.leg) : a = b := by
  cases a
  cases b
  cases h
  rfl

theorem sigma_ext {J : SmallCat} {M : Marking J} {C : Poset2Cat}
    {F : Diagram2 J C} {X : C.Obj} {a b : SigmaCone M F X} (h : a.leg = b.leg) : a = b := by
  cases a
  cases b
  cases h
  rfl

theorem baseline (I J : SmallCat) (f : Functor1 I J) (w : InitialWitness1 f)
    (C : SmallCat) (D : Functor1 J C) (X : C.Obj) :
    ∃ e : Cone1 D X ≃ Cone1 (D.comp f) X, ∀ c, e c = c.restrict f := by
  let val (c : Cone1 (D.comp f) X) {j : J.Obj} (p : CommaObj f j) :=
    C.comp (D.map p.mor) (c.leg p.idx)
  have step (c : Cone1 (D.comp f) X) {j : J.Obj} {p q : CommaObj f j}
      (h : CommaStep p q) : val c p = val c q := by
    obtain ⟨v, hv⟩ := h
    let lp : C.Hom X (D.obj (f.obj p.idx)) := c.leg p.idx
    let lq : C.Hom X (D.obj (f.obj q.idx)) := c.leg q.idx
    have hc := c.comm v
    change C.comp (D.map (f.map v)) lp = lq at hc
    change C.comp (D.map p.mor) lp = C.comp (D.map q.mor) lq
    rw [← hv, D.map_comp, C.assoc, hc]
  have eqv (c : Cone1 (D.comp f) X) {j : J.Obj} (p q : CommaObj f j) :
      val c p = val c q := by
    induction w.connected j p q with
    | refl => rfl
    | fwd h _ ih => exact (step c h).trans ih
    | bwd h _ ih => exact (step c h).symm.trans ih
  let extend (c : Cone1 (D.comp f) X) : Cone1 D X :=
    { leg := fun j => val c (w.pick j)
      comm := by
        intro j k u
        let p : CommaObj f k := ⟨(w.pick j).idx, J.comp u (w.pick j).mor⟩
        have h := eqv c p (w.pick k)
        let l : C.Hom X (D.obj (f.obj (w.pick j).idx)) := c.leg (w.pick j).idx
        change C.comp (D.map (J.comp u (w.pick j).mor)) l = _ at h
        rw [D.map_comp, C.assoc] at h
        exact h }
  refine ⟨⟨Cone1.restrict f, extend, ?_, ?_⟩, fun _ => rfl⟩
  · intro c
    apply cone_ext
    funext j
    exact c.comm (w.pick j).mor
  · intro c
    apply cone_ext
    funext i
    have h := eqv c (w.pick (f.obj i)) (⟨i, J.id (f.obj i)⟩ : CommaObj f (f.obj i))
    change val c (w.pick (f.obj i)) = c.leg i
    change val c (w.pick (f.obj i)) = C.comp (D.map (J.id (f.obj i))) (c.leg i) at h
    rw [D.map_id] at h
    exact h.trans (C.id_comp (Y := D.obj (f.obj i)) (c.leg i))

theorem eps_leg {I J : SmallCat} {f : Functor1 I J} {MI : Marking I}
    {C : Poset2Cat} {F : Diagram2 J C} {X : C.Obj}
    (c : SigmaCone MI (F.precomp f) X) {p i : I.Obj} (h : p = i)
    (u : J.Hom (f.obj p) (f.obj i)) (hu : HEq u (J.id (f.obj i))) :
    C.comp (F.map u) (c.leg p) = c.leg i := by
  cases h
  rw [eq_of_heq hu, F.map_id]
  exact C.id_comp (Y := F.obj (f.obj p)) (c.leg p)

theorem marked (I J : SmallCat) (MI : Marking I) (MJ : Marking J)
    (f : Functor1 I J) (hf : ∀ {a b} (u : I.Hom a b), MI.mem u → MJ.mem (f.map u))
    (w : MarkedRetraction MI MJ f) (C : Poset2Cat) (F : Diagram2 J C) (X : C.Obj) :
    ∃ e : SigmaCone MJ F X ≃ SigmaCone MI (F.precomp f) X,
      ∀ c, e c = c.restrict f hf := by
  let extend (c : SigmaCone MI (F.precomp f) X) : SigmaCone MJ F X :=
    { leg := fun j => C.comp (F.map (w.eps j)) (c.leg (w.r.obj j))
      lax := by
        intro j k u
        let lj : C.Hom X (F.obj (f.obj (w.r.obj j))) := c.leg (w.r.obj j)
        let lk : C.Hom X (F.obj (f.obj (w.r.obj k))) := c.leg (w.r.obj k)
        have h := C.whisker_left (F.map (w.eps k)) (c.lax (w.r.map u))
        change C.TwoCell (C.comp (F.map (w.eps k)) (C.comp (F.map (f.map (w.r.map u))) lj)) (C.comp (F.map (w.eps k)) lk) at h
        rw [← C.assoc, ← F.map_comp, ← w.eps_nat, F.map_comp, C.assoc] at h
        exact h
      marked_inv := by
        intro j k u hu
        let lj : C.Hom X (F.obj (f.obj (w.r.obj j))) := c.leg (w.r.obj j)
        let lk : C.Hom X (F.obj (f.obj (w.r.obj k))) := c.leg (w.r.obj k)
        have h := C.whisker_left (F.map (w.eps k)) (c.marked_inv (w.r.map u) (w.r_mem u hu))
        change C.TwoCell (C.comp (F.map (w.eps k)) lk) (C.comp (F.map (w.eps k)) (C.comp (F.map (f.map (w.r.map u))) lj)) at h
        rw [← C.assoc, ← F.map_comp, ← w.eps_nat, F.map_comp, C.assoc] at h
        exact h }
  refine ⟨⟨SigmaCone.restrict f hf, extend, ?_, ?_⟩, fun _ => rfl⟩
  · intro c
    apply sigma_ext
    funext j
    exact C.two_antisymm (c.lax (w.eps j)) (c.marked_inv (w.eps j) (w.eps_marked j))
  · intro c
    apply sigma_ext
    funext i
    exact eps_leg c (w.r_obj_f i) (w.eps (f.obj i)) (w.eps_on_f i)

def allRetract : MarkedRetraction (markAll unitCat) (markAll arrowCat) inc0 where
  r := { obj := fun _ => PUnit.unit, map := fun _ => PUnit.unit,
         map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
  r_obj_f := fun i => by cases i; rfl
  r_mem := fun _ _ => trivial
  eps := fun _ => ⟨Or.inl rfl⟩
  eps_marked := fun _ => trivial
  eps_nat := fun _ => rfl
  eps_on_f := fun _ => HEq.rfl

def botCone : SigmaCone (markId arrowCat) constTwoDiag PUnit.unit where
  leg := fun _ => false
  lax := fun _ => Or.inl rfl
  marked_inv := fun _ _ => Or.inl rfl

def idCone : SigmaCone (markId arrowCat) constTwoDiag PUnit.unit where
  leg := fun j => j
  lax := by
    intro j k u
    exact u.down
  marked_inv := by
    intro j k u hu
    obtain ⟨h, _⟩ := hu
    cases h
    exact two2Cat.two_refl j

end OMA.P_mo_315852

open OMA.P_mo_315852

theorem OMA.solution : type_of% @OMA.S_mo_315852.main := by
  refine ⟨baseline, marked, ?_, ?_, ?_⟩
  · refine ⟨{pick := fun _ => ⟨PUnit.unit, ⟨Or.inl rfl⟩⟩, connected := ?_}⟩
    intro j p q
    exact CommaZigzag.fwd (q := q) ⟨PUnit.unit, rfl⟩ (CommaZigzag.refl q)
  · exact marked _ _ _ _ inc0 (fun _ _ => trivial) allRetract _ _ _
  · refine ⟨(fun _ _ => ⟨rfl, HEq.rfl⟩), botCone, idCone, ?_, ?_⟩
    · intro h
      have h' := congrArg (fun c : SigmaCone (markId arrowCat) constTwoDiag PUnit.unit => c.leg true) h
      exact Bool.noConfusion h'
    · apply sigma_ext
      rfl
