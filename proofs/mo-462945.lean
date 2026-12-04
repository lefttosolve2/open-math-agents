import OMAStatements.S_mo_462945

open OMA.S_mo_462945
theorem OMA.solution : type_of% @OMA.S_mo_462945.main := by
  intro S ar n valid F t
  let A := F 1
  have natEval (X Y : Model ar n) (hx : valid X) (hy : valid Y)
      (f : Hom X Y) (x : X.carrier) :
      f.map (eval A t X hx x) = eval A t Y hy (f.map x) := by
    let g := A.lift X hx (fun _ => x)
    let comp : Hom A.model Y :=
      ⟨fun z => f.map (g.map z), fun s z => by rw [g.op, f.op],
        fun i z => by rw [g.input, f.input]⟩
    have he := A.lift_unique Y hy (fun _ => f.map x) comp (fun j => by
      change f.map ((A.lift X hx (fun _ => x)).map (A.gen j)) = _
      rw [A.lift_gen])
    exact congrArg (fun (m : Hom A.model Y) => m.map t) he
  have en (η : Operation valid) (he : η.apply A.model A.isValid (A.gen 0) = t)
      (X : Model ar n) (hx : valid X) (x : X.carrier) :
      η.apply X hx x = eval A t X hx x := by
    have hn := η.natural A.model X A.isValid hx (A.lift X hx (fun _ => x)) (A.gen 0)
    rw [he, A.lift_gen] at hn
    exact hn.symm
  constructor
  · intro tests
    let η : Operation valid := {
      apply := eval A t
      natural := natEval
      preserves := by
        intro X hx s x
        let B := F (ar s)
        let g := B.lift X hx x
        have hg (j) : g.map (B.gen j) = x j := B.lift_gen X hx x j
        have hig : (fun j => g.map (B.gen j)) = x := funext hg
        have he := congrArg g.map (tests s)
        change g.map (eval A t B.model B.isValid (B.model.op s B.gen)) =
          g.map (B.model.op s (fun j => eval A t B.model B.isValid (B.gen j))) at he
        rw [natEval B.model X B.isValid hx g, g.op, hig, g.op] at he
        simpa only [natEval B.model X B.isValid hx g, hg] using he }
    have hid : A.lift A.model A.isValid (fun _ => A.gen 0) =
        (⟨id, fun _ _ => rfl, fun _ _ => rfl⟩ : Hom A.model A.model) := by
      symm
      apply A.lift_unique
      intro j
      have : j = 0 := Subsingleton.elim _ _
      subst j
      rfl
    refine ⟨η, ?_, ?_⟩
    · change (A.lift A.model A.isValid (fun _ => A.gen 0)).map t = t
      rw [hid]; rfl
    · intro θ hθ
      have he : θ.apply = η.apply := by
        funext X hx x
        exact en θ hθ X hx x
      have extOp (u v : Operation valid) (h : u.apply = v.apply) : u = v := by
        cases u; cases v; cases h; rfl
      exact extOp θ η he
  · rintro ⟨η, he, _⟩ s
    let B := F (ar s)
    simpa only [en η he] using η.preserves B.model B.isValid s B.gen
