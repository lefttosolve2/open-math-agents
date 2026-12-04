import OMAStatements.S_mo_459324

open OMA.S_mo_459324

theorem OMA.solution : type_of% @OMA.S_mo_459324.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro M C W commit verify h
    let S : Scheme M C :=
      { P := {t : M × W × C // verify t.1 t.2.1 t.2.2 = true}
        msg := fun p => p.1.1
        dst := fun p => p.1.2.2
        honest := fun m => ⟨(m, (commit m).1, (commit m).2), h m⟩
        correct := fun _ => rfl }
    refine ⟨S, fun _ => rfl, ?_⟩
    intro m c
    refine ⟨{ toFun := ?_, invFun := ?_, left_inv := ?_, right_inv := ?_ }⟩
    · rintro ⟨⟨⟨m', w, c'⟩, hv⟩, hm, hc⟩
      change m' = m at hm
      change c' = c at hc
      subst m'
      subst c'
      exact ⟨w, hv⟩
    · intro w
      exact ⟨⟨(m, w.1, c), w.2⟩, rfl, rfl⟩
    · rintro ⟨⟨⟨m', w, c'⟩, hv⟩, hm, hc⟩
      change m' = m at hm
      change c' = c at hc
      subst m'
      subst c'
      rfl
    · rintro ⟨w, hw⟩
      rfl
  · intro A B C S T
    let U : Scheme A C :=
      { P := {pq : S.P × T.P // S.dst pq.1 = T.msg pq.2}
        msg := fun pq => S.msg pq.1.1
        dst := fun pq => T.dst pq.1.2
        honest := fun a =>
          ⟨(S.honest a, T.honest (S.dst (S.honest a))), (T.correct _).symm⟩
        correct := fun a => S.correct a }
    refine ⟨U, fun _ => rfl, ?_, ?_⟩
    · intro a c
      refine ⟨{ toFun := ?_, invFun := ?_, left_inv := ?_, right_inv := ?_ }⟩
      · rintro ⟨⟨⟨p, q⟩, hpq⟩, ha, hc⟩
        exact ⟨S.dst p, ⟨p, ha, rfl⟩, ⟨q, hpq.symm, hc⟩⟩
      · rintro ⟨b, ⟨p, ha, hb⟩, ⟨q, hb', hc⟩⟩
        exact ⟨⟨(p, q), hb.trans hb'.symm⟩, ha, hc⟩
      · rintro ⟨⟨⟨p, q⟩, hpq⟩, ha, hc⟩
        rfl
      · rintro ⟨b, ⟨p, ha, hb⟩, ⟨q, hb', hc⟩⟩
        change S.dst p = b at hb
        cases hb
        rfl
    · intro hS hT p q h
      exact hS p.1.1 q.1.1 (p.2.trans ((hT p.1.2 q.1.2 h).trans q.2.symm))
  · intro A B C D S T
    let U : Scheme (A × C) (B × D) :=
      { P := S.P × T.P
        msg := fun pq => (S.msg pq.1, T.msg pq.2)
        dst := fun pq => (S.dst pq.1, T.dst pq.2)
        honest := fun x => (S.honest x.1, T.honest x.2)
        correct := fun x => Prod.ext (S.correct x.1) (T.correct x.2) }
    refine ⟨U, fun _ => rfl, ?_, ?_⟩
    · intro x y
      refine ⟨{ toFun := ?_, invFun := ?_, left_inv := ?_, right_inv := ?_ }⟩
      · rintro ⟨⟨p, q⟩, hx, hy⟩
        exact (⟨p, congrArg Prod.fst hx, congrArg Prod.fst hy⟩,
          ⟨q, congrArg Prod.snd hx, congrArg Prod.snd hy⟩)
      · rintro ⟨⟨p, hp, hp'⟩, ⟨q, hq, hq'⟩⟩
        exact ⟨(p, q), Prod.ext hp hq, Prod.ext hp' hq'⟩
      · rintro ⟨⟨p, q⟩, hx, hy⟩
        rfl
      · rintro ⟨⟨p, hp, hp'⟩, ⟨q, hq, hq'⟩⟩
        rfl
    · intro hS hT p q h
      exact Prod.ext (hS p.1 q.1 (congrArg Prod.fst h))
        (hT p.2 q.2 (congrArg Prod.snd h))
