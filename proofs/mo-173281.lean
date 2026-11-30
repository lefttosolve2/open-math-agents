import OMAStatements.S_mo_173281

open OMA.S_mo_173281

private lemma conjugation_solves {G : Type*} [Group G] (u v : G) :
    solves (MulAut.conj u) (MulAut.conj u) u v (u * v) := by
  simp only [solves, MulAut.conj_apply]
  group

theorem OMA.solution : type_of% @OMA.S_mo_173281.main := by
  refine ⟨fun _ _ => conjugation_solves, ?_⟩
  let u : FreeGroup Bool := FreeGroup.of false
  let v : FreeGroup Bool := FreeGroup.of true
  refine ⟨MulAut.conj u, MulAut.conj u, u, v, u * v, Commute.refl _,
    conjugation_solves u v, ?_⟩
  intro h
  let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let b : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let η : FreeGroup Bool →* Equiv.Perm (Fin 3) :=
    FreeGroup.lift fun i => if i then b else a
  have he := congrArg η h.eq
  have hswap : a * b = b * a := by
    simpa [η, u, v] using he
  exact (by decide : a * b ≠ b * a) hswap
