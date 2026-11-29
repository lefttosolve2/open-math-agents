import OMAStatements.S_arxiv_2506_09285

private theorem factorInj {A B : Type*} [Zero B] (f : A → A)
    (h : Function.Injective (Prod.map f (id : B → B))) : Function.Injective f := by
  intro x y hxy
  exact congrArg Prod.fst (h (a₁ := (x, (0 : B))) (a₂ := (y, (0 : B))) (Prod.ext hxy rfl))

private theorem factorSurj {A B : Type*} [Zero B] (f : A → A)
    (h : Function.Surjective (Prod.map f (id : B → B))) : Function.Surjective f := by
  intro x
  obtain ⟨p, hp⟩ := h (x, 0)
  exact ⟨p.1, congrArg Prod.fst hp⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_09285.main := by
  intro K A B _ _ _ _ _ n hn
  let i : Fin n := ⟨0, hn⟩
  have matInj (f : A →ₐ[K] A) (h : Function.Injective (f.mapMatrix (m := Fin n))) :
      Function.Injective f := by
    intro x y hxy
    have he : (fun _ _ => x : Matrix (Fin n) (Fin n) A) = fun _ _ => y :=
      h (by ext j k; exact hxy)
    exact congrArg (fun M : Matrix (Fin n) (Fin n) A => M i i) he
  have matSurj (f : A →ₐ[K] A) (h : Function.Surjective (f.mapMatrix (m := Fin n))) :
      Function.Surjective f := by
    intro x
    obtain ⟨M, hM⟩ := h (fun _ _ => x)
    exact ⟨M i i, congrArg (fun N : Matrix (Fin n) (Fin n) A => N i i) hM⟩
  let swap : A × B ≃ B × A := Equiv.prodComm A B
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hm f
    exact ⟨matInj f (hm f.mapMatrix).1, matSurj f (hm f.mapMatrix).2⟩
  · intro hm f hf
    exact matSurj f (hm f.mapMatrix (Matrix.map_injective hf))
  · intro hp
    constructor
    · intro f
      have h := hp (f.prodMap (AlgHom.id K B))
      exact ⟨factorInj f h.1, factorSurj f h.2⟩
    · intro f
      have h := hp ((AlgHom.id K A).prodMap f)
      have hb := (swap.bijective.comp h).comp swap.symm.bijective
      exact ⟨factorInj f hb.1, factorSurj f hb.2⟩
  · intro hp
    constructor
    · intro f hf
      exact factorSurj f (hp (f.prodMap (AlgHom.id K B)) (hf.prodMap Function.injective_id))
    · intro f hf
      have h := hp ((AlgHom.id K A).prodMap f) (Function.injective_id.prodMap hf)
      exact factorSurj f ((swap.surjective.comp h).comp swap.symm.surjective)
