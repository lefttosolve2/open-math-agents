import OMAStatements.S_mo_281615
open OMA.S_mo_281615 Set
open scoped unitInterval

theorem OMA.solution : type_of% @OMA.S_mo_281615.main := by
  intro V Z _ _ _ _
  let E := Set.range (endpoints (X := V × Z))
  let e : C(I,V × Z) → E := fun p => ⟨endpoints p, Set.mem_range_self p⟩
  change IsOpenMap e
  have hz (p : C(I,V × Z)) (a b : I) : (p a).2 = (p b).2 := by
    exact (isPreconnected_range (continuous_snd.comp p.continuous)).subsingleton
      ⟨a,rfl⟩ ⟨b,rfl⟩
  have hE (y : E) : y.val.1.2 = y.val.2.2 := by
    obtain ⟨p,hp⟩ := y.property
    rw [← hp]
    exact hz p 0 1
  intro U hU
  apply isOpen_iff_forall_mem_open.mpr
  rintro _ ⟨p,hp,rfl⟩
  let f (y : E) (t : I) : V × Z :=
    ((p t).1 + (1-(t:ℝ)) • (y.val.1.1-(p 0).1) +
      (t:ℝ) • (y.val.2.1-(p 1).1), y.val.1.2)
  let r (y : E) : C(I,V × Z) := ⟨f y,by dsimp [f]; fun_prop⟩
  have hc : Continuous r := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : E × I => f z.1 z.2)
    dsimp only [f]
    fun_prop
  have hright (y : E) : e (r y) = y := by
    apply Subtype.ext
    change (f y 0, f y 1) = y.val
    apply Prod.ext
    · simp [f]
    · simp [f,hE]
  have hfix : r (e p) = p := by
    apply ContinuousMap.ext
    intro t
    change f (e p) t = p t
    simp [f,e,endpoints,hz p 0 t]
  refine ⟨r ⁻¹' U,?_,hU.preimage hc,?_⟩
  · intro y hy
    exact ⟨r y,hy,hright y⟩
  · change r (e p) ∈ U
    rwa [hfix]
