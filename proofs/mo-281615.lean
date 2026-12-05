import OMAStatements.S_mo_281615

open OMA.S_mo_281615 Set Filter
open scoped unitInterval Topology

private theorem snd_constant {V Z : Type} [TopologicalSpace V] [TopologicalSpace Z]
    [TotallyDisconnectedSpace Z] (p : C(I, V × Z)) (t : I) :
    (p t).2 = (p 0).2 :=
  (isPreconnected_range p.continuous.snd).subsingleton (mem_range_self t) (mem_range_self 0)

theorem OMA.solution : type_of% @OMA.S_mo_281615.main := by
  intro V Z _ _ _ _
  let R := Set.range (endpoints (X := V × Z))
  let endpoint (p : C(I, V × Z)) : R := ⟨endpoints p, Set.mem_range_self p⟩
  change IsOpenMap endpoint
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨p, hp, rfl⟩
  let liftValue (z : R) (t : I) : V × Z :=
    ((p t).1 + (1 - (t : ℝ)) • (z.val.1.1 - (p 0).1) + (t : ℝ) • (z.val.2.1 - (p 1).1),
     z.val.1.2)
  have hc : Continuous (fun q : R × I => liftValue q.1 q.2) := by
    dsimp [liftValue]
    fun_prop
  let lift (z : R) : C(I, V × Z) := ⟨liftValue z, continuous_curry z hc⟩
  have hl : Continuous lift := ContinuousMap.continuous_of_continuous_uncurry lift hc
  have hsection (z : R) : endpoint (lift z) = z := by
    have hz : z.val.1.2 = z.val.2.2 := by
      obtain ⟨q, hq⟩ := z.property
      rw [← hq]
      exact (snd_constant q 1).symm
    apply Subtype.ext
    change (liftValue z 0, liftValue z 1) = z.val
    ext <;> simp [liftValue, hz, sub_eq_add_neg, add_left_comm, add_comm]
  have hlp : lift (endpoint p) = p := by
    apply ContinuousMap.ext
    intro t
    change liftValue (endpoint p) t = p t
    simp [liftValue, endpoint, endpoints]
    exact Prod.ext rfl (snd_constant p t).symm
  have hpre : lift ⁻¹' U ∈ 𝓝 (endpoint p) :=
    (hU.preimage hl).mem_nhds (by simpa [hlp] using hp)
  exact mem_of_superset hpre fun z hz => ⟨lift z, hz, hsection z⟩
