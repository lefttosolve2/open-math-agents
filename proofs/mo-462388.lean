import OMAStatements.S_mo_462388

open Set Filter TopologicalSpace
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_462388.main := by
  intro p hp
  classical
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  letI : TopologicalSpace (ZMod p) := ⊥
  letI : DiscreteTopology (ZMod p) := ⟨rfl⟩
  let I := ℕ → Bool
  let X := I → ZMod p
  change MetrizableSpace (ℕ → ZMod p) ∧ CompactSpace X ∧ TotallyDisconnectedSpace X ∧
    SeparableSpace X ∧ ¬ MetrizableSpace X
  have hn (x : X) (U : Set X) (hU : U ∈ 𝓝 x) :
      ∃ S : Set I, S.Finite ∧ ∀ y : X, (∀ i ∈ S, y i = x i) → y ∈ U := by
    rw [nhds_pi] at hU
    simp only [nhds_discrete] at hU
    exact mem_pi_pure.mp hU
  refine ⟨inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · let initialSegment (n : ℕ) (i : I) : Fin n → Bool := fun k => i k.val
    let J := Σ n : ℕ, (Fin n → Bool) → ZMod p
    let family (a : J) : X := fun i => a.2 (initialSegment a.1 i)
    refine ⟨⟨Set.range family, Set.countable_range family, ?_⟩⟩
    intro x
    apply mem_closure_iff_nhds.mpr
    intro U hU
    obtain ⟨S,hS,hUS⟩ := hn x U hU
    letI := hS.fintype
    have hsep (u v : S) : ∀ᶠ n : ℕ in atTop, initialSegment n u.val = initialSegment n v.val → u = v := by
      by_cases h : u = v
      · exact Eventually.of_forall fun _ _ => h
      · have hv : u.val ≠ v.val := fun hv => h (Subtype.ext hv)
        have hh : ∃ k, u.val k ≠ v.val k := by
          by_contra! he
          exact hv (funext he)
        obtain ⟨k,hk⟩ := hh
        filter_upwards [eventually_gt_atTop k] with n hn' h
        exact (hk (congrFun h ⟨k,hn'⟩)).elim
    have hsep' : ∀ᶠ n : ℕ in atTop, ∀ u v : S, initialSegment n u.val = initialSegment n v.val → u = v := by
      simpa only [eventually_all] using hsep
    obtain ⟨n,hn'⟩ := hsep'.exists
    let g (t : Fin n → Bool) : ZMod p :=
      if h : ∃ i : S, initialSegment n i.val = t then x h.choose.val else 0
    refine ⟨family ⟨n,g⟩, hUS _ ?_, ⟨⟨n,g⟩, rfl⟩⟩
    intro i hi
    change g (initialSegment n i) = x i
    have hh : ∃ j : S, initialSegment n j.val = initialSegment n i := ⟨⟨i,hi⟩,rfl⟩
    change (if h : ∃ j : S, initialSegment n j.val = initialSegment n i then x h.choose.val else 0) = x i
    rw [dif_pos hh]
    exact congrArg (fun j : S => x j.val) (hn' _ ⟨i,hi⟩ hh.choose_spec)
  · intro hm
    letI := hm
    let x : X := fun _ => 0
    obtain ⟨V,hV⟩ := (𝓝 x).exists_antitone_basis
    have hVn (n : ℕ) : V n ∈ 𝓝 x := hV.toHasBasis.mem_of_mem trivial
    choose S hS hVS using fun n => hn x (V n) (hVn n)
    have hC : (⋃ n, S n).Countable := Set.countable_iUnion fun n => (hS n).countable
    have hun : (⋃ n, S n) ≠ (univ : Set I) := by
      intro he
      haveI : Countable I := Set.countable_univ_iff.mp (he ▸ hC)
      obtain ⟨f,hf⟩ := exists_surjective_nat I
      let d (n : ℕ) := !(f n n)
      obtain ⟨n,h⟩ := hf d
      have hh : f n n = !(f n n) := congrFun h n
      cases hh' : f n n <;> simp [hh'] at hh
    obtain ⟨i,hi⟩ : ∃ i : I, i ∉ ⋃ n, S n := by
      by_contra! h
      exact hun (Set.eq_univ_of_forall h)
    let y : X := Function.update x i 1
    have hy (n : ℕ) : y ∈ V n := by
      apply hVS n
      intro j hj
      have hne : j ≠ i := by
        intro h
        subst j
        exact hi (mem_iUnion.mpr ⟨n,hj⟩)
      exact Function.update_of_ne hne _ _
    let U : Set X := {z | z i = 0}
    have ho : IsOpen U := by
      change IsOpen ((fun z : X => z i) ⁻¹' ({0} : Set (ZMod p)))
      have hcont : Continuous (fun z : X => z i) := continuous_apply i
      exact (isOpen_discrete ({0} : Set (ZMod p))).preimage hcont
    obtain ⟨n,_,hnV⟩ := hV.toHasBasis.mem_iff.mp (ho.mem_nhds (by rfl : x ∈ U))
    have he : y i = 0 := hnV (hy n)
    change Function.update x i 1 i = 0 at he
    rw [Function.update_self] at he
    exact one_ne_zero he
