import OMAReductions.R_mo_179168_R1

-- Step mo-179168.R1.H2
-- Credit: @lukatao

theorem OMA.solution : OMA.R_mo_179168_R1.H2 := by
  intro K V ι _ _ _ _ v hfinite
  let : TopologicalSpace K := ⊥
  let : DiscreteTopology K := ⟨rfl⟩
  let linear : Set (V → K) :=
    (⋂ x : V, ⋂ y : V, {f | f (x + y) = f x + f y}) ∩
    (⋂ a : K, ⋂ x : V, {f | f (a • x) = a • f x})
  let avoids (i : ι) : Set (V → K) := {f | f (v i) ≠ 0}
  have eval (x : V) : Continuous (fun f : V → K => f x) := continuous_apply x
  -- Linearity is a closed condition in the product of discrete copies of K.
  have addContinuous : Continuous (fun p : K × K => p.1 + p.2) :=
    continuous_of_discreteTopology
  have linearCompact : IsCompact linear := by
    apply IsClosed.isCompact
    refine (isClosed_iInter fun x => isClosed_iInter fun y => ?_).inter
      (isClosed_iInter fun a => isClosed_iInter fun x => ?_)
    · exact isClosed_eq (eval (x + y)) (addContinuous.comp ((eval x).prodMk (eval y)))
    · exact isClosed_eq (eval (a • x))
        ((continuous_of_discreteTopology : Continuous (fun z : K => a • z)).comp (eval x))
  have avoidsClosed (i : ι) : IsClosed (avoids i) :=
    (isOpen_discrete ({0} : Set K)).isClosed_compl.preimage (eval (v i))
  obtain ⟨f, hfLinear, hfAvoids⟩ := linearCompact.inter_iInter_nonempty avoids avoidsClosed
    (fun s => by
      obtain ⟨g, hg⟩ := hfinite s
      refine ⟨(g : V → K), ⟨?_, ?_⟩, ?_⟩
      · exact Set.mem_iInter.mpr fun x => Set.mem_iInter.mpr fun y => g.map_add x y
      · exact Set.mem_iInter.mpr fun a => Set.mem_iInter.mpr fun x => g.map_smul a x
      · exact Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun hi => hg i hi)
  refine ⟨{ toFun := f, map_add' := ?_, map_smul' := ?_ }, ?_⟩
  · intro x y
    exact Set.mem_iInter.mp (Set.mem_iInter.mp hfLinear.1 x) y
  · intro a x
    exact Set.mem_iInter.mp (Set.mem_iInter.mp hfLinear.2 a) x
  · intro i
    exact Set.mem_iInter.mp hfAvoids i
