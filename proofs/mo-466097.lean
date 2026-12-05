import OMAStatements.S_mo_466097

open OMA.S_mo_466097

theorem OMA.solution : type_of% @OMA.S_mo_466097.main := by
  intro p q m a b
  constructor
  · rintro ⟨c, d, ha, hb⟩
    let f : (Fin q → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun r => ∑ j, r j * d j
        map_add' := by intro r s; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := by intro k r; simp [smul_eq_mul, Finset.mul_sum, mul_assoc] }
    refine ⟨c, fun hm => ?_⟩
    have hker : Submodule.span (ZMod 2) (Set.range (fun k => row (a k) c)) ≤
        LinearMap.ker f := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact ha i
    have hz : f (row b c) = 0 := hker hm
    have h1 : f (row b c) = 1 := hb
    exact zero_ne_one (hz.symm.trans h1)
  · rintro ⟨c, hc⟩
    let s := Submodule.span (ZMod 2) (Set.range (fun k => row (a k) c))
    obtain ⟨f, hf, hb⟩ :=
      LinearMap.exists_extend_of_notMem (0 : s →ₗ[ZMod 2] ZMod 2) hc 1
    let d : Fin q → ZMod 2 := fun j => f (Pi.single j 1)
    have hform (r : Fin q → ZMod 2) : f r = ∑ j, r j * d j := by
      have hs : (∑ j : Fin q, r j • Pi.single j (1 : ZMod 2)) = r := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      calc
        f r = f (∑ j : Fin q, r j • Pi.single j (1 : ZMod 2)) := congrArg f hs.symm
        _ = _ := by simp [d, smul_eq_mul]
    refine ⟨c, d, fun i => ?_, by simpa only [← hform] using hb⟩
    rw [← hform]
    let v : s := ⟨row (a i) c, Submodule.subset_span (Set.mem_range_self i)⟩
    exact DFunLike.congr_fun hf v
