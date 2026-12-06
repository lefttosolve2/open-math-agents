import OMAStatements.S_mo_134578

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_134578.main := by
  classical
  intro k hk G hFG hG M hAdd hMod ρ
  dsimp only
  let R : Submodule k M :=
    Submodule.span k {x : M | ∃ g : G, ∃ m : M, x = ρ g m - m}
  let N : M →ₗ[k] M :=
    { toFun := fun m => ∑ g : G, ρ g m
      map_add' := by
        intro x y
        simp [map_add, Finset.sum_add_distrib]
      map_smul' := by
        intro a x
        simp [map_smul, Finset.smul_sum] }
  have hN_apply : ∀ m : M, N m = ∑ g : G, ρ g m := by
    intro m; rfl
  have hN_mul : ∀ (h : G) (m : M), ρ h (N m) = N m := by
    intro h m
    calc
      ρ h (N m) = ∑ g : G, ρ h (ρ g m) := by
        rw [hN_apply, map_sum]
      _ = ∑ g : G, ρ (h * g) m := by
        refine Finset.sum_congr rfl ?_
        intro g _
        show ρ h (ρ g m) = ρ (h * g) m
        rw [show ρ (h * g) = ρ h * ρ g from map_mul ρ h g]
        rfl
      _ = ∑ g : G, ρ g m := by
        simpa using (Equiv.sum_comp (Equiv.mulLeft h) (fun g : G => ρ g m))
      _ = N m := by rw [hN_apply]
  have hN_inv_mem : ∀ m : M, N m ∈ ρ.invariants := by
    intro m
    rw [Representation.mem_invariants]
    intro h
    exact hN_mul h m
  have hN_comp : ∀ (h : G) (m : M), N (ρ h m) = N m := by
    intro h m
    calc
      N (ρ h m) = ∑ g : G, ρ g (ρ h m) := by rw [hN_apply]
      _ = ∑ g : G, ρ (g * h) m := by
        refine Finset.sum_congr rfl ?_
        intro g _
        show ρ g (ρ h m) = ρ (g * h) m
        rw [show ρ (g * h) = ρ g * ρ h from map_mul ρ g h]
        rfl
      _ = ∑ g : G, ρ g m := by
        simpa using (Equiv.sum_comp (Equiv.mulRight h) (fun g : G => ρ g m))
      _ = N m := by rw [hN_apply]
  have hR_le : R ≤ N.ker := by
    change Submodule.span k {x : M | ∃ g : G, ∃ m : M, x = ρ g m - m} ≤ N.ker
    rw [Submodule.span_le]
    rintro x ⟨g, m, rfl⟩
    change N ((ρ g) m - m) = 0
    rw [map_sub, hN_comp g m, sub_self]
  let Ninv : M →ₗ[k] ρ.invariants :=
    LinearMap.codRestrict ρ.invariants N hN_inv_mem
  have hR_le_Ninv : R ≤ Ninv.ker := by
    intro m hm
    have hNm : N m = 0 := hR_le hm
    change Ninv m = 0
    apply Subtype.ext
    show (Ninv m : M) = 0
    exact hNm
  let D : (M ⧸ R) →ₗ[k] ρ.invariants :=
    Submodule.liftQ R Ninv hR_le_Ninv
  have hD_apply : ∀ m : M, (D (R.mkQ m) : M) = N m := by
    intro m
    simp [D, Ninv]
  let f : N.ker →ₗ[k] D.ker :=
    { toFun := fun x =>
        ⟨R.mkQ (x : M), by
          show D (R.mkQ (x : M)) = 0
          apply Subtype.ext
          show (D (R.mkQ (x : M)) : M) = 0
          rw [hD_apply]
          exact x.property⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        show R.mkQ ((x : M) + (y : M)) = R.mkQ (x : M) + R.mkQ (y : M)
        exact map_add R.mkQ (x : M) (y : M)
      map_smul' := by
        intro a x
        apply Subtype.ext
        show R.mkQ (a • (x : M)) = a • R.mkQ (x : M)
        exact map_smul R.mkQ a (x : M) }
  have hf_surj : Function.Surjective f := by
    intro y
    obtain ⟨m, hm⟩ := Submodule.mkQ_surjective R (y : M ⧸ R)
    have hyD : D (y : M ⧸ R) = 0 := y.property
    have hNm : N m = 0 := by
      have hy' : D (R.mkQ m) = 0 := by
        rw [hm]; exact hyD
      have hM : (D (R.mkQ m) : M) = 0 := by
        simpa using congrArg (fun z : ρ.invariants => (z : M)) hy'
      rw [hD_apply m] at hM
      exact hM
    refine ⟨⟨m, hNm⟩, ?_⟩
    apply Subtype.ext
    show R.mkQ m = (y : M ⧸ R)
    exact hm
  have hf_ker : f.ker = R.comap N.ker.subtype := by
    ext x
    show f x = 0 ↔ (x : M) ∈ R
    constructor
    · intro hx
      have hxq : R.mkQ (x : M) = 0 := by
        have hval := congrArg (fun z : D.ker => (z : M ⧸ R)) hx
        simpa [f] using hval
      have hmem : (x : M) ∈ (Submodule.mkQ R).ker := by
        rw [LinearMap.mem_ker]
        exact hxq
      rwa [Submodule.ker_mkQ] at hmem
    · intro hx
      have hxq : R.mkQ (x : M) = 0 := by
        have hmem : (x : M) ∈ (Submodule.mkQ R).ker := by
          rw [Submodule.ker_mkQ]
          exact hx
        rwa [LinearMap.mem_ker] at hmem
      apply Subtype.ext
      show (f x : M ⧸ R) = 0
      simpa [f] using hxq
  refine ⟨N, D, hN_apply, hR_le, hD_apply, ⟨?_⟩⟩
  rw [← hf_ker]
  exact LinearMap.quotKerEquivOfSurjective f hf_surj
