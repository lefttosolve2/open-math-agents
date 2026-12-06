import OMAStatements.S_mo_332593

theorem OMA.solution : type_of% @OMA.S_mo_332593.main := by
  intro K L g _ _ _ _ _ π hs hker hsimp hperf hinner D
  have adl : ∀ (x z : L), LieDerivation.ad K L x z = ⁅x, z⁆ := by
    intro x z
    simp
  have adg : ∀ (x z : g), LieDerivation.ad K g x z = ⁅x, z⁆ := by
    intro x z
    simp
  -- the center of g is trivial
  have hcg : LieAlgebra.center K g = ⊥ := by
    rcases hsimp.eq_bot_or_eq_top (LieAlgebra.center K g) with h | h
    · exact h
    · exact absurd ((LieAlgebra.isLieAbelian_iff_center_eq_top K g).mpr h) hsimp.non_abelian
  -- central elements of L map to zero
  have hcent : ∀ z : L, z ∈ LieAlgebra.center K L → π z = 0 := by
    intro z hz
    have hmem : π z ∈ LieAlgebra.center K g := by
      rw [LieModule.mem_maxTrivSubmodule]
      intro y
      obtain ⟨x, rfl⟩ := hs y
      rw [← LieHom.map_lie, (LieModule.mem_maxTrivSubmodule K L L z).mp hz x, map_zero]
    rw [hcg] at hmem
    simpa using hmem
  -- D preserves the kernel
  have hDker : ∀ z : L, π z = 0 → π (D z) = 0 := by
    intro z hz
    have hzc : z ∈ LieAlgebra.center K L := hker ((LieHom.mem_ker).mpr hz)
    apply hcent
    rw [LieModule.mem_maxTrivSubmodule]
    intro x
    have h1 := LieDerivation.apply_lie_eq_sub D x z
    have h2 : ⁅x, z⁆ = 0 := (LieModule.mem_maxTrivSubmodule K L L z).mp hzc x
    have h3 : ⁅z, D x⁆ = 0 := by
      rw [← lie_skew, (LieModule.mem_maxTrivSubmodule K L L z).mp hzc (D x), neg_zero]
    rw [h2, map_zero, h3, sub_zero] at h1
    exact h1.symm
  obtain ⟨s, hss⟩ : ∃ s : g → L, ∀ y, π (s y) = y :=
    ⟨Function.surjInv hs, Function.surjInv_eq hs⟩
  have key : ∀ w : L, π (D (s (π w))) = π (D w) := by
    intro w
    have h1 : π (s (π w) - w) = 0 := by rw [map_sub, hss, sub_self]
    have h2 := hDker _ h1
    rw [map_sub, map_sub, sub_eq_zero] at h2
    exact h2
  let Db : LieDerivation K g g :=
    { toFun := fun y => π (D (s y))
      map_add' := by
        intro a b
        have e : a + b = π (s a + s b) := by rw [map_add, hss, hss]
        show π (D (s (a + b))) = π (D (s a)) + π (D (s b))
        rw [e, key, map_add, map_add]
      map_smul' := by
        intro c a
        have e : c • a = π (c • s a) := by rw [map_smul, hss]
        show π (D (s (c • a))) = c • π (D (s a))
        rw [e, key, map_smul, map_smul]
      leibniz' := by
        intro a b
        have e : ⁅a, b⁆ = π ⁅s a, s b⁆ := by rw [LieHom.map_lie, hss, hss]
        show π (D (s ⁅a, b⁆)) = ⁅a, π (D (s b))⁆ - ⁅b, π (D (s a))⁆
        rw [e, key, LieDerivation.apply_lie_eq_sub, map_sub, LieHom.map_lie, LieHom.map_lie]
        simp only [hss] }
  have hDb : ∀ z : g, Db z = π (D (s z)) := fun z => rfl
  obtain ⟨y, hy⟩ := hinner Db
  refine ⟨s y, ?_⟩
  -- E = D - ad (s y) takes values in the center
  have hE : ∀ x : L, D x - ⁅s y, x⁆ ∈ LieAlgebra.center K L := by
    intro x
    apply hker
    rw [LieHom.mem_ker, map_sub, LieHom.map_lie, hss, ← key, ← hDb, ← hy, adg, sub_self]
  have hEzero : ∀ a b : L, D ⁅a, b⁆ - ⁅s y, ⁅a, b⁆⁆ = 0 := by
    intro a b
    have hEa := (LieModule.mem_maxTrivSubmodule K L L _).mp (hE a)
    have hEb := (LieModule.mem_maxTrivSubmodule K L L _).mp (hE b)
    have e1 : ⁅a, D b⁆ = ⁅a, ⁅s y, b⁆⁆ := by
      have := hEb a
      rw [lie_sub, sub_eq_zero] at this
      exact this
    have e2 : ⁅b, D a⁆ = ⁅b, ⁅s y, a⁆⁆ := by
      have := hEa b
      rw [lie_sub, sub_eq_zero] at this
      exact this
    rw [LieDerivation.apply_lie_eq_sub, e1, e2, leibniz_lie (s y) a b]
    rw [← lie_skew b ⁅s y, a⁆]
    abel
  -- E vanishes on [L, L] = L
  let E : L →ₗ[K] L := (D : L →ₗ[K] L) - ((LieDerivation.ad K L (s y) : LieDerivation K L L) : L →ₗ[K] L)
  have hEapp : ∀ x : L, E x = D x - ⁅s y, x⁆ := by
    intro x
    simp only [E, LinearMap.sub_apply, LieDerivation.coeFn_coe, adl]
  have hle : Submodule.span K {m : L | ∃ a ∈ (⊤ : LieIdeal K L), ∃ b ∈ (⊤ : LieIdeal K L), ⁅a, b⁆ = m}
      ≤ LinearMap.ker E := by
    rw [Submodule.span_le]
    rintro m ⟨a, -, b, -, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, hEapp]
    exact hEzero a b
  apply LieDerivation.ext
  intro x
  have hx : x ∈ ⁅(⊤ : LieIdeal K L), (⊤ : LieIdeal K L)⁆ := by
    rw [hperf]
    exact LieSubmodule.mem_top x
  rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
  have h0 := hle hx
  rw [LinearMap.mem_ker, hEapp, sub_eq_zero] at h0
  rw [adl, h0]
