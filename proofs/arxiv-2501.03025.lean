import OMAStatements.S_arxiv_2501_03025

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_03025.main := by
  classical
  intro E _ _ _ C _ _ A B A' B' _ _ _ _ hA hB g q h
  have hAtop : ⊤ ≤ Submodule.span ℝ A := hA.symm.le
  let b := Module.Basis.ofSpan hAtop
  let a i : A := ⟨b i, Module.Basis.ofSpan_subset hAtop (Set.mem_range_self i)⟩
  let F : E →ₗ[ℝ] E := b.constr ℝ fun i => (g (a i) : E)
  have hFpair (x : E) (y : B) : ⟪F x, (q y : E)⟫_ℝ = ⟪x, (y : E)⟫_ℝ := by
    have heq : ((innerₗ E).flip (q y : E)).comp F = (innerₗ E).flip (y : E) := by
      apply b.ext
      intro i
      change ⟪F (b i), (q y : E)⟫_ℝ = ⟪b i, (y : E)⟫_ℝ
      simpa only [F, Module.Basis.constr_basis] using (h (a i) y).symm
    exact DFunLike.congr_fun heq x
  have hFinj : Function.Injective F := by
    intro x x' hx
    apply ext_inner_right ℝ
    have heq : innerₗ E x = innerₗ E x' := by
      apply LinearMap.ext_on hB
      intro y hy
      change ⟪x, y⟫_ℝ = ⟪x', y⟫_ℝ
      rw [← hFpair x ⟨y, hy⟩, ← hFpair x' ⟨y, hy⟩, hx]
    exact DFunLike.congr_fun heq
  let G := LinearEquiv.ofInjectiveEndo F hFinj
  let P := G.symm.toLinearMap.adjoint
  have hPinj : Function.Injective P := by
    intro x y hxy
    apply ext_inner_left ℝ
    intro v
    obtain ⟨w, rfl⟩ := G.symm.surjective v
    simpa only [P, LinearMap.adjoint_inner_right, LinearEquiv.coe_coe] using
      congrArg (fun z : E => ⟪w, z⟫_ℝ) hxy
  let Q := LinearEquiv.ofInjectiveEndo P hPinj
  have hpair (x y : E) : ⟪G x, Q y⟫_ℝ = ⟪x, y⟫_ℝ := by
    change ⟪G x, G.symm.toLinearMap.adjoint y⟫_ℝ = ⟪x, y⟫_ℝ
    rw [LinearMap.adjoint_inner_right, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  have hq (y : B) : Q y = (q y : E) := by
    apply ext_inner_left ℝ
    intro v
    obtain ⟨x, rfl⟩ := G.surjective v
    exact (hpair x y).trans (hFpair x y).symm
  refine ⟨G, Q, fun x => ?_, hq, rfl⟩
  apply ext_inner_right ℝ
  have heq : (innerₗ E (G x)).comp Q.toLinearMap =
      (innerₗ E (g x : E)).comp Q.toLinearMap := by
    apply LinearMap.ext_on hB
    intro y hy
    change ⟪G x, Q y⟫_ℝ = ⟪(g x : E), Q y⟫_ℝ
    rw [hpair, hq ⟨y, hy⟩]
    exact h x ⟨y, hy⟩
  intro v
  obtain ⟨y, rfl⟩ := Q.surjective v
  exact DFunLike.congr_fun heq y
