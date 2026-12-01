import OMAStatements.S_mo_465882

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_465882.main := by
  classical
  intro k n a b A B L T kb
  let K := LinearMap.ker T
  have hn : Module.finrank ℝ K = n := by simpa [K] using Module.finrank_eq_card_basis kb
  have hd := K.finrank_add_finrank_orthogonal
  rw [hn, finrank_euclideanSpace_fin] at hd
  let U := (stdOrthonormalBasis ℝ Kᗮ).reindex (finCongr (show Module.finrank ℝ Kᗮ = k - n by omega))
  refine ⟨U, ?_⟩
  intro C
  have hs : T.IsSymmetric := by
    apply Matrix.isHermitian_iff_isSymmetric.mp
    change L.conjTranspose = L
    simp [L, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]
  have hi : ∀ x ∈ Kᗮ, T x ∈ Kᗮ := by
    intro x _
    apply (K.mem_orthogonal' _).2
    intro y hy
    rw [hs, show T y = 0 from hy, inner_zero_right]
  let S : Module.End ℝ Kᗮ := T.restrict hi
  have hC : C = LinearMap.toMatrix U.toBasis U.toBasis S := by
    ext i j
    rw [LinearMap.toMatrix_apply, U.coe_toBasis_repr_apply, U.repr_apply_apply]
    rfl
  rw [hC, LinearMap.det_toMatrix, LinearMap.charpoly_toMatrix]
  constructor
  · intro h
    apply (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h)
    apply le_antisymm _ bot_le
    intro x hx
    apply Subtype.ext
    apply Submodule.disjoint_def.mp K.isCompl_orthogonal.disjoint _ _ x.property
    exact congrArg Subtype.val (show S x = 0 from hx)
  · let e := K.prodEquivOfIsCompl Kᗮ K.isCompl_orthogonal
    let F := (0 : Module.End ℝ K).prodMap S
    have he : e.conj F = T := by
      apply LinearMap.ext
      intro x
      obtain ⟨⟨u,v⟩,rfl⟩ := e.surjective x
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
      change (0 : EuclideanSpace ℝ (Fin k)) + T v = T ((u : EuclideanSpace ℝ (Fin k)) + v)
      rw [map_add, show T u = 0 from u.property]
    have hL : T.charpoly = L.charpoly := by
      dsimp only [T]
      rw [Matrix.toEuclideanLin_eq_toLin, Matrix.charpoly_toLin]
    rw [← hL, ← he, LinearEquiv.charpoly_conj]
    simp only [F, LinearMap.charpoly_prodMap, LinearMap.charpoly_zero, hn]
