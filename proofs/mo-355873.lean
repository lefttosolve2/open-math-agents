import OMAStatements.S_mo_355873

/-!
# Proof for MathOverflow 355873

For a power basis `B` of a normed field extension `L / K` over a complete nontrivially normed
field `K`, each coordinate hyperplane `V = (B.basis.coord i).ker` is closed (since `L` is
finite-dimensional over `K`) and excludes `B.basis i`, so `d = Metric.infDist (B.basis i) V > 0`.
For any `x = ∑ j, a j • B.gen ^ (j : ℕ)` with `a i ≠ 0`, the vector `B.basis i - (a i)⁻¹ • x`
lies in `V`, yielding `d ≤ ‖a i‖⁻¹ * ‖x‖`, i.e. `‖a i‖ ≤ d⁻¹ * ‖x‖`.
-/

/-- Each power-basis coordinate hyperplane has positive distance from the corresponding basis
vector, and its reciprocal bounds that coordinate relative to the norm of any `K`-linear
combination. -/
theorem OMA.solution : type_of% @OMA.S_mo_355873.main := by
  intro K L _ _ _ _ B i
  have : Module.Finite K L := Module.Finite.of_basis B.basis
  let V : Submodule K L := (B.basis.coord i).ker
  have hV_ne : (V : Set L).Nonempty := ⟨0, V.zero_mem⟩
  have hV_closed : IsClosed (V : Set L) := Submodule.closed_of_finiteDimensional V
  have h_not_mem : B.basis i ∉ (V : Set L) := by
    intro hmem
    rw [SetLike.mem_coe, LinearMap.mem_ker, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_eq_same] at hmem
    exact one_ne_zero hmem
  have hd_pos : 0 < Metric.infDist (B.basis i) (V : Set L) :=
    (hV_closed.notMem_iff_infDist_pos hV_ne).mp h_not_mem
  refine ⟨hd_pos, ?_⟩
  intro a
  set x : L := ∑ j : Fin B.dim, a j • B.gen ^ (j : ℕ)
  by_cases ha : a i = 0
  · rw [ha, norm_zero]
    positivity
  · have hx_basis : x = ∑ j : Fin B.dim, a j • B.basis j :=
      Finset.sum_congr rfl fun j _ => by rw [B.basis_eq_pow]
    have hcoord_x : B.basis.coord i x = a i := by
      rw [hx_basis, map_sum, Finset.sum_eq_single i]
      · simp only [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
          Finsupp.single_eq_same, smul_eq_mul, mul_one]
      · intro j _ hj
        rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
          Finsupp.single_eq_of_ne hj.symm, smul_eq_mul, mul_zero]
      · intro hi_mem
        exact False.elim (hi_mem (Finset.mem_univ i))
    let y : L := B.basis i - (a i)⁻¹ • x
    have hy_mem : y ∈ (V : Set L) := by
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      dsimp [y]
      rw [map_sub, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_eq_same, hcoord_x, smul_eq_mul, inv_mul_cancel₀ ha, sub_self]
    have hdist : Metric.infDist (B.basis i) (V : Set L) ≤ ‖a i‖⁻¹ * ‖x‖ := by
      calc
        Metric.infDist (B.basis i) (V : Set L) ≤ dist (B.basis i) y :=
          Metric.infDist_le_dist_of_mem hy_mem
        _ = ‖B.basis i - (B.basis i - (a i)⁻¹ • x)‖ := by rw [dist_eq_norm]
        _ = ‖(a i)⁻¹ • x‖ := by simp
        _ = ‖a i‖⁻¹ * ‖x‖ := by rw [norm_smul, norm_inv]
    have hnorm_pos : 0 < ‖a i‖ := norm_pos_iff.mpr ha
    have hmul : ‖a i‖ * Metric.infDist (B.basis i) (V : Set L) ≤ ‖x‖ := by
      calc
        ‖a i‖ * Metric.infDist (B.basis i) (V : Set L)
            ≤ ‖a i‖ * (‖a i‖⁻¹ * ‖x‖) :=
          mul_le_mul_of_nonneg_left hdist hnorm_pos.le
        _ = ‖x‖ := by rw [← mul_assoc, mul_inv_cancel₀ hnorm_pos.ne', one_mul]
    calc
      ‖a i‖ = (Metric.infDist (B.basis i) (V : Set L))⁻¹ *
          (Metric.infDist (B.basis i) (V : Set L) * ‖a i‖) := by
        rw [← mul_assoc, inv_mul_cancel₀ hd_pos.ne', one_mul]
      _ ≤ (Metric.infDist (B.basis i) (V : Set L))⁻¹ * ‖x‖ := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hd_pos.le)
        rw [mul_comm]
        exact hmul
