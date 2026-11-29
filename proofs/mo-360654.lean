import OMAStatements.S_mo_360654
import Mathlib

-- Problem mo-360654: yes. Cover the unit sphere of U (compact, as U is finite-dimensional) by
-- finitely many balls of radius δ = ε / (1 + ε) centred at points x_i of the sphere, pick
-- norming functionals g_i (‖g_i‖ = 1, g_i x_i = 1) by Hahn–Banach, and let V be the common
-- kernel of the g_i, which has finite codimension. For ‖u‖ = 1 near x_i and v ∈ V,
-- ‖u + v‖ ≥ |g_i u| ≥ 1 - δ, and (1 + ε)(1 - δ) = 1.

namespace OMA.P_mo_360654

theorem main_proof :
    ∀ (𝕜 : Type) [RCLike 𝕜] (X : Type) [NormedAddCommGroup X] [NormedSpace 𝕜 X]
      [CompleteSpace X], ¬ FiniteDimensional 𝕜 X →
      ∀ (U : Submodule 𝕜 X), FiniteDimensional 𝕜 U → ∀ ε : ℝ, 0 < ε →
        ∃ V : Submodule 𝕜 X, FiniteDimensional 𝕜 (X ⧸ V) ∧ U ⊓ V = ⊥ ∧
          ∀ u ∈ U, ∀ v ∈ V, ‖u‖ ≤ (1 + ε) * ‖u + v‖ := by
  intro 𝕜 _ X _ _ _ _ U hU ε hε
  set δ : ℝ := ε / (1 + ε) with hδ
  have hδ0 : 0 < δ := by positivity
  -- the unit sphere of `U`, as a subset of `X`
  set S : Set X := Subtype.val '' Metric.sphere (0 : U) 1 with hS
  have hSc : IsCompact S := (isCompact_sphere (0 : U) 1).image continuous_subtype_val
  obtain ⟨t, htS, htf, hcov⟩ := finite_cover_balls_of_compact hSc hδ0
  have hmemS : ∀ x ∈ S, x ∈ U ∧ ‖x‖ = 1 := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y.2, by simpa using hy⟩
  have hg : ∀ x : t, ∃ g : StrongDual 𝕜 X, ‖g‖ = 1 ∧ g x = ‖(x : X)‖ := fun x =>
    exists_dual_vector 𝕜 (x : X) (by rw [(hmemS x (htS x.2)).2]; norm_num)
  choose g hgn hgx using hg
  have : Finite t := htf.to_subtype
  let L : X →ₗ[𝕜] (t → 𝕜) := LinearMap.pi fun x => (g x : X →ₗ[𝕜] 𝕜)
  have hineq : ∀ u ∈ U, ∀ v ∈ LinearMap.ker L, ‖u‖ ≤ (1 + ε) * ‖u + v‖ := by
    intro u hu v hv
    by_cases hu0 : u = 0
    · subst hu0; simp; positivity
    have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    set w : X := ((‖u‖⁻¹ : ℝ) : 𝕜) • u with hw
    have hwS : w ∈ S := by
      refine ⟨⟨w, U.smul_mem _ hu⟩, ?_, rfl⟩
      simp only [mem_sphere_iff_norm, sub_zero, Submodule.coe_norm]
      rw [hw, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hnu),
        inv_mul_cancel₀ hnu.ne']
    obtain ⟨x, hxt, hwx⟩ := Set.mem_iUnion₂.mp (hcov hwS)
    rw [Metric.mem_ball, dist_eq_norm] at hwx
    let x' : t := ⟨x, hxt⟩
    have hvx : g x' v = 0 := by
      have := congrFun (LinearMap.mem_ker.mp hv) x'
      simpa [L] using this
    have h1 : ‖g x' (u + v)‖ ≤ ‖u + v‖ := by
      calc ‖g x' (u + v)‖ ≤ ‖g x'‖ * ‖u + v‖ := (g x').le_opNorm _
        _ = ‖u + v‖ := by rw [hgn, one_mul]
    have hxn : ‖x‖ = 1 := (hmemS x (htS hxt)).2
    have h2 : ‖g x' (w - x)‖ ≤ ‖w - x‖ := by
      calc ‖g x' (w - x)‖ ≤ ‖g x'‖ * ‖w - x‖ := (g x').le_opNorm _
        _ = ‖w - x‖ := by rw [hgn, one_mul]
    have hgx1 : g x' x = 1 := by rw [show x = (x' : X) from rfl, hgx x', hxn]; simp
    have h3 : 1 - δ ≤ ‖g x' w‖ := by
      have : g x' w = 1 + g x' (w - x) := by
        rw [map_sub, ← hgx1]; ring
      rw [this]
      have := norm_sub_norm_le (1 : 𝕜) (-(g x' (w - x)))
      simp only [sub_neg_eq_add, norm_neg, norm_one] at this
      linarith
    have h4 : g x' (u + v) = (‖u‖ : 𝕜) * g x' w := by
      rw [map_add, hvx, add_zero, hw, map_smul, smul_eq_mul, ← mul_assoc, ← RCLike.ofReal_mul,
        mul_inv_cancel₀ hnu.ne']
      simp
    have h5 : ‖u‖ * (1 - δ) ≤ ‖u + v‖ := by
      have : ‖g x' (u + v)‖ = ‖u‖ * ‖g x' w‖ := by
        rw [h4, norm_mul, RCLike.norm_ofReal, abs_of_pos hnu]
      nlinarith
    have h6 : (1 + ε) * (1 - δ) = 1 := by
      rw [hδ]; field_simp; ring
    nlinarith
  refine ⟨LinearMap.ker L, ?_, ?_, hineq⟩
  · exact Module.Finite.equiv (LinearMap.quotKerEquivRange L).symm
  · rw [eq_bot_iff]
    intro u ⟨huU, huV⟩
    have := hineq u huU (-u) (Submodule.neg_mem _ huV)
    rw [add_neg_cancel, norm_zero, mul_zero] at this
    rw [Submodule.mem_bot]
    exact norm_le_zero_iff.mp this

end OMA.P_mo_360654

theorem OMA.solution : type_of% @OMA.S_mo_360654.main := OMA.P_mo_360654.main_proof
