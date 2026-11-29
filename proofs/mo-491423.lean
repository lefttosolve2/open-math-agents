import OMAStatements.S_mo_491423
import Mathlib.Analysis.Convex.Uniform
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Disproof of mo-491423: Uniform convexity is not a three-space property

We take `X = ℝ × ℝ` equipped with the supremum norm `‖(a, b)‖ = max |a| |b|` and the closed
subspace `V = ker (snd : ℝ × ℝ →ₗ[ℝ] ℝ) = ℝ × {0}`. Both `V` and the quotient `(ℝ × ℝ) ⧸ V`
are isometric to `ℝ` and hence uniformly convex, whereas `ℝ × ℝ` with the supremum norm is not
uniformly convex (witnessed by `x = (1, 1)` and `y = (1, -1)`).
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_491423.main) := by
  intro hmain
  let V : Submodule ℝ (ℝ × ℝ) := LinearMap.ker (LinearMap.snd ℝ ℝ ℝ)
  have hV_closed : IsClosed (V : Set (ℝ × ℝ)) :=
    isClosed_singleton.preimage continuous_snd
  have hV_uc : UniformConvexSpace V := by
    refine ⟨fun ε hε => ⟨1, one_pos, fun x hx y hy hxy => ?_⟩⟩
    have hx2 : x.1.2 = 0 := x.2
    have hy2 : y.1.2 = 0 := y.2
    have hnx : |x.1.1| = 1 := by
      simpa [Submodule.coe_norm, Prod.norm_def, hx2] using hx
    have hny : |y.1.1| = 1 := by
      simpa [Submodule.coe_norm, Prod.norm_def, hy2] using hy
    have hn_sub : ‖x - y‖ = |x.1.1 - y.1.1| := by
      simp [Submodule.coe_norm, Prod.norm_def, hx2, hy2]
    have hn_add : ‖x + y‖ = |x.1.1 + y.1.1| := by
      simp [Submodule.coe_norm, Prod.norm_def, hx2, hy2]
    rw [hn_sub] at hxy
    rw [hn_add]
    rcases abs_eq (by positivity : (0 : ℝ) ≤ 1) |>.mp hnx with hx1 | hx1 <;>
      rcases abs_eq (by positivity : (0 : ℝ) ≤ 1) |>.mp hny with hy1 | hy1 <;>
      simp [hx1, hy1] at hxy ⊢ <;> linarith
  have hq_norm : ∀ p : ℝ × ℝ, ‖(Submodule.Quotient.mk p : (ℝ × ℝ) ⧸ V)‖ = |p.2| := by
    intro p
    apply le_antisymm
    · have hmk : (Submodule.Quotient.mk p : (ℝ × ℝ) ⧸ V) = Submodule.Quotient.mk (0, p.2) := by
        rw [Submodule.Quotient.eq]
        change (p - (0, p.2)).2 = 0
        simp
      rw [hmk]
      calc ‖(Submodule.Quotient.mk (0, p.2) : (ℝ × ℝ) ⧸ V)‖
          ≤ ‖((0 : ℝ), p.2)‖ := Submodule.Quotient.norm_mk_le V (0, p.2)
        _ = |p.2| := by simp [Prod.norm_def]
    · apply le_of_forall_pos_le_add
      intro δ hδ
      obtain ⟨m, hm_eq, hm_lt⟩ := Submodule.Quotient.norm_mk_lt (Submodule.Quotient.mk p : (ℝ × ℝ) ⧸ V) hδ
      have hm2 : m.2 = p.2 := by
        rw [Submodule.Quotient.eq] at hm_eq
        change (m - p).2 = 0 at hm_eq
        exact sub_eq_zero.mp hm_eq
      have hle : |p.2| ≤ ‖m‖ := by
        rw [← hm2, Prod.norm_def]
        exact le_max_right _ _
      linarith
  have hQ_uc : UniformConvexSpace ((ℝ × ℝ) ⧸ V) := by
    refine ⟨fun ε hε => ⟨1, one_pos, fun x hx y hy hxy => ?_⟩⟩
    obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective V x
    obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective V y
    rw [hq_norm p] at hx
    rw [hq_norm q] at hy
    rw [← Submodule.Quotient.mk_sub, hq_norm] at hxy
    rw [← Submodule.Quotient.mk_add, hq_norm]
    rcases abs_eq (by positivity : (0 : ℝ) ≤ 1) |>.mp hx with hp | hp <;>
      rcases abs_eq (by positivity : (0 : ℝ) ≤ 1) |>.mp hy with hq | hq <;>
      simp [hp, hq] at hxy ⊢ <;> linarith
  have hX_uc : UniformConvexSpace (ℝ × ℝ) := hmain (ℝ × ℝ) V hV_closed hV_uc hQ_uc
  obtain ⟨δ, hδ, huc⟩ := hX_uc.uniform_convex zero_lt_one
  have hx : ‖((1 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  have hy : ‖((1 : ℝ), (-1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  have hxy : (1 : ℝ) ≤ ‖((1 : ℝ), (1 : ℝ)) - ((1 : ℝ), (-1 : ℝ))‖ := by
    have : ‖((1 : ℝ), (1 : ℝ)) - ((1 : ℝ), (-1 : ℝ))‖ = 2 := by
      simp [Prod.norm_def]
      norm_num
    linarith
  have hsum : ‖((1 : ℝ), (1 : ℝ)) + ((1 : ℝ), (-1 : ℝ))‖ = 2 := by
    simp [Prod.norm_def]
    norm_num
  have hle := huc hx hy hxy
  linarith
