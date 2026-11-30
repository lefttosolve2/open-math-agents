import OMAStatements.S_mo_360654
import Mathlib

/-!
# Proof of `mo-360654`

For any finite-dimensional subspace `U` of a normed space `X` over `𝕜` (with `RCLike 𝕜`) and any
`ε > 0`, we construct a finite-codimensional subspace `V ≤ X` with `U ⊓ V = ⊥` and
`‖u‖ ≤ (1 + ε) * ‖u + v‖` for all `u ∈ U` and `v ∈ V` (Mazur's lemma).

By compactness of the unit sphere `S` of `U`, we cover `S` by finitely many open balls of radius
`δ = ε / (1 + ε)` centered at points `x ∈ F ⊆ S`. For each `x ∈ F`, Hahn-Banach produces a unit
norm functional `f_x : StrongDual 𝕜 X` with `f_x x = 1`. Setting `V` to be the kernel of the
linear map `z ↦ (f_x z)_{x ∈ F}` gives a finite-codimensional subspace satisfying the required
norm inequality, which in turn forces `U ⊓ V = ⊥`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_360654.main := by
  intro 𝕜 _ X _ _ _ _ U _ ε hε
  set δ : ℝ := ε / (1 + ε)
  have h1ε : 0 < 1 + ε := by linarith
  have hδ : 0 < δ := div_pos hε h1ε
  have h1δ : 1 - δ = (1 + ε)⁻¹ := by
    dsimp [δ]
    field_simp
    ring
  have hcomp : IsCompact (Metric.sphere (0 : U) 1) := isCompact_sphere 0 1
  obtain ⟨F, hFsub, hFfin, hFcov⟩ := hcomp.elim_finite_subcover_image
    (c := fun x : U => Metric.ball x δ)
    (fun _ _ => Metric.isOpen_ball)
    (fun x hx => Set.mem_biUnion hx (Metric.mem_ball_self hδ))
  have : Finite F := hFfin.to_subtype
  have hx_norm : ∀ x : F, ‖(x.1 : X)‖ = 1 := by
    intro ⟨x, hx⟩
    have hmem : x ∈ Metric.sphere (0 : U) 1 := hFsub hx
    simpa [Metric.mem_sphere] using hmem
  have hdual : ∀ x : F, ∃ g : StrongDual 𝕜 X, ‖g‖ = 1 ∧ g (x.1 : X) = ‖(x.1 : X)‖ := by
    intro x
    exact exists_dual_vector 𝕜 (x.1 : X) (by rw [hx_norm x]; norm_num)
  choose f hf_norm hf_val using hdual
  let Φ : X →ₗ[𝕜] (F → 𝕜) :=
    { toFun := fun z x => f x z
      map_add' := fun z₁ z₂ => by ext x; simp
      map_smul' := fun c z => by ext x; simp }
  let V : Submodule 𝕜 X := LinearMap.ker Φ
  have hfin : FiniteDimensional 𝕜 (X ⧸ V) :=
    (LinearMap.quotKerEquivRange Φ).symm.finiteDimensional
  have hbound : ∀ u ∈ U, ∀ v ∈ V, ‖u‖ ≤ (1 + ε) * ‖u + v‖ := by
    intro u hu v hv
    by_cases hu0 : u = 0
    · subst hu0
      simp only [norm_zero, zero_add]
      positivity
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      let c : 𝕜 := ((‖u‖⁻¹ : ℝ) : 𝕜)
      have hc_norm : ‖c‖ = ‖u‖⁻¹ := by
        simp [c]
      let u₀ : U := c • ⟨u, hu⟩
      have hu₀_mem : u₀ ∈ Metric.sphere (0 : U) 1 := by
        simp only [Metric.mem_sphere, dist_zero_right, u₀, norm_smul, hc_norm]
        change ‖u‖⁻¹ * ‖u‖ = 1
        exact inv_mul_cancel₀ (ne_of_gt hu_pos)
      obtain ⟨x, hxF, hxball⟩ := Set.mem_iUnion₂.mp (hFcov hu₀_mem)
      let xf : F := ⟨x, hxF⟩
      let v₀ : X := c • v
      have hv₀ : f xf v₀ = 0 := by
        have hker : v₀ ∈ LinearMap.ker Φ := V.smul_mem c hv
        exact congrFun (LinearMap.mem_ker.mp hker) xf
      have hdist : ‖(u₀ : X) - (x : X)‖ < δ := by
        have h := Metric.mem_ball.mp hxball
        rw [dist_eq_norm] at h
        exact h
      have hfx : ‖f xf (x : X)‖ = 1 := by
        rw [hf_val xf, hx_norm xf]
        simp
      have hfdiff : ‖f xf ((u₀ : X) - (x : X))‖ ≤ δ := by
        calc ‖f xf ((u₀ : X) - (x : X))‖
            ≤ ‖f xf‖ * ‖(u₀ : X) - (x : X)‖ := (f xf).le_opNorm _
          _ = ‖(u₀ : X) - (x : X)‖ := by rw [hf_norm xf, one_mul]
          _ ≤ δ := le_of_lt hdist
      have hfeq : f xf ((u₀ : X) + v₀) = f xf (x : X) + f xf ((u₀ : X) - (x : X)) := by
        rw [map_add, hv₀, add_zero, ← map_add, add_sub_cancel]
      have hlow : 1 - δ ≤ ‖(u₀ : X) + v₀‖ := by
        have h1 : ‖f xf (x : X)‖ - ‖f xf ((u₀ : X) - (x : X))‖ ≤
            ‖f xf (x : X) + f xf ((u₀ : X) - (x : X))‖ := by
          have := norm_add_le (f xf (x : X) + f xf ((u₀ : X) - (x : X))) (-f xf ((u₀ : X) - (x : X)))
          rw [add_neg_cancel_right, norm_neg] at this
          linarith
        have h2 : ‖f xf ((u₀ : X) + v₀)‖ ≤ ‖(u₀ : X) + v₀‖ := by
          calc ‖f xf ((u₀ : X) + v₀)‖
              ≤ ‖f xf‖ * ‖(u₀ : X) + v₀‖ := (f xf).le_opNorm _
            _ = ‖(u₀ : X) + v₀‖ := by rw [hf_norm xf, one_mul]
        rw [hfx, ← hfeq] at h1
        linarith
      have huv₀ : ‖(u₀ : X) + v₀‖ = ‖u‖⁻¹ * ‖u + v‖ := by
        have heq : (u₀ : X) + v₀ = c • (u + v) := by
          simp [u₀, v₀, smul_add]
        rw [heq, norm_smul, hc_norm]
      rw [h1δ, huv₀] at hlow
      have hmul : (1 + ε) * ‖u‖ * (1 + ε)⁻¹ ≤ (1 + ε) * ‖u‖ * (‖u‖⁻¹ * ‖u + v‖) :=
        mul_le_mul_of_nonneg_left hlow (by positivity)
      have hlhs : (1 + ε) * ‖u‖ * (1 + ε)⁻¹ = ‖u‖ := by
        field_simp [ne_of_gt h1ε]
      have hrhs : (1 + ε) * ‖u‖ * (‖u‖⁻¹ * ‖u + v‖) = (1 + ε) * ‖u + v‖ := by
        field_simp [ne_of_gt hu_pos]
      linarith
  refine ⟨V, hfin, ?_, hbound⟩
  rw [Submodule.eq_bot_iff]
  intro u ⟨huU, huV⟩
  have h := hbound u huU (-u) (V.neg_mem huV)
  rw [add_neg_cancel, norm_zero, mul_zero] at h
  exact norm_le_zero_iff.mp h
