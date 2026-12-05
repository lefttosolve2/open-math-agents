import OMAStatements.S_mo_424660
import Mathlib

/-!
# Proof of OMA.S_mo_424660.main

1. For any continuous bijection `e : C(Y, X)`, composition with `e` defines a linear
   isometry `Φ : (X →ᵇ ℝ) →ₗᵢ[ℝ] (Y →ᵇ ℝ)`. Pulling back `l : StrongDual ℝ (X →ᵇ ℝ)`
   along `Φ` onto `Φ.toLinearMap.range` and extending via Hahn–Banach
   (`exists_extension_of_le_sublinear` with `c g = ‖l‖ * ‖g‖`) produces
   `L : StrongDual ℝ (Y →ᵇ ℝ)` with `L (f.compContinuous e) = l f` and `‖L‖ = ‖l‖`.
2. Every `f : CoarseReal →ᵇ ℝ` is constant because `CoarseReal = WithTopology ℝ ⊤` has
   the indiscrete topology, so any step map `ℝ → CoarseReal` is continuous. Taking point
   evaluations `l = eval 0`, `L₀ = eval 0`, and `L₁ = eval 1` gives
   `‖L₀‖ = ‖L₁‖ = ‖l‖ = 1` and matching restrictions on `CoarseReal →ᵇ ℝ`, while the
   clamped identity `x ↦ max 0 (min 1 x)` separates `L₀` and `L₁`.
-/

open BoundedContinuousFunction

namespace OMA.P_mo_424660

private noncomputable def evalAt {Z : Type} [TopologicalSpace Z] (z₀ : Z) :
    StrongDual ℝ (Z →ᵇ ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f => f z₀
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun f => by
      simpa using f.norm_coe_le_norm z₀)

private lemma norm_evalAt {Z : Type} [TopologicalSpace Z] (z₀ : Z) :
    ‖evalAt z₀‖ = 1 := by
  refine le_antisymm ?_ ?_
  · exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  · have hle := (evalAt z₀).le_opNorm (BoundedContinuousFunction.const Z (1 : ℝ))
    have hconst : ‖BoundedContinuousFunction.const Z (1 : ℝ)‖ ≤ 1 :=
      (BoundedContinuousFunction.norm_le zero_le_one).mpr (fun _ => by simp)
    have h1 : (1 : ℝ) ≤ ‖evalAt z₀‖ * 1 := by
      calc (1 : ℝ) = ‖(evalAt z₀) (BoundedContinuousFunction.const Z (1 : ℝ))‖ := by
            simp [evalAt]
        _ ≤ ‖evalAt z₀‖ * ‖BoundedContinuousFunction.const Z (1 : ℝ)‖ := hle
        _ ≤ ‖evalAt z₀‖ * 1 := mul_le_mul_of_nonneg_left hconst (norm_nonneg (evalAt z₀))
    simpa using h1

private lemma coarse_const (f : OMA.S_mo_424660.CoarseReal →ᵇ ℝ)
    (x y : OMA.S_mo_424660.CoarseReal) : f x = f y := by
  let ψ : ℝ → OMA.S_mo_424660.CoarseReal := fun t => if t ≤ 0 then x else y
  have hψ : Continuous ψ := continuous_of_indiscreteTopology
  have hfψ : Continuous (f ∘ ψ) := f.continuous.comp hψ
  have htend_seq : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1))
      Filter.atTop (nhds (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
  have htend1 : Filter.Tendsto (fun n : ℕ => f (ψ ((1 : ℝ) / ((n : ℝ) + 1))))
      Filter.atTop (nhds (f (ψ 0))) := (hfψ.continuousAt).tendsto.comp htend_seq
  have hseq_eq : (fun n : ℕ => f (ψ ((1 : ℝ) / ((n : ℝ) + 1)))) = fun _ : ℕ => f y := by
    ext n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    dsimp [ψ]
    rw [if_neg (not_le.mpr hpos)]
  rw [hseq_eq] at htend1
  have h0_eq : f (ψ 0) = f x := by simp [ψ]
  rw [h0_eq] at htend1
  exact (tendsto_const_nhds_iff.mp htend1).symm

private noncomputable def bump : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x : ℝ => max 0 (min 1 x),
      continuous_const.max (continuous_const.min continuous_id)⟩
    1
    (fun x y => by
      rw [Real.dist_eq, abs_le]
      have hx0 : 0 ≤ max (0 : ℝ) (min 1 x) := le_max_left 0 _
      have hx1 : max (0 : ℝ) (min 1 x) ≤ 1 := max_le zero_le_one (min_le_left 1 x)
      have hy0 : 0 ≤ max (0 : ℝ) (min 1 y) := le_max_left 0 _
      have hy1 : max (0 : ℝ) (min 1 y) ≤ 1 := max_le zero_le_one (min_le_left 1 y)
      constructor <;> dsimp <;> linarith)

end OMA.P_mo_424660

theorem OMA.solution : type_of% @OMA.S_mo_424660.main := by
  constructor
  · intro X Y _ _ e he l
    let Φ : (X →ᵇ ℝ) →ₗᵢ[ℝ] (Y →ᵇ ℝ) :=
      { toFun := fun f => f.compContinuous e
        map_add' := fun f g => by ext y; simp
        map_smul' := fun c f => by ext y; simp
        norm_map' := fun f => by
          refine le_antisymm ?_ ?_
          · exact (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr
              (fun y => f.norm_coe_le_norm (e y))
          · refine (BoundedContinuousFunction.norm_le (norm_nonneg (f.compContinuous e))).mpr
              (fun x => ?_)
            obtain ⟨y, rfl⟩ := he.2 x
            exact (f.compContinuous e).norm_coe_le_norm y }
    let S : Subspace ℝ (Y →ᵇ ℝ) := LinearMap.range Φ.toLinearMap
    let invFun : S → (X →ᵇ ℝ) := fun y => Classical.choose y.2
    have hinv_eq : ∀ y : S, Φ (invFun y) = y.1 := fun y => Classical.choose_spec y.2
    have hinv_add : ∀ y₁ y₂ : S, invFun (y₁ + y₂) = invFun y₁ + invFun y₂ := by
      intro y₁ y₂
      apply Φ.injective
      rw [Φ.map_add, hinv_eq, hinv_eq, hinv_eq]
      rfl
    have hinv_smul : ∀ (c : ℝ) (y : S), invFun (c • y) = c • invFun y := by
      intro c y
      apply Φ.injective
      rw [Φ.map_smul, hinv_eq, hinv_eq]
      rfl
    let lSub : S →ₗ[ℝ] ℝ :=
      { toFun := fun y => l (invFun y)
        map_add' := fun y₁ y₂ => by rw [hinv_add, map_add]
        map_smul' := fun c y => by rw [hinv_smul, map_smul]; rfl }
    have hlSub_apply : ∀ f : X →ᵇ ℝ, lSub ⟨Φ f, ⟨f, rfl⟩⟩ = l f := by
      intro f
      change l (invFun ⟨Φ f, ⟨f, rfl⟩⟩) = l f
      congr 1
      apply Φ.injective
      exact hinv_eq ⟨Φ f, ⟨f, rfl⟩⟩
    have hlSub_bound : ∀ y : S, lSub y ≤ ‖l‖ * ‖y.1‖ := by
      intro y
      have hnorm : ‖invFun y‖ = ‖y.1‖ := by
        calc ‖invFun y‖ = ‖Φ (invFun y)‖ := (Φ.norm_map _).symm
          _ = ‖y.1‖ := by rw [hinv_eq]
      calc lSub y ≤ ‖lSub y‖ := le_abs_self _
        _ = ‖l (invFun y)‖ := rfl
        _ ≤ ‖l‖ * ‖invFun y‖ := l.le_opNorm _
        _ = ‖l‖ * ‖y.1‖ := by rw [hnorm]
    let lPMap : (Y →ᵇ ℝ) →ₗ.[ℝ] ℝ :=
      { domain := S
        toFun := lSub }
    obtain ⟨Llin, hLlin_ext, hLlin_le⟩ :=
      exists_extension_of_le_sublinear lPMap (fun g => ‖l‖ * ‖g‖)
        (fun c hc g => by
          calc ‖l‖ * ‖c • g‖ = ‖l‖ * (c * ‖g‖) := by
                rw [norm_smul, Real.norm_of_nonneg hc.le]
            _ = c * (‖l‖ * ‖g‖) := by ring)
        (fun g₁ g₂ => by
          calc ‖l‖ * ‖g₁ + g₂‖ ≤ ‖l‖ * (‖g₁‖ + ‖g₂‖) :=
                mul_le_mul_of_nonneg_left (norm_add_le g₁ g₂) (norm_nonneg l)
            _ = ‖l‖ * ‖g₁‖ + ‖l‖ * ‖g₂‖ := mul_add _ _ _)
        (fun y => hlSub_bound y)
    let L : StrongDual ℝ (Y →ᵇ ℝ) :=
      LinearMap.mkContinuous Llin ‖l‖ (fun g => by
        rw [Real.norm_eq_abs, abs_le]
        constructor
        · have hneg := hLlin_le (-g)
          rw [map_neg, norm_neg] at hneg
          linarith
        · exact hLlin_le g)
    have hL_apply : ∀ f : X →ᵇ ℝ, L (f.compContinuous e) = l f := by
      intro f
      change Llin (Φ f) = l f
      calc Llin (Φ f) = lPMap ⟨Φ f, ⟨f, rfl⟩⟩ := hLlin_ext ⟨Φ f, ⟨f, rfl⟩⟩
        _ = l f := hlSub_apply f
    refine ⟨L, hL_apply, le_antisymm ?_ ?_⟩
    · exact LinearMap.mkContinuous_norm_le _ (norm_nonneg l) _
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) (fun f => ?_)
      calc ‖l f‖ = ‖L (Φ f)‖ := by rw [← hL_apply f]; rfl
        _ ≤ ‖L‖ * ‖Φ f‖ := L.le_opNorm _
        _ = ‖L‖ * ‖f‖ := by rw [Φ.norm_map]
  · let pt0 : OMA.S_mo_424660.CoarseReal := OMA.S_mo_424660.forgetTopology 0
    let l : StrongDual ℝ (OMA.S_mo_424660.CoarseReal →ᵇ ℝ) :=
      OMA.P_mo_424660.evalAt pt0
    let L₀ : StrongDual ℝ (ℝ →ᵇ ℝ) := OMA.P_mo_424660.evalAt (0 : ℝ)
    let L₁ : StrongDual ℝ (ℝ →ᵇ ℝ) := OMA.P_mo_424660.evalAt (1 : ℝ)
    refine ⟨l, L₀, L₁, ?_, ?_, ?_, ?_⟩
    · intro hEq
      have hval := congrArg (fun T : StrongDual ℝ (ℝ →ᵇ ℝ) => T OMA.P_mo_424660.bump) hEq
      have h0 : L₀ OMA.P_mo_424660.bump = 0 := by
        simp [L₀, OMA.P_mo_424660.evalAt, OMA.P_mo_424660.bump]
      have h1 : L₁ OMA.P_mo_424660.bump = 1 := by
        simp [L₁, OMA.P_mo_424660.evalAt, OMA.P_mo_424660.bump]
      linarith
    · intro f
      constructor
      · exact OMA.P_mo_424660.coarse_const f (OMA.S_mo_424660.forgetTopology 0) pt0
      · exact OMA.P_mo_424660.coarse_const f (OMA.S_mo_424660.forgetTopology 1) pt0
    · rw [OMA.P_mo_424660.norm_evalAt, OMA.P_mo_424660.norm_evalAt]
    · rw [OMA.P_mo_424660.norm_evalAt, OMA.P_mo_424660.norm_evalAt]
