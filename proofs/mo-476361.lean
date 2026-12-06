import OMAStatements.S_mo_476361
import Mathlib

/-!
# Proof of weak `L²` compactness of `Y`-valued functions (`mo-476361`)

For a finite measure `μ` and a compact convex set `Y ⊆ EuclideanSpace ℝ (Fin p)`,
the set `S = {f : Lp E 2 μ | ∀ᵐ x ∂μ, f x ∈ Y}` is:
1. Bounded in `L²`, since `Y ⊆ closedBall 0 R` gives `‖f‖ ≤ R * √(μ univ)`.
2. Convex, since `Y` is convex and `Lp` operations match a.e. pointwise.
3. Norm-closed, since `L²` convergence implies convergence in measure, hence an
   a.e.-convergent subsequence, and `Y` is closed.

By Hahn–Banach (`geometric_hahn_banach_closed_point`), `toWeakSpace ℝ L '' S` is
weakly closed, and via the Riesz isomorphism `InnerProductSpace.toDual ℝ L` and
Banach–Alaoglu (`WeakDual.isCompact_closedBall`), it is contained in the continuous
image of a compact dual ball, hence weakly compact.
-/

namespace OMA.P_mo_476361

open MeasureTheory
open scoped InnerProductSpace

private lemma solve_main :
    ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
      (p : ℕ) (Y : Set (EuclideanSpace ℝ (Fin p))),
      IsCompact Y → Convex ℝ Y →
      IsCompact ((toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin p)) 2 μ)) ''
        {f : Lp (EuclideanSpace ℝ (Fin p)) 2 μ | ∀ᵐ x ∂μ, f x ∈ Y}) := by
  intro X _ μ _ p Y hY_comp hY_conv
  let E := EuclideanSpace ℝ (Fin p)
  let L := Lp E 2 μ
  let S : Set L := {f : L | ∀ᵐ x ∂μ, f x ∈ Y}
  obtain ⟨R₀, hR₀⟩ := hY_comp.isBounded.subset_closedBall (0 : E)
  let R : ℝ := max R₀ 0
  have hR_nonneg : 0 ≤ R := le_max_right R₀ 0
  have hY_bound : ∀ y ∈ Y, ‖y‖ ≤ R := fun y hy =>
    (mem_closedBall_zero_iff.mp (hR₀ hy)).trans (le_max_left R₀ 0)
  let C : ℝ := R * (μ Set.univ).toReal ^ (1 / 2 : ℝ)
  have hS_bound : ∀ f ∈ S, ‖f‖ ≤ C := by
    intro f hf
    by_cases hμ0 : μ = 0
    · subst hμ0
      rw [Lp.norm_def]
      simp [C]
    · have hae : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖(fun _ : X => R) x‖ := by
        filter_upwards [hf] with x hx
        rw [Real.norm_of_nonneg hR_nonneg]
        exact hY_bound (f x) hx
      have heLp : eLpNorm (f : X → E) 2 μ ≤ eLpNorm (fun _ : X => R) 2 μ :=
        eLpNorm_mono_ae hae
      have hconst : eLpNorm (fun _ : X => R) 2 μ =
          ENNReal.ofReal R * μ Set.univ ^ (1 / 2 : ℝ) := by
        rw [eLpNorm_const R (by norm_num) hμ0, Real.enorm_eq_ofReal_abs,
          abs_of_nonneg hR_nonneg]
        norm_num
      have hfin : eLpNorm (fun _ : X => R) 2 μ ≠ ⊤ := by
        rw [hconst]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ Set.univ))
      rw [Lp.norm_def]
      calc
        (eLpNorm (f : X → E) 2 μ).toReal ≤ (eLpNorm (fun _ : X => R) 2 μ).toReal :=
          ENNReal.toReal_mono hfin heLp
        _ = C := by
          dsimp [C]
          rw [hconst, ENNReal.toReal_mul, ENNReal.toReal_ofReal hR_nonneg, ENNReal.toReal_rpow]
  have hS_conv : Convex ℝ S := by
    intro f hf g hg a b ha hb hab
    have hadd : (a • f + b • g : L) =ᵐ[μ] fun x => a • f x + b • g x := by
      have h1 := Lp.coeFn_add (a • f) (b • g)
      have h2 := Lp.coeFn_smul a f
      have h3 := Lp.coeFn_smul b g
      filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
      rw [hx1, Pi.add_apply, hx2, hx3, Pi.smul_apply, Pi.smul_apply]
    filter_upwards [hf, hg, hadd] with x hfx hgx hxeq
    rw [hxeq]
    exact hY_conv hfx hgx ha hb hab
  have hS_closed : IsClosed S := by
    refine IsSeqClosed.isClosed fun g f hg hf_lim => ?_
    have hm : TendstoInMeasure μ (fun n => (g n : X → E)) Filter.atTop (f : X → E) :=
      tendstoInMeasure_of_tendsto_Lp hf_lim
    obtain ⟨ns, _, hns⟩ := hm.exists_seq_tendsto_ae
    have hae : ∀ᵐ x ∂μ, ∀ k, g (ns k) x ∈ Y := ae_all_iff.mpr fun k => hg (ns k)
    filter_upwards [hns, hae] with x hx_tend hx_mem
    exact hY_comp.isClosed.mem_of_tendsto hx_tend (Filter.Eventually.of_forall hx_mem)
  have hW_closed : IsClosed ((toWeakSpace ℝ L) '' S) := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro w hw
    let x : L := (toWeakSpace ℝ L).symm w
    have hx_not : x ∉ S := fun hx => hw ⟨x, hx, (toWeakSpace ℝ L).apply_symm_apply w⟩
    obtain ⟨f, u, hS_lt, hu_lt⟩ := geometric_hahn_banach_closed_point hS_conv hS_closed hx_not
    let U : Set (WeakSpace ℝ L) := {y | u < f ((toWeakSpace ℝ L).symm y)}
    have hU_open : IsOpen U :=
      isOpen_lt continuous_const (WeakBilin.eval_continuous (topDualPairing ℝ L).flip f)
    refine Filter.mem_of_superset (hU_open.mem_nhds hu_lt) ?_
    rintro y hy ⟨a, ha, rfl⟩
    change u < f ((toWeakSpace ℝ L).symm (toWeakSpace ℝ L a)) at hy
    rw [(toWeakSpace ℝ L).symm_apply_apply] at hy
    linarith [hS_lt a ha]
  let Φ : StrongDual ℝ L ≃ₗᵢ[ℝ] L := (InnerProductSpace.toDual ℝ L).symm
  let Ψ : WeakDual ℝ L → WeakSpace ℝ L :=
    fun ℓ => toWeakSpace ℝ L (Φ (WeakDual.toStrongDual ℓ))
  have hΨ_cont : Continuous Ψ := by
    refine WeakBilin.continuous_of_continuous_eval (topDualPairing ℝ L).flip fun f => ?_
    let x : L := Φ f
    have heq : (fun ℓ : WeakDual ℝ L => (topDualPairing ℝ L).flip (Ψ ℓ) f) = fun ℓ => ℓ x := by
      ext ℓ
      change f (Φ (WeakDual.toStrongDual ℓ)) = (WeakDual.toStrongDual ℓ) x
      have hf_eq : f = InnerProductSpace.toDual ℝ L x :=
        ((InnerProductSpace.toDual ℝ L).apply_symm_apply f).symm
      rw [hf_eq]
      change ⟪x, Φ (WeakDual.toStrongDual ℓ)⟫_ℝ = (WeakDual.toStrongDual ℓ) x
      rw [real_inner_comm]
      have hℓ_eq : WeakDual.toStrongDual ℓ =
          InnerProductSpace.toDual ℝ L (Φ (WeakDual.toStrongDual ℓ)) :=
        ((InnerProductSpace.toDual ℝ L).apply_symm_apply (WeakDual.toStrongDual ℓ)).symm
      conv_rhs => rw [hℓ_eq]
      rfl
    rw [heq]
    exact WeakDual.eval_continuous x
  have hK_compact : IsCompact (Ψ '' (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ L) C)) :=
    (WeakDual.isCompact_closedBall (0 : StrongDual ℝ L) C).image hΨ_cont
  have hsub : (toWeakSpace ℝ L) '' S ⊆
      Ψ '' (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ L) C) := by
    rintro _ ⟨f, hf, rfl⟩
    let ℓ : WeakDual ℝ L := (WeakDual.toStrongDual).symm (InnerProductSpace.toDual ℝ L f)
    refine ⟨ℓ, ?_, ?_⟩
    · change WeakDual.toStrongDual ℓ ∈ Metric.closedBall (0 : StrongDual ℝ L) C
      rw [WeakDual.toStrongDual.apply_symm_apply, mem_closedBall_zero_iff,
        LinearIsometryEquiv.norm_map]
      exact hS_bound f hf
    · dsimp [Ψ, ℓ, Φ]
      rw [(InnerProductSpace.toDual ℝ L).symm_apply_apply]
  exact hK_compact.of_isClosed_subset hW_closed hsub

end OMA.P_mo_476361

theorem OMA.solution : type_of% @OMA.S_mo_476361.main :=
  OMA.P_mo_476361.solve_main
