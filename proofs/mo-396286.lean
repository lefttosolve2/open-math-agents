import OMAStatements.S_mo_396286
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.LocallyConvex.BalancedCoreHull
import Mathlib.Analysis.LocallyConvex.Bounded
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Solution to MathOverflow 396286: Evolution PDE in dual space (generalization of Gelfand)

Source: https://mathoverflow.net/questions/396286
Author: Desura (2021-06-27)

We prove that Gelfand's dual evolution theorem (Gelfand–Shilov, *Generalized Functions*, Vol. 3,
Ch. II, §2.2) generalizes affirmatively to `P(∂_t) u(t) = A_t u(t)` on `[0, T]` for every
nonconstant polynomial `P(X) = ∑_{j=0}^k c_j X^j ∈ ℂ[X]` (`k = P.natDegree ≥ 1`, `c_k ≠ 0`) — in
particular `P(∂_t) = ∂_t` (recovering Gelfand's theorem with `S_t = (Q_t^0)*`) and `P(∂_t) = ∂_t^k`
for every `k ≥ 1` — on every complex Fréchet space `Φ` with strongly continuous operator family
`t ↦ A_t φ ∈ C^0([0, T], Φ)`:

1. **Barrelled Banach–Steinhaus equicontinuity on complex Fréchet spaces**: using the Baire
   category theorem on complete metrizable uniform additive groups and closed convex balanced
   barrels, every operator family `L : ℝ → (E →L[ℂ] F)` strongly continuous on a compact set
   `K ⊆ ℝ` is uniformly equicontinuous on `K`. This implies joint continuity of `t ↦ L_t(u(t))`
   and uniform equicontinuity of weak-* continuous curves `g : K → WeakDual ℂ E`.
2. **Abstract first-order Fréchet–Gelfand–Holmgren duality**: on any complex Fréchet space `Ψ`
   (applied to `Ψ = Φ^k`), unique `C^1([0, T], Ψ)` solvability of `∂_t v = B_t v`, `v(t₀) = v₀`
   yields the propagator identity `R_r^t (R_s^r v₀) = R_s^t v₀`. Barrelled equicontinuity of
   `{R_s^0 : s ∈ [0, T]}` implies backward `C^1([0, T], Ψ)` differentiability
   `∂_{t₀}(R_{t₀}^0 v₀) = -R_{t₀}^0(B_{t₀} v₀)`, giving existence of `g(t) = (R_t^0)* g₀` for
   `∂_t g = -B_t* g`, `g(0) = g₀`; barrelled equicontinuity of `{g(s) : s ∈ [0, T]}` yields the
   weak-* Leibniz rule `∂_s ⟨g(s), R_t^s w⟩ = 0` and hence Holmgren uniqueness.
3. **Companion reduction, upper-triangular dual elimination, and automatic weak-* `C^k` bootstrap**:
   for `k = P.natDegree ≥ 1`, primal `C^k` solutions of `P(∂_t) u = A_t u` correspond bijectively
   to `C^1` solutions of `∂_t v = B_t v` on `Φ^k` for the companion family `B_t`. In the dual
   system `∂_t g_0 = c_0 f - A_t* f`, `∂_t g_j = c_j f - g_{j-1}` (`1 ≤ j < k`,
   `f = c_k⁻¹ g_{k-1}`),
   inductive elimination bootstraps `f` automatically to weak-* `C^k([0, T], WeakDual ℂ Φ)` from
   mere `C^0` strong continuity of `A_t`, establishes a bijection between dual `C^k` solutions of
   `P(-∂_t) f = A_t* f`, `(∂_t^j f)(0) = f₀ j` and first-order dual solutions with
   `g_j(0) = ∑_{m=j+1}^k (-1)^{m-j-1} c_m f₀(m - j - 1)`, and yields the explicit weak-*
   continuous linear solution operator
   `⟨S_t f₀, φ⟩ = ∑_{j<k} ∑_{m=j+1}^k (-1)^{m-j-1} c_m ⟨f₀(m-j-1), (Q_t^0(e_{k-1}(c_k⁻¹ φ)))_j⟩`.
-/

open Set Filter Topology
open scoped Pointwise
open OMA.S_mo_396286

namespace Mo396286

/-! ## Section 1: Barrelled Banach–Steinhaus equicontinuity on complex Fréchet spaces -/

/-- Closed, convex, balanced `0`-neighborhood basis in any regular complex locally convex TVS. -/
lemma exists_closed_convex_balanced_nhds {F : Type*}
    [AddCommGroup F] [Module ℂ F] [Module ℝ F] [IsScalarTower ℝ ℂ F]
    [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℂ F] [LocallyConvexSpace ℝ F] [RegularSpace F]
    {U : Set F} (hU : U ∈ 𝓝 (0 : F)) :
    ∃ C : Set F, C ∈ 𝓝 (0 : F) ∧ IsClosed C ∧ Convex ℝ C ∧ Balanced ℂ C ∧ C ⊆ U := by
  have : ContinuousSMul ℝ F := IsScalarTower.continuousSMul ℂ
  have : SMulCommClass ℝ ℂ F :=
    ⟨fun r c x => by
      rw [← algebraMap_smul ℂ r x, ← algebraMap_smul ℂ r (c • x), smul_smul, mul_comm, smul_smul]⟩
  obtain ⟨W, hW_mem, hW_closed, hW_sub⟩ := exists_mem_nhds_isClosed_subset hU
  obtain ⟨V₁, ⟨hV₁_mem, hV₁_conv⟩, hV₁_sub⟩ :=
    ((LocallyConvexSpace.convex_basis_zero ℝ F).mem_iff).mp hW_mem
  let V : Set F := balancedCore ℂ V₁
  have hV_mem : V ∈ 𝓝 (0 : F) := balancedCore_mem_nhds_zero hV₁_mem
  have hV_bal : Balanced ℂ V := balancedCore_balanced V₁
  have hV_conv : Convex ℝ V := by
    intro x hx y hy a b ha hb hab
    rcases hx with ⟨tx, ⟨htx_b, htx_s⟩, hxt⟩
    rcases hy with ⟨ty, ⟨hty_b, hty_s⟩, hyt⟩
    refine ⟨a • tx + b • ty, ⟨?_, ?_⟩, Set.add_mem_add (Set.smul_mem_smul_set hxt)
      (Set.smul_mem_smul_set hyt)⟩
    · rintro c hc _ ⟨_, ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩, rfl⟩
      dsimp only
      rw [smul_add, smul_comm c a, smul_comm c b]
      exact Set.add_mem_add (Set.smul_mem_smul_set (htx_b.smul_mem hc hu))
        (Set.smul_mem_smul_set (hty_b.smul_mem hc hv))
    · rintro _ ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
      exact hV₁_conv (htx_s hu) (hty_s hv) ha hb hab
  have hV_sub : V ⊆ W := (balancedCore_subset V₁).trans hV₁_sub
  refine ⟨closure V, mem_of_superset hV_mem subset_closure, isClosed_closure,
    hV_conv.closure, hV_bal.closure, (closure_minimal hV_sub hW_closed).trans hW_sub⟩

/-- **Barrelled Banach–Steinhaus theorem on complex Fréchet spaces**: any operator family
`L : ℝ → (E →L[ℂ] F)` strongly continuous on a compact set `K ⊆ ℝ` is uniformly equicontinuous
on `K`. -/
lemma frechet_equicontinuous_of_compact {E F : Type*}
    [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
    [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E]
    [LocallyConvexSpace ℝ E] [CompleteSpace E] [TopologicalSpace.MetrizableSpace E]
    [AddCommGroup F] [Module ℂ F] [Module ℝ F] [IsScalarTower ℝ ℂ F]
    [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℂ F] [LocallyConvexSpace ℝ F] [RegularSpace F]
    {K : Set ℝ} (hK : IsCompact K) {L : ℝ → E →L[ℂ] F}
    (hL : ∀ x : E, ContinuousOn (fun t : ℝ => L t x) K)
    {U : Set F} (hU : U ∈ 𝓝 (0 : F)) :
    ∃ B : Set E, B ∈ 𝓝 (0 : E) ∧ ∀ t ∈ K, ∀ x ∈ B, L t x ∈ U := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul ℂ
  have : (uniformity E).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  obtain ⟨C, hC_mem, hC_closed, hC_conv, hC_bal, hC_sub⟩ :=
    exists_closed_convex_balanced_nhds hU
  let B : Set E := ⋂ t ∈ K, (L t) ⁻¹' C
  have hB_closed : IsClosed B :=
    isClosed_biInter fun t _ => hC_closed.preimage (L t).continuous
  have hB_conv : Convex ℝ B :=
    convex_iInter fun t => convex_iInter fun _ =>
      hC_conv.linear_preimage ((L t).toLinearMap.restrictScalars ℝ)
  have hB_bal : Balanced ℂ B := by
    intro a ha y hy
    rcases hy with ⟨x, hx, rfl⟩
    refine mem_iInter₂.mpr fun t ht => ?_
    rw [mem_preimage, map_smul]
    exact hC_bal.smul_mem ha (mem_iInter₂.mp hx t ht)
  have hcover : (⋃ m : ℕ, ((m + 1 : ℕ) : ℂ) • B) = univ := by
    refine eq_univ_of_forall fun x => mem_iUnion.mpr ?_
    have hM_bdd : Bornology.IsVonNBounded ℂ ((fun t : ℝ => L t x) '' K) :=
      (hK.image_of_continuousOn (hL x)).isVonNBounded ℂ
    obtain ⟨r, hr_pos, hr⟩ := (hM_bdd hC_mem).exists_pos
    obtain ⟨m, hm⟩ := exists_nat_ge r
    let c : ℂ := ((m + 1 : ℕ) : ℂ)
    have hc_ne : c ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hc_norm : r ≤ ‖c‖ := by
      have hm1 : r ≤ ((m + 1 : ℕ) : ℝ) := hm.trans (Nat.cast_le.mpr (Nat.le_succ m))
      simpa only [c, Complex.norm_natCast] using hm1
    have hmem_c : (fun t : ℝ => L t x) '' K ⊆ c • C := hr c hc_norm
    refine ⟨m, c⁻¹ • x, mem_iInter₂.mpr fun t ht => ?_, smul_inv_smul₀ hc_ne x⟩
    obtain ⟨y, hy, hyx⟩ := hmem_c ⟨t, ht, rfl⟩
    dsimp only at hyx
    change L t (c⁻¹ • x) ∈ C
    rw [map_smul, ← hyx, inv_smul_smul₀ hc_ne]
    exact hy
  have hclosed_seq : ∀ m : ℕ, IsClosed (((m + 1 : ℕ) : ℂ) • B) := fun m => by
    let c : ℂ := ((m + 1 : ℕ) : ℂ)
    have hc_ne : c ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have heq : c • B = (fun y : E => c⁻¹ • y) ⁻¹' B := by
      ext y
      refine ⟨?_, fun hy => ⟨c⁻¹ • y, hy, smul_inv_smul₀ hc_ne y⟩⟩
      rintro ⟨x, hx, rfl⟩
      simpa [inv_smul_smul₀ hc_ne] using hx
    rw [heq]
    exact hB_closed.preimage (continuous_const.smul continuous_id)
  obtain ⟨m, y, hy⟩ := nonempty_interior_of_iUnion_of_closed hclosed_seq hcover
  let c : ℂ := ((m + 1 : ℕ) : ℂ)
  have hc_ne : c ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hx₀ : c⁻¹ • y ∈ interior B := by
    rw [mem_interior] at hy ⊢
    obtain ⟨O, hOB, hO_open, hyO⟩ := hy
    refine ⟨(fun z : E => c • z) ⁻¹' O, fun z hz => ?_,
      hO_open.preimage (continuous_const.smul continuous_id), ?_⟩
    · obtain ⟨w, hw, hwz⟩ := hOB hz
      have : w = z := smul_right_injective E hc_ne hwz
      exact this ▸ hw
    · change c • (c⁻¹ • y) ∈ O
      rwa [smul_inv_smul₀ hc_ne]
  have hneg_x₀ : -(c⁻¹ • y) ∈ interior B := by
    rw [mem_interior] at hx₀ ⊢
    obtain ⟨O, hOB, hO_open, hO_mem⟩ := hx₀
    refine ⟨(fun z : E => -z) ⁻¹' O, fun z hz => ?_, hO_open.preimage continuous_neg, ?_⟩
    · have := hB_bal.smul_mem (a := (-1 : ℂ)) (by simp) (hOB hz)
      simpa using this
    · change - -(c⁻¹ • y) ∈ O
      rwa [neg_neg]
  have h0_int : (0 : E) ∈ interior B := by
    have hmid := hB_conv.interior hx₀ hneg_x₀ (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
    simpa [smul_neg] using hmid
  refine ⟨B, mem_nhds_iff.mpr ⟨interior B, interior_subset, isOpen_interior, h0_int⟩,
    fun t ht x hx => hC_sub (mem_iInter₂.mp hx t ht)⟩

/-- Joint continuity of `t ↦ L t (u t)` on a compact set `K ⊆ ℝ` for any strongly continuous
operator family `L` on a complex Fréchet space `E` and any continuous curve `u : K → E`. -/
lemma frechet_apply_continuousOn {E F : Type*}
    [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
    [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E]
    [LocallyConvexSpace ℝ E] [CompleteSpace E] [TopologicalSpace.MetrizableSpace E]
    [AddCommGroup F] [Module ℂ F] [Module ℝ F] [IsScalarTower ℝ ℂ F]
    [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℂ F] [LocallyConvexSpace ℝ F] [RegularSpace F]
    {K : Set ℝ} (hK : IsCompact K) {L : ℝ → E →L[ℂ] F}
    (hL : ∀ x : E, ContinuousOn (fun t : ℝ => L t x) K)
    {u : ℝ → E} (hu : ContinuousOn u K) :
    ContinuousOn (fun t : ℝ => L t (u t)) K := by
  intro t₀ ht₀ U hU
  have hU0 : (fun z : F => L t₀ (u t₀) + z) ⁻¹' U ∈ 𝓝 (0 : F) := by
    have hc : Continuous (fun z : F => L t₀ (u t₀) + z) := continuous_const.add continuous_id
    exact hc.continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨V, hV, hVV⟩ := exists_nhds_zero_half hU0
  obtain ⟨B, hB, hLB⟩ := frechet_equicontinuous_of_compact hK hL hV
  have hev1 : ∀ᶠ t in 𝓝[K] t₀, u t - u t₀ ∈ B := by
    have hsub : ContinuousWithinAt (fun t : ℝ => u t - u t₀) K t₀ :=
      (hu t₀ ht₀).sub continuousWithinAt_const
    exact hsub.eventually (by simpa using hB)
  have hev2 : ∀ᶠ t in 𝓝[K] t₀, L t (u t₀) - L t₀ (u t₀) ∈ V := by
    have hsub : ContinuousWithinAt (fun t : ℝ => L t (u t₀) - L t₀ (u t₀)) K t₀ :=
      (hL (u t₀) t₀ ht₀).sub continuousWithinAt_const
    exact hsub.eventually (by simpa using hV)
  rw [Filter.mem_map]
  filter_upwards [self_mem_nhdsWithin, hev1, hev2] with t ht h1 h2
  have hsum : L t (u t) - L t₀ (u t₀) ∈ (fun z : F => L t₀ (u t₀) + z) ⁻¹' U := by
    have hdecomp : L t (u t) - L t₀ (u t₀) = L t (u t - u t₀) + (L t (u t₀) - L t₀ (u t₀)) := by
      rw [map_sub, sub_add_sub_cancel]
    rw [hdecomp]
    exact hVV _ (hLB t ht _ h1) _ h2
  simpa using hsum

/-- Uniform equicontinuity of any weak-* continuous curve `g : K → WeakDual ℂ E` on a compact set
`K ⊆ ℝ`, for any complex Fréchet space `E`. -/
lemma frechet_weakDual_equicontinuous {E : Type*}
    [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
    [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E]
    [LocallyConvexSpace ℝ E] [CompleteSpace E] [TopologicalSpace.MetrizableSpace E]
    {K : Set ℝ} (hK : IsCompact K) {g : ℝ → WeakDual ℂ E}
    (hg : ∀ x : E, ContinuousOn (fun t : ℝ => g t x) K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Set E, B ∈ 𝓝 (0 : E) ∧ ∀ t ∈ K, ∀ x ∈ B, ‖g t x‖ < ε := by
  obtain ⟨B, hB, hLB⟩ :=
    frechet_equicontinuous_of_compact hK (L := fun t => WeakDual.toStrongDual (g t)) hg
      (Metric.ball_mem_nhds (0 : ℂ) hε)
  exact ⟨B, hB, fun t ht x hx => by simpa using hLB t ht x hx⟩

/-! ## Section 2: Calculus of `HasTVSDerivWithinAt`, jets, and `WeakDual ℂ Φ` -/

lemma dualAdjoint_apply {Φ : Type*} [AddCommGroup Φ] [Module ℂ Φ] [TopologicalSpace Φ]
    (L : Φ →L[ℂ] Φ) (f : WeakDual ℂ Φ) (φ : Φ) :
    dualAdjoint L f φ = f (L φ) :=
  rfl

/-- The transpose `dualAdjoint L : WeakDual ℂ Φ →L[ℂ] WeakDual ℂ Φ` as a weak-* continuous linear
map, for any `L : Φ →L[ℂ] Φ`. -/
noncomputable def dualAdjointCLM {Φ : Type*} [AddCommGroup Φ] [Module ℂ Φ] [TopologicalSpace Φ]
    (L : Φ →L[ℂ] Φ) : WeakDual ℂ Φ →L[ℂ] WeakDual ℂ Φ where
  toFun := dualAdjoint L
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := WeakDual.continuous_of_continuous_eval fun φ => WeakDual.eval_continuous (L φ)

lemma weakDual_tendsto_iff {α E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    {l : Filter α} {f : α → WeakDual ℂ E} {g : WeakDual ℂ E} :
    Tendsto f l (𝓝 g) ↔ ∀ x : E, Tendsto (fun a => f a x) l (𝓝 (g x)) :=
  WeakBilin.tendsto_iff_forall_eval_tendsto (topDualPairing ℂ E)
    (LinearMap.ker_eq_bot.mp ((Submodule.eq_bot_iff _).mpr fun _ hf =>
      DFunLike.ext _ _ fun x => DFunLike.congr_fun hf x))

lemma weakDual_zero_apply {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (x : E) : (0 : WeakDual ℂ E) x = 0 := rfl

lemma weakDual_add_apply {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (f g : WeakDual ℂ E) (x : E) : (f + g) x = f x + g x := rfl

lemma weakDual_sub_apply {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (f g : WeakDual ℂ E) (x : E) : (f - g) x = f x - g x := rfl

lemma weakDual_smul_apply {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (c : ℂ) (f : WeakDual ℂ E) (x : E) : (c • f) x = c * f x := rfl

lemma weakDual_sum_apply {ι E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (J : Finset ι) (f : ι → WeakDual ℂ E) (x : E) :
    (∑ i ∈ J, f i) x = ∑ i ∈ J, f i x := by
  classical
  induction J using Finset.induction_on with
  | empty => rfl
  | insert a J ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, weakDual_add_apply, ih]

lemma weakDual_smulComm {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] :
    SMulCommClass ℝ ℂ (WeakDual ℂ E) :=
  ⟨fun r c f => DFunLike.ext _ _ fun x => by
    change (r : ℂ) * (c * f x) = c * ((r : ℂ) * f x)
    ring⟩

lemma continuousWithinAt_weakDual_iff {E : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] {f : ℝ → WeakDual ℂ E} {s : Set ℝ} {t : ℝ} :
    ContinuousWithinAt f s t ↔ ∀ x : E, ContinuousWithinAt (fun r : ℝ => f r x) s t :=
  weakDual_tendsto_iff

lemma continuousOn_weakDual_iff {E : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] {f : ℝ → WeakDual ℂ E} {s : Set ℝ} :
    ContinuousOn f s ↔ ∀ x : E, ContinuousOn (fun r : ℝ => f r x) s :=
  ⟨fun hf x t ht => (continuousWithinAt_weakDual_iff.mp (hf t ht)) x,
    fun hf t ht => continuousWithinAt_weakDual_iff.mpr fun x => hf x t ht⟩

lemma hasTVSDerivWithinAt_weakDual_iff {E : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] {f : ℝ → WeakDual ℂ E} {v : WeakDual ℂ E} {s : Set ℝ} {t : ℝ} :
    HasTVSDerivWithinAt f v s t ↔
      ∀ x : E, HasTVSDerivWithinAt (fun r : ℝ => f r x) (v x) s t := by
  unfold HasTVSDerivWithinAt
  rw [continuousWithinAt_weakDual_iff, weakDual_tendsto_iff]
  exact forall_and.symm

lemma hasTVSDerivWithinAt_complex_iff {g : ℝ → ℂ} {z : ℂ} {s : Set ℝ} {t : ℝ} :
    HasTVSDerivWithinAt g z s t ↔ HasDerivWithinAt g z s t := by
  refine ⟨fun h => ?_, fun h => ⟨h.continuousWithinAt, ?_⟩⟩
  · rw [hasDerivWithinAt_iff_tendsto_slope]
    exact h.2.congr fun r => (slope_def_module g t r).symm
  · rw [hasDerivWithinAt_iff_tendsto_slope] at h
    exact h.congr fun r => slope_def_module g t r

lemma hasTVSDerivWithinAt_pi_iff {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {v : ℝ → ι → E} {w : ι → E} {s : Set ℝ} {t : ℝ} :
    HasTVSDerivWithinAt v w s t ↔
      ∀ i : ι, HasTVSDerivWithinAt (fun r : ℝ => v r i) (w i) s t := by
  unfold HasTVSDerivWithinAt
  rw [ContinuousWithinAt, tendsto_pi_nhds, tendsto_pi_nhds]
  exact forall_and.symm

lemma hasTVSDerivWithinAt_add {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] {u₁ u₂ : ℝ → E} {v₁ v₂ : E} {s : Set ℝ} {t : ℝ}
    (h₁ : HasTVSDerivWithinAt u₁ v₁ s t) (h₂ : HasTVSDerivWithinAt u₂ v₂ s t) :
    HasTVSDerivWithinAt (fun r => u₁ r + u₂ r) (v₁ + v₂) s t :=
  ⟨h₁.1.add h₂.1, (h₁.2.add h₂.2).congr fun r => by
    rw [← smul_add, add_sub_add_comm]⟩

lemma hasTVSDerivWithinAt_sub {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] {u₁ u₂ : ℝ → E} {v₁ v₂ : E} {s : Set ℝ} {t : ℝ}
    (h₁ : HasTVSDerivWithinAt u₁ v₁ s t) (h₂ : HasTVSDerivWithinAt u₂ v₂ s t) :
    HasTVSDerivWithinAt (fun r => u₁ r - u₂ r) (v₁ - v₂) s t :=
  ⟨h₁.1.sub h₂.1, (h₁.2.sub h₂.2).congr fun r => by
    rw [← smul_sub, sub_sub_sub_comm]⟩

lemma hasTVSDerivWithinAt_const_smul {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E]
    [SMulCommClass ℝ ℂ E] [TopologicalSpace E] [ContinuousSMul ℂ E]
    (c : ℂ) {u : ℝ → E} {v : E} {s : Set ℝ} {t : ℝ}
    (h : HasTVSDerivWithinAt u v s t) :
    HasTVSDerivWithinAt (fun r => c • u r) (c • v) s t :=
  ⟨h.1.const_smul c, (h.2.const_smul c).congr fun r => by
    rw [← smul_comm, ← smul_sub]⟩

lemma hasTVSDerivWithinAt_sum {ι E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] (J : Finset ι) {u : ι → ℝ → E} {v : ι → E} {s : Set ℝ} {t : ℝ}
    (h : ∀ i ∈ J, HasTVSDerivWithinAt (u i) (v i) s t) :
    HasTVSDerivWithinAt (fun r => ∑ i ∈ J, u i r) (∑ i ∈ J, v i) s t := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨continuousWithinAt_const, ?_⟩
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : E)) (𝓝[s \ {t}] t) (𝓝 0))
  | insert a J ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact hasTVSDerivWithinAt_add (h a (Finset.mem_insert_self a J))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma hasTVSDerivWithinAt_congr {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {u₁ u₂ : ℝ → E} {v : E} {s : Set ℝ} {t : ℝ}
    (h : HasTVSDerivWithinAt u₁ v s t) (heq : EqOn u₁ u₂ s) (ht : t ∈ s) :
    HasTVSDerivWithinAt u₂ v s t := by
  refine ⟨h.1.congr (fun _ hr => (heq hr).symm) (heq ht).symm, h.2.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [heq hr.1, heq ht]

/-- Every point of `[0, T]` (`0 < T`) is a non-isolated limit point of `[0, T]`. -/
lemma nhdsWithin_Icc_diff_neBot {T t : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 T) :
    (𝓝[Icc 0 T \ {t}] t).NeBot := by
  by_cases hlt : t < T
  · have hseq : Tendsto (fun m : ℕ => t + (T - t) / ((m + 2 : ℕ) : ℝ)) atTop (𝓝 t) := by
      have h0 : Tendsto (fun m : ℕ => (T - t) / ((m + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 2))
      simpa using tendsto_const_nhds.add h0
    have hmem : ∀ m : ℕ, t + (T - t) / ((m + 2 : ℕ) : ℝ) ∈ Icc 0 T \ {t} := fun m => by
      have hden : (1 : ℝ) < ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < m + 2)
      have hpos : 0 < (T - t) / ((m + 2 : ℕ) : ℝ) := div_pos (sub_pos.mpr hlt) (by linarith)
      have hle : (T - t) / ((m + 2 : ℕ) : ℝ) ≤ T - t :=
        div_le_self (sub_nonneg.mpr hlt.le) hden.le
      exact ⟨⟨by linarith [ht.1], by linarith⟩, Set.mem_singleton_iff.not.mpr (by linarith)⟩
    exact (tendsto_inf.mpr ⟨hseq, tendsto_principal.mpr (Eventually.of_forall hmem)⟩).neBot
  · have htT : t = T := le_antisymm ht.2 (not_lt.mp hlt)
    subst htT
    have hseq : Tendsto (fun m : ℕ => t - t / ((m + 2 : ℕ) : ℝ)) atTop (𝓝 t) := by
      have h0 : Tendsto (fun m : ℕ => t / ((m + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 2))
      simpa using tendsto_const_nhds.sub h0
    have hmem : ∀ m : ℕ, t - t / ((m + 2 : ℕ) : ℝ) ∈ Icc 0 t \ {t} := fun m => by
      have hden : (1 : ℝ) < ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < m + 2)
      have hpos : 0 < t / ((m + 2 : ℕ) : ℝ) := div_pos hT (by linarith)
      have hle : t / ((m + 2 : ℕ) : ℝ) ≤ t := div_le_self hT.le hden.le
      exact ⟨⟨by linarith, by linarith⟩, Set.mem_singleton_iff.not.mpr (by linarith)⟩
    exact (tendsto_inf.mpr ⟨hseq, tendsto_principal.mpr (Eventually.of_forall hmem)⟩).neBot

lemma hasTVSDerivWithinAt_unique_Icc {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [T2Space E] {T t : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 T)
    {u : ℝ → E} {v₁ v₂ : E}
    (h₁ : HasTVSDerivWithinAt u v₁ (Icc 0 T) t) (h₂ : HasTVSDerivWithinAt u v₂ (Icc 0 T) t) :
    v₁ = v₂ :=
  have := nhdsWithin_Icc_diff_neBot hT ht
  tendsto_nhds_unique h₁.2 h₂.2

lemma hasDerivJet_unique {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [T2Space E] {T : ℝ} (hT : 0 < T) {k : ℕ} {u₁ u₂ : ℝ → E}
    {D₁ D₂ : Fin (k + 1) → ℝ → E}
    (h₁ : HasDerivJet T k u₁ D₁) (h₂ : HasDerivJet T k u₂ D₂)
    (heq : EqOn u₁ u₂ (Icc 0 T)) :
    ∀ j : Fin (k + 1), EqOn (D₁ j) (D₂ j) (Icc 0 T) := by
  intro j
  refine Fin.induction (fun t ht => (h₁.1 t ht).trans ((heq ht).trans (h₂.1 t ht).symm))
    (fun i ih t ht => ?_) j
  exact hasTVSDerivWithinAt_unique_Icc hT ht
    (hasTVSDerivWithinAt_congr (h₁.2.1 i t ht) ih ht) (h₂.2.1 i t ht)

lemma hasDerivJet_continuousOn {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {T : ℝ} {k : ℕ} {u : ℝ → E} {D : Fin (k + 1) → ℝ → E} (h : HasDerivJet T k u D)
    (j : Fin (k + 1)) : ContinuousOn (D j) (Icc 0 T) := by
  refine Fin.lastCases h.2.2 (fun i t ht => (h.2.1 i t ht).1) j

/-! ## Section 3: First-order Fréchet–Gelfand–Holmgren duality on arbitrary Fréchet spaces -/

/-- A `C^1([0, T], Ψ)` solution of `∂_t v(t) = B_t v(t)` on `[0, T]` with `v(t₀) = v₀`. -/
def IsFirstOrderSolution {Ψ : Type*} [AddCommGroup Ψ] [Module ℂ Ψ] [Module ℝ Ψ]
    [TopologicalSpace Ψ] (T : ℝ) (B : ℝ → Ψ →L[ℂ] Ψ) (t₀ : ℝ) (v₀ : Ψ) (v : ℝ → Ψ) : Prop :=
  (∀ t ∈ Icc 0 T, HasTVSDerivWithinAt v (B t (v t)) (Icc 0 T) t) ∧ v t₀ = v₀

/-- Backward differentiability `∂_{t₀}(R_{t₀}^0 v₀) = -R_{t₀}^0(B_{t₀} v₀)` on `[0, T]` for any
well-posed first-order Cauchy propagator `R` on a complex Fréchet space `Ψ`. -/
lemma firstOrder_backward_deriv {Ψ : Type*}
    [AddCommGroup Ψ] [Module ℂ Ψ] [Module ℝ Ψ] [IsScalarTower ℝ ℂ Ψ]
    [UniformSpace Ψ] [IsUniformAddGroup Ψ] [ContinuousSMul ℂ Ψ]
    [LocallyConvexSpace ℝ Ψ] [CompleteSpace Ψ] [TopologicalSpace.MetrizableSpace Ψ]
    {T : ℝ} (B : ℝ → Ψ →L[ℂ] Ψ) (R : ℝ → ℝ → Ψ →L[ℂ] Ψ)
    (hsol : ∀ t₀ ∈ Icc 0 T, ∀ v₀ : Ψ, IsFirstOrderSolution T B t₀ v₀ (fun t => R t₀ t v₀))
    (huniq : ∀ t₀ ∈ Icc 0 T, ∀ v₀ : Ψ, ∀ v₁ v₂ : ℝ → Ψ,
      IsFirstOrderSolution T B t₀ v₀ v₁ → IsFirstOrderSolution T B t₀ v₀ v₂ →
        EqOn v₁ v₂ (Icc 0 T))
    (hcont0 : ∀ v₀ : Ψ, ContinuousOn (fun s : ℝ => R s 0 v₀) (Icc 0 T))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 T) (v₀ : Ψ) :
    HasTVSDerivWithinAt (fun s : ℝ => R s 0 v₀) (-R t₀ 0 (B t₀ v₀)) (Icc 0 T) t₀ := by
  have : SMulCommClass ℝ ℂ Ψ :=
    ⟨fun r c x => by
      rw [← algebraMap_smul ℂ r x, ← algebraMap_smul ℂ r (c • x), smul_smul, mul_comm, smul_smul]⟩
  have hcomp : ∀ s ∈ Icc 0 T, ∀ r ∈ Icc 0 T, ∀ t ∈ Icc 0 T, R r t (R s r v₀) = R s t v₀ :=
    fun s hs r hr t ht =>
      huniq r hr (R s r v₀) (fun τ => R r τ (R s r v₀)) (fun τ => R s τ v₀)
        (hsol r hr (R s r v₀)) ⟨(hsol s hs v₀).1, rfl⟩ ht
  refine ⟨hcont0 v₀ t₀ ht₀, ?_⟩
  have hfwd : Tendsto (fun s : ℝ => (s - t₀)⁻¹ • (R t₀ s v₀ - v₀) - B t₀ v₀)
      (𝓝[Icc 0 T \ {t₀}] t₀) (𝓝 0) := by
    have hd2 : Tendsto (fun x : ℝ => (x - t₀)⁻¹ • (R t₀ x v₀ - v₀))
        (𝓝[Icc 0 T \ {t₀}] t₀) (𝓝 (B t₀ v₀)) := by
      simpa only [(hsol t₀ ht₀ v₀).2] using ((hsol t₀ ht₀ v₀).1 t₀ ht₀).2
    simpa using hd2.sub (tendsto_const_nhds (x := B t₀ v₀))
  have hb_cont : Tendsto (fun s : ℝ => -(R s 0 (B t₀ v₀) - R t₀ 0 (B t₀ v₀)))
      (𝓝[Icc 0 T \ {t₀}] t₀) (𝓝 0) := by
    have hc : ContinuousWithinAt (fun s : ℝ => -(R s 0 (B t₀ v₀) - R t₀ 0 (B t₀ v₀)))
        (Icc 0 T) t₀ := ((hcont0 (B t₀ v₀) t₀ ht₀).sub continuousWithinAt_const).neg
    simpa using (hc.mono sdiff_subset).tendsto
  intro U hU
  have hU0 : (fun z : Ψ => -R t₀ 0 (B t₀ v₀) + z) ⁻¹' U ∈ 𝓝 (0 : Ψ) :=
    (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨V, hV, hVV⟩ := exists_nhds_zero_half hU0
  have hVneg : (fun z : Ψ => -z) ⁻¹' V ∈ 𝓝 (0 : Ψ) :=
    continuous_neg.continuousAt.preimage_mem_nhds (by simpa using hV)
  obtain ⟨D, hD, hRD⟩ :=
    frechet_equicontinuous_of_compact isCompact_Icc (L := fun s => R s 0) hcont0 hVneg
  rw [Filter.mem_map]
  filter_upwards [self_mem_nhdsWithin, hfwd.eventually hD, hb_cont.eventually hV] with s hs h1 h2
  have hR_map : ∀ a : ℝ, ∀ x : Ψ, R s 0 (a • x) = a • R s 0 x := fun a x => by
    rw [← algebraMap_smul ℂ a x, map_smul, algebraMap_smul]
  have hid : (s - t₀)⁻¹ • (R s 0 v₀ - R t₀ 0 v₀) - (-R t₀ 0 (B t₀ v₀)) =
      -R s 0 ((s - t₀)⁻¹ • (R t₀ s v₀ - v₀) - B t₀ v₀) +
        -(R s 0 (B t₀ v₀) - R t₀ 0 (B t₀ v₀)) := by
    rw [map_sub, hR_map, map_sub, hcomp t₀ ht₀ s hs.1 0 ⟨le_rfl, ht₀.1.trans ht₀.2⟩,
      smul_sub, smul_sub]
    abel
  have hmem : (s - t₀)⁻¹ • (R s 0 v₀ - R t₀ 0 v₀) - (-R t₀ 0 (B t₀ v₀)) ∈
      (fun z : Ψ => -R t₀ 0 (B t₀ v₀) + z) ⁻¹' U := by
    rw [hid]
    exact hVV _ (hRD s hs.1 _ h1) _ h2
  simpa using hmem

/-- **Holmgren uniqueness on complex Fréchet spaces**: any weak-* differentiable solution
`g : [0, T] → WeakDual ℂ Ψ` of `∂_s g(s) = -B_s* g(s)` satisfies `g(t) = (R_t^0)* (g(0))` for all
`t ∈ [0, T]`. -/
lemma firstOrder_dual_unique {Ψ : Type*}
    [AddCommGroup Ψ] [Module ℂ Ψ] [Module ℝ Ψ] [IsScalarTower ℝ ℂ Ψ]
    [UniformSpace Ψ] [IsUniformAddGroup Ψ] [ContinuousSMul ℂ Ψ]
    [LocallyConvexSpace ℝ Ψ] [CompleteSpace Ψ] [TopologicalSpace.MetrizableSpace Ψ]
    {T : ℝ} (hT : 0 < T) (B : ℝ → Ψ →L[ℂ] Ψ) (R : ℝ → ℝ → Ψ →L[ℂ] Ψ)
    (hsol : ∀ t₀ ∈ Icc 0 T, ∀ v₀ : Ψ, IsFirstOrderSolution T B t₀ v₀ (fun t => R t₀ t v₀))
    {g : ℝ → WeakDual ℂ Ψ}
    (hg : ∀ s ∈ Icc 0 T, HasTVSDerivWithinAt g (-dualAdjoint (B s) (g s)) (Icc 0 T) s)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    g t = dualAdjoint (R t 0) (g 0) := by
  have : SMulCommClass ℝ ℂ Ψ :=
    ⟨fun r c x => by
      rw [← algebraMap_smul ℂ r x, ← algebraMap_smul ℂ r (c • x), smul_smul, mul_comm, smul_smul]⟩
  refine DFunLike.ext _ _ fun w => ?_
  let ψ : ℝ → Ψ := fun s => R t s w
  have hψ : IsFirstOrderSolution T B t w ψ := hsol t ht w
  have hg_cont : ∀ v : Ψ, ContinuousOn (fun s : ℝ => g s v) (Icc 0 T) := fun v s hs =>
    ((hasTVSDerivWithinAt_weakDual_iff.mp (hg s hs)) v).1
  let φ : ℝ → ℂ := fun s => g s (ψ s)
  have hφ_deriv : ∀ s₀ ∈ Icc 0 T, HasDerivWithinAt φ 0 (Icc 0 T) s₀ := by
    intro s₀ hs₀
    rw [hasDerivWithinAt_iff_tendsto_slope]
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨D, hD, hgD⟩ :=
      frechet_weakDual_equicontinuous isCompact_Icc hg_cont (show 0 < ε / 3 by linarith)
    have h1 : Tendsto (fun s : ℝ => (s - s₀)⁻¹ • (ψ s - ψ s₀) - B s₀ (ψ s₀))
        (𝓝[Icc 0 T \ {s₀}] s₀) (𝓝 0) := by
      simpa using (hψ.1 s₀ hs₀).2.sub (tendsto_const_nhds (x := B s₀ (ψ s₀)))
    have h2 : Tendsto (fun s : ℝ => g s (B s₀ (ψ s₀)) - g s₀ (B s₀ (ψ s₀)))
        (𝓝[Icc 0 T \ {s₀}] s₀) (𝓝 0) := by
      have hc : ContinuousWithinAt (fun s => g s (B s₀ (ψ s₀)) - g s₀ (B s₀ (ψ s₀)))
          (Icc 0 T) s₀ := (hg_cont (B s₀ (ψ s₀)) s₀ hs₀).sub continuousWithinAt_const
      simpa using (hc.mono sdiff_subset).tendsto
    have h3 : Tendsto
        (fun s : ℝ => (s - s₀)⁻¹ • (g s (ψ s₀) - g s₀ (ψ s₀)) + g s₀ (B s₀ (ψ s₀)))
        (𝓝[Icc 0 T \ {s₀}] s₀) (𝓝 0) := by
      have hd : Tendsto (fun s => (s - s₀)⁻¹ • (g s (ψ s₀) - g s₀ (ψ s₀)))
          (𝓝[Icc 0 T \ {s₀}] s₀) (𝓝 (-g s₀ (B s₀ (ψ s₀)))) :=
        ((hasTVSDerivWithinAt_weakDual_iff.mp (hg s₀ hs₀)) (ψ s₀)).2
      simpa using hd.add (tendsto_const_nhds (x := g s₀ (B s₀ (ψ s₀))))
    filter_upwards [self_mem_nhdsWithin, h1.eventually hD,
      h2.eventually (Metric.ball_mem_nhds 0 (by linarith : 0 < ε / 3)),
      h3.eventually (Metric.ball_mem_nhds 0 (by linarith : 0 < ε / 3))] with s hs e1 e2 e3
    rw [dist_zero_right, slope_def_module]
    have hg_r : ∀ a : ℝ, ∀ x : Ψ, g s (a • x) = a • g s x := fun a x => by
      change (WeakDual.toStrongDual (g s)) (a • x) = a • g s x
      rw [← algebraMap_smul ℂ a x, map_smul, algebraMap_smul]
      rfl
    have hsplit : (s - s₀)⁻¹ • (φ s - φ s₀) =
        g s ((s - s₀)⁻¹ • (ψ s - ψ s₀) - B s₀ (ψ s₀)) +
          (g s (B s₀ (ψ s₀)) - g s₀ (B s₀ (ψ s₀))) +
          ((s - s₀)⁻¹ • (g s (ψ s₀) - g s₀ (ψ s₀)) + g s₀ (B s₀ (ψ s₀))) := by
      dsimp only [φ]
      rw [map_sub, hg_r, map_sub]
      simp only [Complex.real_smul]
      ring
    rw [hsplit]
    have n1 : ‖g s ((s - s₀)⁻¹ • (ψ s - ψ s₀) - B s₀ (ψ s₀))‖ < ε / 3 := hgD s hs.1 _ e1
    have n2 : ‖g s (B s₀ (ψ s₀)) - g s₀ (B s₀ (ψ s₀))‖ < ε / 3 := by simpa using e2
    have n3 : ‖(s - s₀)⁻¹ • (g s (ψ s₀) - g s₀ (ψ s₀)) + g s₀ (B s₀ (ψ s₀))‖ < ε / 3 := by
      simpa using e3
    have ht1 := norm_add_le
      (g s ((s - s₀)⁻¹ • (ψ s - ψ s₀) - B s₀ (ψ s₀)) +
        (g s (B s₀ (ψ s₀)) - g s₀ (B s₀ (ψ s₀))))
      ((s - s₀)⁻¹ • (g s (ψ s₀) - g s₀ (ψ s₀)) + g s₀ (B s₀ (ψ s₀)))
    have ht2 := norm_add_le (g s ((s - s₀)⁻¹ • (ψ s - ψ s₀) - B s₀ (ψ s₀)))
      (g s (B s₀ (ψ s₀)) - g s₀ (B s₀ (ψ s₀)))
    linarith
  have hconst : φ t = φ 0 :=
    Convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (convex_Icc (0 : ℝ) T)
      (fun s hs => (hφ_deriv s hs).differentiableWithinAt)
      (fun s hs => by
        have hf := (hφ_deriv s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hT s hs)
        rw [hf]
        ext
        simp)
      ht ⟨le_rfl, hT.le⟩
  calc
    g t w = g t (ψ t) := by rw [hψ.2]
    _ = φ t := rfl
    _ = φ 0 := hconst
    _ = dualAdjoint (R t 0) (g 0) w := rfl

/-! ## Section 4: Companion reduction and upper-triangular weak-* `C^k` dual elimination -/

/-- The first-order companion operator `B_t : Φ^k →L[ℂ] Φ^k` associated to `P(∂_t) u = A_t u`
for a polynomial `P ∈ ℂ[X]` of degree `k = P.natDegree ≥ 1` with leading coefficient `c_k ≠ 0`:
`(B_t v)_i = v_{i+1}` for `i + 1 < k`, and `(B_t v)_{k-1} = c_k⁻¹ (A_t v_0 - ∑_{j<k} c_j v_j)`. -/
noncomputable def companionOp {Φ : Type*} [AddCommGroup Φ] [Module ℂ Φ] [TopologicalSpace Φ]
    [IsTopologicalAddGroup Φ] [ContinuousSMul ℂ Φ]
    (P : Polynomial ℂ) (hP : 1 ≤ P.natDegree) (L : Φ →L[ℂ] Φ) :
    (Fin P.natDegree → Φ) →L[ℂ] (Fin P.natDegree → Φ) :=
  ContinuousLinearMap.pi fun i : Fin P.natDegree =>
    if h : i.1 + 1 < P.natDegree then
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin P.natDegree => Φ) ⟨i.1 + 1, h⟩
    else
      (P.coeff P.natDegree)⁻¹ •
        (L.comp (ContinuousLinearMap.proj (R := ℂ)
            (φ := fun _ : Fin P.natDegree => Φ) ⟨0, lt_of_lt_of_le Nat.zero_lt_one hP⟩) -
          ∑ j : Fin P.natDegree, P.coeff j.1 •
            ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin P.natDegree => Φ) j)

lemma companionOp_apply_lt {Φ : Type*} [AddCommGroup Φ] [Module ℂ Φ] [TopologicalSpace Φ]
    [IsTopologicalAddGroup Φ] [ContinuousSMul ℂ Φ]
    (P : Polynomial ℂ) (hP : 1 ≤ P.natDegree) (L : Φ →L[ℂ] Φ)
    (v : Fin P.natDegree → Φ) {i : Fin P.natDegree} (hi : i.1 + 1 < P.natDegree) :
    companionOp P hP L v i = v ⟨i.1 + 1, hi⟩ := by
  simp [companionOp, hi]

lemma companionOp_apply_last {Φ : Type*} [AddCommGroup Φ] [Module ℂ Φ] [TopologicalSpace Φ]
    [IsTopologicalAddGroup Φ] [ContinuousSMul ℂ Φ]
    (P : Polynomial ℂ) (hP : 1 ≤ P.natDegree) (L : Φ →L[ℂ] Φ)
    (v : Fin P.natDegree → Φ) {i : Fin P.natDegree} (hi : ¬ i.1 + 1 < P.natDegree) :
    companionOp P hP L v i =
      (P.coeff P.natDegree)⁻¹ •
        (L (v ⟨0, lt_of_lt_of_le Nat.zero_lt_one hP⟩) -
          ∑ j : Fin P.natDegree, P.coeff j.1 • v j) := by
  simp [companionOp, hi]

lemma leading_coeff_ne_zero_of_pos {P : Polynomial ℂ} (hP : 1 ≤ P.natDegree) :
    P.coeff P.natDegree ≠ 0 := by
  rw [← Polynomial.leadingCoeff, Polynomial.leadingCoeff_ne_zero]
  intro h0
  rw [h0, Polynomial.natDegree_zero] at hP
  omega

/-- Equivalence between `C^k([0, T], Φ)` solutions of `P(∂_t) u(t) = A_t u(t)` with initial jet
`u₀` at `t₀` and `C^1([0, T], Φ^k)` solutions of the companion system `∂_t v = B_t v`. -/
lemma primal_to_companion {Φ : Type*} [AddCommGroup Φ] [Module ℂ Φ] [Module ℝ Φ]
    [TopologicalSpace Φ] [IsTopologicalAddGroup Φ] [ContinuousSMul ℂ Φ]
    {T : ℝ} {P : Polynomial ℂ} (hP : 1 ≤ P.natDegree) {A : ℝ → Φ →L[ℂ] Φ}
    {t₀ : ℝ} {u₀ : Fin P.natDegree → Φ} {u : ℝ → Φ} {D : Fin (P.natDegree + 1) → ℝ → Φ}
    (hsol : IsPrimalCauchySolution T P A t₀ u₀ u D) :
    IsFirstOrderSolution T (fun t => companionOp P hP (A t)) t₀ u₀
      (fun t (j : Fin P.natDegree) => D j.castSucc t) := by
  have hck : P.coeff P.natDegree ≠ 0 := leading_coeff_ne_zero_of_pos hP
  refine ⟨fun t ht => hasTVSDerivWithinAt_pi_iff.mpr fun i => ?_, funext hsol.2.2⟩
  have hd := hsol.1.2.1 i t ht
  by_cases hi : i.1 + 1 < P.natDegree
  · rw [companionOp_apply_lt P hP (A t) _ hi]
    have hidx : (⟨i.1 + 1, hi⟩ : Fin P.natDegree).castSucc = i.succ := Fin.ext rfl
    simpa only [← hidx] using hd
  · rw [companionOp_apply_last P hP (A t) _ hi]
    have hilast : i.succ = Fin.last P.natDegree := Fin.ext (by simp; omega)
    have hpde := hsol.2.1 t ht
    unfold evalPolyJet at hpde
    rw [Fin.sum_univ_castSucc] at hpde
    have h0 : (⟨0, lt_of_lt_of_le Nat.zero_lt_one hP⟩ : Fin P.natDegree).castSucc = 0 :=
      Fin.ext rfl
    have hu0 : D (⟨0, lt_of_lt_of_le Nat.zero_lt_one hP⟩ : Fin P.natDegree).castSucc t = u t := by
      rw [h0, hsol.1.1 t ht]
    have htop : D (Fin.last P.natDegree) t =
        (P.coeff P.natDegree)⁻¹ •
          (A t (u t) - ∑ j : Fin P.natDegree, P.coeff j.1 • D j.castSucc t) := by
      have hsub : P.coeff P.natDegree • D (Fin.last P.natDegree) t =
          A t (u t) - ∑ j : Fin P.natDegree, P.coeff j.1 • D j.castSucc t :=
        eq_sub_of_add_eq' (by simpa [Fin.val_last, Fin.val_castSucc] using hpde)
      rw [← hsub, inv_smul_smul₀ hck]
    have hd' : HasTVSDerivWithinAt (D i.castSucc) (D (Fin.last P.natDegree) t) (Icc 0 T) t :=
      hilast ▸ hd
    rw [htop, ← hu0] at hd'
    exact hd'

lemma companion_to_primal {Φ : Type*}
    [AddCommGroup Φ] [Module ℂ Φ] [Module ℝ Φ] [IsScalarTower ℝ ℂ Φ]
    [UniformSpace Φ] [IsUniformAddGroup Φ] [ContinuousSMul ℂ Φ]
    [LocallyConvexSpace ℝ Φ] [CompleteSpace Φ] [TopologicalSpace.MetrizableSpace Φ]
    {T : ℝ} {P : Polynomial ℂ} (hP : 1 ≤ P.natDegree) {A : ℝ → Φ →L[ℂ] Φ}
    (hA : IsStronglyContinuousFamily T A)
    {t₀ : ℝ} {u₀ : Fin P.natDegree → Φ} {v : ℝ → Fin P.natDegree → Φ}
    (hv : IsFirstOrderSolution T (fun t => companionOp P hP (A t)) t₀ u₀ v) :
    ∃ D : Fin (P.natDegree + 1) → ℝ → Φ,
      IsPrimalCauchySolution T P A t₀ u₀
        (fun t => v t ⟨0, lt_of_lt_of_le Nat.zero_lt_one hP⟩) D ∧
      ∀ j : Fin P.natDegree, ∀ t : ℝ, D j.castSucc t = v t j := by
  have hck : P.coeff P.natDegree ≠ 0 := leading_coeff_ne_zero_of_pos hP
  let i0 : Fin P.natDegree := ⟨0, lt_of_lt_of_le Nat.zero_lt_one hP⟩
  let iL : Fin P.natDegree := ⟨P.natDegree - 1, Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_one hP)
    Nat.one_pos⟩
  have hiL_not : ¬ iL.1 + 1 < P.natDegree := by dsimp [iL]; omega
  let D : Fin (P.natDegree + 1) → ℝ → Φ := fun j t =>
    if h : j.1 < P.natDegree then v t ⟨j.1, h⟩
    else companionOp P hP (A t) (v t) iL
  have hD_cast : ∀ j : Fin P.natDegree, ∀ t : ℝ, D j.castSucc t = v t j := fun j t => by
    simp [D, j.isLt]
  have hD_last : ∀ t : ℝ, D (Fin.last P.natDegree) t = companionOp P hP (A t) (v t) iL :=
    fun t => by simp [D]
  have hv_cont : ∀ j : Fin P.natDegree, ContinuousOn (fun t => v t j) (Icc 0 T) :=
    fun j t ht => ((hasTVSDerivWithinAt_pi_iff.mp (hv.1 t ht)) j).1
  have hlast_cont : ContinuousOn (D (Fin.last P.natDegree)) (Icc 0 T) := by
    have heq : D (Fin.last P.natDegree) = fun t =>
        (P.coeff P.natDegree)⁻¹ •
          (A t (v t i0) - ∑ j : Fin P.natDegree, P.coeff j.1 • v t j) := by
      funext t
      rw [hD_last, companionOp_apply_last P hP (A t) (v t) hiL_not]
    rw [heq]
    have hAv : ContinuousOn (fun t => A t (v t i0)) (Icc 0 T) :=
      frechet_apply_continuousOn isCompact_Icc hA (hv_cont i0)
    have hsum : ContinuousOn (fun t => ∑ j : Fin P.natDegree, P.coeff j.1 • v t j) (Icc 0 T) :=
      continuousOn_finsetSum Finset.univ fun j _ => (hv_cont j).const_smul (P.coeff j.1)
    exact (hAv.sub hsum).const_smul (P.coeff P.natDegree)⁻¹
  refine ⟨D, ⟨⟨fun t _ => by simp [D, lt_of_lt_of_le Nat.zero_lt_one hP],
    fun j t ht => ?_, hlast_cont⟩, fun t _ => ?_, fun j => ?_⟩, hD_cast⟩
  · have hdj := (hasTVSDerivWithinAt_pi_iff.mp (hv.1 t ht)) j
    have hfn : D j.castSucc = fun r => v r j := funext (hD_cast j)
    rw [hfn]
    by_cases hj : j.1 + 1 < P.natDegree
    · have hval : D j.succ t = companionOp P hP (A t) (v t) j := by
        rw [companionOp_apply_lt P hP (A t) (v t) hj]
        simp [D, hj]
      rwa [hval]
    · have hj_eq : j = iL := Fin.ext (by dsimp [iL]; omega)
      have hsucc : j.succ = Fin.last P.natDegree := Fin.ext (by simp; omega)
      rw [hsucc, hD_last, ← hj_eq]
      exact hdj
  · unfold evalPolyJet
    rw [Fin.sum_univ_castSucc, hD_last, companionOp_apply_last P hP (A t) (v t) hiL_not]
    simp only [Fin.val_last, hD_cast, Fin.val_castSucc, smul_inv_smul₀ hck, add_sub_cancel]
  · rw [hD_cast, hv.2]

/-- Packing a `k`-tuple of functionals `g : Fin k → WeakDual ℂ Φ` into a continuous linear
functional on the product space `Fin k → Φ`: `⟨packDual g, v⟩ = ∑ j, ⟨g j, v j⟩`. -/
noncomputable def packDual {k : ℕ} {Φ : Type*} [AddCommGroup Φ] [Module ℂ Φ] [TopologicalSpace Φ]
    (g : Fin k → WeakDual ℂ Φ) : WeakDual ℂ (Fin k → Φ) :=
  WeakDual.toStrongDual.symm
    (∑ j : Fin k, (WeakDual.toStrongDual (g j)).comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => Φ) j))

lemma packDual_apply {k : ℕ} {Φ : Type*} [AddCommGroup Φ] [Module ℂ Φ] [TopologicalSpace Φ]
    (g : Fin k → WeakDual ℂ Φ) (v : Fin k → Φ) :
    packDual g v = ∑ j : Fin k, g j (v j) := by
  change (∑ j : Fin k, (WeakDual.toStrongDual (g j)).comp
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => Φ) j)) v = _
  simp

/-- Continuous linear inclusion `singleCLM j : Φ →L[ℂ] (Fin k → Φ)` into the `j`-th coordinate. -/
noncomputable def singleCLM {k : ℕ} {Φ : Type*} [AddCommGroup Φ] [Module ℂ Φ] [TopologicalSpace Φ]
    (j : Fin k) : Φ →L[ℂ] (Fin k → Φ) :=
  ContinuousLinearMap.pi fun i : Fin k =>
    if i = j then ContinuousLinearMap.id ℂ Φ else 0

lemma singleCLM_apply {k : ℕ} {Φ : Type*} [AddCommGroup Φ] [Module ℂ Φ] [TopologicalSpace Φ]
    (j i : Fin k) (φ : Φ) :
    singleCLM j φ i = if i = j then φ else 0 := by
  by_cases h : i = j <;> simp [singleCLM, h]

/-- Unpacking `G : WeakDual ℂ (Fin k → Φ)` into its coordinate functionals in `WeakDual ℂ Φ`. -/
noncomputable def unpackDual {k : ℕ} {Φ : Type*} [AddCommGroup Φ] [Module ℂ Φ] [TopologicalSpace Φ]
    (G : WeakDual ℂ (Fin k → Φ)) (j : Fin k) : WeakDual ℂ Φ :=
  WeakDual.toStrongDual.symm ((WeakDual.toStrongDual G).comp (singleCLM j))

lemma unpackDual_apply {k : ℕ} {Φ : Type*} [AddCommGroup Φ] [Module ℂ Φ] [TopologicalSpace Φ]
    (G : WeakDual ℂ (Fin k → Φ)) (j : Fin k) (φ : Φ) :
    unpackDual G j φ = G (singleCLM j φ) :=
  rfl

lemma unpackDual_packDual {k : ℕ} {Φ : Type*} [AddCommGroup Φ] [Module ℂ Φ] [TopologicalSpace Φ]
    (g : Fin k → WeakDual ℂ Φ) (j : Fin k) :
    unpackDual (packDual g) j = g j := by
  refine DFunLike.ext _ _ fun φ => ?_
  rw [unpackDual_apply, packDual_apply,
    Finset.sum_eq_single j (fun i _ hij => by
      rw [singleCLM_apply, if_neg hij]
      exact map_zero (WeakDual.toStrongDual (g i)))
      (fun hj => (hj (Finset.mem_univ j)).elim),
    singleCLM_apply, if_pos rfl]

lemma packDual_unpackDual {k : ℕ} {Φ : Type*} [AddCommGroup Φ] [Module ℂ Φ] [TopologicalSpace Φ]
    [IsTopologicalAddGroup Φ] (G : WeakDual ℂ (Fin k → Φ)) :
    packDual (unpackDual G) = G := by
  refine DFunLike.ext _ _ fun v => ?_
  rw [packDual_apply]
  have hv : v = ∑ j : Fin k, singleCLM j (v j) := by
    ext i
    simp [Finset.sum_apply, singleCLM_apply]
  conv_rhs => rw [hv]
  change (∑ j : Fin k, (WeakDual.toStrongDual G) (singleCLM j (v j))) =
    (WeakDual.toStrongDual G) (∑ j : Fin k, singleCLM j (v j))
  rw [map_sum]

/-- Explicit coordinate formula for `-B_t* G` on `WeakDual ℂ (Fin k → Φ)`: with `g = unpackDual G`
and `f = c_k⁻¹ • g_{k-1}`, coordinate `0` is `c_0 • f - A_t* f` and coordinate `j` (`j ≥ 1`) is
`c_j • f - g_{j-1}`. -/
lemma unpackDual_neg_companion {Φ : Type*} [AddCommGroup Φ] [Module ℂ Φ] [TopologicalSpace Φ]
    [IsTopologicalAddGroup Φ] [ContinuousSMul ℂ Φ]
    (P : Polynomial ℂ) (hP : 1 ≤ P.natDegree) (L : Φ →L[ℂ] Φ)
    (G : WeakDual ℂ (Fin P.natDegree → Φ)) (j : Fin P.natDegree) :
    let iL : Fin P.natDegree := ⟨P.natDegree - 1,
      Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_one hP) Nat.one_pos⟩
    let f : WeakDual ℂ Φ := (P.coeff P.natDegree)⁻¹ • unpackDual G iL
    unpackDual (-dualAdjoint (companionOp P hP L) G) j =
      if _ : j.1 = 0 then
        P.coeff 0 • f - dualAdjoint L f
      else
        P.coeff j.1 • f - unpackDual G ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) j.isLt⟩ := by
  intro iL f
  have hiL_not : ¬ iL.1 + 1 < P.natDegree := by dsimp [iL]; omega
  refine DFunLike.ext _ _ fun φ => ?_
  have hG : G = packDual (unpackDual G) := (packDual_unpackDual G).symm
  change -G (companionOp P hP L (singleCLM j φ)) = _
  conv_lhs => rw [hG]
  rw [packDual_apply]
  have hterm : ∀ i : Fin P.natDegree,
      unpackDual G i (companionOp P hP L (singleCLM j φ) i) =
        if hi : i.1 + 1 < P.natDegree then
          (if i.1 + 1 = j.1 then unpackDual G i φ else 0)
        else
          (if j.1 = 0 then f (L φ) - P.coeff 0 * f φ else -(P.coeff j.1 * f φ)) := by
    intro i
    by_cases hi : i.1 + 1 < P.natDegree
    · rw [dif_pos hi, companionOp_apply_lt P hP L _ hi, singleCLM_apply]
      by_cases hij : (⟨i.1 + 1, hi⟩ : Fin P.natDegree) = j
      · have hv : i.1 + 1 = j.1 := congr_arg Fin.val hij
        rw [if_pos hij, if_pos hv]
      · have hv : i.1 + 1 ≠ j.1 := fun h => hij (Fin.ext h)
        simp [hij, hv]
    · have hi_eq : i = iL := Fin.ext (by dsimp [iL]; omega)
      rw [dif_neg hi, companionOp_apply_last P hP L _ hi, hi_eq]
      have hsum_s : (∑ r : Fin P.natDegree, P.coeff r.1 • singleCLM j φ r) =
          P.coeff j.1 • φ := by
        simp [singleCLM_apply]
      rw [hsum_s]
      have hmap : ∀ x : Φ, unpackDual G iL ((P.coeff P.natDegree)⁻¹ • x) = f x := fun x => by
        change (WeakDual.toStrongDual (unpackDual G iL)) ((P.coeff P.natDegree)⁻¹ • x) =
          (P.coeff P.natDegree)⁻¹ * unpackDual G iL x
        rw [map_smul, smul_eq_mul]
        rfl
      rw [hmap]
      by_cases hj0 : j.1 = 0
      · have hj_eq : (⟨0, lt_of_lt_of_le Nat.zero_lt_one hP⟩ : Fin P.natDegree) = j :=
          Fin.ext hj0.symm
        rw [if_pos hj0, singleCLM_apply, if_pos hj_eq]
        have hflin : f (L φ - P.coeff j.1 • φ) = f (L φ) - P.coeff j.1 * f φ := by
          have h1 : f (L φ - P.coeff j.1 • φ) = f (L φ) - f (P.coeff j.1 • φ) :=
            map_sub (WeakDual.toStrongDual f) (L φ) (P.coeff j.1 • φ)
          have h2 : f (P.coeff j.1 • φ) = P.coeff j.1 * f φ :=
            map_smul (WeakDual.toStrongDual f) (P.coeff j.1) φ
          rw [h1, h2]
        rw [hflin, hj0]
      · have hj_ne : (⟨0, lt_of_lt_of_le Nat.zero_lt_one hP⟩ : Fin P.natDegree) ≠ j :=
          fun h => hj0 (congr_arg Fin.val h).symm
        rw [if_neg hj0, singleCLM_apply, if_neg hj_ne, map_zero, zero_sub]
        change (WeakDual.toStrongDual f) (-(P.coeff j.1 • φ)) = -(P.coeff j.1 * f φ)
        rw [map_neg, map_smul, smul_eq_mul]
        rfl
  simp_rw [hterm]
  have hsplit : ∀ i : Fin P.natDegree, (i.1 + 1 < P.natDegree ↔ i ≠ iL) := fun i => by
    refine ⟨fun h he => hiL_not (he ▸ h), fun h => ?_⟩
    have : i.1 ≠ P.natDegree - 1 := fun hv => h (Fin.ext hv)
    have := i.isLt
    omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ iL), dif_neg hiL_not]
  by_cases hj0 : j.1 = 0
  · have herase : ∑ i ∈ Finset.univ.erase iL,
        (if hi : i.1 + 1 < P.natDegree then
          if i.1 + 1 = j.1 then unpackDual G i φ else 0
        else if j.1 = 0 then f (L φ) - P.coeff 0 * f φ else -(P.coeff j.1 * f φ)) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [dif_pos ((hsplit i).mpr (Finset.ne_of_mem_erase hi)), if_neg (by omega)]
    rw [herase, add_zero, if_pos hj0, dif_pos hj0]
    change -(f (L φ) - P.coeff 0 * f φ) = P.coeff 0 * f φ - f (L φ)
    ring
  · let jp : Fin P.natDegree := ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) j.isLt⟩
    have hjp_lt : jp.1 + 1 < P.natDegree := by
      have : jp.1 + 1 = j.1 := by dsimp [jp]; omega
      rw [this]; exact j.isLt
    have hjp_mem : jp ∈ Finset.univ.erase iL :=
      Finset.mem_erase.mpr ⟨(hsplit jp).mp hjp_lt, Finset.mem_univ jp⟩
    have herase : ∑ i ∈ Finset.univ.erase iL,
        (if hi : i.1 + 1 < P.natDegree then
          if i.1 + 1 = j.1 then unpackDual G i φ else 0
        else if j.1 = 0 then f (L φ) - P.coeff 0 * f φ else -(P.coeff j.1 * f φ)) =
        unpackDual G jp φ := by
      rw [← Finset.add_sum_erase _ _ hjp_mem, dif_pos hjp_lt,
        if_pos (by dsimp [jp]; omega)]
      have hrest : ∑ i ∈ (Finset.univ.erase iL).erase jp,
          (if hi : i.1 + 1 < P.natDegree then
            if i.1 + 1 = j.1 then unpackDual G i φ else 0
          else if j.1 = 0 then f (L φ) - P.coeff 0 * f φ else -(P.coeff j.1 * f φ)) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have hne_jp : i ≠ jp := Finset.ne_of_mem_erase hi
          have hne_iL : i ≠ iL := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
          rw [dif_pos ((hsplit i).mpr hne_iL), if_neg]
          intro heq
          exact hne_jp (Fin.ext (by dsimp [jp]; omega))
      rw [hrest, add_zero]
    rw [herase, if_neg hj0, dif_neg hj0]
    change -(-(P.coeff j.1 * f φ) + unpackDual G jp φ) = P.coeff j.1 * f φ - unpackDual G jp φ
    ring

/-- Weak-* continuous linear map converting dual Cauchy data `f₀ = (f(0), ..., ∂_t^{k-1} f(0))`
into companion dual initial data `g₀ j = ∑_{r=0}^{k-1-j} (-1)^r P.coeff (j + 1 + r) • f₀ r`. -/
noncomputable def initToCompanion {Φ : Type*} [AddCommGroup Φ] [Module ℂ Φ] [TopologicalSpace Φ]
    (P : Polynomial ℂ) :
    (Fin P.natDegree → WeakDual ℂ Φ) →L[ℂ] (Fin P.natDegree → WeakDual ℂ Φ) :=
  ContinuousLinearMap.pi fun j : Fin P.natDegree =>
    ∑ r : Fin P.natDegree,
      if j.1 + 1 + r.1 ≤ P.natDegree then
        ((-1 : ℂ) ^ r.1 * P.coeff (j.1 + 1 + r.1)) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin P.natDegree => WeakDual ℂ Φ) r
      else 0

lemma initToCompanion_apply {Φ : Type*} [AddCommGroup Φ] [Module ℂ Φ] [TopologicalSpace Φ]
    (P : Polynomial ℂ) (f₀ : Fin P.natDegree → WeakDual ℂ Φ) (j : Fin P.natDegree) :
    initToCompanion P f₀ j =
      ∑ r : Fin P.natDegree,
        if j.1 + 1 + r.1 ≤ P.natDegree then
          ((-1 : ℂ) ^ r.1 * P.coeff (j.1 + 1 + r.1)) • f₀ r
        else 0 := by
  unfold initToCompanion
  rw [ContinuousLinearMap.pi_apply, sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases h : j.1 + 1 + r.1 ≤ P.natDegree <;> simp [h]

/-- Recursive recovery of the weak-* derivative jet `F : Fin (k + 1) → ℝ → WeakDual ℂ Φ` (up to
order `k - 1`) from a companion dual trajectory `g : ℝ → Fin k → WeakDual ℂ Φ`:
`F 0 = c_k⁻¹ g_{k-1}` and `F d = (-1)^d c_k⁻¹ (g_{k-1-d} - ∑_{q<d} (-1)^q c_{k-d+q} F q)`. -/
noncomputable def recoverJetAux {Φ : Type*} [AddCommGroup Φ] [Module ℂ Φ] [TopologicalSpace Φ]
    (P : Polynomial ℂ) (g : ℝ → Fin P.natDegree → WeakDual ℂ Φ) :
    (d : ℕ) → d < P.natDegree → ℝ → WeakDual ℂ Φ
  | 0, hd, t =>
      (P.coeff P.natDegree)⁻¹ •
        g t ⟨P.natDegree - 1, Nat.sub_lt (Nat.zero_lt_of_lt hd) Nat.one_pos⟩
  | d + 1, hd, t =>
      ((-1 : ℂ) ^ (d + 1) * (P.coeff P.natDegree)⁻¹) •
        (g t ⟨P.natDegree - 1 - (d + 1), by omega⟩ -
          ∑ q : Fin (d + 1),
            ((-1 : ℂ) ^ q.1 * P.coeff (P.natDegree - (d + 1) + q.1)) •
              recoverJetAux P g q.1 (Nat.lt_trans q.isLt hd) t)

/-- At `t = 0`, `recoverJetAux P g d hd 0 = f₀ ⟨d, hd⟩` whenever `g 0 = initToCompanion P f₀`. -/
lemma recoverJetAux_init {Φ : Type*} [AddCommGroup Φ] [Module ℂ Φ] [TopologicalSpace Φ]
    {P : Polynomial ℂ} (hP : 1 ≤ P.natDegree)
    (g : ℝ → Fin P.natDegree → WeakDual ℂ Φ) (f₀ : Fin P.natDegree → WeakDual ℂ Φ)
    (hg0 : g 0 = initToCompanion P f₀) :
    ∀ (d : ℕ) (hd : d < P.natDegree), recoverJetAux P g d hd 0 = f₀ ⟨d, hd⟩ := by
  have hck : P.coeff P.natDegree ≠ 0 := leading_coeff_ne_zero_of_pos hP
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd
    cases d with
    | zero =>
      simp only [recoverJetAux, hg0, initToCompanion_apply]
      let r0 : Fin P.natDegree := ⟨0, hd⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r0)]
      have hrest : ∑ r ∈ Finset.univ.erase r0,
          (if (P.natDegree - 1) + 1 + r.1 ≤ P.natDegree then
            ((-1 : ℂ) ^ r.1 * P.coeff ((P.natDegree - 1) + 1 + r.1)) • f₀ r
          else 0) = 0 :=
        Finset.sum_eq_zero fun r hr => by
          have hne : r.1 ≠ 0 := fun h => (Finset.ne_of_mem_erase hr) (Fin.ext h)
          rw [if_neg (by omega)]
      have htop : (P.natDegree - 1) + 1 + r0.1 = P.natDegree := by dsimp [r0]; omega
      rw [hrest, add_zero, htop, if_pos le_rfl]
      simp only [r0, pow_zero, one_mul, inv_smul_smul₀ hck]
    | succ m =>
      simp only [recoverJetAux, hg0]
      have hih : ∀ q : Fin (m + 1),
          recoverJetAux P g q.1 (Nat.lt_trans q.isLt hd) 0 =
            f₀ ⟨q.1, Nat.lt_trans q.isLt hd⟩ :=
        fun q => ih q.1 q.isLt (Nat.lt_trans q.isLt hd)
      simp_rw [hih]
      refine DFunLike.ext _ _ fun φ => ?_
      have hsub : (initToCompanion P f₀ ⟨P.natDegree - 1 - (m + 1), by omega⟩) φ -
          (∑ q : Fin (m + 1),
            ((-1 : ℂ) ^ q.1 * P.coeff (P.natDegree - (m + 1) + q.1)) •
              f₀ ⟨q.1, Nat.lt_trans q.isLt hd⟩) φ =
          ((-1 : ℂ) ^ (m + 1) * P.coeff P.natDegree) * f₀ ⟨m + 1, hd⟩ φ := by
        rw [initToCompanion_apply]
        have hidx : P.natDegree - 1 - (m + 1) + 1 = P.natDegree - (m + 1) := by omega
        simp only [hidx]
        have hcond : ∀ r : Fin P.natDegree,
            (P.natDegree - (m + 1) + r.1 ≤ P.natDegree ↔ r.1 ≤ m + 1) := fun _ => by omega
        let S1 : Finset (Fin P.natDegree) := Finset.univ.filter (fun r => r.1 ≤ m + 1)
        let S0 : Finset (Fin P.natDegree) := Finset.univ.filter (fun r => r.1 < m + 1)
        let rm : Fin P.natDegree := ⟨m + 1, hd⟩
        have hrm_mem : rm ∈ S1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
        have hS_eq : S1.erase rm = S0 := by
          ext r
          simp only [S1, S0, rm, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun ⟨hne, hle⟩ => Nat.lt_of_le_of_ne hle fun hv => hne (Fin.ext hv),
            fun hlt => ⟨fun he => Nat.ne_of_lt hlt (congr_arg Fin.val he), Nat.le_of_lt hlt⟩⟩
        have h1 : (∑ r : Fin P.natDegree,
            if P.natDegree - (m + 1) + r.1 ≤ P.natDegree then
              ((-1 : ℂ) ^ r.1 * P.coeff (P.natDegree - (m + 1) + r.1)) • f₀ r
            else 0) φ =
            ∑ r ∈ S1, ((-1 : ℂ) ^ r.1 * P.coeff (P.natDegree - (m + 1) + r.1)) * f₀ r φ := by
          rw [weakDual_sum_apply]
          simp_rw [hcond]
          have hite : ∀ r : Fin P.natDegree,
              (if r.1 ≤ m + 1 then
                ((-1 : ℂ) ^ r.1 * P.coeff (P.natDegree - (m + 1) + r.1)) • f₀ r
              else 0) φ =
              if r.1 ≤ m + 1 then
                ((-1 : ℂ) ^ r.1 * P.coeff (P.natDegree - (m + 1) + r.1)) * f₀ r φ
              else 0 := fun r => by
            by_cases hr : r.1 ≤ m + 1 <;> simp [hr, weakDual_smul_apply, weakDual_zero_apply]
          simp_rw [hite]
          rw [← Finset.sum_filter]
        rw [h1, ← Finset.add_sum_erase _ _ hrm_mem, hS_eq]
        have h2 : (∑ q : Fin (m + 1),
            ((-1 : ℂ) ^ q.1 * P.coeff (P.natDegree - (m + 1) + q.1)) •
              f₀ ⟨q.1, Nat.lt_trans q.isLt hd⟩) φ =
            ∑ r ∈ S0, ((-1 : ℂ) ^ r.1 * P.coeff (P.natDegree - (m + 1) + r.1)) * f₀ r φ := by
          rw [weakDual_sum_apply]
          simp_rw [weakDual_smul_apply]
          refine Finset.sum_bij (fun q _ => (⟨q.1, Nat.lt_trans q.isLt hd⟩ : Fin P.natDegree))
            (fun q _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.isLt⟩)
            (fun _ _ _ _ h => Fin.ext (by simpa using congr_arg Fin.val h))
            (fun r hr => ⟨⟨r.1, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
        rw [h2, add_sub_cancel_right]
        have htop : P.natDegree - (m + 1) + rm.1 = P.natDegree := by dsimp [rm]; omega
        rw [htop]
      rw [weakDual_smul_apply, weakDual_sub_apply, hsub]
      have hsign : (-1 : ℂ) ^ (m + 1) * (-1 : ℂ) ^ (m + 1) = 1 := by
        rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
      calc
        (-1 : ℂ) ^ (m + 1) * (P.coeff P.natDegree)⁻¹ *
            ((-1 : ℂ) ^ (m + 1) * P.coeff P.natDegree * f₀ ⟨m + 1, hd⟩ φ)
            = ((-1 : ℂ) ^ (m + 1) * (-1 : ℂ) ^ (m + 1)) *
                ((P.coeff P.natDegree)⁻¹ * P.coeff P.natDegree) * f₀ ⟨m + 1, hd⟩ φ := by ring
        _ = f₀ ⟨m + 1, hd⟩ φ := by rw [hsign, inv_mul_cancel₀ hck, one_mul, one_mul]

/-- Full weak-* `C^k([0, T], WeakDual ℂ Φ)` derivative jet `recoverJet P A g` built from a
solution `g` of the first-order companion dual system, bootstrapping automatically from `C^1` to
`C^k` without any differentiability assumption on `t ↦ A t`. -/
noncomputable def recoverJet {Φ : Type*} [AddCommGroup Φ] [Module ℂ Φ] [TopologicalSpace Φ]
    (P : Polynomial ℂ) (hP : 1 ≤ P.natDegree) (A : ℝ → Φ →L[ℂ] Φ)
    (g : ℝ → Fin P.natDegree → WeakDual ℂ Φ) :
    Fin (P.natDegree + 1) → ℝ → WeakDual ℂ Φ := fun j t =>
  if hj : j.1 < P.natDegree then
    recoverJetAux P g j.1 hj t
  else
    ((-1 : ℂ) ^ P.natDegree * (P.coeff P.natDegree)⁻¹) •
      (dualAdjoint (A t) (recoverJetAux P g 0 (lt_of_lt_of_le Nat.zero_lt_one hP) t) -
        ∑ q : Fin P.natDegree,
          ((-1 : ℂ) ^ q.1 * P.coeff q.1) • recoverJetAux P g q.1 q.isLt t)

/-- **Automatic weak-* `C^k` bootstrap**: every weak-* differentiable solution `g` of the
companion dual system on `[0, T]` with `g 0 = initToCompanion P f₀` produces a weak-*
`C^k([0, T], WeakDual ℂ Φ)` solution `f = c_k⁻¹ g_{k-1}` of the dual Cauchy problem
`P(-∂_t) f(t) = A_t* f(t)`, `(∂_t^j f)(0) = f₀ j` (`0 ≤ j < k`). -/
lemma companionDual_to_dualSolution {Φ : Type*}
    [AddCommGroup Φ] [Module ℂ Φ] [Module ℝ Φ] [IsScalarTower ℝ ℂ Φ]
    [UniformSpace Φ] [IsUniformAddGroup Φ] [ContinuousSMul ℂ Φ]
    [LocallyConvexSpace ℝ Φ] [CompleteSpace Φ] [TopologicalSpace.MetrizableSpace Φ]
    {T : ℝ} {P : Polynomial ℂ} (hP : 1 ≤ P.natDegree)
    {A : ℝ → Φ →L[ℂ] Φ} (hA : IsStronglyContinuousFamily T A)
    {f₀ : Fin P.natDegree → WeakDual ℂ Φ} {g : ℝ → Fin P.natDegree → WeakDual ℂ Φ}
    (hg_0 : ∀ t ∈ Icc 0 T,
      HasTVSDerivWithinAt (fun s => g s ⟨0, lt_of_lt_of_le Nat.zero_lt_one hP⟩)
        (P.coeff 0 • ((P.coeff P.natDegree)⁻¹ •
            g t ⟨P.natDegree - 1,
              Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_one hP) Nat.one_pos⟩) -
          dualAdjoint (A t) ((P.coeff P.natDegree)⁻¹ •
            g t ⟨P.natDegree - 1,
              Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_one hP) Nat.one_pos⟩))
        (Icc 0 T) t)
    (hg_step : ∀ (j : Fin P.natDegree) (_ : j.1 ≠ 0), ∀ t ∈ Icc 0 T,
      HasTVSDerivWithinAt (fun s => g s j)
        (P.coeff j.1 • ((P.coeff P.natDegree)⁻¹ •
            g t ⟨P.natDegree - 1,
              Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_one hP) Nat.one_pos⟩) -
          g t ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) j.isLt⟩)
        (Icc 0 T) t)
    (hg_init : g 0 = initToCompanion P f₀) :
    IsDualCauchySolution T P A f₀
      (fun t => recoverJetAux P g 0 (lt_of_lt_of_le Nat.zero_lt_one hP) t)
      (recoverJet P hP A g) := by
  have : SMulCommClass ℝ ℂ (WeakDual ℂ Φ) := weakDual_smulComm
  have hck : P.coeff P.natDegree ≠ 0 := leading_coeff_ne_zero_of_pos hP
  have hk0 : 0 < P.natDegree := lt_of_lt_of_le Nat.zero_lt_one hP
  let F := recoverJet P hP A g
  let f : ℝ → WeakDual ℂ Φ := fun t => recoverJetAux P g 0 hk0 t
  have hF_lt : ∀ (d : ℕ) (hd : d < P.natDegree) (t : ℝ),
      F ⟨d, Nat.lt_succ_of_lt hd⟩ t = recoverJetAux P g d hd t :=
    fun d hd t => by simp [F, recoverJet, hd]
  have hF_last : ∀ t : ℝ, F (Fin.last P.natDegree) t =
      ((-1 : ℂ) ^ P.natDegree * (P.coeff P.natDegree)⁻¹) •
        (dualAdjoint (A t) (f t) -
          ∑ q : Fin P.natDegree,
            ((-1 : ℂ) ^ q.1 * P.coeff q.1) • recoverJetAux P g q.1 q.isLt t) :=
    fun t => by simp [F, f, recoverJet]
  have hstep_deriv : ∀ (d : ℕ) (hd : d < P.natDegree), ∀ t ∈ Icc 0 T,
      HasTVSDerivWithinAt (recoverJetAux P g d hd)
        (F ⟨d + 1, Nat.succ_lt_succ hd⟩ t) (Icc 0 T) t := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro hd t ht
      cases d with
      | zero =>
        have hfun0 : recoverJetAux P g 0 hd =
            fun s => (P.coeff P.natDegree)⁻¹ •
              g s ⟨P.natDegree - 1, Nat.sub_lt hk0 Nat.one_pos⟩ :=
          funext fun s => by simp [recoverJetAux]
        rw [hfun0]
        by_cases hk1 : P.natDegree = 1
        · have hidx : (⟨P.natDegree - 1, Nat.sub_lt hk0 Nat.one_pos⟩ : Fin P.natDegree) =
              ⟨0, hk0⟩ := Fin.ext (by simp [hk1])
          have hd0 := hasTVSDerivWithinAt_const_smul (P.coeff P.natDegree)⁻¹ (hg_0 t ht)
          simp_rw [hidx]
          have hlast : (⟨1, Nat.succ_lt_succ hd⟩ : Fin (P.natDegree + 1)) =
              Fin.last P.natDegree := Fin.ext (by simp [hk1])
          rw [hlast, hF_last]
          convert hd0 using 1
          refine DFunLike.ext _ _ fun φ => ?_
          have hsum1 : (∑ q : Fin P.natDegree,
              ((-1 : ℂ) ^ q.1 * P.coeff q.1) • recoverJetAux P g q.1 q.isLt t) φ =
              P.coeff 0 * f t φ := by
            have huniq_q : ∀ q : Fin P.natDegree, q = ⟨0, hk0⟩ := fun q => Fin.ext (by omega)
            rw [Finset.sum_eq_single ⟨0, hk0⟩ (fun q _ hne => absurd (huniq_q q) hne)
              (fun h => absurd (Finset.mem_univ _) h)]
            simp [f, weakDual_smul_apply]
          have hf_eq : (P.coeff P.natDegree)⁻¹ •
              g t ⟨P.natDegree - 1, Nat.sub_lt hk0 Nat.one_pos⟩ = f t := by
            simp only [f, recoverJetAux]
          rw [weakDual_smul_apply, weakDual_sub_apply, hsum1,
            weakDual_smul_apply, weakDual_sub_apply, weakDual_smul_apply,
            dualAdjoint_apply, dualAdjoint_apply, hf_eq, hk1]
          ring
        · have h1lt : 1 < P.natDegree := by omega
          have hne0 : (⟨P.natDegree - 1, Nat.sub_lt hk0 Nat.one_pos⟩ : Fin P.natDegree).1 ≠ 0 := by
            simp; omega
          have hds := hasTVSDerivWithinAt_const_smul (P.coeff P.natDegree)⁻¹
            (hg_step ⟨P.natDegree - 1, Nat.sub_lt hk0 Nat.one_pos⟩ hne0 t ht)
          rw [hF_lt 1 h1lt t]
          convert hds using 1
          refine DFunLike.ext _ _ fun φ => ?_
          have hf_eq : (P.coeff P.natDegree)⁻¹ •
              g t ⟨P.natDegree - 1, Nat.sub_lt hk0 Nat.one_pos⟩ = f t := by
            simp only [f, recoverJetAux]
          simp only [recoverJetAux]
          rw [weakDual_smul_apply, weakDual_sub_apply, Fin.sum_univ_one,
            weakDual_smul_apply, weakDual_smul_apply, weakDual_sub_apply,
            weakDual_smul_apply, hf_eq]
          simp only [Fin.val_zero, pow_zero, one_mul, Nat.zero_add, Nat.add_zero, pow_one, f]
          ring
      | succ m =>
        have hsum_d : HasTVSDerivWithinAt
            (fun s => ∑ q : Fin (m + 1),
              ((-1 : ℂ) ^ q.1 * P.coeff (P.natDegree - (m + 1) + q.1)) •
                recoverJetAux P g q.1 (Nat.lt_trans q.isLt hd) s)
            (∑ q : Fin (m + 1),
              ((-1 : ℂ) ^ q.1 * P.coeff (P.natDegree - (m + 1) + q.1)) •
                recoverJetAux P g (q.1 + 1) (by omega) t) (Icc 0 T) t :=
          hasTVSDerivWithinAt_sum Finset.univ fun q _ => by
            have hq := ih q.1 q.isLt (Nat.lt_trans q.isLt hd) t ht
            rw [hF_lt (q.1 + 1) (by omega) t] at hq
            exact hasTVSDerivWithinAt_const_smul _ hq
        by_cases htop : m + 2 < P.natDegree
        · let jm : Fin P.natDegree := ⟨P.natDegree - 1 - (m + 1), by omega⟩
          have hjm_ne : jm.1 ≠ 0 := by dsimp [jm]; omega
          have hdg := hg_step jm hjm_ne t ht
          have htot := hasTVSDerivWithinAt_const_smul (E := WeakDual ℂ Φ)
            ((-1 : ℂ) ^ (m + 1) * (P.coeff P.natDegree)⁻¹)
            (hasTVSDerivWithinAt_sub hdg hsum_d)
          have hfun1 : recoverJetAux P g (m + 1) hd =
              fun s => ((-1 : ℂ) ^ (m + 1) * (P.coeff P.natDegree)⁻¹) •
                (g s jm - ∑ q : Fin (m + 1),
                  ((-1 : ℂ) ^ q.1 * P.coeff (P.natDegree - (m + 1) + q.1)) •
                    recoverJetAux P g q.1 (Nat.lt_trans q.isLt hd) s) :=
            funext fun s => by simp [recoverJetAux, jm]
          rw [hfun1, hF_lt (m + 2) htop t]
          convert htot using 1
          refine DFunLike.ext _ _ fun φ => ?_
          have hsum_shift : (∑ q : Fin (m + 2),
              ((-1 : ℂ) ^ q.1 * P.coeff (P.natDegree - (m + 2) + q.1)) •
                recoverJetAux P g q.1 (Nat.lt_trans q.isLt htop) t) φ =
              P.coeff jm.1 * f t φ -
                (∑ q : Fin (m + 1),
                  ((-1 : ℂ) ^ q.1 * P.coeff (P.natDegree - (m + 1) + q.1)) •
                    recoverJetAux P g (q.1 + 1) (by omega) t) φ := by
            rw [Fin.sum_univ_succ]
            have hc0 : P.natDegree - (m + 2) + 0 = jm.1 := by dsimp [jm]; omega
            have hcs : ∀ q : Fin (m + 1),
                P.natDegree - (m + 2) + (q.1 + 1) = P.natDegree - (m + 1) + q.1 :=
              fun _ => by omega
            rw [weakDual_add_apply, weakDual_smul_apply, weakDual_sum_apply, weakDual_sum_apply]
            simp_rw [weakDual_smul_apply]
            change ((-1 : ℂ) ^ 0 * P.coeff (P.natDegree - (m + 2) + 0)) * f t φ +
                ∑ q : Fin (m + 1),
                  ((-1 : ℂ) ^ (q.1 + 1) * P.coeff (P.natDegree - (m + 2) + (q.1 + 1))) *
                    recoverJetAux P g (q.1 + 1) (by omega) t φ =
              P.coeff jm.1 * f t φ -
                ∑ q : Fin (m + 1),
                  ((-1 : ℂ) ^ q.1 * P.coeff (P.natDegree - (m + 1) + q.1)) *
                    recoverJetAux P g (q.1 + 1) (by omega) t φ
            simp_rw [hc0, hcs, pow_zero, one_mul, pow_succ, mul_neg_one, neg_mul,
              Finset.sum_neg_distrib, sub_eq_add_neg]
          have hjm_pred : (⟨jm.1 - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) jm.isLt⟩ :
              Fin P.natDegree) = ⟨P.natDegree - 1 - (m + 2), by omega⟩ :=
            Fin.ext (by dsimp [jm]; omega)
          have hf_eq : (P.coeff P.natDegree)⁻¹ •
              g t ⟨P.natDegree - 1, Nat.sub_lt hk0 Nat.one_pos⟩ = f t := by
            simp only [f, recoverJetAux]
          have hlhs_m : recoverJetAux P g (m + 2) htop t φ =
              ((-1 : ℂ) ^ (m + 2) * (P.coeff P.natDegree)⁻¹) *
                (g t ⟨P.natDegree - 1 - (m + 2), by omega⟩ φ -
                  (∑ q : Fin (m + 2),
                    ((-1 : ℂ) ^ q.1 * P.coeff (P.natDegree - (m + 2) + q.1)) •
                      recoverJetAux P g q.1 (Nat.lt_trans q.isLt htop) t) φ) := by
            rw [recoverJetAux, weakDual_smul_apply, weakDual_sub_apply]
          rw [hlhs_m, weakDual_smul_apply, weakDual_sub_apply, weakDual_sub_apply,
            weakDual_smul_apply, hf_eq, hsum_shift, hjm_pred, pow_succ (-1 : ℂ) (m + 1)]
          ring
        · have hmk : m + 2 = P.natDegree := by omega
          have hidx0 : (⟨P.natDegree - 1 - (m + 1), by omega⟩ : Fin P.natDegree) = ⟨0, hk0⟩ :=
            Fin.ext (by simp; omega)
          have htot := hasTVSDerivWithinAt_const_smul (E := WeakDual ℂ Φ)
            ((-1 : ℂ) ^ (m + 1) * (P.coeff P.natDegree)⁻¹)
            (hasTVSDerivWithinAt_sub (by simpa [hidx0] using hg_0 t ht) hsum_d)
          have hlast : (⟨m + 2, Nat.succ_lt_succ hd⟩ : Fin (P.natDegree + 1)) =
              Fin.last P.natDegree := Fin.ext (by simp [hmk])
          have hfun2 : recoverJetAux P g (m + 1) hd =
              fun s => ((-1 : ℂ) ^ (m + 1) * (P.coeff P.natDegree)⁻¹) •
                (g s ⟨0, hk0⟩ - ∑ q : Fin (m + 1),
                  ((-1 : ℂ) ^ q.1 * P.coeff (P.natDegree - (m + 1) + q.1)) •
                    recoverJetAux P g q.1 (Nat.lt_trans q.isLt hd) s) :=
            funext fun s => by simp [recoverJetAux, hidx0]
          rw [hfun2, hlast, hF_last]
          convert htot using 1
          refine DFunLike.ext _ _ fun φ => ?_
          have hsum_shift : (∑ q : Fin P.natDegree,
              ((-1 : ℂ) ^ q.1 * P.coeff q.1) • recoverJetAux P g q.1 q.isLt t) φ =
              P.coeff 0 * f t φ -
                (∑ q : Fin (m + 1),
                  ((-1 : ℂ) ^ q.1 * P.coeff (P.natDegree - (m + 1) + q.1)) •
                    recoverJetAux P g (q.1 + 1) (by omega) t) φ := by
            let e : Fin (m + 2) ≃ Fin P.natDegree := finCongr hmk
            rw [← Equiv.sum_comp e, Fin.sum_univ_succ]
            have hcs : ∀ q : Fin (m + 1), P.natDegree - (m + 1) + q.1 = q.1 + 1 :=
              fun _ => by omega
            rw [weakDual_add_apply, weakDual_smul_apply, weakDual_sum_apply, weakDual_sum_apply]
            simp_rw [weakDual_smul_apply]
            change ((-1 : ℂ) ^ 0 * P.coeff 0) * f t φ +
                ∑ q : Fin (m + 1),
                  ((-1 : ℂ) ^ (q.1 + 1) * P.coeff (q.1 + 1)) *
                    recoverJetAux P g (q.1 + 1) (by omega) t φ =
              P.coeff 0 * f t φ -
                ∑ q : Fin (m + 1),
                  ((-1 : ℂ) ^ q.1 * P.coeff (P.natDegree - (m + 1) + q.1)) *
                    recoverJetAux P g (q.1 + 1) (by omega) t φ
            simp_rw [hcs, pow_zero, one_mul, pow_succ, mul_neg_one, neg_mul,
              Finset.sum_neg_distrib, sub_eq_add_neg]
          have hf_lc : P.leadingCoeff⁻¹ •
              g t ⟨P.natDegree - 1, Nat.sub_lt hk0 Nat.one_pos⟩ = f t := by
            simp only [f, recoverJetAux, Polynomial.leadingCoeff]
          rw [weakDual_smul_apply, weakDual_sub_apply, dualAdjoint_apply,
            weakDual_smul_apply, weakDual_sub_apply, weakDual_sub_apply,
            weakDual_smul_apply, dualAdjoint_apply, hf_lc,
            hsum_shift, show (-1 : ℂ) ^ P.natDegree = (-1 : ℂ) ^ (m + 2) by rw [hmk],
            pow_succ (-1 : ℂ) (m + 1)]
          ring
  have hrec_cont : ∀ (d : ℕ) (hd : d < P.natDegree),
      ContinuousOn (recoverJetAux P g d hd) (Icc 0 T) :=
    fun d hd t ht => (hstep_deriv d hd t ht).1
  have hAf_cont : ContinuousOn (fun t => dualAdjoint (A t) (f t)) (Icc 0 T) := by
    rw [continuousOn_weakDual_iff]
    intro φ t₀ ht₀
    have hf_ev : ∀ ψ : Φ, ContinuousOn (fun t => f t ψ) (Icc 0 T) :=
      continuousOn_weakDual_iff.mp (hrec_cont 0 hk0)
    rw [Metric.continuousWithinAt_iff']
    intro ε hε
    obtain ⟨D, hD, hfD⟩ :=
      frechet_weakDual_equicontinuous isCompact_Icc hf_ev (half_pos hε)
    have h1 : ∀ᶠ t in 𝓝[Icc 0 T] t₀, A t φ - A t₀ φ ∈ D :=
      ((hA φ t₀ ht₀).sub continuousWithinAt_const).tendsto.eventually (by simpa using hD)
    have h2 : ∀ᶠ t in 𝓝[Icc 0 T] t₀, ‖f t (A t₀ φ) - f t₀ (A t₀ φ)‖ < ε / 2 := by
      have hc : ContinuousWithinAt (fun t => f t (A t₀ φ) - f t₀ (A t₀ φ)) (Icc 0 T) t₀ :=
        (hf_ev (A t₀ φ) t₀ ht₀).sub continuousWithinAt_const
      have hball : Metric.ball (0 : ℂ) (ε / 2) ∈ 𝓝 (f t₀ (A t₀ φ) - f t₀ (A t₀ φ)) := by
        simpa using Metric.ball_mem_nhds (0 : ℂ) (half_pos hε)
      exact (hc.tendsto.eventually hball).mono fun t ht => by simpa using ht
    filter_upwards [self_mem_nhdsWithin, h1, h2] with t ht e1 e2
    rw [dist_eq_norm]
    have hsplit : f t (A t φ) - f t₀ (A t₀ φ) =
        f t (A t φ - A t₀ φ) + (f t (A t₀ φ) - f t₀ (A t₀ φ)) := by
      have hsub : f t (A t φ - A t₀ φ) = f t (A t φ) - f t (A t₀ φ) :=
        map_sub (WeakDual.toStrongDual (f t)) (A t φ) (A t₀ φ)
      rw [hsub, sub_add_sub_cancel]
    change ‖f t (A t φ) - f t₀ (A t₀ φ)‖ < ε
    rw [hsplit]
    exact (norm_add_le _ _).trans_lt (by linarith [hfD t ht _ e1])
  have hlast_cont : ContinuousOn (F (Fin.last P.natDegree)) (Icc 0 T) := by
    rw [show F (Fin.last P.natDegree) = _ from funext hF_last]
    rw [continuousOn_weakDual_iff]
    intro φ
    have hsum_c : ContinuousOn (fun t =>
        (∑ q : Fin P.natDegree,
          ((-1 : ℂ) ^ q.1 * P.coeff q.1) • recoverJetAux P g q.1 q.isLt t) φ) (Icc 0 T) := by
      have hsum_fn : (fun t =>
          (∑ q : Fin P.natDegree,
            ((-1 : ℂ) ^ q.1 * P.coeff q.1) • recoverJetAux P g q.1 q.isLt t) φ) =
          fun t => ∑ q : Fin P.natDegree,
            ((-1 : ℂ) ^ q.1 * P.coeff q.1) * recoverJetAux P g q.1 q.isLt t φ := by
        funext t
        rw [weakDual_sum_apply]
        simp_rw [weakDual_smul_apply]
      rw [hsum_fn]
      exact continuousOn_finsetSum Finset.univ fun q _ =>
        continuousOn_const.mul ((continuousOn_weakDual_iff.mp (hrec_cont q.1 q.isLt)) φ)
    exact continuousOn_const.mul (((continuousOn_weakDual_iff.mp hAf_cont) φ).sub hsum_c)
  refine ⟨⟨fun t _ => hF_lt 0 hk0 t, fun j t ht => ?_, hlast_cont⟩, fun t _ => ?_, fun j => ?_⟩
  · exact hasTVSDerivWithinAt_congr (hstep_deriv j.1 j.isLt t ht)
      (fun r _ => (hF_lt j.1 j.isLt r).symm) ht
  · unfold evalAdjointPolyJet
    change (∑ j : Fin (P.natDegree + 1), ((-1 : ℂ) ^ j.1 * P.coeff j.1) • F j t) =
      dualAdjoint (A t) (f t)
    rw [Fin.sum_univ_castSucc, hF_last t]
    refine DFunLike.ext _ _ fun φ => ?_
    have hsign : (-1 : ℂ) ^ P.natDegree * (-1 : ℂ) ^ P.natDegree = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    have hcast : ∀ q : Fin P.natDegree, F q.castSucc t = recoverJetAux P g q.1 q.isLt t :=
      fun q => hF_lt q.1 q.isLt t
    simp only [Fin.val_last, Fin.val_castSucc, hcast]
    let Sφ : ℂ := (∑ q : Fin P.natDegree,
      ((-1 : ℂ) ^ q.1 * P.coeff q.1) • recoverJetAux P g q.1 q.isLt t) φ
    change Sφ + ((-1 : ℂ) ^ P.natDegree * P.coeff P.natDegree) *
        (((-1 : ℂ) ^ P.natDegree * (P.coeff P.natDegree)⁻¹) * (f t (A t φ) - Sφ)) =
      f t (A t φ)
    have hprod : ((-1 : ℂ) ^ P.natDegree * P.coeff P.natDegree) *
        ((-1 : ℂ) ^ P.natDegree * (P.coeff P.natDegree)⁻¹) = 1 := by
      calc
        ((-1 : ℂ) ^ P.natDegree * P.coeff P.natDegree) *
            ((-1 : ℂ) ^ P.natDegree * (P.coeff P.natDegree)⁻¹)
            = ((-1 : ℂ) ^ P.natDegree * (-1 : ℂ) ^ P.natDegree) *
                (P.coeff P.natDegree * (P.coeff P.natDegree)⁻¹) := by ring
        _ = 1 := by rw [hsign, mul_inv_cancel₀ hck, one_mul]
    have hmul : ((-1 : ℂ) ^ P.natDegree * P.coeff P.natDegree) *
        (((-1 : ℂ) ^ P.natDegree * (P.coeff P.natDegree)⁻¹) * (f t (A t φ) - Sφ)) =
        f t (A t φ) - Sφ := by
      rw [← mul_assoc, hprod, one_mul]
    rw [hmul, add_sub_cancel]
  · exact (hF_lt j.1 j.isLt 0).trans (recoverJetAux_init hP g f₀ hg_init j.1 j.isLt)

/-- Converse elimination: any weak-* `C^k([0, T], WeakDual ℂ Φ)` solution `(f₁, F₁)` of the dual
Cauchy problem produces a solution `G₁(t) = packDual (initToCompanion P (F₁ · t))` of the
companion first-order dual system `∂_t G₁ = -B_t* G₁` with `G₁(0) = packDual (initToCompanion P f₀)`
and `f₁(t) = c_k⁻¹ • unpackDual (G₁ t) (k - 1)` on `[0, T]`. -/
lemma dualSolution_to_companionDual {Φ : Type*} [AddCommGroup Φ] [Module ℂ Φ] [TopologicalSpace Φ]
    [IsTopologicalAddGroup Φ] [ContinuousSMul ℂ Φ]
    {T : ℝ} {P : Polynomial ℂ} (hP : 1 ≤ P.natDegree) {A : ℝ → Φ →L[ℂ] Φ}
    {f₀ : Fin P.natDegree → WeakDual ℂ Φ} {f₁ : ℝ → WeakDual ℂ Φ}
    {F₁ : Fin (P.natDegree + 1) → ℝ → WeakDual ℂ Φ}
    (hsol : IsDualCauchySolution T P A f₀ f₁ F₁) :
    let G₁ : ℝ → WeakDual ℂ (Fin P.natDegree → Φ) :=
      fun t => packDual (initToCompanion P (fun r : Fin P.natDegree => F₁ r.castSucc t))
    let iL : Fin P.natDegree := ⟨P.natDegree - 1,
      Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_one hP) Nat.one_pos⟩
    (∀ s ∈ Icc 0 T,
      HasTVSDerivWithinAt G₁ (-dualAdjoint (companionOp P hP (A s)) (G₁ s)) (Icc 0 T) s) ∧
      G₁ 0 = packDual (initToCompanion P f₀) ∧
      ∀ t ∈ Icc 0 T, f₁ t = (P.coeff P.natDegree)⁻¹ • unpackDual (G₁ t) iL := by
  intro G₁ iL
  have : SMulCommClass ℝ ℂ (WeakDual ℂ Φ) := weakDual_smulComm
  have hck : P.coeff P.natDegree ≠ 0 := leading_coeff_ne_zero_of_pos hP
  have hk0 : 0 < P.natDegree := lt_of_lt_of_le Nat.zero_lt_one hP
  have htop : ∀ t ∈ Icc 0 T, (P.coeff P.natDegree)⁻¹ • unpackDual (G₁ t) iL = f₁ t := by
    intro t ht
    rw [unpackDual_packDual, initToCompanion_apply]
    let r0 : Fin P.natDegree := ⟨0, hk0⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r0)]
    have hrest : ∑ r ∈ Finset.univ.erase r0,
        (if iL.1 + 1 + r.1 ≤ P.natDegree then
          ((-1 : ℂ) ^ r.1 * P.coeff (iL.1 + 1 + r.1)) • F₁ r.castSucc t
        else 0) = 0 :=
      Finset.sum_eq_zero fun r hr => by
        have hne : r.1 ≠ 0 := fun h => (Finset.ne_of_mem_erase hr) (Fin.ext h)
        rw [if_neg (by dsimp [iL]; omega)]
    have hiL1 : iL.1 + 1 + r0.1 = P.natDegree := by dsimp [iL, r0]; omega
    have hr0_cast : r0.castSucc = 0 := Fin.ext rfl
    rw [hrest, add_zero, hiL1, if_pos le_rfl, hr0_cast]
    simp only [r0, pow_zero, one_mul, inv_smul_smul₀ hck]
    exact hsol.1.1 t ht
  have hcoord : ∀ j : Fin P.natDegree, ∀ s ∈ Icc 0 T,
      HasTVSDerivWithinAt (fun τ => unpackDual (G₁ τ) j)
        (unpackDual (-dualAdjoint (companionOp P hP (A s)) (G₁ s)) j) (Icc 0 T) s := by
    intro j s hs
    have hfn : (fun τ => unpackDual (G₁ τ) j) = fun τ =>
        ∑ r : Fin P.natDegree,
          if j.1 + 1 + r.1 ≤ P.natDegree then
            ((-1 : ℂ) ^ r.1 * P.coeff (j.1 + 1 + r.1)) • F₁ r.castSucc τ
          else 0 := by
      funext τ
      rw [unpackDual_packDual, initToCompanion_apply]
    rw [hfn]
    have hsum_d : HasTVSDerivWithinAt
        (fun τ => ∑ r : Fin P.natDegree,
          if j.1 + 1 + r.1 ≤ P.natDegree then
            ((-1 : ℂ) ^ r.1 * P.coeff (j.1 + 1 + r.1)) • F₁ r.castSucc τ
          else 0)
        (∑ r : Fin P.natDegree,
          if j.1 + 1 + r.1 ≤ P.natDegree then
            ((-1 : ℂ) ^ r.1 * P.coeff (j.1 + 1 + r.1)) • F₁ r.succ s
          else 0) (Icc 0 T) s :=
      hasTVSDerivWithinAt_sum Finset.univ fun r _ => by
        by_cases hr : j.1 + 1 + r.1 ≤ P.natDegree
        · simp only [hr, ↓reduceIte]
          exact hasTVSDerivWithinAt_const_smul _ (hsol.1.2.1 r s hs)
        · simp only [hr, ↓reduceIte]
          exact ⟨continuousWithinAt_const, by simpa using
            (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : WeakDual ℂ Φ)) _ (𝓝 0))⟩
    rw [unpackDual_neg_companion P hP (A s) (G₁ s) j]
    convert hsum_d using 1
    by_cases hj0 : j.1 = 0
    · rw [dif_pos hj0, htop s hs]
      have hpde := hsol.2.1 s hs
      unfold evalAdjointPolyJet at hpde
      rw [Fin.sum_univ_succ, hsol.1.1 s hs] at hpde
      refine DFunLike.ext _ _ fun φ => ?_
      have hcond : ∀ r : Fin P.natDegree, j.1 + 1 + r.1 ≤ P.natDegree :=
        fun r => by have := r.isLt; omega
      have h1 : (∑ r : Fin P.natDegree,
          if j.1 + 1 + r.1 ≤ P.natDegree then
            ((-1 : ℂ) ^ r.1 * P.coeff (j.1 + 1 + r.1)) • F₁ r.succ s
          else 0) φ =
          -(∑ r : Fin P.natDegree,
            ((-1 : ℂ) ^ r.succ.1 * P.coeff r.succ.1) • F₁ r.succ s) φ := by
        simp_rw [if_pos (hcond _), hj0, zero_add]
        rw [weakDual_sum_apply, weakDual_sum_apply]
        simp_rw [weakDual_smul_apply, Fin.val_succ]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [add_comm 1 r.1, pow_succ]
        ring
      have hpde_φ := congr_arg (fun h : WeakDual ℂ Φ => h φ) hpde
      simp only [Fin.val_zero, pow_zero, one_mul] at hpde_φ
      change P.coeff 0 * f₁ s φ - f₁ s (A s φ) = _
      change P.coeff 0 * f₁ s φ +
        (∑ r : Fin P.natDegree,
          ((-1 : ℂ) ^ r.succ.1 * P.coeff r.succ.1) • F₁ r.succ s) φ =
        f₁ s (A s φ) at hpde_φ
      rw [h1]
      linear_combination hpde_φ
    · rw [dif_neg hj0, htop s hs, unpackDual_packDual, initToCompanion_apply]
      refine DFunLike.ext _ _ fun φ => ?_
      let jp : Fin P.natDegree := ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) j.isLt⟩
      have hjp1 : jp.1 + 1 = j.1 := by dsimp [jp]; omega
      let r0 : Fin P.natDegree := ⟨0, hk0⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r0)]
      have h0_val : (if jp.1 + 1 + r0.1 ≤ P.natDegree then
          ((-1 : ℂ) ^ r0.1 * P.coeff (jp.1 + 1 + r0.1)) • F₁ r0.castSucc s
        else 0) φ = P.coeff j.1 * f₁ s φ := by
        have hle : jp.1 + 1 + r0.1 ≤ P.natDegree := by dsimp [r0]; omega
        have hrc : r0.castSucc = 0 := Fin.ext rfl
        rw [if_pos hle, hrc, hsol.1.1 s hs, weakDual_smul_apply]
        simp [r0, hjp1]
      have hshift : (∑ r ∈ Finset.univ.erase r0,
          if jp.1 + 1 + r.1 ≤ P.natDegree then
            ((-1 : ℂ) ^ r.1 * P.coeff (jp.1 + 1 + r.1)) • F₁ r.castSucc s
          else 0) φ =
          -(∑ q : Fin P.natDegree,
            if j.1 + 1 + q.1 ≤ P.natDegree then
              ((-1 : ℂ) ^ q.1 * P.coeff (j.1 + 1 + q.1)) • F₁ q.succ s
            else 0) φ := by
        let T1 : Finset (Fin P.natDegree) :=
          (Finset.univ.erase r0).filter (fun r => jp.1 + 1 + r.1 ≤ P.natDegree)
        let T2 : Finset (Fin P.natDegree) :=
          Finset.univ.filter (fun q => j.1 + 1 + q.1 ≤ P.natDegree)
        rw [← Finset.sum_filter, ← Finset.sum_filter, weakDual_sum_apply, weakDual_sum_apply]
        simp_rw [weakDual_smul_apply]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_bij
          (fun r hr => ⟨r.1 - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) r.isLt⟩)
          (fun r hr => by
            have hne : r.1 ≠ 0 := fun h =>
              (Finset.mem_erase.mp (Finset.mem_filter.mp hr).1).1 (Fin.ext h)
            have hle := (Finset.mem_filter.mp hr).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)
          (fun r₁ hr₁ r₂ hr₂ h => by
            have h1 : r₁.1 ≠ 0 := fun e =>
              (Finset.mem_erase.mp (Finset.mem_filter.mp hr₁).1).1 (Fin.ext e)
            have h2 : r₂.1 ≠ 0 := fun e =>
              (Finset.mem_erase.mp (Finset.mem_filter.mp hr₂).1).1 (Fin.ext e)
            have hv := congr_arg Fin.val h
            exact Fin.ext (by dsimp at hv; omega))
          (fun q hq => by
            have hle := (Finset.mem_filter.mp hq).2
            have hqlt : q.1 + 1 < P.natDegree := by omega
            refine ⟨⟨q.1 + 1, hqlt⟩, Finset.mem_filter.mpr
              ⟨Finset.mem_erase.mpr ⟨fun h => by
                have := congr_arg Fin.val h; dsimp [r0] at this; omega,
                Finset.mem_univ _⟩, by dsimp only; omega⟩, Fin.ext rfl⟩)
          (fun r hr => by
            have hne : r.1 ≠ 0 := fun e =>
              (Finset.mem_erase.mp (Finset.mem_filter.mp hr).1).1 (Fin.ext e)
            have hidx : j.1 + 1 + (r.1 - 1) = jp.1 + 1 + r.1 := by omega
            have hfin : (⟨r.1 - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) r.isLt⟩ :
                Fin P.natDegree).succ = r.castSucc := Fin.ext (by simp; omega)
            have hpow : (-1 : ℂ) ^ r.1 = -((-1 : ℂ) ^ (r.1 - 1)) := by
              conv_lhs => rw [show r.1 = (r.1 - 1) + 1 by omega, pow_succ]
              ring
            dsimp only
            rw [hidx, hfin, hpow]
            ring)
      change P.coeff j.1 * f₁ s φ -
        ((if jp.1 + 1 + r0.1 ≤ P.natDegree then
            ((-1 : ℂ) ^ r0.1 * P.coeff (jp.1 + 1 + r0.1)) • F₁ r0.castSucc s
          else 0) φ +
          (∑ r ∈ Finset.univ.erase r0,
            if jp.1 + 1 + r.1 ≤ P.natDegree then
              ((-1 : ℂ) ^ r.1 * P.coeff (jp.1 + 1 + r.1)) • F₁ r.castSucc s
            else 0) φ) = _
      rw [h0_val, hshift]
      ring
  refine ⟨fun s hs => hasTVSDerivWithinAt_weakDual_iff.mpr fun v => ?_, ?_,
    fun t ht => (htop t ht).symm⟩
  · have hfn : (fun τ => G₁ τ v) = fun τ => ∑ j : Fin P.natDegree, unpackDual (G₁ τ) j (v j) := by
      funext τ
      simp [G₁, packDual_apply, unpackDual_packDual]
    have hval : (-dualAdjoint (companionOp P hP (A s)) (G₁ s)) v =
        ∑ j : Fin P.natDegree,
          unpackDual (-dualAdjoint (companionOp P hP (A s)) (G₁ s)) j (v j) := by
      conv_lhs => rw [← packDual_unpackDual (-dualAdjoint (companionOp P hP (A s)) (G₁ s))]
      rw [packDual_apply]
    rw [hfn, hval]
    exact hasTVSDerivWithinAt_sum Finset.univ fun j _ =>
      (hasTVSDerivWithinAt_weakDual_iff.mp (hcoord j s hs)) (v j)
  · dsimp only [G₁]
    rw [show (fun r : Fin P.natDegree => F₁ r.castSucc 0) = f₀ from funext hsol.2.2]

/-! ## Section 5: Main generalized Gelfand dual evolution theorem -/

/-- Full proof of the higher-order Gelfand dual evolution theorem for arbitrary nonconstant
`P ∈ ℂ[X]` on arbitrary complex Fréchet spaces `Φ`. -/
theorem generalized_gelfand_duality
    (Φ : Type*) [AddCommGroup Φ] [Module ℂ Φ] [Module ℝ Φ] [IsScalarTower ℝ ℂ Φ]
    [UniformSpace Φ] [IsUniformAddGroup Φ] [ContinuousSMul ℂ Φ]
    [LocallyConvexSpace ℝ Φ] [CompleteSpace Φ] [TopologicalSpace.MetrizableSpace Φ]
    (T : ℝ) (hT : 0 < T)
    (P : Polynomial ℂ) (hP : 1 ≤ P.natDegree)
    (A : ℝ → Φ →L[ℂ] Φ) (hA : IsStronglyContinuousFamily T A)
    (Q : ℝ → ℝ → (Fin P.natDegree → Φ) →L[ℂ] (Fin P.natDegree → Φ))
    (hQ : IsPrimalWellPosed T P A Q) :
    ∃ S : ℝ → (Fin P.natDegree → WeakDual ℂ Φ) →L[ℂ] WeakDual ℂ Φ,
      ∀ f₀ : Fin P.natDegree → WeakDual ℂ Φ,
        (∃ F : Fin (P.natDegree + 1) → ℝ → WeakDual ℂ Φ,
          IsDualCauchySolution T P A f₀ (fun t : ℝ => S t f₀) F) ∧
        ∀ f₁ : ℝ → WeakDual ℂ Φ,
          ∀ F₁ : Fin (P.natDegree + 1) → ℝ → WeakDual ℂ Φ,
            IsDualCauchySolution T P A f₀ f₁ F₁ →
              ∀ t ∈ Icc 0 T, f₁ t = S t f₀ := by
  let B : ℝ → (Fin P.natDegree → Φ) →L[ℂ] (Fin P.natDegree → Φ) :=
    fun t => companionOp P hP (A t)
  have hQ_sol : ∀ t₀ ∈ Icc 0 T, ∀ v₀ : Fin P.natDegree → Φ,
      IsFirstOrderSolution T B t₀ v₀ (fun t => Q t₀ t v₀) := by
    intro t₀ ht₀ v₀
    obtain ⟨u, D, hsol, hD_eq⟩ := hQ.1 t₀ ht₀ v₀
    have hc := primal_to_companion hP hsol
    refine ⟨fun t ht => ?_, ?_⟩
    · have heq : EqOn (fun s j => D j.castSucc s) (fun s => Q t₀ s v₀) (Icc 0 T) :=
        fun s hs => funext (hD_eq s hs)
      have hct := hc.1 t ht
      rw [heq ht] at hct
      exact hasTVSDerivWithinAt_congr hct heq ht
    · exact (funext (hD_eq t₀ ht₀)).symm.trans hc.2
  have hQ_uniq : ∀ t₀ ∈ Icc 0 T, ∀ v₀ : Fin P.natDegree → Φ,
      ∀ v₁ v₂ : ℝ → Fin P.natDegree → Φ,
        IsFirstOrderSolution T B t₀ v₀ v₁ → IsFirstOrderSolution T B t₀ v₀ v₂ →
          EqOn v₁ v₂ (Icc 0 T) := by
    intro t₀ ht₀ v₀ v₁ v₂ hv₁ hv₂
    obtain ⟨D₁, hs₁, hD₁⟩ := companion_to_primal hP hA hv₁
    obtain ⟨D₂, hs₂, hD₂⟩ := companion_to_primal hP hA hv₂
    have hu_eq := hQ.2.1 t₀ ht₀ v₀ _ D₁ _ D₂ hs₁ hs₂
    have hjet_eq := hasDerivJet_unique hT hs₁.1 hs₂.1 hu_eq
    intro t ht
    ext j
    rw [← hD₁ j t, ← hD₂ j t]
    exact hjet_eq j.castSucc ht
  let iL : Fin P.natDegree := ⟨P.natDegree - 1,
    Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_one hP) Nat.one_pos⟩
  let slotOp (t : ℝ) (j : Fin P.natDegree) : Φ →L[ℂ] Φ :=
    (P.coeff P.natDegree)⁻¹ •
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin P.natDegree => Φ) j).comp
        ((Q t 0).comp (singleCLM iL)))
  let S (t : ℝ) : (Fin P.natDegree → WeakDual ℂ Φ) →L[ℂ] WeakDual ℂ Φ :=
    (∑ j : Fin P.natDegree,
      (dualAdjointCLM (slotOp t j)).comp
        (ContinuousLinearMap.proj (R := ℂ)
          (φ := fun _ : Fin P.natDegree => WeakDual ℂ Φ) j)).comp
      (initToCompanion P)
  refine ⟨S, fun f₀ => ?_⟩
  let G : ℝ → WeakDual ℂ (Fin P.natDegree → Φ) :=
    fun t => dualAdjoint (Q t 0) (packDual (initToCompanion P f₀))
  let g : ℝ → Fin P.natDegree → WeakDual ℂ Φ := fun t => unpackDual (G t)
  have hS_eq : ∀ t : ℝ, S t f₀ = (P.coeff P.natDegree)⁻¹ • g t iL := by
    intro t
    refine DFunLike.ext _ _ fun φ => ?_
    have hlhs : S t f₀ φ = ∑ j : Fin P.natDegree,
        initToCompanion P f₀ j ((P.coeff P.natDegree)⁻¹ • Q t 0 (singleCLM iL φ) j) := by
      dsimp only [S]
      rw [ContinuousLinearMap.comp_apply, sum_apply, weakDual_sum_apply]
      rfl
    rw [hlhs, weakDual_smul_apply]
    change (∑ j : Fin P.natDegree,
        initToCompanion P f₀ j ((P.coeff P.natDegree)⁻¹ • Q t 0 (singleCLM iL φ) j)) =
      (P.coeff P.natDegree)⁻¹ * packDual (initToCompanion P f₀) (Q t 0 (singleCLM iL φ))
    rw [packDual_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (WeakDual.toStrongDual (initToCompanion P f₀ j))
        ((P.coeff P.natDegree)⁻¹ • Q t 0 (singleCLM iL φ) j) =
      (P.coeff P.natDegree)⁻¹ * initToCompanion P f₀ j (Q t 0 (singleCLM iL φ) j)
    rw [map_smul, smul_eq_mul]
    rfl
  have hG_deriv : ∀ t ∈ Icc 0 T,
      HasTVSDerivWithinAt G (-dualAdjoint (B t) (G t)) (Icc 0 T) t := by
    intro t ht
    rw [hasTVSDerivWithinAt_weakDual_iff]
    intro v
    have hback := firstOrder_backward_deriv B Q hQ_sol hQ_uniq hQ.2.2 ht v
    let g0L : (Fin P.natDegree → Φ) →L[ℂ] ℂ :=
      WeakDual.toStrongDual (packDual (initToCompanion P f₀))
    have hmap : ∀ a : ℝ, ∀ x : Fin P.natDegree → Φ, g0L (a • x) = a • g0L x := fun a x => by
      rw [← algebraMap_smul ℂ a x, map_smul, algebraMap_smul]
    refine ⟨g0L.continuous.continuousWithinAt.comp hback.1 (mapsTo_image _ _), ?_⟩
    have htend := (g0L.continuous.tendsto (-Q t 0 (B t v))).comp hback.2
    rw [map_neg] at htend
    exact htend.congr fun r => by
      dsimp only [Function.comp_def, G, dualAdjoint_apply]
      change g0L ((r - t)⁻¹ • (Q r 0 v - Q t 0 v)) = (r - t)⁻¹ • (g0L (Q r 0 v) - g0L (Q t 0 v))
      rw [hmap, map_sub]
  have hg_coord : ∀ j : Fin P.natDegree, ∀ t ∈ Icc 0 T,
      HasTVSDerivWithinAt (fun s => g s j)
        (unpackDual (-dualAdjoint (B t) (G t)) j) (Icc 0 T) t :=
    fun j t ht => hasTVSDerivWithinAt_weakDual_iff.mpr fun φ =>
      (hasTVSDerivWithinAt_weakDual_iff.mp (hG_deriv t ht)) (singleCLM j φ)
  have hQ00 : ∀ v : Fin P.natDegree → Φ, Q 0 0 v = v :=
    fun v => (hQ_sol 0 ⟨le_rfl, hT.le⟩ v).2
  have hg_init : g 0 = initToCompanion P f₀ := by
    ext j
    refine DFunLike.ext _ _ fun φ => ?_
    change packDual (initToCompanion P f₀) (Q 0 0 (singleCLM j φ)) = initToCompanion P f₀ j φ
    rw [hQ00]
    exact congr_arg (fun h : WeakDual ℂ Φ => h φ) (unpackDual_packDual (initToCompanion P f₀) j)
  have hex : IsDualCauchySolution T P A f₀ (fun t => S t f₀) (recoverJet P hP A g) := by
    have hfun : (fun t => S t f₀) =
        fun t => recoverJetAux P g 0 (lt_of_lt_of_le Nat.zero_lt_one hP) t :=
      funext fun t => by simp only [recoverJetAux]; exact hS_eq t
    rw [hfun]
    refine companionDual_to_dualSolution hP hA (fun t ht => ?_) (fun j hj t ht => ?_) hg_init
    · have hc := hg_coord ⟨0, lt_of_lt_of_le Nat.zero_lt_one hP⟩ t ht
      have hun := unpackDual_neg_companion P hP (A t) (G t) ⟨0, lt_of_lt_of_le Nat.zero_lt_one hP⟩
      dsimp only at hun
      rw [dif_pos rfl] at hun
      rwa [hun] at hc
    · have hc := hg_coord j t ht
      have hun := unpackDual_neg_companion P hP (A t) (G t) j
      dsimp only at hun
      rw [dif_neg hj] at hun
      rwa [hun] at hc
  refine ⟨⟨recoverJet P hP A g, hex⟩, fun f₁ F₁ hsol₁ t ht => ?_⟩
  obtain ⟨hG₁_d, hG₁_0, hf₁_eq⟩ := dualSolution_to_companionDual hP hsol₁
  have hG₁_eq :
      packDual (initToCompanion P (fun r : Fin P.natDegree => F₁ r.castSucc t)) = G t := by
    have hu := firstOrder_dual_unique hT B Q hQ_sol hG₁_d ht
    dsimp only at hu hG₁_0
    rw [hu, hG₁_0]
  have hf1 := hf₁_eq t ht
  dsimp only at hf1
  rw [hf1, hG₁_eq, hS_eq t]

end Mo396286

/-- Affirmative solution to MathOverflow 396286: Gelfand's dual evolution theorem in complex
Fréchet spaces generalizes to `P(∂_t) u(t) = A_t u(t)` for every nonconstant polynomial
`P ∈ ℂ[X]` (including `P(∂_t) = ∂_t^k` for all `k ≥ 1`), yielding unique weak-*
`C^k([0, T], WeakDual ℂ Φ)` solvability of `P(-∂_t) f(t) = A_t* f(t)` with weak-* continuous
linear dependence on the initial jet `f₀ ∈ (WeakDual ℂ Φ)^k`. -/
theorem OMA.solution : type_of% @OMA.S_mo_396286.main :=
  Mo396286.generalized_gelfand_duality
