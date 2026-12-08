import OMAStatements.S_mo_421444
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Bases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Proof for `mo-421444`: Convex optimization over compact sets defined as Aumann set-valued integrals

Source: https://mathoverflow.net/questions/421444

We prove all three parts of `OMA.S_mo_421444.main`:
1. **Geometry of the Aumann integral `A = ∫_X M(x) K dP(x)`**:
   Nonemptiness (from any constant selection `y₀ ∈ K`), convexity (by linearity of `M x` and
   Bochner integration), and explicit diameter bound `‖z₁ - z₂‖ ≤ 2 R ∫_X ‖M x‖ dP(x)` whenever
   `K ⊆ closedBall 0 R`.
2. **Exact Linear Minimization Oracle (LMO) duality**:
   Using separability of `K ⊆ ℝ^d` (`exists_dense_seq`) and `measurable_of_tendsto_metrizable`,
   we prove `x ↦ inf_{y ∈ K} ⟨w, M(x) y⟩` is measurable and `P`-integrable. Using compactness
   of `K` to extract a finite `δ`-net `t ⊆ K`, we build an explicit measurable finite-range
   argmin `f : X → t ⊆ K` yielding `s = ∫_X M(x) (f x) dP(x) ∈ A` with
   `⟨w, s⟩ ≤ ∫_X inf_{y ∈ K} ⟨w, M(x) y⟩ dP(x) + ε`, establishing both the constructive `ε`-LMO
   and the exact duality identity `inf_{z ∈ A} ⟨w, z⟩ = ∫_X inf_{y ∈ K} ⟨w, M(x) y⟩ dP(x)`.
3. **Frank–Wolfe (Conditional Gradient) convergence rates**:
   We derive the first-order convexity lower bound and the `L`-smoothness quadratic upper bound
   from `ConvexOn`, `HasGradientAt`, and `LipschitzWith L g` via the 1D chain rule and
   Fundamental Theorem of Calculus. A unified Jaggi induction proves `O(1/k)` convergence for
   both the exact Frank–Wolfe method (`2 L D^2 / (k + 2)`) and the unconditional constructive
   finite-net Aumann Frank–Wolfe method (`(2 L D^2 + δ) / (k + 2)`).
-/

open MeasureTheory Filter Set Topology Metric

namespace OMA.P_mo_421444

open OMA.S_mo_421444

/-! ### Section 1: Integrability and Geometry of the Aumann Integral -/

/-- Applying a measurable operator-valued map `M` with `‖M ·‖ ∈ L^1(P)` to an a.e. bounded
strongly measurable selection `f` yields a Bochner integrable function `x ↦ M x (f x)`. -/
lemma integrable_apply_of_ae_norm_le
    {X : Type*} [MeasurableSpace X] {P : Measure X} {d n : ℕ}
    {M : X → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    (hM_meas : StronglyMeasurable M) (hM_int : Integrable (fun x => ‖M x‖) P)
    {f : X → EuclideanSpace ℝ (Fin d)} (hf_meas : AEStronglyMeasurable f P)
    {R : ℝ} (_hR : 0 ≤ R) (hf_bdd : ∀ᵐ x ∂P, ‖f x‖ ≤ R) :
    Integrable (fun x => M x (f x)) P := by
  have hcont_app : Continuous (fun p : (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin n)) ×
      EuclideanSpace ℝ (Fin d) => p.1 p.2) :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ)).continuous
  have hmeas : AEStronglyMeasurable (fun x => M x (f x)) P :=
    hcont_app.comp_aestronglyMeasurable (hM_meas.aestronglyMeasurable.prodMk hf_meas)
  refine (hM_int.mul_const R).mono' hmeas ?_
  filter_upwards [hf_bdd] with x hx
  calc ‖M x (f x)‖ ≤ ‖M x‖ * ‖f x‖ := (M x).le_opNorm (f x)
    _ ≤ ‖M x‖ * R := mul_le_mul_of_nonneg_left hx (norm_nonneg _)

/-- Every compact subset `K` of `EuclideanSpace ℝ (Fin d)` admits a uniform norm bound `R ≥ 0`. -/
lemma exists_norm_bound_of_isCompact {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_comp : IsCompact K) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ y ∈ K, ‖y‖ ≤ R := by
  rcases hK_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d)) with ⟨r, hr⟩
  refine ⟨max r 0, le_max_right _ _, fun y hy => ?_⟩
  have h1 : ‖y‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hr hy
  exact h1.trans (le_max_left _ _)

/-- Part 1: Nonemptiness, convexity, and explicit diameter bound for `aumannIntegral P M K`. -/
lemma part1_geometry
    {X : Type*} [MeasurableSpace X] (P : Measure X)
    {d n : ℕ}
    (M : X → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (K : Set (EuclideanSpace ℝ (Fin d)))
    (hM_meas : StronglyMeasurable M) (hM_int : Integrable (fun x => ‖M x‖) P)
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) :
    (aumannIntegral P M K).Nonempty ∧
    Convex ℝ (aumannIntegral P M K) ∧
    (∀ R : ℝ, 0 ≤ R → (∀ y ∈ K, ‖y‖ ≤ R) →
      ∀ z₁ ∈ aumannIntegral P M K, ∀ z₂ ∈ aumannIntegral P M K,
        ‖z₁ - z₂‖ ≤ 2 * R * ∫ x, ‖M x‖ ∂P) := by
  rcases exists_norm_bound_of_isCompact hK_comp with ⟨R₀, hR₀, hK_bdd₀⟩
  refine ⟨?_, ?_, ?_⟩
  · -- Nonemptiness via a constant selection `y₀ ∈ K`.
    rcases hK_ne with ⟨y₀, hy₀⟩
    exact ⟨∫ x, M x y₀ ∂P, fun _ => y₀, aestronglyMeasurable_const, Eventually.of_forall (fun _ => hy₀), rfl⟩
  · -- Convexity via pointwise convex combination of selections.
    rintro z₁ ⟨f₁, hf₁_meas, hf₁_mem, rfl⟩ z₂ ⟨f₂, hf₂_meas, hf₂_mem, rfl⟩ a b ha hb hab
    have hint₁ : Integrable (fun x => M x (f₁ x)) P :=
      integrable_apply_of_ae_norm_le hM_meas hM_int hf₁_meas hR₀
        (hf₁_mem.mono fun x hx => hK_bdd₀ _ hx)
    have hint₂ : Integrable (fun x => M x (f₂ x)) P :=
      integrable_apply_of_ae_norm_le hM_meas hM_int hf₂_meas hR₀
        (hf₂_mem.mono fun x hx => hK_bdd₀ _ hx)
    refine ⟨fun x => a • f₁ x + b • f₂ x,
      (hf₁_meas.const_smul a).add (hf₂_meas.const_smul b), ?_, ?_⟩
    · filter_upwards [hf₁_mem, hf₂_mem] with x hx₁ hx₂
      exact hK_conv hx₁ hx₂ ha hb hab
    · have hlin : (fun x => M x (a • f₁ x + b • f₂ x)) =
          fun x => a • M x (f₁ x) + b • M x (f₂ x) :=
        funext fun x => by rw [map_add, map_smul, map_smul]
      have hi1 : Integrable (fun x => a • M x (f₁ x)) P := hint₁.smul a
      have hi2 : Integrable (fun x => b • M x (f₂ x)) P := hint₂.smul b
      rw [hlin, integral_add hi1 hi2, integral_smul, integral_smul]
  · -- Diameter bound `‖z₁ - z₂‖ ≤ 2 * R * ∫ x, ‖M x‖ ∂P`.
    intro R hR hKR z₁ hz₁ z₂ hz₂
    rcases hz₁ with ⟨f₁, hf₁_meas, hf₁_mem, rfl⟩
    rcases hz₂ with ⟨f₂, hf₂_meas, hf₂_mem, rfl⟩
    have hint₁ : Integrable (fun x => M x (f₁ x)) P :=
      integrable_apply_of_ae_norm_le hM_meas hM_int hf₁_meas hR
        (hf₁_mem.mono fun x hx => hKR _ hx)
    have hint₂ : Integrable (fun x => M x (f₂ x)) P :=
      integrable_apply_of_ae_norm_le hM_meas hM_int hf₂_meas hR
        (hf₂_mem.mono fun x hx => hKR _ hx)
    rw [← integral_sub hint₁ hint₂]
    calc ‖∫ x, (M x (f₁ x) - M x (f₂ x)) ∂P‖
        ≤ ∫ x, ‖M x (f₁ x) - M x (f₂ x)‖ ∂P := norm_integral_le_integral_norm _
      _ ≤ ∫ x, (2 * R) * ‖M x‖ ∂P := by
          refine integral_mono_ae (hint₁.sub hint₂).norm (hM_int.const_mul (2 * R)) ?_
          filter_upwards [hf₁_mem, hf₂_mem] with x hx₁ hx₂
          rw [← map_sub]
          calc ‖M x (f₁ x - f₂ x)‖ ≤ ‖M x‖ * ‖f₁ x - f₂ x‖ := (M x).le_opNorm _
            _ ≤ ‖M x‖ * (‖f₁ x‖ + ‖f₂ x‖) :=
                mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
            _ ≤ ‖M x‖ * (R + R) :=
                mul_le_mul_of_nonneg_left (add_le_add (hKR _ hx₁) (hKR _ hx₂)) (norm_nonneg _)
            _ = (2 * R) * ‖M x‖ := by ring
      _ = 2 * R * ∫ x, ‖M x‖ ∂P := integral_const_mul _ _

/-! ### Section 2: Pointwise Linear Minimization Oracle and Measurable `δ`-Net Selections -/

/-- For any nonempty finite set `t ⊆ ℝ^d`, measurable `M`, and direction `w`, there is a
measurable selection `f : X → t` attaining the pointwise minimum of `y ↦ ⟨w, M x y⟩` over `t`. -/
lemma measurable_finset_argmin
    {X : Type*} [MeasurableSpace X] {d n : ℕ}
    (M : X → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (hM_meas : StronglyMeasurable M) (w : EuclideanSpace ℝ (Fin n))
    (t : Finset (EuclideanSpace ℝ (Fin d))) (ht : t.Nonempty) :
    ∃ f : X → EuclideanSpace ℝ (Fin d),
      StronglyMeasurable f ∧ (∀ x, f x ∈ t) ∧
      ∀ x, ∀ q ∈ t, inner ℝ w (M x (f x)) ≤ inner ℝ w (M x q) := by
  have hcont_eval : Continuous (fun p : (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin n)) ×
      EuclideanSpace ℝ (Fin d) => inner ℝ w (p.1 p.2)) :=
    (innerSL ℝ w).continuous.comp (isBoundedBilinearMap_apply (𝕜 := ℝ)).continuous
  induction ht using Finset.Nonempty.cons_induction with
  | singleton a =>
    refine ⟨fun _ => a, stronglyMeasurable_const, fun _ => Finset.mem_singleton_self a, ?_⟩
    intro x q hq
    rw [Finset.mem_singleton.mp hq]
  | cons a s ha hs ih =>
    rcases ih with ⟨fs, hfs_meas, hfs_mem, hfs_min⟩
    have hm_a : StronglyMeasurable (fun x => inner ℝ w (M x a)) :=
      hcont_eval.comp_stronglyMeasurable (hM_meas.prodMk stronglyMeasurable_const)
    have hm_fs : StronglyMeasurable (fun x => inner ℝ w (M x (fs x))) :=
      hcont_eval.comp_stronglyMeasurable (hM_meas.prodMk hfs_meas)
    let f : X → EuclideanSpace ℝ (Fin d) :=
      fun x => if inner ℝ w (M x a) ≤ inner ℝ w (M x (fs x)) then a else fs x
    refine ⟨f, ?_, ?_, ?_⟩
    · exact StronglyMeasurable.ite (measurableSet_le hm_a.measurable hm_fs.measurable) stronglyMeasurable_const hfs_meas
    · intro x
      dsimp only [f]
      split_ifs
      · exact Finset.mem_cons_self a s
      · exact Finset.mem_cons_of_mem (hfs_mem x)
    · intro x q hq
      dsimp only [f]
      rcases Finset.mem_cons.mp hq with rfl | hqs
      · split_ifs with hle
        · exact le_rfl
        · exact (not_le.mp hle).le
      · split_ifs with hle
        · exact hle.trans (hfs_min x q hqs)
        · exact hfs_min x q hqs

/-- The pointwise minimum `x ↦ inf_{y ∈ K} ⟨w, M(x) y⟩` is measurable and `P`-integrable. -/
lemma integrable_sInf_inner
    {X : Type*} [MeasurableSpace X] (P : Measure X)
    {d n : ℕ}
    (M : X → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (K : Set (EuclideanSpace ℝ (Fin d)))
    (hM_meas : StronglyMeasurable M) (hM_int : Integrable (fun x => ‖M x‖) P)
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K)
    (w : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun x => sInf ((fun y => inner ℝ w (M x y)) '' K)) P := by
  have : Nonempty K := hK_ne.to_subtype
  rcases TopologicalSpace.exists_dense_seq (α := K) with ⟨u, hu_dense⟩
  have hcont_eval : Continuous (fun p : (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin n)) ×
      EuclideanSpace ℝ (Fin d) => inner ℝ w (p.1 p.2)) :=
    (innerSL ℝ w).continuous.comp (isBoundedBilinearMap_apply (𝕜 := ℝ)).continuous
  -- Define the monotone approximating sequence `g_N(x) = min_{0 ≤ j ≤ N} ⟨w, M x (u j)⟩`.
  let g : ℕ → X → ℝ := Nat.rec
    (fun x => inner ℝ w (M x (u 0).1))
    (fun N gN x => min (gN x) (inner ℝ w (M x (u (N + 1)).1)))
  have hg_meas : ∀ N : ℕ, StronglyMeasurable (g N) := by
    intro N
    induction N with
    | zero =>
      exact hcont_eval.comp_stronglyMeasurable (hM_meas.prodMk stronglyMeasurable_const)
    | succ N ih =>
      exact (ih.measurable.min
        (hcont_eval.comp_stronglyMeasurable (hM_meas.prodMk stronglyMeasurable_const)).measurable).stronglyMeasurable
  -- Prove pointwise convergence `g N x → sInf ((fun y => inner ℝ w (M x y)) '' K)`.
  have hg_tendsto : ∀ x : X,
      Tendsto (fun N => g N x) atTop (𝓝 (sInf ((fun y => inner ℝ w (M x y)) '' K))) := by
    intro x
    set Sx : Set ℝ := (fun y => inner ℝ w (M x y)) '' K
    have hSx_ne : Sx.Nonempty := hK_ne.image _
    have hcont_y : Continuous (fun y => inner ℝ w (M x y)) :=
      (innerSL ℝ w).continuous.comp (M x).continuous
    have hSx_bdd : BddBelow Sx := (hK_comp.image hcont_y).bddBelow
    have hg_ge : ∀ N : ℕ, sInf Sx ≤ g N x := by
      intro N
      induction N with
      | zero => exact csInf_le hSx_bdd ⟨(u 0).1, (u 0).2, rfl⟩
      | succ N ih =>
        exact le_min ih (csInf_le hSx_bdd ⟨(u (N + 1)).1, (u (N + 1)).2, rfl⟩)
    have hg_le : ∀ N j : ℕ, j ≤ N → g N x ≤ inner ℝ w (M x (u j).1) := by
      intro N
      induction N with
      | zero =>
        intro j hj
        have : j = 0 := Nat.le_zero.mp hj
        subst this
        exact le_rfl
      | succ N ih =>
        intro j hj
        rcases Nat.lt_or_eq_of_le hj with hlt | rfl
        · exact (min_le_left _ _).trans (ih j (Nat.lt_succ_iff.mp hlt))
        · exact min_le_right _ _
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases Real.lt_sInf_add_pos hSx_ne hε with ⟨_, ⟨y, hyK, rfl⟩, hy_lt⟩
    have hopen : IsOpen ((fun z : K => inner ℝ w (M x z.1)) ⁻¹' Iio (sInf Sx + ε)) :=
      isOpen_Iio.preimage (hcont_y.comp continuous_subtype_val)
    have hmem : (⟨y, hyK⟩ : K) ∈ (fun z : K => inner ℝ w (M x z.1)) ⁻¹' Iio (sInf Sx + ε) := hy_lt
    rcases hu_dense.exists_mem_open hopen ⟨⟨y, hyK⟩, hmem⟩ with ⟨N₀, hN₀⟩
    refine ⟨N₀, fun N hN => ?_⟩
    have hge : sInf Sx ≤ g N x := hg_ge N
    have hle : g N x < sInf Sx + ε := (hg_le N N₀ hN).trans_lt hN₀
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]
    linarith
  have hmeas_inf : StronglyMeasurable (fun x => sInf ((fun y => inner ℝ w (M x y)) '' K)) :=
    stronglyMeasurable_of_tendsto atTop hg_meas (tendsto_pi_nhds.mpr hg_tendsto)
  rcases exists_norm_bound_of_isCompact hK_comp with ⟨R, hR, hKR⟩
  refine (hM_int.const_mul (‖w‖ * R)).mono' hmeas_inf.aestronglyMeasurable ?_
  refine Eventually.of_forall fun x => ?_
  have hcont_y : Continuous (fun y => inner ℝ w (M x y)) :=
    (innerSL ℝ w).continuous.comp (M x).continuous
  have hSx_ne : ((fun y => inner ℝ w (M x y)) '' K).Nonempty := hK_ne.image _
  have hSx_bdd : BddBelow ((fun y => inner ℝ w (M x y)) '' K) := (hK_comp.image hcont_y).bddBelow
  have hbound_pt : ∀ y ∈ K, |inner ℝ w (M x y)| ≤ ‖w‖ * R * ‖M x‖ := by
    intro y hy
    calc |inner ℝ w (M x y)| ≤ ‖w‖ * ‖M x y‖ := abs_real_inner_le_norm w (M x y)
      _ ≤ ‖w‖ * (‖M x‖ * ‖y‖) := mul_le_mul_of_nonneg_left ((M x).le_opNorm y) (norm_nonneg w)
      _ ≤ ‖w‖ * (‖M x‖ * R) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hKR y hy) (norm_nonneg _)) (norm_nonneg w)
      _ = ‖w‖ * R * ‖M x‖ := by ring
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · refine le_csInf hSx_ne ?_
    rintro _ ⟨y, hy, rfl⟩
    exact (abs_le.mp (hbound_pt y hy)).1
  · rcases hK_ne with ⟨y₀, hy₀⟩
    exact (csInf_le hSx_bdd ⟨y₀, hy₀, rfl⟩).trans (abs_le.mp (hbound_pt y₀ hy₀)).2

/-- Part 2: Exact linear minimization duality and constructive measurable `ε`-LMO selections. -/
lemma part2_linear_duality
    {X : Type*} [MeasurableSpace X] (P : Measure X)
    {d n : ℕ}
    (M : X → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (K : Set (EuclideanSpace ℝ (Fin d)))
    (hM_meas : StronglyMeasurable M) (hM_int : Integrable (fun x => ‖M x‖) P)
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K)
    (w : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun x => sInf ((fun y => inner ℝ w (M x y)) '' K)) P ∧
    sInf ((fun z => inner ℝ w z) '' aumannIntegral P M K) =
      ∫ x, sInf ((fun y => inner ℝ w (M x y)) '' K) ∂P ∧
    (∀ ε : ℝ, 0 < ε →
      ∃ f : X → EuclideanSpace ℝ (Fin d),
        StronglyMeasurable f ∧ (∀ x, f x ∈ K) ∧
        (∫ x, M x (f x) ∂P) ∈ aumannIntegral P M K ∧
        inner ℝ w (∫ x, M x (f x) ∂P) ≤
          (∫ x, sInf ((fun y => inner ℝ w (M x y)) '' K) ∂P) + ε) := by
  have hint_inf := integrable_sInf_inner P M K hM_meas hM_int hK_ne hK_comp w
  rcases exists_norm_bound_of_isCompact hK_comp with ⟨R, hR, hKR⟩
  -- Lower bound: for every `z ∈ aumannIntegral P M K`, `∫ sInf ≤ inner ℝ w z`.
  have hlower : ∀ z ∈ aumannIntegral P M K,
      ∫ x, sInf ((fun y => inner ℝ w (M x y)) '' K) ∂P ≤ inner ℝ w z := by
    rintro z ⟨f, hf_meas, hf_mem, rfl⟩
    have hint_Mf : Integrable (fun x => M x (f x)) P :=
      integrable_apply_of_ae_norm_le hM_meas hM_int hf_meas hR
        (hf_mem.mono fun x hx => hKR _ hx)
    have hcomm : inner ℝ w (∫ x, M x (f x) ∂P) = ∫ x, inner ℝ w (M x (f x)) ∂P := by
      simpa using ((innerSL ℝ w).integral_comp_comm hint_Mf).symm
    rw [hcomm]
    refine integral_mono_ae hint_inf ((innerSL ℝ w).integrable_comp hint_Mf) ?_
    filter_upwards [hf_mem] with x hx
    have hcont_y : Continuous (fun y => inner ℝ w (M x y)) :=
      (innerSL ℝ w).continuous.comp (M x).continuous
    exact csInf_le (hK_comp.image hcont_y).bddBelow ⟨f x, hx, rfl⟩
  -- Constructive measurable `ε`-optimal selection via a finite `δ`-net of compact `K`.
  have heps : ∀ ε : ℝ, 0 < ε →
      ∃ f : X → EuclideanSpace ℝ (Fin d),
        StronglyMeasurable f ∧ (∀ x, f x ∈ K) ∧
        (∫ x, M x (f x) ∂P) ∈ aumannIntegral P M K ∧
        inner ℝ w (∫ x, M x (f x) ∂P) ≤
          (∫ x, sInf ((fun y => inner ℝ w (M x y)) '' K) ∂P) + ε := by
    intro ε hε
    have hint_nn : 0 ≤ ∫ x, ‖M x‖ ∂P := integral_nonneg fun _ => norm_nonneg _
    have hdenom_pos : 0 < 1 + ‖w‖ * ∫ x, ‖M x‖ ∂P := by positivity
    let δ : ℝ := ε / (1 + ‖w‖ * ∫ x, ‖M x‖ ∂P)
    have hδ_pos : 0 < δ := div_pos hε hdenom_pos
    -- Extract a finite `δ`-net `t ⊆ K` using compactness of `K`.
    have hcov : K ⊆ ⋃ y ∈ K, Metric.ball y δ := fun y hy =>
      Set.mem_biUnion hy (Metric.mem_ball_self hδ_pos)
    rcases hK_comp.elim_finite_subcover_image (fun y _ => Metric.isOpen_ball) hcov with
      ⟨t_set, ht_sub, ht_fin, ht_cov⟩
    rcases hK_ne with ⟨y₀, hy₀⟩
    let t : Finset (EuclideanSpace ℝ (Fin d)) := insert y₀ ht_fin.toFinset
    have ht_ne : t.Nonempty := Finset.insert_nonempty y₀ _
    have ht_K : ∀ q ∈ t, q ∈ K := by
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq'
      · exact hy₀
      · exact ht_sub (ht_fin.mem_toFinset.mp hq')
    rcases measurable_finset_argmin M hM_meas w t ht_ne with ⟨f, hf_meas, hf_t, hf_min⟩
    have hf_K : ∀ x, f x ∈ K := fun x => ht_K (f x) (hf_t x)
    have hmem_A : (∫ x, M x (f x) ∂P) ∈ aumannIntegral P M K :=
      ⟨f, hf_meas.aestronglyMeasurable, Eventually.of_forall hf_K, rfl⟩
    have hint_Mf : Integrable (fun x => M x (f x)) P :=
      integrable_apply_of_ae_norm_le hM_meas hM_int hf_meas.aestronglyMeasurable hR
        (Eventually.of_forall fun x => hKR _ (hf_K x))
    have hcomm : inner ℝ w (∫ x, M x (f x) ∂P) = ∫ x, inner ℝ w (M x (f x)) ∂P := by
      simpa using ((innerSL ℝ w).integral_comp_comm hint_Mf).symm
    have hpt_le : ∀ x, inner ℝ w (M x (f x)) ≤
        sInf ((fun y => inner ℝ w (M x y)) '' K) + (‖w‖ * δ) * ‖M x‖ := by
      intro x
      have hge : inner ℝ w (M x (f x)) - (‖w‖ * δ) * ‖M x‖ ≤
          sInf ((fun y => inner ℝ w (M x y)) '' K) := by
        refine le_csInf ⟨inner ℝ w (M x y₀), y₀, hy₀, rfl⟩ ?_
        rintro _ ⟨y, hyK, rfl⟩
        rcases Set.mem_iUnion₂.mp (ht_cov hyK) with ⟨q, hqt, hyq⟩
        have hq_mem : q ∈ t := Finset.mem_insert_of_mem (ht_fin.mem_toFinset.mpr hqt)
        have h1 : inner ℝ w (M x (f x)) ≤ inner ℝ w (M x q) := hf_min x q hq_mem
        have hdiff : inner ℝ w (M x q) - inner ℝ w (M x y) ≤ (‖w‖ * δ) * ‖M x‖ := by
          rw [← inner_sub_right, ← map_sub]
          calc inner ℝ w (M x (q - y)) ≤ ‖w‖ * ‖M x (q - y)‖ := real_inner_le_norm _ _
            _ ≤ ‖w‖ * (‖M x‖ * ‖q - y‖) :=
                mul_le_mul_of_nonneg_left ((M x).le_opNorm _) (norm_nonneg w)
            _ ≤ ‖w‖ * (‖M x‖ * δ) := by
                have hdist : ‖q - y‖ ≤ δ := by
                  rw [← dist_eq_norm, dist_comm]
                  exact (Metric.mem_ball.mp hyq).le
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hdist (norm_nonneg _)) (norm_nonneg w)
            _ = (‖w‖ * δ) * ‖M x‖ := by ring
        linarith
      linarith
    have hint_le : inner ℝ w (∫ x, M x (f x) ∂P) ≤
        (∫ x, sInf ((fun y => inner ℝ w (M x y)) '' K) ∂P) + ε := by
      rw [hcomm]
      calc ∫ x, inner ℝ w (M x (f x)) ∂P
          ≤ ∫ x, (sInf ((fun y => inner ℝ w (M x y)) '' K) + (‖w‖ * δ) * ‖M x‖) ∂P :=
            integral_mono ((innerSL ℝ w).integrable_comp hint_Mf)
              (hint_inf.add (hM_int.const_mul (‖w‖ * δ))) hpt_le
        _ = (∫ x, sInf ((fun y => inner ℝ w (M x y)) '' K) ∂P) + (‖w‖ * δ) * ∫ x, ‖M x‖ ∂P := by
            rw [integral_add hint_inf (hM_int.const_mul (‖w‖ * δ)), integral_const_mul]
        _ ≤ (∫ x, sInf ((fun y => inner ℝ w (M x y)) '' K) ∂P) + ε := by
            have hmul_le : (‖w‖ * δ) * ∫ x, ‖M x‖ ∂P ≤ ε := by
              dsimp only [δ]
              have hprod : (‖w‖ * (ε / (1 + ‖w‖ * ∫ x, ‖M x‖ ∂P))) * ∫ x, ‖M x‖ ∂P =
                  ε * ((‖w‖ * ∫ x, ‖M x‖ ∂P) / (1 + ‖w‖ * ∫ x, ‖M x‖ ∂P)) := by ring
              rw [hprod]
              have hfrac : (‖w‖ * ∫ x, ‖M x‖ ∂P) / (1 + ‖w‖ * ∫ x, ‖M x‖ ∂P) ≤ 1 := by
                rw [div_le_one hdenom_pos]; linarith
              calc ε * ((‖w‖ * ∫ x, ‖M x‖ ∂P) / (1 + ‖w‖ * ∫ x, ‖M x‖ ∂P))
                  ≤ ε * 1 := mul_le_mul_of_nonneg_left hfrac hε.le
                _ = ε := mul_one ε
            linarith
    exact ⟨f, hf_meas, hf_K, hmem_A, hint_le⟩
  -- Deduce exact `sInf` equality from `hlower` and `heps`.
  have hA_ne : (aumannIntegral P M K).Nonempty := by
    rcases hK_ne with ⟨y₀, hy₀⟩
    exact ⟨∫ x, M x y₀ ∂P, fun _ => y₀, aestronglyMeasurable_const, Eventually.of_forall (fun _ => hy₀), rfl⟩
  have hsInf_eq : sInf ((fun z => inner ℝ w z) '' aumannIntegral P M K) =
      ∫ x, sInf ((fun y => inner ℝ w (M x y)) '' K) ∂P := by
    apply le_antisymm
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      rcases heps ε hε with ⟨f, _, _, hmem, hle⟩
      have hbdd : BddBelow ((fun z => inner ℝ w z) '' aumannIntegral P M K) :=
        ⟨∫ x, sInf ((fun y => inner ℝ w (M x y)) '' K) ∂P, by
          rintro _ ⟨z, hz, rfl⟩; exact hlower z hz⟩
      exact (csInf_le hbdd ⟨∫ x, M x (f x) ∂P, hmem, rfl⟩).trans hle
    · refine le_csInf (hA_ne.image _) ?_
      rintro _ ⟨z, hz, rfl⟩
      exact hlower z hz
  exact ⟨hint_inf, hsInf_eq, heps⟩

/-! ### Section 3: First-Order Convexity and `L`-Smoothness Inequalities -/

/-- Directional derivative of `t ↦ φ (x + t • v)` from `HasGradientAt φ (g (x + t • v)) (x + t • v)`. -/
lemma hasDerivAt_line_of_hasGradientAt {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : ∀ z, HasGradientAt φ (g z) z) (x v : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun s : ℝ => φ (x + s • v)) (inner ℝ (g (x + t • v)) v) t := by
  have hline : HasDerivAt (fun s : ℝ => x + s • v) v t := by
    have h1 : HasFDerivAt (fun s : ℝ => s • v) (ContinuousLinearMap.toSpanSingleton ℝ v) t :=
      (ContinuousLinearMap.toSpanSingleton ℝ v).hasFDerivAt
    have h2 : HasDerivAt (fun s : ℝ => s • v) v t := by
      simpa using h1.hasDerivAt
    exact h2.const_add x
  have hcomp := (hg (x + t • v)).hasFDerivAt.comp_hasDerivAt t hline
  rw [InnerProductSpace.toDual_apply_apply] at hcomp
  exact hcomp

/-- First-order convexity lower bound: `φ x + ⟨g x, y - x⟩ ≤ φ y`. -/
lemma convex_first_order_lower {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hconv : ConvexOn ℝ Set.univ φ) (hg : ∀ z, HasGradientAt φ (g z) z)
    (x y : EuclideanSpace ℝ (Fin n)) :
    φ x + inner ℝ (g x) (y - x) ≤ φ y := by
  have hderiv := hasDerivAt_line_of_hasGradientAt hg x (y - x) 0
  simp only [zero_smul, add_zero] at hderiv
  have htend : Tendsto (fun t : ℝ => (φ (x + t • (y - x)) - φ x) / t) (𝓝[>] (0 : ℝ))
      (𝓝 (inner ℝ (g x) (y - x))) := by
    have h1 := hderiv.tendsto_slope_zero_right
    simpa [smul_eq_mul, div_eq_inv_mul] using h1
  have hle_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (φ (x + t • (y - x)) - φ x) / t ≤ φ y - φ x := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have ht_pos : 0 < t := ht.1
    have ht_lt : t < 1 := ht.2
    have hpt : x + t • (y - x) = (1 - t) • x + t • y := by module
    have hcv := hconv.2 (Set.mem_univ x) (Set.mem_univ y) (by linarith : 0 ≤ 1 - t) ht_pos.le (by ring)
    rw [hpt]
    rw [div_le_iff₀ ht_pos]
    simp only [smul_eq_mul] at hcv
    linarith
  have hlim : inner ℝ (g x) (y - x) ≤ φ y - φ x :=
    le_of_tendsto htend hle_ev
  linarith

/-- `L`-smoothness quadratic upper bound: `φ y ≤ φ x + ⟨g x, y - x⟩ + (L / 2) * ‖y - x‖^2`. -/
lemma smooth_quadratic_upper {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L : NNReal} (hg : ∀ z, HasGradientAt φ (g z) z) (hL : LipschitzWith L g)
    (x y : EuclideanSpace ℝ (Fin n)) :
    φ y ≤ φ x + inner ℝ (g x) (y - x) + ((L : ℝ) / 2) * ‖y - x‖ ^ 2 := by
  let v : EuclideanSpace ℝ (Fin n) := y - x
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => φ (x + s • v)) (inner ℝ (g (x + t • v)) v) t :=
    fun t _ => hasDerivAt_line_of_hasGradientAt hg x v t
  have hcont_line : Continuous (fun t : ℝ => x + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hcont_deriv : Continuous (fun t : ℝ => inner ℝ (g (x + t • v)) v) :=
    (hL.continuous.comp hcont_line).inner continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_deriv.intervalIntegrable 0 1)
  have h01 : x + (1 : ℝ) • v = y := by simp [v]
  have h00 : x + (0 : ℝ) • v = x := by simp
  rw [h01, h00] at hftc
  have hsub_eq : φ y - φ x - inner ℝ (g x) v =
      ∫ t in (0 : ℝ)..1, inner ℝ (g (x + t • v) - g x) v := by
    have hconst : inner ℝ (g x) v = ∫ _t in (0 : ℝ)..1, inner ℝ (g x) v := by
      simp [intervalIntegral.integral_const]
    rw [← hftc, hconst, ← intervalIntegral.integral_sub (hcont_deriv.intervalIntegrable 0 1)
      (continuous_const.intervalIntegrable 0 1)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [inner_sub_left]
  have hint_le : ∫ t in (0 : ℝ)..1, inner ℝ (g (x + t • v) - g x) v ≤
      ∫ t in (0 : ℝ)..1, ((L : ℝ) * ‖v‖ ^ 2) * t := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (((hL.continuous.comp hcont_line).sub continuous_const).inner continuous_const |>.intervalIntegrable 0 1)
      ((continuous_const.mul continuous_id).intervalIntegrable 0 1) fun t ht => ?_
    have hlip : ‖g (x + t • v) - g x‖ ≤ (L : ℝ) * ‖t • v‖ := by
      have h1 := hL.dist_le_mul (x + t • v) x
      simpa [dist_eq_norm] using h1
    calc inner ℝ (g (x + t • v) - g x) v
        ≤ ‖g (x + t • v) - g x‖ * ‖v‖ := real_inner_le_norm _ _
      _ ≤ ((L : ℝ) * ‖t • v‖) * ‖v‖ := mul_le_mul_of_nonneg_right hlip (norm_nonneg v)
      _ = ((L : ℝ) * (|t| * ‖v‖)) * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ = ((L : ℝ) * ‖v‖ ^ 2) * t := by rw [abs_of_nonneg ht.1]; ring
  have hint_t : ∫ t in (0 : ℝ)..1, ((L : ℝ) * ‖v‖ ^ 2) * t = ((L : ℝ) / 2) * ‖v‖ ^ 2 := by
    rw [intervalIntegral.integral_const_mul]
    have hid : ∫ t in (0 : ℝ)..1, t = (1 : ℝ) / 2 := by
      have hid2 : ∫ t in (0 : ℝ)..1, (2 : ℝ) * t = 1 := by
        have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => s ^ 2) ((2 : ℝ) * t) t := fun t _ => by
          simpa using hasDerivAt_pow 2 t
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((continuous_const.mul continuous_id).intervalIntegrable 0 1)]
        norm_num
      rw [intervalIntegral.integral_const_mul] at hid2
      linarith
    rw [hid]
    ring
  rw [hint_t] at hint_le
  linarith [hsub_eq]

/-! ### Section 4: Jaggi's Frank–Wolfe Convergence Theorem -/

/-- Unified Frank–Wolfe convergence theorem (covering both exact `C_err = 0` and inexact `C_err = δ`). -/
lemma frankWolfe_rate_general {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA_conv : Convex ℝ A)
    {D : ℝ} (_hD_nn : 0 ≤ D) (hA_diam : ∀ z₁ ∈ A, ∀ z₂ ∈ A, ‖z₁ - z₂‖ ≤ D)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L : NNReal} (hconv : ConvexOn ℝ Set.univ φ)
    (hg : ∀ z, HasGradientAt φ (g z) z) (hL : LipschitzWith L g)
    {C_err : ℝ} (hCerr_nn : 0 ≤ C_err)
    (z s : ℕ → EuclideanSpace ℝ (Fin n))
    (hz0 : z 0 ∈ A) (hs : ∀ k, s k ∈ A)
    (hstep : ∀ k, z (k + 1) = (1 - 2 / ((k : ℝ) + 2)) • z k + (2 / ((k : ℝ) + 2)) • s k)
    (hlmo : ∀ k, ∀ z' ∈ A, inner ℝ (g (z k)) (s k) ≤ inner ℝ (g (z k)) z' + C_err / (2 * ((k : ℝ) + 2))) :
    (∀ k, z k ∈ A) ∧
    (∀ k, 1 ≤ k → ∀ zStar ∈ A,
      φ (z k) - φ zStar ≤ (2 * (L : ℝ) * D ^ 2 + C_err) / ((k : ℝ) + 2)) := by
  have hz_mem : ∀ k, z k ∈ A := by
    intro k
    induction k with
    | zero => exact hz0
    | succ k ih =>
      rw [hstep k]
      have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hγ_le : 2 / ((k : ℝ) + 2) ≤ 1 := by
        rw [div_le_one hk_pos]; linarith
      exact hA_conv ih (hs k) (by linarith) (by positivity) (by ring)
  refine ⟨hz_mem, ?_⟩
  intro k hk zStar hzStar
  set C : ℝ := 2 * (L : ℝ) * D ^ 2 + C_err
  have hC_nn : 0 ≤ C := by positivity
  -- Single-step descent inequality for every `j : ℕ`.
  have hdescent : ∀ j : ℕ,
      φ (z (j + 1)) - φ zStar ≤
        (1 - 2 / ((j : ℝ) + 2)) * (φ (z j) - φ zStar) + C / ((j : ℝ) + 2) ^ 2 := by
    intro j
    let γ : ℝ := 2 / ((j : ℝ) + 2)
    have hj_pos : (0 : ℝ) < (j : ℝ) + 2 := by positivity
    have hγ_nn : 0 ≤ γ := by positivity
    have hdiff : z (j + 1) - z j = γ • (s j - z j) := by
      rw [hstep j]; dsimp only [γ]; module
    have hup := smooth_quadratic_upper hg hL (z j) (z (j + 1))
    rw [hdiff, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hγ_nn, mul_pow] at hup
    have hdiam : ‖s j - z j‖ ^ 2 ≤ D ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hA_diam (s j) (hs j) (z j) (hz_mem j)) 2
    have hquad : ((L : ℝ) / 2) * (γ ^ 2 * ‖s j - z j‖ ^ 2) ≤ ((L : ℝ) / 2) * (γ ^ 2 * D ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiam (sq_nonneg γ)) (by positivity)
    have hlin : inner ℝ (g (z j)) (s j - z j) ≤ φ zStar - φ (z j) + C_err / (2 * ((j : ℝ) + 2)) := by
      have hl1 := hlmo j zStar hzStar
      have hl2 := convex_first_order_lower hconv hg (z j) zStar
      rw [inner_sub_right] at hl2 ⊢
      linarith
    have hlin_γ : γ * inner ℝ (g (z j)) (s j - z j) ≤
        γ * (φ zStar - φ (z j)) + γ * (C_err / (2 * ((j : ℝ) + 2))) := by
      have := mul_le_mul_of_nonneg_left hlin hγ_nn
      linarith
    have hC_term : γ * (C_err / (2 * ((j : ℝ) + 2))) + ((L : ℝ) / 2) * (γ ^ 2 * D ^ 2) =
        C / ((j : ℝ) + 2) ^ 2 := by
      dsimp only [γ, C]
      field_simp [hj_pos.ne']
      ring
    linarith
  -- Induction on `k ≥ 1`.
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      have h0 := hdescent 0
      simp only [Nat.cast_zero, zero_add] at h0 ⊢
      have h1 : (1 - 2 / (2 : ℝ)) = 0 := by norm_num
      rw [h1, zero_mul, zero_add] at h0
      have h2 : C / (2 : ℝ) ^ 2 ≤ C / ((1 : ℝ) + 2) := by
        have : C / 4 ≤ C / 3 := div_le_div_of_nonneg_left hC_nn (by norm_num) (by norm_num)
        linarith
      linarith
    · have hm_ge : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      have ihm := ih hm_ge
      have hdm := hdescent m
      have hm2_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hm3_pos : (0 : ℝ) < (m : ℝ) + 3 := by positivity
      have h1sub_nn : 0 ≤ 1 - 2 / ((m : ℝ) + 2) := by
        have : 2 / ((m : ℝ) + 2) ≤ 1 := by rw [div_le_one hm2_pos]; linarith
        linarith
      have hstep_le : (1 - 2 / ((m : ℝ) + 2)) * (φ (z m) - φ zStar) + C / ((m : ℝ) + 2) ^ 2 ≤
          (1 - 2 / ((m : ℝ) + 2)) * (C / ((m : ℝ) + 2)) + C / ((m : ℝ) + 2) ^ 2 := by
        linarith [mul_le_mul_of_nonneg_left ihm h1sub_nn]
      have halg : (1 - 2 / ((m : ℝ) + 2)) * (C / ((m : ℝ) + 2)) + C / ((m : ℝ) + 2) ^ 2 ≤
          C / (((m + 1 : ℕ) : ℝ) + 2) := by
        push_cast
        have hcomb : (1 - 2 / ((m : ℝ) + 2)) * (C / ((m : ℝ) + 2)) + C / ((m : ℝ) + 2) ^ 2 =
            C * (((m : ℝ) + 1) / ((m : ℝ) + 2) ^ 2) := by
          field_simp [hm2_pos.ne']
          ring
        rw [hcomb]
        have hfrac : ((m : ℝ) + 1) / ((m : ℝ) + 2) ^ 2 ≤ 1 / ((m : ℝ) + 1 + 2) := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hm2_pos) (by linarith)]
          nlinarith
        calc C * (((m : ℝ) + 1) / ((m : ℝ) + 2) ^ 2)
            ≤ C * (1 / ((m : ℝ) + 1 + 2)) := mul_le_mul_of_nonneg_left hfrac hC_nn
          _ = C / ((m : ℝ) + 1 + 2) := by ring
      exact hdm.trans (hstep_le.trans halg)

/-! ### Section 5: Assemble all three parts of `OMA.S_mo_421444.main` -/

theorem main_proof :
    ∀ {X : Type*} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
      {d n : ℕ}
      (M : X → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin n)))
      (K : Set (EuclideanSpace ℝ (Fin d))),
      StronglyMeasurable M →
      Integrable (fun x => ‖M x‖) P →
      K.Nonempty →
      IsCompact K →
      Convex ℝ K →
      ((aumannIntegral P M K).Nonempty ∧
       Convex ℝ (aumannIntegral P M K) ∧
       (∀ R : ℝ, 0 ≤ R → (∀ y ∈ K, ‖y‖ ≤ R) →
         ∀ z₁ ∈ aumannIntegral P M K, ∀ z₂ ∈ aumannIntegral P M K,
           ‖z₁ - z₂‖ ≤ 2 * R * ∫ x, ‖M x‖ ∂P)) ∧
      (∀ w : EuclideanSpace ℝ (Fin n),
        Integrable (fun x => sInf ((fun y => inner ℝ w (M x y)) '' K)) P ∧
        sInf ((fun z => inner ℝ w z) '' aumannIntegral P M K) =
          ∫ x, sInf ((fun y => inner ℝ w (M x y)) '' K) ∂P ∧
        (∀ ε : ℝ, 0 < ε →
          ∃ f : X → EuclideanSpace ℝ (Fin d),
            StronglyMeasurable f ∧ (∀ x, f x ∈ K) ∧
            (∫ x, M x (f x) ∂P) ∈ aumannIntegral P M K ∧
            inner ℝ w (∫ x, M x (f x) ∂P) ≤
              (∫ x, sInf ((fun y => inner ℝ w (M x y)) '' K) ∂P) + ε)) ∧
      (∀ (φ : EuclideanSpace ℝ (Fin n) → ℝ)
         (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
         (L : NNReal) (R : ℝ),
        0 ≤ R →
        (∀ y ∈ K, ‖y‖ ≤ R) →
        ConvexOn ℝ Set.univ φ →
        (∀ x, HasGradientAt φ (g x) x) →
        LipschitzWith L g →
        let D : ℝ := 2 * R * ∫ x, ‖M x‖ ∂P
        (∀ δ : ℝ, 0 < δ →
          ∃ (z s : ℕ → EuclideanSpace ℝ (Fin n)),
            (∀ k, z k ∈ aumannIntegral P M K) ∧
            (∀ k, ∃ f : X → EuclideanSpace ℝ (Fin d),
              StronglyMeasurable f ∧ (∀ x, f x ∈ K) ∧ s k = ∫ x, M x (f x) ∂P) ∧
            (∀ k, z (k + 1) =
              (1 - 2 / ((k : ℝ) + 2)) • z k + (2 / ((k : ℝ) + 2)) • s k) ∧
            (∀ k, 1 ≤ k → ∀ zStar ∈ aumannIntegral P M K,
              φ (z k) - φ zStar ≤ (2 * (L : ℝ) * D ^ 2 + δ) / ((k : ℝ) + 2))) ∧
        (∀ (z s : ℕ → EuclideanSpace ℝ (Fin n)),
          z 0 ∈ aumannIntegral P M K →
          (∀ k, s k ∈ aumannIntegral P M K) →
          (∀ k, ∀ z' ∈ aumannIntegral P M K,
            inner ℝ (g (z k)) (s k) ≤ inner ℝ (g (z k)) z') →
          (∀ k, z (k + 1) =
            (1 - 2 / ((k : ℝ) + 2)) • z k + (2 / ((k : ℝ) + 2)) • s k) →
          (∀ k, z k ∈ aumannIntegral P M K) ∧
          (∀ k, 1 ≤ k → ∀ zStar ∈ aumannIntegral P M K,
            φ (z k) - φ zStar ≤ (2 * (L : ℝ) * D ^ 2) / ((k : ℝ) + 2)))) := by
  intro X _ P _ d n M K hM_meas hM_int hK_ne hK_comp hK_conv
  have hp1 := part1_geometry P M K hM_meas hM_int hK_ne hK_comp hK_conv
  refine ⟨hp1, fun w => part2_linear_duality P M K hM_meas hM_int hK_ne hK_comp w, ?_⟩
  intro φ g L R hR hKR hconv hg hL
  dsimp only
  set D : ℝ := 2 * R * ∫ x, ‖M x‖ ∂P
  have hD_nn : 0 ≤ D := mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)
  have hA_ne : (aumannIntegral P M K).Nonempty := hp1.1
  have hA_conv : Convex ℝ (aumannIntegral P M K) := hp1.2.1
  have hA_diam : ∀ z₁ ∈ aumannIntegral P M K, ∀ z₂ ∈ aumannIntegral P M K, ‖z₁ - z₂‖ ≤ D :=
    hp1.2.2 R hR hKR
  constructor
  · -- Part 3a: Unconditional constructive Frank–Wolfe sequence via measurable `ε_k`-LMO.
    intro δ hδ
    -- Choose an `ε`-LMO oracle function for every direction `w` and `ε > 0`.
    have hlmo_ex : ∀ (w : EuclideanSpace ℝ (Fin n)) (ε : ℝ), 0 < ε →
        ∃ f : X → EuclideanSpace ℝ (Fin d),
          StronglyMeasurable f ∧ (∀ x, f x ∈ K) ∧
          (∫ x, M x (f x) ∂P) ∈ aumannIntegral P M K ∧
          ∀ z' ∈ aumannIntegral P M K,
            inner ℝ w (∫ x, M x (f x) ∂P) ≤ inner ℝ w z' + ε := by
      intro w ε hε
      have hp2 := part2_linear_duality P M K hM_meas hM_int hK_ne hK_comp w
      rcases hp2.2.2 ε hε with ⟨f, hf_meas, hf_K, hmem, hle⟩
      refine ⟨f, hf_meas, hf_K, hmem, fun z' hz' => ?_⟩
      have hbdd : BddBelow ((fun z => inner ℝ w z) '' aumannIntegral P M K) := by
        rcases hp2 with ⟨_, hsInf_eq, _⟩
        -- Since `sInf` equals the integral and every `z' ∈ A` satisfies `∫ sInf ≤ inner w z'`,
        -- we obtain the lower bound directly from `part2_linear_duality`'s integral bound.
        refine ⟨- (‖w‖ * R * ∫ x, ‖M x‖ ∂P), ?_⟩
        rintro _ ⟨z, ⟨fz, hfz_meas, hfz_mem, rfl⟩, rfl⟩
        have hint_Mfz : Integrable (fun x => M x (fz x)) P :=
          integrable_apply_of_ae_norm_le hM_meas hM_int hfz_meas hR
            (hfz_mem.mono fun x hx => hKR _ hx)
        have hcomm : inner ℝ w (∫ x, M x (fz x) ∂P) = ∫ x, inner ℝ w (M x (fz x)) ∂P := by
          simpa using ((innerSL ℝ w).integral_comp_comm hint_Mfz).symm
        dsimp only
        rw [hcomm, ← integral_const_mul, ← integral_neg]
        refine integral_mono_ae ((hM_int.const_mul (‖w‖ * R)).neg) ((innerSL ℝ w).integrable_comp hint_Mfz) ?_
        filter_upwards [hfz_mem] with x hx
        have habs : |inner ℝ w (M x (fz x))| ≤ ‖w‖ * R * ‖M x‖ := by
          calc |inner ℝ w (M x (fz x))| ≤ ‖w‖ * ‖M x (fz x)‖ := abs_real_inner_le_norm _ _
            _ ≤ ‖w‖ * (‖M x‖ * ‖fz x‖) := mul_le_mul_of_nonneg_left ((M x).le_opNorm _) (norm_nonneg w)
            _ ≤ ‖w‖ * (‖M x‖ * R) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hKR _ hx) (norm_nonneg _)) (norm_nonneg w)
            _ = ‖w‖ * R * ‖M x‖ := by ring
        linarith [(abs_le.mp habs).1]
      have hle_z' : ∫ x, sInf ((fun y => inner ℝ w (M x y)) '' K) ∂P ≤ inner ℝ w z' := by
        rw [← hp2.2.1]
        exact csInf_le hbdd ⟨z', hz', rfl⟩
      linarith
    choose fOracle hf_meas hf_K hf_mem hf_opt using hlmo_ex
    -- Define the Frank–Wolfe iterate sequence `z` recursively.
    let z0 : EuclideanSpace ℝ (Fin n) := Classical.choose hA_ne
    have hz0 : z0 ∈ aumannIntegral P M K := Classical.choose_spec hA_ne
    let ε : ℕ → ℝ := fun k => δ / (2 * ((k : ℝ) + 2))
    have hε_pos : ∀ k : ℕ, 0 < ε k := fun k => by dsimp only [ε]; positivity
    let z : ℕ → EuclideanSpace ℝ (Fin n) := Nat.rec z0 fun k zk =>
      (1 - 2 / ((k : ℝ) + 2)) • zk +
        (2 / ((k : ℝ) + 2)) • ∫ x, M x (fOracle (g zk) (ε k) (hε_pos k) x) ∂P
    let s : ℕ → EuclideanSpace ℝ (Fin n) := fun k =>
      ∫ x, M x (fOracle (g (z k)) (ε k) (hε_pos k) x) ∂P
    have hs_mem : ∀ k, s k ∈ aumannIntegral P M K := fun k => hf_mem (g (z k)) (ε k) (hε_pos k)
    have hstep : ∀ k, z (k + 1) = (1 - 2 / ((k : ℝ) + 2)) • z k + (2 / ((k : ℝ) + 2)) • s k :=
      fun _ => rfl
    have hlmo : ∀ k, ∀ z' ∈ aumannIntegral P M K,
        inner ℝ (g (z k)) (s k) ≤ inner ℝ (g (z k)) z' + δ / (2 * ((k : ℝ) + 2)) :=
      fun k z' hz' => hf_opt (g (z k)) (ε k) (hε_pos k) z' hz'
    have hfw := frankWolfe_rate_general hA_conv hD_nn hA_diam hconv hg hL hδ.le z s hz0 hs_mem hstep hlmo
    exact ⟨z, s, hfw.1, fun k => ⟨fOracle (g (z k)) (ε k) (hε_pos k),
      hf_meas _ _ _, hf_K _ _ _, rfl⟩, hstep, hfw.2⟩
  · -- Part 3b: Sharp `2 L D^2 / (k + 2)` rate for exact Frank–Wolfe steps.
    intro z s hz0 hs hlmo hstep
    have hlmo' : ∀ k, ∀ z' ∈ aumannIntegral P M K,
        inner ℝ (g (z k)) (s k) ≤ inner ℝ (g (z k)) z' + (0 : ℝ) / (2 * ((k : ℝ) + 2)) := by
      intro k z' hz'
      simpa using hlmo k z' hz'
    have hfw := frankWolfe_rate_general hA_conv hD_nn hA_diam hconv hg hL le_rfl z s hz0 hs hstep hlmo'
    refine ⟨hfw.1, fun k hk zStar hzStar => ?_⟩
    simpa using hfw.2 k hk zStar hzStar

end OMA.P_mo_421444

/-- Main theorem establishing `OMA.S_mo_421444.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_421444.main :=
  OMA.P_mo_421444.main_proof
