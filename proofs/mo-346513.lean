import OMAStatements.S_mo_346513
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic
import Mathlib.Topology.Compactification.OnePoint.Basic

namespace MO346513Proof

open OMA.S_mo_346513 Filter Topology Set Metric Matrix
open scoped BigOperators

abbrev Mat3 : Type := Matrix (Fin 3) (Fin 3) ℂ
abbrev GL3 : Type := Matrix.GeneralLinearGroup (Fin 3) ℂ
abbrev Vec3 : Type := Fin 3 → ℂ

lemma localChart_coe (z w : ℂ) : localChart (z : CP1) w = ((z + w : ℂ) : CP1) := rfl

lemma localChart_top (w : ℂ) : localChart OnePoint.infty w = invChart w := rfl

lemma localChart_zero (p : CP1) : localChart p 0 = p := by
  induction p using OnePoint.rec with
  | infty => change invChart 0 = OnePoint.infty; simp [invChart]
  | coe z => change ((z + 0 : ℂ) : CP1) = (z : CP1); simp

lemma continuous_invChart : Continuous invChart := by
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hw : w = 0
  · subst hw
    rw [ContinuousAt, invChart, if_pos rfl, _root_.tendsto_nhds]
    intro U hU hinf
    have hKcp : IsCompact (((fun x : ℂ => (x : CP1)) ⁻¹' U)ᶜ) :=
      ((OnePoint.isOpen_iff_of_mem hinf).mp hU).2
    rcases hKcp.isBounded.exists_pos_norm_le with ⟨R, hRpos, hKR⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (inv_pos.mpr (by linarith : 0 < R + 1))]
      with z hz
    by_cases hz0 : z = 0
    · simpa [invChart, hz0] using hinf
    · change (if z = 0 then OnePoint.infty else ((z⁻¹ : ℂ) : CP1)) ∈ U
      rw [if_neg hz0]
      by_contra hnot
      have hle : ‖z⁻¹‖ ≤ R := hKR z⁻¹ hnot
      rw [norm_inv] at hle
      rw [mem_ball_zero_iff] at hz
      have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have h1 : ‖z‖ * (R + 1) < 1 := by
        simpa only [inv_mul_cancel₀ (show (R +
        1 : ℝ) ≠ 0 by linarith)] using mul_lt_mul_of_pos_right hz (show (0 : ℝ) < R + 1 by linarith)
      have h2 : 1 ≤ ‖z‖ * R := (inv_le_iff_one_le_mul₀' hzpos).mp hle
      nlinarith
  · have hev : invChart =ᶠ[nhds w] fun z : ℂ => ((z⁻¹ : ℂ) : CP1) := by
      filter_upwards [isOpen_ne.mem_nhds hw] with z hz
      exact if_neg hz
    exact ContinuousAt.congr
      (OnePoint.continuous_coe.continuousAt.comp (continuousAt_inv₀ hw)) hev.symm

lemma continuous_localChart (p : CP1) : Continuous (localChart p) := by
  induction p using OnePoint.rec with
  | infty => exact continuous_invChart
  | coe z => exact OnePoint.continuous_coe.comp (continuous_const.add continuous_id)

lemma isOpen_coe_image {s : Set ℂ} (hs : IsOpen s) : IsOpen ((fun z : ℂ => (z : CP1)) '' s) :=
  OnePoint.isOpenEmbedding_coe.isOpenMap s hs

lemma invChart_ball_eq (r : ℝ) (hr : 0 < r) :
    invChart '' Metric.ball (0 : ℂ) r =
      {OnePoint.infty} ∪ (fun z : ℂ => (z : CP1)) '' {z : ℂ | r⁻¹ < ‖z‖} := by
  ext q
  induction q using OnePoint.rec with
  | infty =>
    simp only [mem_image, mem_ball_zero_iff, mem_union, mem_singleton_iff, true_or, iff_true]
    exact ⟨0, by simpa using hr, by simp [invChart]⟩
  | coe z =>
    simp only [mem_image, mem_ball_zero_iff, mem_union, mem_singleton_iff,
      OnePoint.coe_ne_infty, false_or, OnePoint.coe_eq_coe, exists_eq_right]
    change (∃ x, ‖x‖ < r ∧ invChart x = (z : CP1)) ↔ r⁻¹ < ‖z‖
    constructor
    · rintro ⟨w, hw, hzw⟩
      by_cases hw0 : w = 0
      · simp [invChart, hw0] at hzw
      · simp only [invChart, if_neg hw0, OnePoint.coe_eq_coe] at hzw
        subst hzw
        rw [norm_inv]
        exact inv_strictAnti₀ (norm_pos_iff.mpr hw0) hw
    · intro hz
      have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (inv_nonneg.mpr hr.le) hz)
      refine ⟨z⁻¹, ?_, by simp [invChart, hz0]⟩
      rw [norm_inv]; exact (inv_lt_comm₀ hr (norm_pos_iff.mpr hz0)).mp hz

lemma isOpen_invChart_image {s : Set ℂ} (hs : IsOpen s) : IsOpen (invChart '' s) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨w, hw, rfl⟩
  rcases Metric.isOpen_iff.mp hs w hw with ⟨r, hr, hsub⟩
  refine Filter.mem_of_superset ?_ (Set.image_mono hsub)
  by_cases hw0 : w = 0
  · subst hw0
    rw [invChart_ball_eq r hr]
    have hmem_inf : OnePoint.infty ∈
        ({OnePoint.infty} : Set CP1) ∪ (fun z : ℂ => (z : CP1)) '' {z : ℂ | r⁻¹ < ‖z‖} :=
      Set.mem_union_left _ (Set.mem_singleton OnePoint.infty)
    refine IsOpen.mem_nhds ?_ (by
      rw [show invChart 0 = OnePoint.infty from if_pos rfl]; exact hmem_inf)
    have heq : ({OnePoint.infty} : Set CP1) ∪ (fun z : ℂ => (z : CP1)) '' {z : ℂ | r⁻¹ < ‖z‖} =
        ((fun z : ℂ => (z : CP1)) '' Metric.closedBall (0 : ℂ) r⁻¹)ᶜ := by
      ext q
      induction q using OnePoint.rec with
      | infty => simp
      | coe z => simp [Metric.mem_closedBall, dist_zero_right]
    rw [heq]
    exact ((isCompact_closedBall (0 : ℂ) r⁻¹).image OnePoint.continuous_coe).isClosed.isOpen_compl
  · let r' := min r (‖w‖ / 2)
    have hr' : 0 < r' := lt_min hr (half_pos (norm_pos_iff.mpr hw0))
    refine Filter.mem_of_superset ?_ (Set.image_mono (Metric.ball_subset_ball (min_le_left r (‖w‖ /
      2))))
    have h0not : ∀ z ∈ Metric.ball w r', z ≠ 0 := by
      intro z hz h0
      rw [h0, mem_ball, dist_zero_left] at hz
      linarith [lt_of_lt_of_le hz (min_le_right _ _), norm_nonneg w]
    have himg : invChart '' Metric.ball w r' =
        (fun z : ℂ => (z : CP1)) '' {z : ℂ | z ≠ 0 ∧ z⁻¹ ∈ Metric.ball w r'} := by
      ext q; simp only [mem_image]
      constructor
      · rintro ⟨z, hz, rfl⟩
        rw [invChart, if_neg (h0not z hz)]
        exact ⟨z⁻¹, ⟨inv_ne_zero (h0not z hz), by simpa using hz⟩, rfl⟩
      · rintro ⟨z, ⟨hz, hzi⟩, rfl⟩
        exact ⟨z⁻¹, hzi, by simp [invChart, hz]⟩
    rw [himg]
    have hop_inv : IsOpen {z : ℂ | z ≠ 0 ∧ z⁻¹ ∈ Metric.ball w r'} := by
      rw [isOpen_iff_mem_nhds]
      rintro z ⟨hz, hzi⟩
      filter_upwards [isOpen_ne.mem_nhds hz,
        (continuousAt_inv₀ hz).eventually (Metric.isOpen_ball.mem_nhds hzi)] with u hu1 hu2
      exact ⟨hu1, hu2⟩
    exact (isOpen_coe_image hop_inv).mem_nhds
      ⟨w⁻¹, ⟨inv_ne_zero hw0, by rw [inv_inv]; exact mem_ball_self hr'⟩, by simp [invChart, hw0]⟩

lemma isOpen_localChart_image (p : CP1) {s : Set ℂ} (hs : IsOpen s) :
    IsOpen (localChart p '' s) := by
  induction p using OnePoint.rec with
  | infty => exact isOpen_invChart_image hs
  | coe z =>
    have heq : localChart (z : CP1) '' s =
        (fun ζ : ℂ => (ζ : CP1)) '' ((fun w : ℂ => z + w) '' s) := by
      rw [← Set.image_comp]; rfl
    rw [heq]
    exact isOpen_coe_image ((isOpenMap_add_left z) s hs)

lemma isHolomorphicAtCP1_coe {k : ℕ} {f : CP1 → Fin k → ℂ} {z : ℂ} :
    IsHolomorphicAtCP1 f (z : CP1) ↔ DifferentiableAt ℂ (fun ζ : ℂ => f (ζ : CP1)) z := by
  constructor
  · intro h
    have hc : (fun ζ : ℂ => f (ζ : CP1)) =
        (fun w : ℂ => f (localChart (z : CP1) w)) ∘ (fun ζ => ζ - z) := by
      ext ζ; simp [localChart_coe]
    rw [hc]
    have h' : DifferentiableAt ℂ (fun w : ℂ => f (localChart (z : CP1) w)) (z - z) := by
      rw [sub_self]; exact h
    exact DifferentiableAt.comp (g := fun w : ℂ => f (localChart (z : CP1) w))
      (f := fun ζ : ℂ => ζ - z) z h' (differentiableAt_id.sub (differentiableAt_const z))
  · intro h
    unfold IsHolomorphicAtCP1
    have h' : DifferentiableAt ℂ (fun ζ : ℂ => f (ζ : CP1)) (z + 0) := by
      rw [add_zero]; exact h
    exact DifferentiableAt.comp (g := fun ζ : ℂ => f (ζ : CP1))
      (f := fun w : ℂ => z + w) 0 h' ((differentiableAt_const z).add differentiableAt_id)

lemma isHolomorphicOn_diffOn_chart {k : ℕ} {f : CP1 → Fin k → ℂ} {V : Set CP1}
    (hf : IsHolomorphicOnCP1 f V) (p : CP1) {r : ℝ} (hsub : localChart p '' Metric.ball 0 r ⊆ V) :
    DifferentiableOn ℂ (fun w : ℂ => f (localChart p w)) (Metric.ball 0 r) := by
  intro w hw
  refine DifferentiableAt.differentiableWithinAt ?_
  have hfq := hf.2 (localChart p w) (hsub ⟨w, hw, rfl⟩)
  induction p using OnePoint.rec with
  | infty =>
    by_cases hw0 : w = 0
    · subst hw0; rw [localChart_zero] at hfq; exact hfq
    · simp only [localChart_top, invChart, if_neg hw0] at hfq
      rw [isHolomorphicAtCP1_coe] at hfq
      have hev : (fun u : ℂ => f (localChart OnePoint.infty u)) =ᶠ[nhds w]
          ((fun ζ : ℂ => f (ζ : CP1)) ∘ fun u : ℂ => u⁻¹) := by
        filter_upwards [isOpen_ne.mem_nhds hw0] with u hu
        simp [localChart_top, invChart, hu]
      exact (DifferentiableAt.comp (g := fun ζ : ℂ => f (ζ : CP1)) (f := fun u : ℂ => u⁻¹) w hfq
        (differentiableAt_inv hw0)).congr_of_eventuallyEq hev
  | coe z =>
    simp only [localChart_coe] at hfq
    rw [isHolomorphicAtCP1_coe] at hfq
    exact DifferentiableAt.comp (g := fun ζ : ℂ => f (ζ : CP1)) (f := fun u : ℂ => z + u) w hfq
      ((differentiableAt_const z).add differentiableAt_id)

lemma analyticContinuation_unique {k : ℕ} {U : Set CP1} {γ : ℝ → CP1}
    {g₀ : Filter.Germ (nhds (γ 0)) (Fin k → ℂ)}
    {g₁ g₂ : Filter.Germ (nhds (γ 1)) (Fin k → ℂ)}
    (h₁ : AnalyticContinuation U γ g₀ g₁) (h₂ : AnalyticContinuation U γ g₀ g₂) :
    g₁ = g₂ := by
  rcases h₁ with ⟨hpath, G₁, hG₁0, hG₁1, hloc₁⟩
  rcases h₂ with ⟨_, G₂, hG₂0, hG₂1, hloc₂⟩
  let S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | G₁ t = G₂ t}
  have h0S : (0 : ℝ) ∈ S := ⟨left_mem_Icc.mpr zero_le_one, hG₁0.trans hG₂0.symm⟩
  suffices hsub : Icc (0 : ℝ) 1 ⊆ S from
    hG₁1.symm.trans ((hsub (right_mem_Icc.mpr zero_le_one)).2.trans hG₂1)
  have hopen : ∀ t ∈ S, ∃ ε > 0, ∀ s ∈ Icc (0 : ℝ) 1, |s - t| < ε → s ∈ S := by
    rintro t ⟨ht, hGt⟩
    rcases hloc₁ t ht with ⟨_, f₁, _, _, δ₁, hδ₁, h₁s⟩
    rcases hloc₂ t ht with ⟨_, f₂, _, _, δ₂, hδ₂, h₂s⟩
    have heq_t : (f₁ : Filter.Germ (nhds (γ t)) (Fin k → ℂ)) = f₂ :=
      (h₁s t ht (by simp [hδ₁])).2.symm.trans (hGt.trans (h₂s t ht (by simp [hδ₂])).2)
    rcases mem_nhds_iff.mp (Filter.Germ.coe_eq.mp heq_t) with ⟨W, hWsub, hWop, hWt⟩
    rcases Metric.mem_nhdsWithin_iff.mp ((hpath.1 t ht).eventually (hWop.mem_nhds hWt))
      with ⟨δ₃, hδ₃, h₃s⟩
    refine ⟨min (min δ₁ δ₂) δ₃, lt_min (lt_min hδ₁ hδ₂) hδ₃, fun s hs hst => ⟨hs, ?_⟩⟩
    have hsW : γ s ∈ W :=
      h₃s ⟨by simpa [Real.dist_eq] using lt_of_lt_of_le hst (min_le_right _ _), hs⟩
    rw [(h₁s s hs (lt_of_lt_of_le hst ((min_le_left _ _).trans (min_le_left _ _)))).2,
      (h₂s s hs (lt_of_lt_of_le hst ((min_le_left _ _).trans (min_le_right _ _)))).2,
      Filter.Germ.coe_eq]
    exact Filter.mem_of_superset (hWop.mem_nhds hsW) hWsub
  have hclosed : ∀ t ∈ Icc (0 : ℝ) 1, (∀ ε > 0, ∃ s ∈ S, |s - t| < ε) → t ∈ S := by
    intro t ht hcl
    rcases hloc₁ t ht with ⟨V₁, f₁, hf₁, _, δ₁, hδ₁, h₁s⟩
    rcases hloc₂ t ht with ⟨V₂, f₂, hf₂, _, δ₂, hδ₂, h₂s⟩
    have htV : γ t ∈ V₁ ∩ V₂ := ⟨(h₁s t ht (by simp [hδ₁])).1, (h₂s t ht (by simp [hδ₂])).1⟩
    have hop_pre : IsOpen (localChart (γ t) ⁻¹' (V₁ ∩ V₂)) :=
      (hf₁.1.inter hf₂.1).preimage (continuous_localChart (γ t))
    rcases Metric.isOpen_iff.mp hop_pre 0 (by simpa [localChart_zero] using htV)
      with ⟨r, hr, hrsub⟩
    let B : Set CP1 := localChart (γ t) '' Metric.ball 0 r
    have hBop : IsOpen B := isOpen_localChart_image (γ t) Metric.isOpen_ball
    have htB : γ t ∈ B := ⟨0, mem_ball_self hr, localChart_zero (γ t)⟩
    have hB1 : B ⊆ V₁ := fun _ ⟨w, hw, he⟩ => he ▸ (hrsub hw).1
    have hB2 : B ⊆ V₂ := fun _ ⟨w, hw, he⟩ => he ▸ (hrsub hw).2
    rcases Metric.mem_nhdsWithin_iff.mp ((hpath.1 t ht).eventually (hBop.mem_nhds htB))
      with ⟨δ₃, hδ₃, h₃s⟩
    rcases hcl (min (min δ₁ δ₂) δ₃) (lt_min (lt_min hδ₁ hδ₂) hδ₃) with ⟨s, ⟨hs, hGs⟩, hst⟩
    rcases h₃s ⟨by simpa [Real.dist_eq] using lt_of_lt_of_le hst (min_le_right _ _), hs⟩
      with ⟨w₀, hw₀, hw₀eq⟩
    have hd1 := isHolomorphicOn_diffOn_chart hf₁ (γ t) hB1
    have hd2 := isHolomorphicOn_diffOn_chart hf₂ (γ t) hB2
    have hev_s : f₁ =ᶠ[nhds (γ s)] f₂ := Filter.Germ.coe_eq.mp
      ((h₁s s hs (lt_of_lt_of_le hst ((min_le_left _ _).trans (min_le_left _ _)))).2.symm.trans
        (hGs.trans (h₂s s hs (lt_of_lt_of_le hst ((min_le_left _ _).trans (min_le_right _ _)))).2))
    have hev_w : (fun w => f₁ (localChart (γ t) w)) =ᶠ[nhds w₀]
        (fun w => f₂ (localChart (γ t) w)) := by
      have hc : ContinuousAt (localChart (γ t)) w₀ := (continuous_localChart (γ t)).continuousAt
      exact hc.eventually (hw₀eq.symm ▸ hev_s)
    have heq_B : EqOn f₁ f₂ B := by
      rintro _ ⟨w, hw, rfl⟩; funext i
      have ha1 := (differentiableOn_pi.mp hd1 i).analyticOnNhd Metric.isOpen_ball
      have ha2 := (differentiableOn_pi.mp hd2 i).analyticOnNhd Metric.isOpen_ball
      exact (ha1.eqOn_of_preconnected_of_eventuallyEq ha2
        (convex_ball (0 : ℂ) r).isPreconnected hw₀
        (hev_w.mono fun u hu => congrFun hu i)) hw
    refine ⟨ht, ?_⟩
    rw [(h₁s t ht (by simp [hδ₁])).2, (h₂s t ht (by simp [hδ₂])).2, Filter.Germ.coe_eq]
    exact Filter.mem_of_superset (hBop.mem_nhds htB) heq_B
  let U₁ : Set ℝ :=
    {t : ℝ | ∃ s ∈ S, ∃ ε > 0, (∀ u ∈ Icc (0 : ℝ) 1, |u - s| < ε → u ∈ S) ∧ |t - s| < ε}
  let U₂ : Set ℝ := {t : ℝ | ∃ ε > 0, ∀ s ∈ S, ε ≤ |s - t|}
  have hU₁ : IsOpen U₁ := by
    rw [Metric.isOpen_iff]; rintro t ⟨s, hs, ε, hε, hSε, hts⟩
    refine ⟨ε - |t - s|, sub_pos.mpr hts, fun u hu => ⟨s, hs, ε, hε, hSε, ?_⟩⟩
    rw [mem_ball, Real.dist_eq] at hu
    have hle : |u - s| ≤ |u - t| + |t - s| := by
      simpa [show (u - t) + (t - s) = u - s by ring] using abs_add_le (u - t) (t - s)
    linarith
  have hU₂ : IsOpen U₂ := by
    rw [Metric.isOpen_iff]; rintro t ⟨ε, hε, hfar⟩
    refine ⟨ε / 2, half_pos hε, fun u hu => ⟨ε / 2, half_pos hε, fun s hs => ?_⟩⟩
    rw [mem_ball, Real.dist_eq] at hu
    have hle : |s - t| ≤ |s - u| + |u - t| := by
      simpa [show (s - u) + (u - t) = s - t by ring] using abs_add_le (s - u) (u - t)
    linarith [hfar s hs]
  have hcov : Icc (0 : ℝ) 1 ⊆ U₁ ∪ U₂ := fun t ht => by
    by_cases htS : t ∈ S
    · rcases hopen t htS with ⟨ε, hε, hSε⟩
      exact Or.inl ⟨t, htS, ε, hε, hSε, by simp [hε]⟩
    · refine Or.inr ?_; by_contra hnu; change ¬ ∃ ε > 0, ∀ s ∈ S, ε ≤ |s - t| at hnu
      push Not at hnu; exact htS (hclosed t ht hnu)
  have hdisj : ¬ (Icc (0 : ℝ) 1 ∩ (U₁ ∩ U₂)).Nonempty := by
    rintro ⟨t, ht, ⟨_, _, _, _, hSε₁, hts⟩, ⟨_, hε₂, hfar⟩⟩
    have := hfar t (hSε₁ t ht hts); simp at this; linarith
  have hne₁ : (Icc (0 : ℝ) 1 ∩ U₁).Nonempty := by
    rcases hopen 0 h0S with ⟨ε, hε, hSε⟩
    exact ⟨0, left_mem_Icc.mpr zero_le_one, 0, h0S, ε, hε, hSε, by simp [hε]⟩
  intro t ht
  by_cases htS : t ∈ S
  · exact htS
  · exfalso; apply hdisj
    refine isPreconnected_Icc U₁ U₂ hU₁ hU₂ hcov hne₁ ⟨t, ht, ?_⟩
    by_contra hnu
    change ¬ ∃ ε > 0, ∀ s ∈ S, ε ≤ |s - t| at hnu
    push Not at hnu
    exact htS (hclosed t ht hnu)

lemma contAlong_unique {k : ℕ} {U : Set CP1} {p₀ p₁ : CP1} {γ : ℝ → CP1}
    {g₀ : Filter.Germ (nhds p₀) (Fin k → ℂ)}
    {g₁ g₂ : Filter.Germ (nhds p₁) (Fin k → ℂ)}
    (h₁ : ContAlong U γ g₀ g₁) (h₂ : ContAlong U γ g₀ g₂) : g₁ = g₂ := by
  rcases h₁ with ⟨h0, h1, ha1⟩
  rcases h₂ with ⟨_, _, ha2⟩
  subst h0; subst h1
  exact analyticContinuation_unique ha1 ha2

lemma contAlong_of_single {k : ℕ} {U V : Set CP1} {f : CP1 → Fin k → ℂ}
    (hf : IsHolomorphicOnCP1 f V) (hVU : V ⊆ U) {γ : ℝ → CP1}
    (hcont : ContinuousOn γ (Icc 0 1)) (hγV : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ V) :
    ContAlong U γ (f : Filter.Germ (nhds (γ 0)) (Fin k → ℂ))
      (f : Filter.Germ (nhds (γ 1)) (Fin k → ℂ)) :=
  ⟨rfl, rfl, ⟨hcont, fun t ht => hVU (hγV t ht)⟩,
    fun t => (f : Filter.Germ (nhds (γ t)) (Fin k → ℂ)), rfl, rfl,
    fun _ _ => ⟨V, f, hf, hVU, 1, one_pos, fun s hs _ => ⟨hγV s hs, rfl⟩⟩⟩

lemma germ_cast_eq {α : Type*} {p q : CP1} (h : p = q) (f : CP1 → α) :
    h ▸ (f : Filter.Germ (nhds p) α) = (f : Filter.Germ (nhds q) α) := by
  subst h; rfl

lemma germ_heq_trans {k : ℕ} {γ : ℝ → CP1} {x y z : ℝ} (h1 : x = y) (h2 : y = z)
    (e1 : γ y = γ x) (e2 : γ x = γ z) (e3 : γ y = γ z)
    (g : Filter.Germ (nhds (γ y)) (Fin k → ℂ)) :
    e2 ▸ (e1 ▸ g) = e3 ▸ g := by
  subst h1; subst h2; rfl

lemma contAlong_germAct {k : ℕ} {U : Set CP1} {p₀ p₁ : CP1} {γ : ℝ → CP1}
    {g₀ : Filter.Germ (nhds p₀) (Fin k → ℂ)} {g₁ : Filter.Germ (nhds p₁) (Fin k → ℂ)}
    (M : Matrix.GeneralLinearGroup (Fin k) ℂ) (h : ContAlong U γ g₀ g₁) :
    ContAlong U γ (germAct M g₀) (germAct M g₁) := by
  rcases h with ⟨h0, h1, hpath, G, hG0, hG1, hloc⟩
  subst h0; subst h1
  refine ⟨rfl, rfl, hpath, fun t => germAct M (G t),
    congrArg (germAct M) hG0, congrArg (germAct M) hG1, fun t ht => ?_⟩
  rcases hloc t ht with ⟨V, f, ⟨hVop, hfV⟩, hVU, δ, hδ, hs⟩
  refine ⟨V, fun q => M.1.mulVec (f q), ⟨hVop, fun q hq => ?_⟩, hVU, δ, hδ, fun s hsi hst => ?_⟩
  · have hfq := hfV q hq
    unfold IsHolomorphicAtCP1 at hfq ⊢
    rw [differentiableAt_pi] at hfq ⊢
    intro i
    change DifferentiableAt ℂ (fun w : ℂ => ∑ j : Fin k, M.1 i j * f (localChart q w) j) 0
    exact DifferentiableAt.fun_sum fun j _ => (hfq j).const_mul (M.1 i j)
  · rcases hs s hsi hst with ⟨h1, h2⟩
    exact ⟨h1, by dsimp only; rw [h2]; rfl⟩

lemma germAct_mul {k : ℕ} (M N : Matrix.GeneralLinearGroup (Fin k) ℂ) {p : CP1}
    (g : Filter.Germ (nhds p) (Fin k → ℂ)) :
    germAct M (germAct N g) = germAct (M * N) g := by
  induction g using Quotient.inductionOn with
  | h f =>
    change ((fun q => M.1.mulVec (N.1.mulVec (f q))) : Filter.Germ (nhds p) (Fin k → ℂ)) =
      ((fun q => (M.1 * N.1).mulVec (f q)) : Filter.Germ (nhds p) (Fin k → ℂ))
    simp [Matrix.mulVec_mulVec]

lemma contAlong_symm {k : ℕ} {U : Set CP1} {p₀ p₁ : CP1} {γ : ℝ → CP1}
    {g₀ : Filter.Germ (nhds p₀) (Fin k → ℂ)} {g₁ : Filter.Germ (nhds p₁) (Fin k → ℂ)}
    (h : ContAlong U γ g₀ g₁) : ContAlong U (fun t => γ (1 - t)) g₁ g₀ := by
  rcases h with ⟨h0, h1, hpath, G, hG0, hG1, hloc⟩
  subst h0; subst h1
  have a0 : (1 : ℝ) - 0 = 1 := sub_zero 1
  have a1 : (1 : ℝ) - 1 = 0 := sub_self 1
  refine ⟨congrArg γ a0, congrArg γ a1,
    ⟨hpath.1.comp (continuousOn_const.sub continuousOn_id)
      (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩),
      fun t ht => hpath.2 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩,
    fun t => G (1 - t), ?_, ?_, fun t ht => ?_⟩
  · subst hG1
    exact (fun (u : ℝ) (hu : u = 1) => by subst hu; rfl :
      ∀ (u : ℝ) (hu : u = 1), G u = (congrArg γ hu).symm ▸ G 1) (1 - 0) a0
  · subst hG0
    exact (fun (u : ℝ) (hu : u = 0) => by subst hu; rfl :
      ∀ (u : ℝ) (hu : u = 0), G u = (congrArg γ hu).symm ▸ G 0) (1 - 1) a1
  · rcases hloc (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ with ⟨V, f, hf, hVU, δ, hδ, hs⟩
    refine ⟨V, f, hf, hVU, δ, hδ, fun s hsi hst => hs (1 - s)
      ⟨by linarith [hsi.2], by linarith [hsi.1]⟩ ?_⟩
    rwa [show (1 - s) - (1 - t) = -(s - t) by ring, abs_neg]

lemma contAlong_reparam_subinterval {k : ℕ} {U : Set CP1} {γ : ℝ → CP1}
    (hpath : IsPathIn U γ) {N : ℕ} (hN : 1 ≤ N)
    (Gpt : (m : ℕ) → Filter.Germ (nhds (γ ((m : ℝ) / (N : ℝ)))) (Fin k → ℂ))
    (hstep : ∀ m < N,
      ContAlong U (fun u => γ (((m : ℝ) + u) / (N : ℝ))) (Gpt m) (Gpt (m + 1))) :
    ContAlong U γ (Gpt 0) (Gpt N) := by
  have hcast_ca : ∀ {q₀ q₁ q₀' q₁' : CP1} {σ₁ σ₂ : ℝ → CP1}
      (hs : EqOn σ₁ σ₂ (Icc 0 1)) (eq0 : q₀ = q₀') (eq1 : q₁ = q₁')
      {x₀ : Filter.Germ (nhds q₀) (Fin k → ℂ)} {x₁ : Filter.Germ (nhds q₁) (Fin k → ℂ)},
      ContAlong U σ₁ x₀ x₁ → ContAlong U σ₂ (eq0 ▸ x₀) (eq1 ▸ x₁) := by
    intro q₀ q₁ q₀' q₁' σ₁ σ₂ hs eq0 eq1 x₀ x₁ ⟨a0, a1, hp, G, hG0, hG1, hloc⟩
    subst eq0; subst eq1
    have e0 : σ₁ 0 = σ₂ 0 := hs ⟨le_rfl, zero_le_one⟩
    have e1 : σ₁ 1 = σ₂ 1 := hs ⟨zero_le_one, le_rfl⟩
    let G' : (t : ℝ) → Filter.Germ (nhds (σ₂ t)) (Fin k → ℂ) := fun t =>
      if ht : t ∈ Icc (0 : ℝ) 1 then (hs ht) ▸ G t else 0
    refine ⟨e0.symm.trans a0, e1.symm.trans a1,
      ⟨hp.1.congr fun t ht => (hs ht).symm, fun t ht => hs ht ▸ hp.2 t ht⟩,
      G', ?_, ?_, fun t ht => ?_⟩
    · dsimp only [G']; rw [dif_pos ⟨le_rfl, zero_le_one⟩, hG0]
      exact (fun {p q r : CP1} (h1 : p = q) (h2 : p = r)
        (g : Filter.Germ (nhds r) (Fin k → ℂ)) => by
          cases h1; cases h2; rfl :
        ∀ {p q r : CP1} (h1 : p = q) (h2 : p = r)
          (g : Filter.Germ (nhds r) (Fin k → ℂ)),
          h1 ▸ (h2.symm ▸ g) = (h1.symm.trans h2).symm ▸ g) e0 a0 x₀
    · dsimp only [G']; rw [dif_pos ⟨zero_le_one, le_rfl⟩, hG1]
      exact (fun {p q r : CP1} (h1 : p = q) (h2 : p = r)
        (g : Filter.Germ (nhds r) (Fin k → ℂ)) => by
          cases h1; cases h2; rfl :
        ∀ {p q r : CP1} (h1 : p = q) (h2 : p = r)
          (g : Filter.Germ (nhds r) (Fin k → ℂ)),
          h1 ▸ (h2.symm ▸ g) = (h1.symm.trans h2).symm ▸ g) e1 a1 x₁
    · rcases hloc t ht with ⟨V, f, hf, hVU, δ, hδ, hls⟩
      refine ⟨V, f, hf, hVU, δ, hδ, fun s hsi hst => ?_⟩
      rcases hls s hsi hst with ⟨hv, hg⟩
      exact ⟨hs hsi ▸ hv, by dsimp only [G']; rw [dif_pos hsi, hg]; exact germ_cast_eq _ f⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hind : ∀ m ≤ N, 1 ≤ m →
      ContAlong U (fun t => γ (t * ((m : ℝ) / (N : ℝ)))) (Gpt 0) (Gpt m) := by
    intro m hm hm1
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        exact hcast_ca (fun t _ => by congr 1; simp [div_eq_mul_inv]) rfl rfl (hstep 0 (by omega))
      · rcases ih (by omega) (by omega) with ⟨a10, a11, _, G1, hG10, hG11, hloc1⟩
        rcases hstep m (by omega) with ⟨a20, a21, _, G2, hG20, hG21, hloc2⟩
        let c : ℝ := (m : ℝ) / ((m + 1 : ℕ) : ℝ)
        have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        have hc0 : 0 < c := div_pos hmpos hm1pos
        have hc1 : c < 1 := (div_lt_one hm1pos).mpr (by exact_mod_cast Nat.lt_succ_self m)
        let σ : ℝ → CP1 := fun t => γ (t * (((m + 1 : ℕ) : ℝ) / (N : ℝ)))
        have hσ1 : ∀ t : ℝ, σ t = γ ((t / c) * ((m : ℝ) / (N : ℝ))) := fun t => by
          dsimp [σ, c]; congr 1; field_simp
        let ufn : ℝ → ℝ := fun t => t * ((m + 1 : ℕ) : ℝ) - (m : ℝ)
        have hσ2 : ∀ t : ℝ, σ t = γ (((m : ℝ) + ufn t) / (N : ℝ)) :=
          fun t => by dsimp [σ, ufn]; congr 1; push_cast; ring
        have hufn_c : ufn c = 0 := by dsimp [ufn, c]; field_simp; ring
        have hufn_1 : ufn 1 = 1 := by dsimp [ufn]; push_cast; ring
        have hσpath : IsPathIn U σ := by
          have hle1 : ((m + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 1 :=
            (div_le_one hNpos).mpr (by exact_mod_cast hm)
          refine ⟨hpath.1.comp (continuousOn_id.mul continuousOn_const) fun t ht =>
            ⟨mul_nonneg ht.1 (by positivity),
              (mul_le_mul_of_nonneg_right ht.2 (by positivity)).trans (by linarith)⟩,
            fun t ht => hpath.2 _ ⟨mul_nonneg ht.1 (by positivity),
              (mul_le_mul_of_nonneg_right ht.2 (by positivity)).trans (by linarith)⟩⟩
        let G : (t : ℝ) → Filter.Germ (nhds (σ t)) (Fin k → ℂ) := fun t =>
          if t ≤ c then (hσ1 t).symm ▸ G1 (t / c)
          else (hσ2 t).symm ▸ G2 (ufn t)
        have hbc : (m : ℝ) / (N : ℝ) = c * (((m + 1 : ℕ) : ℝ) / (N : ℝ)) := by
          dsimp [c]; field_simp
        have hcast_pt : ∀ {q : CP1} (τ : ℝ → CP1) {u v : ℝ} (huv : u = v)
            (Gτ : (s : ℝ) → Filter.Germ (nhds (τ s)) (Fin k → ℂ))
            {p : CP1} (e1 : τ v = p) (e2 : τ u = q) (e3 : p = q)
            (x : Filter.Germ (nhds p) (Fin k → ℂ)),
            Gτ v = e1.symm ▸ x → e2 ▸ Gτ u = e3 ▸ x := by
          intro q τ u v huv Gτ p e1 e2 e3 x hGv
          subst huv; subst e1; subst e2; simpa using hGv
        have hGc_eq : G c = (hσ2 c).symm ▸ G2 (ufn c) := by
          dsimp only [G]; rw [if_pos le_rfl]
          have hdiv : c / c = 1 := div_self (ne_of_gt hc0)
          have hbc' : γ ((m : ℝ) / (N : ℝ)) = σ c := congrArg γ hbc
          have h1v : (hσ1 c).symm ▸ G1 (c / c) = hbc' ▸ Gpt m :=
            hcast_pt (fun u => γ (u * ((m : ℝ) / (N : ℝ)))) hdiv G1 a11 (hσ1 c).symm
              hbc' (Gpt m) hG11
          have h2v : (hσ2 c).symm ▸ G2 (ufn c) = hbc' ▸ Gpt m :=
            hcast_pt (fun u => γ (((m : ℝ) + u) / (N : ℝ))) hufn_c G2 a20 (hσ2 c).symm
              hbc' (Gpt m) hG20
          exact h1v.trans h2v.symm
        refine ⟨show σ 0 = γ (((0 : ℕ) : ℝ) / (N : ℝ)) by dsimp [σ]; congr 1; simp,
          show σ 1 = γ (((m + 1 : ℕ) : ℝ) / (N : ℝ)) by dsimp [σ]; congr 1; ring,
          hσpath, G, ?_, ?_, fun t ht => ?_⟩
        · dsimp only [G]; rw [if_pos hc0.le]
          exact hcast_pt (fun u => γ (u * ((m : ℝ) / (N : ℝ)))) (zero_div c) G1 a10 (hσ1 0).symm
            _ (Gpt 0) hG10
        · dsimp only [G]; rw [if_neg (not_le.mpr hc1)]
          exact hcast_pt (fun u => γ (((m : ℝ) + u) / (N : ℝ))) hufn_1 G2 a21 (hσ2 1).symm
            _ (Gpt (m + 1)) hG21
        · rcases lt_trichotomy t c with htc | rfl | hct
          · rcases hloc1 (t / c) ⟨div_nonneg ht.1 hc0.le, (div_le_one hc0).mpr htc.le⟩
              with ⟨V, f, hf, hVU, δ, hδ, hs⟩
            refine ⟨V, f, hf, hVU, min (c - t) (δ * c),
              lt_min (sub_pos.mpr htc) (mul_pos hδ hc0), fun s hsi hst => ?_⟩
            have hsc : s < c := by
              linarith [(abs_lt.mp (lt_of_lt_of_le hst (min_le_left _ _))).2]
            have hsd : |s / c - t / c| < δ := by
              rw [← sub_div, abs_div, abs_of_pos hc0]
              exact (div_lt_iff₀ hc0).mpr (lt_of_lt_of_le hst (min_le_right _ _))
            rcases hs (s / c) ⟨div_nonneg hsi.1 hc0.le, (div_le_one hc0).mpr hsc.le⟩ hsd
              with ⟨hV, hGs⟩
            exact ⟨by change σ s ∈ V; rw [hσ1 s]; exact hV, by
              dsimp only [G]; rw [if_pos hsc.le, hGs]; exact germ_cast_eq _ f⟩
          · rcases hloc1 1 ⟨zero_le_one, le_rfl⟩ with ⟨V₁, f₁, hf₁, hV₁U, δ₁, hδ₁, hs₁⟩
            rcases hloc2 0 ⟨le_rfl, zero_le_one⟩ with ⟨V₂, f₂, hf₂, _, δ₂, hδ₂, hs₂⟩
            have hdiv : c / c = 1 := div_self (ne_of_gt hc0)
            have h1c : (hσ1 c).symm ▸ G1 (c / c) = (f₁ : Filter.Germ (nhds (σ c)) (Fin k → ℂ)) := by
              rw [(hs₁ (c / c) (by simp [hdiv]) (by simp [hdiv, hδ₁])).2]; exact germ_cast_eq _ f₁
            have h2c : (hσ2 c).symm ▸ G2 (ufn c) = (f₂ : Filter.Germ (nhds (σ c)) (Fin k → ℂ)) := by
              rw [(hs₂ (ufn c) (by simp [hufn_c]) (by simp [hufn_c, hδ₂])).2]
              exact germ_cast_eq _ f₂
            have hGc1 : G c = (hσ1 c).symm ▸ G1 (c / c) := by dsimp [G]; rw [if_pos le_rfl]
            have hfeq : (f₁ : Filter.Germ (nhds (σ c)) (Fin k → ℂ)) = f₂ :=
              h1c.symm.trans (hGc1.symm.trans (hGc_eq.trans h2c))
            rcases mem_nhds_iff.mp (Filter.Germ.coe_eq.mp hfeq) with ⟨W, hWsub, hWop, hWc⟩
            let V := V₁ ∩ (V₂ ∩ W)
            have hVop : IsOpen V := hf₁.1.inter (hf₂.1.inter hWop)
            have hcV : σ c ∈ V := ⟨by rw [hσ1 c]; exact
                (hs₁ (c / c) (by simp [hdiv]) (by simp [hdiv, hδ₁])).1,
              by rw [hσ2 c]; exact (hs₂ (ufn c) (by simp [hufn_c]) (by simp [hufn_c, hδ₂])).1,
              hWc⟩
            rcases Metric.mem_nhdsWithin_iff.mp
              ((hσpath.1 c ⟨hc0.le, hc1.le⟩).eventually (hVop.mem_nhds hcV)) with ⟨δ₃, hδ₃, h₃s⟩
            let δ := min δ₃ (min (δ₁ * c) (δ₂ / ((m + 1 : ℕ) : ℝ)))
            have hδ : 0 < δ := lt_min hδ₃ (lt_min (mul_pos hδ₁ hc0) (div_pos hδ₂ hm1pos))
            refine ⟨V, f₁, ⟨hVop, fun q hq => hf₁.2 q hq.1⟩, fun q hq => hV₁U hq.1, δ, hδ,
              fun s hsi hst => ?_⟩
            have hsV : σ s ∈ V :=
              h₃s ⟨by simpa [Real.dist_eq] using lt_of_lt_of_le hst (min_le_left _ _), hsi⟩
            refine ⟨hsV, ?_⟩
            dsimp only [G]
            by_cases hsc : s ≤ c
            · rw [if_pos hsc]
              have hsd : |s / c - 1| < δ₁ := by
                rw [show s / c - 1 = (s - c) / c by field_simp, abs_div, abs_of_pos hc0]
                exact (div_lt_iff₀ hc0).mpr
                  (lt_of_lt_of_le hst ((min_le_right _ _).trans (min_le_left _ _)))
              rw [(hs₁ (s / c) ⟨div_nonneg hsi.1 hc0.le, (div_le_one hc0).mpr hsc⟩ hsd).2]
              exact germ_cast_eq _ f₁
            · rw [if_neg hsc]
              have hgt : c < s := lt_of_not_ge hsc
              let u := s * ((m + 1 : ℕ) : ℝ) - (m : ℝ)
              have hu_eq : u = (s - c) * ((m + 1 : ℕ) : ℝ) := by dsimp [u, c]; field_simp
              have hu0 : 0 ≤ u := by rw [hu_eq]; exact mul_nonneg (sub_nonneg.mpr hgt.le) hm1pos.le
              have hu1 : u ≤ 1 := by
                have := mul_le_mul_of_nonneg_right hsi.2 hm1pos.le
                dsimp [u]; push_cast at this ⊢; linarith
              have hud : |u - 0| < δ₂ := by
                rw [sub_zero, hu_eq, abs_mul, abs_of_pos hm1pos]
                exact (lt_div_iff₀ hm1pos).mp
                  (lt_of_lt_of_le hst ((min_le_right _ _).trans (min_le_right _ _)))
              rw [(hs₂ u ⟨hu0, hu1⟩ hud).2, germ_cast_eq]
              exact (Filter.Germ.coe_eq.mpr
                (Filter.mem_of_superset (hWop.mem_nhds hsV.2.2) hWsub)).symm
          · have hc_mul : c * ((m + 1 : ℕ) : ℝ) = (m : ℝ) := by dsimp [c]; field_simp
            have ht0 : 0 ≤ t * ((m + 1 : ℕ) : ℝ) - (m : ℝ) := by
              linarith [mul_lt_mul_of_pos_right hct hm1pos]
            have ht1 : t * ((m + 1 : ℕ) : ℝ) - (m : ℝ) ≤ 1 := by
              have := mul_le_mul_of_nonneg_right ht.2 hm1pos.le
              push_cast at this ⊢; linarith
            rcases hloc2 _ ⟨ht0, ht1⟩ with ⟨V, f, hf, hVU, δ, hδ, hs⟩
            refine ⟨V, f, hf, hVU, min (t - c) (δ / ((m + 1 : ℕ) : ℝ)),
              lt_min (sub_pos.mpr hct) (div_pos hδ hm1pos), fun s hsi hst => ?_⟩
            have hsc : c < s := by
              linarith [(abs_lt.mp (lt_of_lt_of_le hst (min_le_left _ _))).1]
            have hsd : |(s * ((m + 1 : ℕ) : ℝ) - (m : ℝ)) -
                (t * ((m + 1 : ℕ) : ℝ) - (m : ℝ))| < δ := by
              rw [show (s * ((m + 1 : ℕ) : ℝ) - (m : ℝ)) - (t * ((m + 1 : ℕ) : ℝ) - (m : ℝ)) =
                (s - t) * ((m + 1 : ℕ) : ℝ) by ring, abs_mul, abs_of_pos hm1pos]
              exact (lt_div_iff₀ hm1pos).mp (lt_of_lt_of_le hst (min_le_right _ _))
            have hsu0 : 0 ≤ s * ((m + 1 : ℕ) : ℝ) - (m : ℝ) := by
              linarith [mul_lt_mul_of_pos_right hsc hm1pos]
            have hsu1 : s * ((m + 1 : ℕ) : ℝ) - (m : ℝ) ≤ 1 := by
              have := mul_le_mul_of_nonneg_right hsi.2 hm1pos.le
              push_cast at this ⊢; linarith
            rcases hs _ ⟨hsu0, hsu1⟩ hsd with ⟨hV, hGs⟩
            exact ⟨by change σ s ∈ V; rw [hσ2 s]; exact hV, by
              dsimp only [G]; rw [if_neg (not_le.mpr hsc), hGs]; exact germ_cast_eq _ f⟩
  have hfinal := hind N le_rfl hN
  have hfn : (fun t : ℝ => γ (t * ((N : ℝ) / (N : ℝ)))) = γ := by
    ext t; rw [div_self hNne, mul_one]
  rwa [hfn] at hfinal

lemma continuousOn_piecewise_Icc {X : Type*} [TopologicalSpace X] {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) {f g : ℝ → X}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc b c)) (hfg : f b = g b) :
    ContinuousOn (fun t => if t ≤ b then f t else g t) (Icc a c) := by
  intro t ht
  rcases lt_trichotomy t b with hlt | rfl | hgt
  · have hev : (fun s => if s ≤ b then f s else g s) =ᶠ[nhdsWithin t (Icc a c)] f := by
      filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hlt)] with s hs; exact if_pos hs.le
    refine ((hf t ⟨ht.1,
      hlt.le⟩).mono_of_mem_nhdsWithin ?_).congr_of_eventuallyEq hev (if_pos hlt.le)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hlt)] with s hs1 hs2
    exact ⟨hs1.1, hs2.le⟩
  · rw [ContinuousWithinAt, if_pos le_rfl]; intro V hV
    rcases Metric.mem_nhdsWithin_iff.mp ((hf t ⟨hab, le_rfl⟩).eventually hV) with ⟨d1, hd1, hs1⟩
    rcases Metric.mem_nhdsWithin_iff.mp ((hg t ⟨le_rfl, hbc⟩).eventually (hfg ▸ hV))
      with ⟨d2, hd2, hs2⟩
    rw [Filter.mem_map, Metric.mem_nhdsWithin_iff]
    refine ⟨min d1 d2, lt_min hd1 hd2, fun s ⟨hsd, hsi⟩ => ?_⟩
    by_cases hsc : s ≤ t
    · rw [mem_ball] at hsd
      have h1 : f s ∈ V := hs1 ⟨mem_ball.mpr (lt_of_lt_of_le hsd (min_le_left _ _)), hsi.1, hsc⟩
      change (if s ≤ t then f s else g s) ∈ V; rwa [if_pos hsc]
    · rw [mem_ball] at hsd
      have h2 : g s ∈ V :=
        hs2 ⟨mem_ball.mpr (lt_of_lt_of_le hsd (min_le_right _ _)), (not_le.mp hsc).le, hsi.2⟩
      change (if s ≤ t then f s else g s) ∈ V; rwa [if_neg hsc]
  · have hev : (fun s => if s ≤ b then f s else g s) =ᶠ[nhdsWithin t (Icc a c)] g := by
      filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds hgt)] with s hs
      exact if_neg (not_le.mpr hs)
    refine ((hg t ⟨hgt.le,
      ht.2⟩).mono_of_mem_nhdsWithin ?_).congr_of_eventuallyEq hev (if_neg (not_le.mpr hgt))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds hgt)] with s hs1 hs2
    exact ⟨hs2.le, hs1.2⟩

lemma contAlong_lollipop {k : ℕ} {U : Set CP1} {p₀ p : CP1} {r : ℝ} {α : ℝ → CP1}
    {g₀ g₃ : Filter.Germ (nhds p₀) (Fin k → ℂ)}
    {g₁ g₂ : Filter.Germ (nhds (circleLoop p r 0)) (Fin k → ℂ)}
    (hα : IsPathIn U α) (hα0 : α 0 = p₀) (hα1 : α 1 = circleLoop p r 0)
    (hcir : IsPathIn U (circleLoop p r))
    (h1 : ContAlong U α g₀ g₁)
    (h2 : ContAlong U (circleLoop p r) g₁ g₂)
    (h3 : ContAlong U (fun t => α (1 - t)) g₂ g₃) :
    ContAlong U (lollipopLoop α p r) g₀ g₃ := by
  let γ := lollipopLoop α p r
  have hc10 : circleLoop p r 1 = circleLoop p r 0 := by
    simp only [circleLoop, Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, Complex.exp_two_pi_mul_I]
  have hγpath : IsPathIn U γ := by
    have hcont1 : ContinuousOn (fun t : ℝ => α (3 * t)) (Icc 0 (1 / 3)) :=
      hα.1.comp (continuousOn_const.mul continuousOn_id)
        (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have hcont2 : ContinuousOn (fun t : ℝ => circleLoop p r (3 * t - 1)) (Icc (1 / 3) (2 / 3)) :=
      hcir.1.comp ((continuousOn_const.mul continuousOn_id).sub continuousOn_const)
        (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have hcont3 : ContinuousOn (fun t : ℝ => α (3 - 3 * t)) (Icc (2 / 3) 1) :=
      hα.1.comp (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
        (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    have h12 := continuousOn_piecewise_Icc (by norm_num) (by norm_num) hcont1 hcont2
      (by norm_num; exact hα1)
    have h123 := continuousOn_piecewise_Icc (by norm_num) (by norm_num) h12 hcont3
      (by norm_num; exact hc10.trans hα1.symm)
    refine ⟨h123.congr fun t _ => ?_, fun t ht => ?_⟩
    · dsimp [γ, lollipopLoop]
      by_cases c1 : t ≤ 1 / 3
      · rw [if_pos c1, if_pos (by linarith), if_pos c1]
      · by_cases c2 : t ≤ 2 / 3
        · rw [if_neg c1, if_pos c2, if_pos c2, if_neg c1]
        · rw [if_neg c1, if_neg c2, if_neg c2]
    · dsimp [γ, lollipopLoop]
      split_ifs with c1 c2
      · exact hα.2 _ ⟨by linarith [ht.1], by linarith [c1]⟩
      · exact hcir.2 _ ⟨by linarith [c1], by linarith [c2]⟩
      · exact hα.2 _ ⟨by linarith [ht.2], by linarith [c2]⟩
  have he0 : γ (((0 : ℕ) : ℝ) / (3 : ℝ)) = p₀ := by dsimp [γ, lollipopLoop]; norm_num; exact hα0
  have he1 : γ (((1 : ℕ) : ℝ) / (3 : ℝ)) = circleLoop p r 0 := by
    dsimp [γ, lollipopLoop]; norm_num; exact hα1
  have he2 : γ (((2 : ℕ) : ℝ) / (3 : ℝ)) = circleLoop p r 0 := by
    dsimp [γ, lollipopLoop]; norm_num; exact hc10
  have he3 : γ (((3 : ℕ) : ℝ) / (3 : ℝ)) = p₀ := by dsimp [γ, lollipopLoop]; norm_num; exact hα0
  let Gpt : (m : ℕ) → Filter.Germ (nhds (γ ((m : ℝ) / (3 : ℝ)))) (Fin k → ℂ) := fun m =>
    match m with
    | 0 => he0.symm ▸ g₀
    | 1 => he1.symm ▸ g₁
    | 2 => he2.symm ▸ g₂
    | 3 => he3.symm ▸ g₃
    | _ + 4 => 0
  have hcast_ca : ∀ {q₀ q₁ q₀' q₁' : CP1} {σ₁ σ₂ : ℝ → CP1}
      (hs : EqOn σ₁ σ₂ (Icc 0 1)) (eq0 : q₀ = q₀') (eq1 : q₁ = q₁')
      {x₀ : Filter.Germ (nhds q₀) (Fin k → ℂ)} {x₁ : Filter.Germ (nhds q₁) (Fin k → ℂ)},
      ContAlong U σ₁ x₀ x₁ → ContAlong U σ₂ (eq0 ▸ x₀) (eq1 ▸ x₁) := by
    intro q₀ q₁ q₀' q₁' σ₁ σ₂ hs eq0 eq1 x₀ x₁ ⟨a0, a1, hp, G, hG0, hG1, hloc⟩
    subst eq0; subst eq1
    have b0 : σ₂ 0 = q₀ := (hs ⟨le_rfl, zero_le_one⟩).symm.trans a0
    have b1 : σ₂ 1 = q₁ := (hs ⟨zero_le_one, le_rfl⟩).symm.trans a1
    let G' : (t : ℝ) → Filter.Germ (nhds (σ₂ t)) (Fin k → ℂ) := fun t =>
      if ht : t ∈ Icc (0 : ℝ) 1 then (hs ht) ▸ G t else 0
    refine ⟨b0, b1, ⟨hp.1.congr fun t ht => (hs ht).symm, fun t ht => hs ht ▸ hp.2 t ht⟩,
      G', ?_, ?_, fun t ht => ?_⟩
    · dsimp only [G']; rw [dif_pos ⟨le_rfl, zero_le_one⟩, hG0]
      exact (fun {x y z : CP1} (h1 : x = y) (h2 : x = z)
        (g : Filter.Germ (nhds z) (Fin k → ℂ)) => by
          cases h1; cases h2; rfl :
        ∀ {x y z : CP1} (h1 : x = y) (h2 : x = z)
          (g : Filter.Germ (nhds z) (Fin k → ℂ)),
          h1 ▸ (h2.symm ▸ g) = (h1.symm.trans h2).symm ▸ g) (hs ⟨le_rfl, zero_le_one⟩) a0 x₀
    · dsimp only [G']; rw [dif_pos ⟨zero_le_one, le_rfl⟩, hG1]
      exact (fun {x y z : CP1} (h1 : x = y) (h2 : x = z)
        (g : Filter.Germ (nhds z) (Fin k → ℂ)) => by
          cases h1; cases h2; rfl :
        ∀ {x y z : CP1} (h1 : x = y) (h2 : x = z)
          (g : Filter.Germ (nhds z) (Fin k → ℂ)),
          h1 ▸ (h2.symm ▸ g) = (h1.symm.trans h2).symm ▸ g) (hs ⟨zero_le_one, le_rfl⟩) a1 x₁
    · rcases hloc t ht with ⟨V, f, hf, hVU, δ, hδ, hls⟩
      refine ⟨V, f, hf, hVU, δ, hδ, fun s hsi hst => ?_⟩
      rcases hls s hsi hst with ⟨hv, hg⟩
      exact ⟨hs hsi ▸ hv, by dsimp [G']; rw [dif_pos hsi, hg]; exact germ_cast_eq _ f⟩
  have hmain := contAlong_reparam_subinterval hγpath (N := 3) (by omega) Gpt fun m hm => by
    interval_cases m
    · dsimp only [Gpt]
      refine hcast_ca (fun u hu => ?_) he0.symm he1.symm h1
      dsimp [γ, lollipopLoop]
      rw [if_pos (by linarith [hu.2])]; congr 1; ring
    · dsimp only [Gpt]
      refine hcast_ca (fun u hu => ?_) he1.symm he2.symm h2
      dsimp [γ, lollipopLoop]
      by_cases hu0 : u = 0
      · subst hu0; norm_num; exact hα1.symm
      · have hup : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
        rw [if_neg (by linarith), if_pos (by linarith [hu.2])]; congr 1; ring
    · dsimp only [Gpt]
      refine hcast_ca (fun u hu => ?_) he2.symm he3.symm h3
      dsimp [γ, lollipopLoop]
      by_cases hu0 : u = 0
      · subst hu0; norm_num; exact hα1.trans hc10.symm
      · have hup : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
        rw [if_neg (by linarith), if_neg (by linarith)]; congr 1; ring
  have hlast := hcast_ca (fun _ _ => rfl) he0 he3 hmain
  dsimp only [Gpt] at hlast
  have hcc : ∀ {a b : CP1} (e : a = b) (x : Filter.Germ (nhds b) (Fin k → ℂ)),
      e ▸ (e.symm ▸ x) = x := by intro a b e x; subst e; rfl
  rwa [hcc, hcc] at hlast

def uCoord (j : Fin 9) : ℂ := (j.1 : ℂ) - 4

noncomputable def uPt (j : Fin 9) : CP1 := (uCoord j : CP1)

def uSet : Set CP1 := (Set.range uPt)ᶜ

lemma uCoord_injective : Function.Injective uCoord := by
  intro i j h
  have : (i.1 : ℂ) = (j.1 : ℂ) := by dsimp [uCoord] at h; linear_combination h
  exact Fin.ext (Nat.cast_injective this)

lemma uPt_injective : Function.Injective uPt :=
  fun _ _ h => uCoord_injective (OnePoint.coe_injective h)

lemma uCoord_dist_ge_one {i j : Fin 9} (h : i ≠ j) : (1 : ℝ) ≤ ‖uCoord i - uCoord j‖ := by
  have hne : (i.1 : ℤ) ≠ (j.1 : ℤ) := fun he => h (Fin.ext (Int.ofNat.inj he))
  have habs : (1 : ℝ) ≤ |((i.1 : ℤ) - (j.1 : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
  have heq : uCoord i - uCoord j = (((i.1 : ℤ) - (j.1 : ℤ) : ℝ) : ℂ) := by simp [uCoord]
  rw [heq, Complex.norm_real, Real.norm_eq_abs]; exact habs

lemma uCoord_norm_le (j : Fin 9) : ‖uCoord j‖ ≤ 4 := by
  have heq : uCoord j = (((j.1 : ℝ) - 4 : ℝ) : ℂ) := by simp [uCoord]
  rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_le]
  have hj : (j.1 : ℝ) ≤ 8 := by exact_mod_cast Nat.le_of_lt_succ j.2
  have hj0 : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg j.1
  constructor <;> linarith

def cVec : Fin 9 → ℂ := ![1, -8, 28, -56, 70, -56, 28, -8, 1]
def dVec : Fin 9 → ℂ := ![-4, 24, -56, 56, 0, -56, 56, -24, 4]
noncomputable def aVec : Fin 9 → ℂ :=
  ![1, -1 / 8, 1 / 28, -1 / 112, 1 / 35, -1 / 112, 1 / 28, -1 / 8, 1]
noncomputable def bVec : Fin 9 → ℂ :=
  ![-1 / 4, 1 / 24, -1 / 56, 3 / 112, 0, -3 / 112, 1 / 56, -1 / 24, 1 / 4]

noncomputable def vVec (j : Fin 9) : Vec3 := ![1, aVec j, bVec j]
def wVec (j : Fin 9) : Vec3 := ![-1, cVec j, dVec j]

noncomputable def QMat (j : Fin 9) : Mat3 := Matrix.of fun p q => vVec j p * wVec j q
noncomputable def PMat (j : Fin 9) : Mat3 := 1 - QMat j
noncomputable def RMat (j : Fin 9) : Mat3 := (1 / 3 : ℂ) • (1 : Mat3) + (1 / 3 : ℂ) • QMat j

lemma wv_dot_one (j : Fin 9) : ∑ k : Fin 3, wVec j k * vVec j k = 1 := by
  rw [Fin.sum_univ_three]
  fin_cases j <;> simp [vVec, wVec, aVec, bVec, cVec, dVec] <;> norm_num

lemma QMat_sq (j : Fin 9) : QMat j * QMat j = QMat j := by
  ext p q; simp only [Matrix.mul_apply, QMat, Matrix.of_apply]
  calc ∑ k : Fin 3, vVec j p * wVec j k * (vVec j k * wVec j q)
      = vVec j p * (∑ k : Fin 3, wVec j k * vVec j k) * wVec j q := by
        rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = vVec j p * wVec j q := by rw [wv_dot_one, mul_one]

lemma PMat_sq (j : Fin 9) : PMat j * PMat j = PMat j := by simp [PMat, sub_mul, mul_sub, QMat_sq]
lemma PMat_mul_QMat (j : Fin 9) : PMat j * QMat j = 0 := by simp [PMat, sub_mul, QMat_sq]
lemma QMat_mul_PMat (j : Fin 9) : QMat j * PMat j = 0 := by simp [PMat, mul_sub, QMat_sq]
lemma PMat_add_QMat (j : Fin 9) : PMat j + QMat j = 1 := by simp [PMat]

lemma RMat_decomp (j : Fin 9) :
    RMat j = (1 / 3 : ℂ) • PMat j + (2 / 3 : ℂ) • QMat j := by
  ext p q; simp [RMat, PMat]; ring

lemma RMat_00 (j : Fin 9) : RMat j 0 0 = 0 := by simp [RMat, QMat, vVec, wVec]

lemma sum_RMat_11 : ∑ j : Fin 9, RMat j 1 1 = 6 := by
  simp [Fin.sum_univ_succ, RMat, QMat, vVec, wVec, aVec, cVec]; norm_num

lemma sum_RMat_22 : ∑ j : Fin 9, RMat j 2 2 = 6 := by
  simp [Fin.sum_univ_succ, RMat, QMat, vVec, wVec, bVec, dVec]; norm_num

lemma sum_RMat_12 : ∑ j : Fin 9, RMat j 1 2 = 0 := by
  simp [Fin.sum_univ_succ, RMat, QMat, vVec, wVec, aVec, dVec]

lemma sum_RMat_21 : ∑ j : Fin 9, RMat j 2 1 = 0 := by
  simp [Fin.sum_univ_succ, RMat, QMat, vVec, wVec, bVec, cVec]; norm_num

noncomputable def mSys (z : ℂ) : Mat3 := ∑ j : Fin 9, (z - uCoord j)⁻¹ • RMat j

noncomputable def denomInf (w : ℂ) : ℂ := ∏ j : Fin 9, (1 - uCoord j * w)

lemma one_sub_uCoord_ne {w : ℂ} (hw : ‖w‖ < 1 / 4) (j : Fin 9) : 1 - uCoord j * w ≠ 0 := by
  intro h
  have h2 : (1 : ℝ) = ‖uCoord j‖ * ‖w‖ := by simpa [norm_mul] using congrArg norm (sub_eq_zero.mp h)
  have h3 := uCoord_norm_le j
  by_cases hu : ‖uCoord j‖ = 0
  · rw [hu, zero_mul] at h2; norm_num at h2
  · have hup : 0 < ‖uCoord j‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu)
    nlinarith

lemma denomInf_ne {w : ℂ} (hw : ‖w‖ < 1 / 4) : denomInf w ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ => one_sub_uCoord_ne hw j

lemma cVec_partial_frac {w : ℂ} (hw : ‖w‖ < 1 / 4) :
    (1 / 3 : ℂ) * ∑ j : Fin 9, cVec j * (1 - uCoord j * w)⁻¹ =
      13440 * w ^ 8 * (denomInf w)⁻¹ := by
  have hn := one_sub_uCoord_ne hw
  have h0 : 1 + 4 * w ≠ 0 := by convert hn 0 using 1; norm_num [uCoord]
  have h1 : 1 + 3 * w ≠ 0 := by convert hn 1 using 1; norm_num [uCoord]
  have h2 : 1 + 2 * w ≠ 0 := by convert hn 2 using 1; norm_num [uCoord]
  have h3 : 1 + w ≠ 0 := by convert hn 3 using 1; norm_num [uCoord]
  have h5 : 1 - w ≠ 0 := by convert hn 5 using 1; norm_num [uCoord]
  have h6 : 1 - 2 * w ≠ 0 := by convert hn 6 using 1; norm_num [uCoord]
  have h7 : 1 - 3 * w ≠ 0 := by convert hn 7 using 1; norm_num [uCoord]
  have h8 : 1 - 4 * w ≠ 0 := by convert hn 8 using 1; norm_num [uCoord]
  have hden : denomInf w = (1 + 4 * w) * (1 + 3 * w) * (1 + 2 * w) * (1 + w) *
      (1 - w) * (1 - 2 * w) * (1 - 3 * w) * (1 - 4 * w) := by
    simp [denomInf, Fin.prod_univ_succ, uCoord]; norm_num; ring
  have hsum : (∑ j : Fin 9, cVec j * (1 - uCoord j * w)⁻¹) =
      (1 + 4 * w)⁻¹ - 8 * (1 + 3 * w)⁻¹ + 28 * (1 + 2 * w)⁻¹ - 56 * (1 + w)⁻¹ + 70 -
      56 * (1 - w)⁻¹ + 28 * (1 - 2 * w)⁻¹ - 8 * (1 - 3 * w)⁻¹ + (1 - 4 * w)⁻¹ := by
    simp [Fin.sum_univ_succ, cVec, uCoord]; norm_num; ring
  rw [hsum]; apply (mul_left_inj' (denomInf_ne hw)).mp
  rw [mul_assoc (13440 * _), inv_mul_cancel₀ (denomInf_ne hw), mul_one, hden]
  let P : ℂ := (1 + 4 * w) * (1 + 3 * w) * (1 + 2 * w) * (1 + w) *
    (1 - w) * (1 - 2 * w) * (1 - 3 * w) * (1 - 4 * w)
  change (1 / 3 : ℂ) * _ * P = _
  have cancel : ∀ a b : ℂ, a ≠ 0 → P = a * b → a⁻¹ * P = b := fun a b ha hp => by
    rw [hp, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
  have e0 := cancel (1 + 4 * w) ((1 + 3 * w) * (1 + 2 * w) * (1 +
    w) * (1 - w) * (1 - 2 * w) * (1 - 3 * w) * (1 - 4 * w)) h0 (by dsimp [P]; ring)
  have e1 := cancel (1 + 3 * w) ((1 + 4 * w) * (1 + 2 * w) * (1 +
    w) * (1 - w) * (1 - 2 * w) * (1 - 3 * w) * (1 - 4 * w)) h1 (by dsimp [P]; ring)
  have e2 := cancel (1 + 2 * w) ((1 + 4 * w) * (1 + 3 * w) * (1 +
    w) * (1 - w) * (1 - 2 * w) * (1 - 3 * w) * (1 - 4 * w)) h2 (by dsimp [P]; ring)
  have e3 := cancel (1 + w) ((1 + 4 * w) * (1 + 3 * w) * (1 +
    2 * w) * (1 - w) * (1 - 2 * w) * (1 - 3 * w) * (1 - 4 * w)) h3 (by dsimp [P]; ring)
  have e5 := cancel (1 - w) ((1 + 4 * w) * (1 + 3 * w) * (1 + 2 * w) * (1 +
    w) * (1 - 2 * w) * (1 - 3 * w) * (1 - 4 * w)) h5 (by dsimp [P]; ring)
  have e6 := cancel (1 - 2 * w) ((1 + 4 * w) * (1 + 3 * w) * (1 + 2 * w) * (1 +
    w) * (1 - w) * (1 - 3 * w) * (1 - 4 * w)) h6 (by dsimp [P]; ring)
  have e7 := cancel (1 - 3 * w) ((1 + 4 * w) * (1 + 3 * w) * (1 + 2 * w) * (1 +
    w) * (1 - w) * (1 - 2 * w) * (1 - 4 * w)) h7 (by dsimp [P]; ring)
  have e8 := cancel (1 - 4 * w) ((1 + 4 * w) * (1 + 3 * w) * (1 + 2 * w) * (1 +
    w) * (1 - w) * (1 - 2 * w) * (1 - 3 * w)) h8 (by dsimp [P]; ring)
  simp only [mul_add, mul_sub, add_mul, sub_mul, mul_assoc, e0, e1, e2, e3, e5, e6, e7, e8]
  ring

lemma dVec_partial_frac {w : ℂ} (hw : ‖w‖ < 1 / 4) :
    (1 / 3 : ℂ) * ∑ j : Fin 9, dVec j * (1 - uCoord j * w)⁻¹ =
      13440 * w ^ 7 * (denomInf w)⁻¹ := by
  have hn := one_sub_uCoord_ne hw
  have h0 : 1 + 4 * w ≠ 0 := by convert hn 0 using 1; norm_num [uCoord]
  have h1 : 1 + 3 * w ≠ 0 := by convert hn 1 using 1; norm_num [uCoord]
  have h2 : 1 + 2 * w ≠ 0 := by convert hn 2 using 1; norm_num [uCoord]
  have h3 : 1 + w ≠ 0 := by convert hn 3 using 1; norm_num [uCoord]
  have h5 : 1 - w ≠ 0 := by convert hn 5 using 1; norm_num [uCoord]
  have h6 : 1 - 2 * w ≠ 0 := by convert hn 6 using 1; norm_num [uCoord]
  have h7 : 1 - 3 * w ≠ 0 := by convert hn 7 using 1; norm_num [uCoord]
  have h8 : 1 - 4 * w ≠ 0 := by convert hn 8 using 1; norm_num [uCoord]
  have hden : denomInf w = (1 + 4 * w) * (1 + 3 * w) * (1 + 2 * w) * (1 + w) *
      (1 - w) * (1 - 2 * w) * (1 - 3 * w) * (1 - 4 * w) := by
    simp [denomInf, Fin.prod_univ_succ, uCoord]; norm_num; ring
  have hsum : (∑ j : Fin 9, dVec j * (1 - uCoord j * w)⁻¹) =
      -4 * (1 + 4 * w)⁻¹ + 24 * (1 + 3 * w)⁻¹ - 56 * (1 + 2 * w)⁻¹ + 56 * (1 + w)⁻¹ -
      56 * (1 - w)⁻¹ + 56 * (1 - 2 * w)⁻¹ - 24 * (1 - 3 * w)⁻¹ + 4 * (1 - 4 * w)⁻¹ := by
    simp [Fin.sum_univ_succ, dVec, uCoord]; norm_num; ring
  rw [hsum]; apply (mul_left_inj' (denomInf_ne hw)).mp
  rw [mul_assoc (13440 * _), inv_mul_cancel₀ (denomInf_ne hw), mul_one, hden]
  let P : ℂ := (1 + 4 * w) * (1 + 3 * w) * (1 + 2 * w) * (1 + w) *
    (1 - w) * (1 - 2 * w) * (1 - 3 * w) * (1 - 4 * w)
  change (1 / 3 : ℂ) * _ * P = _
  have cancel : ∀ a b : ℂ, a ≠ 0 → P = a * b → a⁻¹ * P = b := fun a b ha hp => by
    rw [hp, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
  have e0 := cancel (1 + 4 * w) ((1 + 3 * w) * (1 + 2 * w) * (1 +
    w) * (1 - w) * (1 - 2 * w) * (1 - 3 * w) * (1 - 4 * w)) h0 (by dsimp [P]; ring)
  have e1 := cancel (1 + 3 * w) ((1 + 4 * w) * (1 + 2 * w) * (1 +
    w) * (1 - w) * (1 - 2 * w) * (1 - 3 * w) * (1 - 4 * w)) h1 (by dsimp [P]; ring)
  have e2 := cancel (1 + 2 * w) ((1 + 4 * w) * (1 + 3 * w) * (1 +
    w) * (1 - w) * (1 - 2 * w) * (1 - 3 * w) * (1 - 4 * w)) h2 (by dsimp [P]; ring)
  have e3 := cancel (1 + w) ((1 + 4 * w) * (1 + 3 * w) * (1 +
    2 * w) * (1 - w) * (1 - 2 * w) * (1 - 3 * w) * (1 - 4 * w)) h3 (by dsimp [P]; ring)
  have e5 := cancel (1 - w) ((1 + 4 * w) * (1 + 3 * w) * (1 + 2 * w) * (1 +
    w) * (1 - 2 * w) * (1 - 3 * w) * (1 - 4 * w)) h5 (by dsimp [P]; ring)
  have e6 := cancel (1 - 2 * w) ((1 + 4 * w) * (1 + 3 * w) * (1 + 2 * w) * (1 +
    w) * (1 - w) * (1 - 3 * w) * (1 - 4 * w)) h6 (by dsimp [P]; ring)
  have e7 := cancel (1 - 3 * w) ((1 + 4 * w) * (1 + 3 * w) * (1 + 2 * w) * (1 +
    w) * (1 - w) * (1 - 2 * w) * (1 - 4 * w)) h7 (by dsimp [P]; ring)
  have e8 := cancel (1 - 4 * w) ((1 + 4 * w) * (1 + 3 * w) * (1 + 2 * w) * (1 +
    w) * (1 - w) * (1 - 2 * w) * (1 - 3 * w)) h8 (by dsimp [P]; ring)
  simp only [mul_add, mul_sub, add_mul, sub_mul, neg_mul, mul_assoc, e0, e1, e2, e3, e5, e6, e7, e8]
  ring

noncomputable def mInf (w : ℂ) : Mat3 :=
  Matrix.of fun p q =>
    match p, q with
    | 0, 0 => 0
    | 0, 1 => -(13440 * w * (denomInf w)⁻¹)
    | 0, 2 => -(13440 * (denomInf w)⁻¹)
    | 1, 0 => -(w ^ 5 * ∑ j : Fin 9, RMat j 1 0 * (1 - uCoord j * w)⁻¹)
    | 2, 0 => -(w ^ 5 * ∑ j : Fin 9, RMat j 2 0 * (1 - uCoord j * w)⁻¹)
    | p, q => -(∑ j : Fin 9, RMat j p q * uCoord j * (1 - uCoord j * w)⁻¹)

noncomputable def gDiag (w : ℂ) : Mat3 := Matrix.diagonal ![1, w ^ 6, w ^ 6]
noncomputable def gDiagInv (w : ℂ) : Mat3 := Matrix.diagonal ![1, (w ^ 6)⁻¹, (w ^ 6)⁻¹]
noncomputable def gDiagDeriv (w : ℂ) : Mat3 := Matrix.diagonal ![0, 6 * w ^ 5, 6 * w ^ 5]

lemma gDiag_mul_inv {w : ℂ} (hw : w ≠ 0) : gDiag w * gDiagInv w = 1 := by
  have hw6 : w ^ 6 ≠ 0 := pow_ne_zero 6 hw
  ext p q; fin_cases p <;> fin_cases q <;> simp [gDiag, gDiagInv, hw6]

lemma gDiagInv_mul {w : ℂ} (hw : w ≠ 0) : gDiagInv w * gDiag w = 1 := by
  have hw6 : w ^ 6 ≠ 0 := pow_ne_zero 6 hw
  ext p q; fin_cases p <;> fin_cases q <;> simp [gDiag, gDiagInv, hw6]

lemma mInf_gauge_eq {w : ℂ} (hw0 : w ≠ 0) (hw : ‖w‖ < 1 / 4) :
    gDiagDeriv w - (w ^ 2)⁻¹ • (gDiag w * mSys w⁻¹) = mInf w * gDiag w := by
  have hinv : ∀ j : Fin 9, (w⁻¹ - uCoord j)⁻¹ = w * (1 - uCoord j * w)⁻¹ := fun j => by
    have h2 : w⁻¹ - uCoord j = (1 - uCoord j * w) * w⁻¹ := by field_simp [hw0]
    rw [h2, _root_.mul_inv_rev, inv_inv]
  ext p q
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gDiag, gDiagDeriv,
    Matrix.mul_diagonal, Matrix.diagonal_mul, mSys, Matrix.sum_apply, hinv]
  fin_cases p <;> fin_cases q
  · simp [mInf, RMat_00]
  · simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.diagonal_apply_ne _ (show (0 : Fin 3) ≠ 1 by omega), zero_sub, one_mul, mInf,
      Matrix.of_apply]
    have hR : ∀ j : Fin 9, RMat j 0 1 = (1 / 3 : ℂ) * cVec j := fun j => by
      simp [RMat, QMat, vVec, wVec]
    have hlhs : (w ^ 2)⁻¹ * ∑ j : Fin 9, w * (1 - uCoord j * w)⁻¹ * RMat j 0 1 =
        w⁻¹ * ((1 / 3 : ℂ) * ∑ j : Fin 9, cVec j * (1 - uCoord j * w)⁻¹) := by
      simp only [hR, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by field_simp [hw0]
    rw [hlhs, cVec_partial_frac hw]; field_simp [hw0]
  · simp only [Fin.zero_eta, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val,
      Matrix.diagonal_apply_ne _ (show (0 : Fin 3) ≠ 2 by omega), zero_sub, one_mul, mInf,
      Matrix.of_apply]
    have hR : ∀ j : Fin 9, RMat j 0 2 = (1 / 3 : ℂ) * dVec j := fun j => by
      simp [RMat, QMat, vVec, wVec]
    have hlhs : (w ^ 2)⁻¹ * ∑ j : Fin 9, w * (1 - uCoord j * w)⁻¹ * RMat j 0 2 =
        w⁻¹ * ((1 / 3 : ℂ) * ∑ j : Fin 9, dVec j * (1 - uCoord j * w)⁻¹) := by
      simp only [hR, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by field_simp [hw0]
    rw [hlhs, dVec_partial_frac hw]; field_simp [hw0]
  · simp only [Fin.mk_one, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.diagonal_apply_ne _ (show (1 : Fin 3) ≠ 0 by omega), zero_sub, mul_one, mInf,
      Matrix.of_apply, neg_inj, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by field_simp [hw0]
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val, Matrix.diagonal_apply_eq, mInf,
      Matrix.of_apply]
    have h6 : 6 * w ^ 5 = w ^ 5 * ∑ j : Fin 9, RMat j 1 1 := by rw [sum_RMat_11]; ring
    rw [h6, sub_eq_add_neg]; simp only [Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 := one_sub_uCoord_ne hw j
    have hw2 : (w ^ 2)⁻¹ * w ^ 6 = w ^ 4 := by
      calc (w ^ 2)⁻¹ * w ^ 6 = ((w ^ 2)⁻¹ * w ^ 2) * w ^ 4 := by ring
        _ = w ^ 4 := by rw [inv_mul_cancel₀ (pow_ne_zero 2 hw0), one_mul]
    have hfrac : w ^ 5 - w ^ 5 * (1 - uCoord j * w)⁻¹ =
        -(uCoord j * (1 - uCoord j * w)⁻¹ * w ^ 6) := by
      apply (mul_left_inj' h1).mp
      calc (w ^ 5 - w ^ 5 * (1 - uCoord j * w)⁻¹) * (1 - uCoord j * w)
          = w ^ 5 * (1 - uCoord j * w) - w ^ 5 * ((1 - uCoord j * w)⁻¹ * (1 - uCoord j * w)) := by
            ring
        _ = -(uCoord j * w ^ 6) * ((1 - uCoord j * w)⁻¹ * (1 - uCoord j * w)) := by
            rw [inv_mul_cancel₀ h1]; ring
        _ = -(uCoord j * (1 - uCoord j * w)⁻¹ * w ^ 6) * (1 - uCoord j * w) := by ring
    have hprod1 : (w ^ 2)⁻¹ * (w ^ 6 * (w * (1 - uCoord j * w)⁻¹ * RMat j 1 1)) =
        RMat j 1 1 * (w ^ 5 * (1 - uCoord j * w)⁻¹) := by
      calc _ = ((w ^ 2)⁻¹ * w ^ 6) * (w * (1 - uCoord j * w)⁻¹ * RMat j 1 1) := by ring
        _ = RMat j 1 1 * (w ^ 5 * (1 - uCoord j * w)⁻¹) := by rw [hw2]; ring
    linear_combination RMat j 1 1 * hfrac - hprod1
  · simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val,
      Matrix.diagonal_apply_ne _ (show (1 : Fin 3) ≠ 2 by omega), zero_sub, mInf, Matrix.of_apply]
    have h0 : (0 : ℂ) = w ^ 5 * ∑ j : Fin 9, RMat j 1 2 := by rw [sum_RMat_12, mul_zero]
    conv_lhs => rw [← add_zero (-_), h0]
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 := one_sub_uCoord_ne hw j
    have hw2 : (w ^ 2)⁻¹ * w ^ 6 = w ^ 4 := by
      calc (w ^ 2)⁻¹ * w ^ 6 = ((w ^ 2)⁻¹ * w ^ 2) * w ^ 4 := by ring
        _ = w ^ 4 := by rw [inv_mul_cancel₀ (pow_ne_zero 2 hw0), one_mul]
    have hfrac : w ^ 5 - w ^ 5 * (1 - uCoord j * w)⁻¹ =
        -(uCoord j * (1 - uCoord j * w)⁻¹ * w ^ 6) := by
      apply (mul_left_inj' h1).mp
      calc (w ^ 5 - w ^ 5 * (1 - uCoord j * w)⁻¹) * (1 - uCoord j * w)
          = w ^ 5 * (1 - uCoord j * w) - w ^ 5 * ((1 - uCoord j * w)⁻¹ * (1 - uCoord j * w)) := by
            ring
        _ = -(uCoord j * w ^ 6) * ((1 - uCoord j * w)⁻¹ * (1 - uCoord j * w)) := by
            rw [inv_mul_cancel₀ h1]; ring
        _ = -(uCoord j * (1 - uCoord j * w)⁻¹ * w ^ 6) * (1 - uCoord j * w) := by ring
    have hprod1 : (w ^ 2)⁻¹ * (w ^ 6 * (w * (1 - uCoord j * w)⁻¹ * RMat j 1 2)) =
        RMat j 1 2 * (w ^ 5 * (1 - uCoord j * w)⁻¹) := by
      calc _ = ((w ^ 2)⁻¹ * w ^ 6) * (w * (1 - uCoord j * w)⁻¹ * RMat j 1 2) := by ring
        _ = RMat j 1 2 * (w ^ 5 * (1 - uCoord j * w)⁻¹) := by rw [hw2]; ring
    linear_combination RMat j 1 2 * hfrac - hprod1
  · simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.isValue, Matrix.cons_val,
      Matrix.diagonal_apply_ne _ (show (2 : Fin 3) ≠ 0 by omega), zero_sub, mul_one, mInf,
      Matrix.of_apply, neg_inj, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by field_simp [hw0]
  · simp only [Fin.reduceFinMk, Fin.mk_one, Fin.isValue, Matrix.cons_val,
      Matrix.diagonal_apply_ne _ (show (2 : Fin 3) ≠ 1 by omega), zero_sub, mInf, Matrix.of_apply]
    have h0 : (0 : ℂ) = w ^ 5 * ∑ j : Fin 9, RMat j 2 1 := by rw [sum_RMat_21, mul_zero]
    conv_lhs => rw [← add_zero (-_), h0]
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 := one_sub_uCoord_ne hw j
    have hw2 : (w ^ 2)⁻¹ * w ^ 6 = w ^ 4 := by
      calc (w ^ 2)⁻¹ * w ^ 6 = ((w ^ 2)⁻¹ * w ^ 2) * w ^ 4 := by ring
        _ = w ^ 4 := by rw [inv_mul_cancel₀ (pow_ne_zero 2 hw0), one_mul]
    have hfrac : w ^ 5 - w ^ 5 * (1 - uCoord j * w)⁻¹ =
        -(uCoord j * (1 - uCoord j * w)⁻¹ * w ^ 6) := by
      apply (mul_left_inj' h1).mp
      calc (w ^ 5 - w ^ 5 * (1 - uCoord j * w)⁻¹) * (1 - uCoord j * w)
          = w ^ 5 * (1 - uCoord j * w) - w ^ 5 * ((1 - uCoord j * w)⁻¹ * (1 - uCoord j * w)) := by
            ring
        _ = -(uCoord j * w ^ 6) * ((1 - uCoord j * w)⁻¹ * (1 - uCoord j * w)) := by
            rw [inv_mul_cancel₀ h1]; ring
        _ = -(uCoord j * (1 - uCoord j * w)⁻¹ * w ^ 6) * (1 - uCoord j * w) := by ring
    have hprod1 : (w ^ 2)⁻¹ * (w ^ 6 * (w * (1 - uCoord j * w)⁻¹ * RMat j 2 1)) =
        RMat j 2 1 * (w ^ 5 * (1 - uCoord j * w)⁻¹) := by
      calc _ = ((w ^ 2)⁻¹ * w ^ 6) * (w * (1 - uCoord j * w)⁻¹ * RMat j 2 1) := by ring
        _ = RMat j 2 1 * (w ^ 5 * (1 - uCoord j * w)⁻¹) := by rw [hw2]; ring
    linear_combination RMat j 2 1 * hfrac - hprod1
  · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val, Matrix.diagonal_apply_eq, mInf,
      Matrix.of_apply]
    have h6 : 6 * w ^ 5 = w ^ 5 * ∑ j : Fin 9, RMat j 2 2 := by rw [sum_RMat_22]; ring
    rw [h6, sub_eq_add_neg]; simp only [Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 := one_sub_uCoord_ne hw j
    have hw2 : (w ^ 2)⁻¹ * w ^ 6 = w ^ 4 := by
      calc (w ^ 2)⁻¹ * w ^ 6 = ((w ^ 2)⁻¹ * w ^ 2) * w ^ 4 := by ring
        _ = w ^ 4 := by rw [inv_mul_cancel₀ (pow_ne_zero 2 hw0), one_mul]
    have hfrac : w ^ 5 - w ^ 5 * (1 - uCoord j * w)⁻¹ =
        -(uCoord j * (1 - uCoord j * w)⁻¹ * w ^ 6) := by
      apply (mul_left_inj' h1).mp
      calc (w ^ 5 - w ^ 5 * (1 - uCoord j * w)⁻¹) * (1 - uCoord j * w)
          = w ^ 5 * (1 - uCoord j * w) - w ^ 5 * ((1 - uCoord j * w)⁻¹ * (1 - uCoord j * w)) := by
            ring
        _ = -(uCoord j * w ^ 6) * ((1 - uCoord j * w)⁻¹ * (1 - uCoord j * w)) := by
            rw [inv_mul_cancel₀ h1]; ring
        _ = -(uCoord j * (1 - uCoord j * w)⁻¹ * w ^ 6) * (1 - uCoord j * w) := by ring
    have hprod1 : (w ^ 2)⁻¹ * (w ^ 6 * (w * (1 - uCoord j * w)⁻¹ * RMat j 2 2)) =
        RMat j 2 2 * (w ^ 5 * (1 - uCoord j * w)⁻¹) := by
      calc _ = ((w ^ 2)⁻¹ * w ^ 6) * (w * (1 - uCoord j * w)⁻¹ * RMat j 2 2) := by ring
        _ = RMat j 2 2 * (w ^ 5 * (1 - uCoord j * w)⁻¹) := by rw [hw2]; ring
    linear_combination RMat j 2 2 * hfrac - hprod1

lemma differentiableOn_mInf :
    ∀ p q : Fin 3, DifferentiableOn ℂ (fun w => mInf w p q) (Metric.ball 0 (1 / 4)) := by
  have hd_fac : ∀ j : Fin 9,
      DifferentiableOn ℂ (fun w => (1 - uCoord j * w)⁻¹) (Metric.ball 0 (1 / 4)) :=
    fun j w hw => (((differentiableAt_const (1 : ℂ)).sub
      ((differentiableAt_const _).mul differentiableAt_id)).inv
      (one_sub_uCoord_ne (mem_ball_zero_iff.mp hw) j)).differentiableWithinAt
  have hd_den : DifferentiableOn ℂ (fun w => (denomInf w)⁻¹) (Metric.ball 0 (1 / 4)) := by
    intro w hw
    have hp : DifferentiableAt ℂ denomInf w := by
      unfold denomInf
      exact DifferentiableAt.fun_finsetProd fun j _ =>
        (differentiableAt_const (1 : ℂ)).sub ((differentiableAt_const _).mul differentiableAt_id)
    exact (hp.inv (denomInf_ne (mem_ball_zero_iff.mp hw))).differentiableWithinAt
  intro p q
  fin_cases p <;> fin_cases q <;> simp only [mInf, Matrix.of_apply]
  · exact differentiableOn_const 0
  · exact (((differentiableOn_const (13440 : ℂ)).mul differentiableOn_id).mul hd_den).neg
  · exact ((differentiableOn_const (13440 : ℂ)).mul hd_den).neg
  · exact ((differentiableOn_id.pow 5).mul
      (DifferentiableOn.fun_sum fun j _ => (hd_fac j).const_mul _)).neg
  · exact (DifferentiableOn.fun_sum fun j _ => (hd_fac j).const_mul _).neg
  · exact (DifferentiableOn.fun_sum fun j _ => (hd_fac j).const_mul _).neg
  · exact ((differentiableOn_id.pow 5).mul
      (DifferentiableOn.fun_sum fun j _ => (hd_fac j).const_mul _)).neg
  · exact (DifferentiableOn.fun_sum fun j _ => (hd_fac j).const_mul _).neg
  · exact (DifferentiableOn.fun_sum fun j _ => (hd_fac j).const_mul _).neg

noncomputable def matNorm (X : Mat3) : ℝ := ∑ p : Fin 3, ∑ q : Fin 3, ‖X p q‖

lemma matNorm_nonneg (X : Mat3) : 0 ≤ matNorm X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma entry_le_matNorm (X : Mat3) (p q : Fin 3) : ‖X p q‖ ≤ matNorm X :=
  le_trans (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ q))
    (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.mem_univ p))

lemma matNorm_zero : matNorm 0 = 0 := by simp [matNorm]
lemma matNorm_one : matNorm 1 = 3 := by
  simp [matNorm, Fin.sum_univ_three, Matrix.one_apply]; norm_num
lemma matNorm_neg (X : Mat3) : matNorm (-X) = matNorm X := by simp [matNorm]

lemma matNorm_add (X Y : Mat3) : matNorm (X + Y) ≤ matNorm X + matNorm Y := by
  simp only [matNorm, ← Finset.sum_add_distrib, Matrix.add_apply]
  exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => norm_add_le _ _

lemma matNorm_smul (c : ℂ) (X : Mat3) : matNorm (c • X) = ‖c‖ * matNorm X := by
  simp only [matNorm, Matrix.smul_apply, smul_eq_mul, norm_mul, Finset.mul_sum]

lemma matNorm_sum {ι : Type*} (s : Finset ι) (f : ι → Mat3) :
    matNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, matNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [matNorm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (matNorm_add _ _).trans (add_le_add_right ih _)

lemma matNorm_mul (X Y : Mat3) : matNorm (X * Y) ≤ matNorm X * matNorm Y := by
  calc matNorm (X * Y)
      ≤ ∑ p : Fin 3, ∑ q : Fin 3, ∑ k : Fin 3, ‖X p k‖ * ‖Y k q‖ :=
        Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => by
          simpa only [Matrix.mul_apply, norm_mul] using
            norm_sum_le Finset.univ (fun k => X p k * Y k q)
    _ = ∑ p : Fin 3, ∑ k : Fin 3, ‖X p k‖ * (∑ q : Fin 3, ‖Y k q‖) :=
        Finset.sum_congr rfl fun p _ => by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ p : Fin 3, ∑ k : Fin 3, ‖X p k‖ * matNorm Y :=
        Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
              (Finset.mem_univ k)) (norm_nonneg _)
    _ = matNorm X * matNorm Y := by simp only [matNorm, ← Finset.sum_mul]

noncomputable def matToUnit {X Y : Mat3} (hXY : X * Y = 1) : GL3 :=
  ⟨X, Y, hXY, mul_eq_one_comm.mp hXY⟩

lemma hasDerivAt_mat_mul {f g : ℂ → Mat3} {f' g' : Mat3} {z : ℂ}
    (hf : ∀ p q, HasDerivAt (fun w => f w p q) (f' p q) z)
    (hg : ∀ p q, HasDerivAt (fun w => g w p q) (g' p q) z) :
    ∀ p q, HasDerivAt (fun w => (f w * g w) p q) ((f' * g z + f z * g') p q) z := by
  intro p q
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ => (hf p k).mul (hg k q)

lemma mat_const_of_deriv_zero {F : ℂ → Mat3} {U : Set ℂ} (hU : IsOpen U)
    (hconn : IsPreconnected U)
    (hd : ∀ z ∈ U, ∀ p q, HasDerivAt (fun w => F w p q) 0 z) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ U) (hz₂ : z₂ ∈ U) : F z₁ = F z₂ := by
  ext p q
  exact hU.is_const_of_deriv_eq_zero hconn
    (fun z hz => (hd z hz p q).differentiableAt.differentiableWithinAt)
    (fun z hz => (hd z hz p q).deriv) hz₁ hz₂

lemma hasDerivAt_power_series_mat (c : ℕ → Mat3) {C M : ℝ} (hC : 0 ≤ C) (hM : 1 ≤ M)
    (hbd : ∀ m, matNorm (c m) ≤ C * M ^ m) {z₀ z : ℂ} (hz : z ∈ Metric.ball z₀ (1 / (2 * M))) :
    (∀ p q, Summable (fun m : ℕ => (z - z₀) ^ m * c m p q)) ∧
    (∀ p q, Summable (fun m : ℕ => (((m : ℂ) + 1) * (z - z₀) ^ m) * c (m + 1) p q)) ∧
    (∀ p q, HasDerivAt (fun w => ∑' m : ℕ, (w - z₀) ^ m * c m p q)
      (∑' m : ℕ, (((m : ℂ) + 1) * (z - z₀) ^ m) * c (m + 1) p q) z) := by
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  let r : ℝ := 1 / (2 * M)
  have hMr : M * r = 1 / 2 := by dsimp [r]; field_simp
  have hsum0 : Summable (fun m : ℕ => C * (1 / 2 : ℝ) ^ m) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C
  have hsum1 : Summable (fun m : ℕ => (C * M) * (((m : ℝ) + 1) * (3 / 4 : ℝ) ^ m)) := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (r := (3 / 4 : ℝ)) (by norm_num)
    have h2 := summable_geometric_of_lt_one (r := (3 / 4 : ℝ)) (by norm_num) (by norm_num)
    exact (show Summable (fun m : ℕ => ((m : ℝ) + 1) * (3 / 4 : ℝ) ^ m) by
      simpa [pow_one, add_mul, one_mul] using h1.add h2).mul_left (C * M)
  have hterm0 : ∀ w ∈ Metric.ball z₀ r, ∀ p q m,
      ‖(w - z₀) ^ m * c m p q‖ ≤ C * (1 / 2 : ℝ) ^ m := by
    intro w hw p q m
    rw [mem_ball, dist_eq_norm] at hw
    calc ‖(w - z₀) ^ m * c m p q‖ = ‖w - z₀‖ ^ m * ‖c m p q‖ := by rw [norm_mul, norm_pow]
      _ ≤ r ^ m * (C * M ^ m) := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hw.le m)
          ((entry_le_matNorm _ p q).trans (hbd m)) (norm_nonneg _) (by positivity)
      _ = C * (M * r) ^ m := by rw [mul_pow]; ring
      _ = C * (1 / 2 : ℝ) ^ m := by rw [hMr]
  have hterm1 : ∀ w ∈ Metric.ball z₀ r, ∀ p q (m : ℕ),
      ‖(((m : ℂ) + 1) * (w - z₀) ^ m) * c (m + 1) p q‖ ≤
        (C * M) * (((m : ℝ) + 1) * (3 / 4 : ℝ) ^ m) := by
    intro w hw p q m
    rw [mem_ball, dist_eq_norm] at hw
    have hcm : ‖((m : ℂ) + 1)‖ = (m : ℝ) + 1 := by
      rw [show ((m : ℂ) + 1) = (((m : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc ‖(((m : ℂ) + 1) * (w - z₀) ^ m) * c (m + 1) p q‖
        = ((m : ℝ) + 1) * ‖w - z₀‖ ^ m * ‖c (m + 1) p q‖ := by
          rw [norm_mul, norm_mul, norm_pow, hcm]
      _ ≤ ((m : ℝ) + 1) * r ^ m * (C * M ^ (m + 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) hw.le m) (by positivity))
            ((entry_le_matNorm _ p q).trans (hbd (m + 1))) (norm_nonneg _) (by positivity)
      _ = (C * M) * (((m : ℝ) + 1) * (M * r) ^ m) := by rw [pow_succ, mul_pow]; ring
      _ ≤ (C * M) * (((m : ℝ) + 1) * (3 / 4 : ℝ) ^ m) := by
          rw [hMr]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by norm_num) (by norm_num) m) (by positivity)) (by positivity)
  refine ⟨fun p q => Summable.of_norm_bounded hsum0 (hterm0 z hz p q),
    fun p q => Summable.of_norm_bounded hsum1 (hterm1 z hz p q), fun p q => ?_⟩
  have hpow_rem : ∀ (n : ℕ) (a b : ℂ) (s : ℝ), 0 ≤ s → ‖a‖ ≤ s → ‖b‖ ≤ s →
      ‖(b ^ (n + 1) - a ^ (n + 1)) - ((n : ℂ) + 1) * a ^ n * (b - a)‖ ≤
        ((n : ℝ) + 1) ^ 2 * s ^ (n - 1) * ‖b - a‖ ^ 2 := by
    intro n a b s hs ha hb
    cases n with
    | zero => simp
    | succ n =>
      have hsub_pow : ∀ k : ℕ, ‖b ^ k - a ^ k‖ ≤ (k : ℝ) * s ^ (k - 1) * ‖b - a‖ := fun k => by
        induction k with
        | zero => simp
        | succ k ih =>
          cases k with
          | zero => simp
          | succ k =>
            rw [show b ^ (k + 2) - a ^ (k + 2) =
              b * (b ^ (k + 1) - a ^ (k + 1)) + (b - a) * a ^ (k + 1) by ring]
            calc ‖b * (b ^ (k + 1) - a ^ (k + 1)) + (b - a) * a ^ (k + 1)‖
                ≤ ‖b‖ * ‖b ^ (k + 1) - a ^ (k + 1)‖ + ‖b - a‖ * ‖a‖ ^ (k + 1) :=
                  (norm_add_le _ _).trans (by rw [norm_mul, norm_mul, norm_pow])
              _ ≤ s * (((k + 1 : ℕ) : ℝ) * s ^ k * ‖b - a‖) + ‖b - a‖ * s ^ (k + 1) :=
                  add_le_add (mul_le_mul hb ih (norm_nonneg _) hs)
                    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ha _)
                      (norm_nonneg _))
              _ = ((k + 2 : ℕ) : ℝ) * s ^ (k + 1) * ‖b - a‖ := by push_cast; rw [pow_succ']; ring
      have hgeom : b ^ (n + 2) - a ^ (n + 2) - (((n + 1 : ℕ) : ℂ) + 1) * a ^ (n + 1) * (b - a) =
          (b - a) * ∑ k ∈ Finset.range (n + 2), a ^ (n + 1 - k) * (b ^ k - a ^ k) := by
        have h1 : b ^ (n + 2) - a ^ (n + 2) =
            (b - a) * ∑ k ∈ Finset.range (n + 2), b ^ k * a ^ (n + 1 - k) := by
          induction n with
          | zero => simp [Finset.sum_range_succ]; ring
          | succ m ihm =>
            rw [Finset.sum_range_succ]
            have hsp : (∑ x ∈ Finset.range (m + 2), b ^ x * a ^ (m + 2 - x)) =
                a * ∑ x ∈ Finset.range (m + 2), b ^ x * a ^ (m + 1 - x) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x hx => ?_
              have hlt := Finset.mem_range.mp hx
              rw [show m + 2 - x = (m + 1 - x) + 1 by omega, pow_succ]; ring
            rw [hsp, mul_add, ← mul_left_comm, ← ihm]; simp [pow_succ]; ring
        have h2 : (((n + 1 : ℕ) : ℂ) + 1) * a ^ (n + 1) =
            ∑ k ∈ Finset.range (n + 2), a ^ (n + 1 - k) * a ^ k := by
          have hc : ∀ k ∈ Finset.range (n + 2), a ^ (n + 1 - k) * a ^ k = a ^ (n + 1) :=
            fun k hk => by
              rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
          rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast; ring
        rw [h1, h2, mul_comm (∑ k ∈ _, _) (b - a), ← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; exact Finset.sum_congr rfl fun k _ => by ring
      have hgeom' : ‖b ^ (n + 1 + 1) - a ^ (n + 1 + 1) -
          (((n + 1 : ℕ) : ℂ) + 1) * a ^ (n + 1) * (b - a)‖ =
          ‖b - a‖ * ‖∑ k ∈ Finset.range (n + 2), a ^ (n + 1 - k) * (b ^ k - a ^ k)‖ := by
        rw [hgeom, norm_mul]
      rw [hgeom', show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; rfl, Nat.add_sub_cancel]
      have hsum_le : ‖∑ k ∈ Finset.range (n + 2), a ^ (n + 1 - k) * (b ^ k - a ^ k)‖ ≤
          ((n : ℝ) + 1 + 1) ^ 2 * s ^ n * ‖b - a‖ := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ k ∈ Finset.range (n + 2), ‖a ^ (n + 1 - k) * (b ^ k - a ^ k)‖
            ≤ ∑ _k ∈ Finset.range (n + 2), ((n : ℝ) + 2) * s ^ n * ‖b - a‖ := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hkl : k ≤ n + 1 := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
              cases k with
              | zero => simp; positivity
              | succ k =>
                rw [norm_mul, norm_pow]
                calc ‖a‖ ^ (n + 1 - (k + 1)) * ‖b ^ (k + 1) - a ^ (k + 1)‖
                    ≤ s ^ (n - k) * (((k + 1 : ℕ) : ℝ) * s ^ k * ‖b - a‖) := by
                      rw [Nat.succ_sub_succ]
                      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ha _)
                        (hsub_pow (k + 1)) (norm_nonneg _) (pow_nonneg hs _)
                  _ = ((k + 1 : ℕ) : ℝ) * (s ^ (n - k) * s ^ k) * ‖b - a‖ := by ring
                  _ = ((k + 1 : ℕ) : ℝ) * s ^ n * ‖b - a‖ := by
                      rw [← pow_add, Nat.sub_add_cancel (by omega)]
                  _ ≤ ((n : ℝ) + 2) * s ^ n * ‖b - a‖ :=
                      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                        (by have ht : (k : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast hkl
                            push_cast; linarith) (pow_nonneg hs _)) (norm_nonneg _)
          _ = ((n : ℝ) + 1 + 1) ^ 2 * s ^ n * ‖b - a‖ := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      calc ‖b - a‖ * ‖∑ k ∈ Finset.range (n + 2), a ^ (n + 1 - k) * (b ^ k - a ^ k)‖
          ≤ ‖b - a‖ * (((n : ℝ) + 1 + 1) ^ 2 * s ^ n * ‖b - a‖) :=
            mul_le_mul_of_nonneg_left hsum_le (norm_nonneg _)
        _ = ((n : ℝ) + 1 + 1) ^ 2 * s ^ n * ‖b - a‖ ^ 2 := by ring
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hsum2 :
      Summable (fun m : ℕ => (C * M ^ 2) * (((m : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ (m - 1))) := by
    have hsh : Summable (fun m : ℕ => (C * M ^ 2) * (((m : ℝ) + 2) ^ 2 * (1 / 2 : ℝ) ^ m)) := by
      have s2 := summable_pow_mul_geometric_of_norm_lt_one 2 (r := (1 / 2 : ℝ)) (by norm_num)
      have s1 := summable_pow_mul_geometric_of_norm_lt_one 1 (r := (1 / 2 : ℝ)) (by norm_num)
      have s0 := summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      exact ((s2.add ((s1.mul_left 4).add (s0.mul_left 4))).congr fun m => by ring).mul_left _
    exact (summable_nat_add_iff 1).mp (hsh.congr fun m => by
      simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]; ring)
  let K2 : ℝ := 1 + ∑' m : ℕ, (C * M ^ 2) * (((m : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ (m - 1))
  have hK2pos : 0 < K2 := lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right
    (tsum_nonneg fun m => by positivity))
  have hzr : ‖z - z₀‖ < r := by rw [mem_ball, dist_eq_norm] at hz; exact hz
  let δ : ℝ := min (r - ‖z - z₀‖) (ε / K2)
  have hδpos : 0 < δ := lt_min (sub_pos.mpr hzr) (div_pos hε hK2pos)
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδpos] with h hh
  rw [mem_ball_zero_iff] at hh
  have hzh : z + h ∈ Metric.ball z₀ r := by
    rw [mem_ball, dist_eq_norm, show z + h - z₀ = (z - z₀) + h by ring]
    exact lt_of_le_of_lt (norm_add_le _ _) (by linarith [lt_of_lt_of_le hh (min_le_left _ _)])
  have hzh_le : ‖z + h - z₀‖ ≤ r := by
    have := hzh; rw [mem_ball, dist_eq_norm] at this; exact this.le
  have hs_zh := Summable.of_norm_bounded hsum0 (hterm0 (z + h) hzh p q)
  have hs_z := Summable.of_norm_bounded hsum0 (hterm0 z hz p q)
  have hs_d := (Summable.of_norm_bounded hsum1 (hterm1 z hz p q)).mul_left h
  have hdiff_eq : (∑' m : ℕ, (z + h - z₀) ^ m * c m p q) - (∑' m : ℕ, (z - z₀) ^ m * c m p q) -
      h • ∑' m : ℕ, (((m : ℂ) + 1) * (z - z₀) ^ m) * c (m + 1) p q =
      ∑' m : ℕ, (((z + h - z₀) ^ (m + 1) - (z - z₀) ^ (m + 1)) -
        ((m : ℂ) + 1) * (z - z₀) ^ m * h) * c (m + 1) p q := by
    rw [← hs_zh.tsum_sub hs_z, (hs_zh.sub hs_z).tsum_eq_zero_add]
    simp only [pow_zero, one_mul, sub_self, zero_add, smul_eq_mul]
    rw [← tsum_mul_left, ← (((summable_nat_add_iff 1).mpr (hs_zh.sub hs_z)).tsum_sub hs_d)]
    exact tsum_congr fun m => by ring
  have hbd_rem : ∀ m : ℕ,
      ‖(((z + h - z₀) ^ (m + 1) - (z - z₀) ^ (m + 1)) -
        ((m : ℂ) + 1) * (z - z₀) ^ m * h) * c (m + 1) p q‖ ≤
      ‖h‖ ^ 2 * ((C * M ^ 2) * (((m : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ (m - 1))) := fun m => by
    have hpr := hpow_rem m (z - z₀) (z + h - z₀) r (by dsimp [r]; positivity) hzr.le hzh_le
    simp only [show (z + h - z₀) - (z - z₀) = h by ring] at hpr
    rw [norm_mul]
    calc ‖(z + h - z₀) ^ (m + 1) - (z - z₀) ^ (m + 1) - ((m : ℂ) + 1) * (z - z₀) ^ m * h‖ *
            ‖c (m + 1) p q‖
        ≤ (((m : ℝ) + 1) ^ 2 * r ^ (m - 1) * ‖h‖ ^ 2) * (C * M ^ (m + 1)) :=
          mul_le_mul hpr ((entry_le_matNorm _ p q).trans (hbd (m + 1)))
            (norm_nonneg _) (by positivity)
      _ = ‖h‖ ^ 2 * (C * ((m : ℝ) + 1) ^ 2 * (M ^ (m + 1) * r ^ (m - 1))) := by ring
      _ ≤ ‖h‖ ^ 2 * ((C * M ^ 2) * (((m : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ (m - 1))) := by
          cases m with
          | zero =>
            simp only [Nat.zero_sub, pow_zero, CharP.cast_eq_zero, zero_add, one_pow, mul_one,
              pow_one]
            have hMsq : M ≤ M ^ 2 := by nlinarith
            exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
          | succ m =>
            simp only [Nat.add_sub_cancel]
            have hmr2 : M ^ (m + 2) * r ^ m = M ^ 2 * (M * r) ^ m := by
              rw [mul_pow, show m + 2 = m + 1 + 1 by rfl, pow_succ, pow_succ]; ring
            rw [hmr2, hMr]; exact le_of_eq (by ring)
  rw [hdiff_eq]
  calc ‖∑' m : ℕ, (((z + h - z₀) ^ (m + 1) - (z - z₀) ^ (m + 1)) -
          ((m : ℂ) + 1) * (z - z₀) ^ m * h) * c (m + 1) p q‖
      ≤ ∑' m : ℕ, ‖h‖ ^ 2 * ((C * M ^ 2) * (((m : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ (m - 1))) :=
        (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd_rem
          (hsum2.mul_left (‖h‖ ^ 2)))).trans (Summable.tsum_le_tsum hbd_rem
          (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd_rem (hsum2.mul_left (‖h‖ ^ 2)))
          (hsum2.mul_left (‖h‖ ^ 2)))
    _ = ‖h‖ ^ 2 * ∑' m : ℕ, (C * M ^ 2) * (((m : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ (m - 1)) :=
        tsum_mul_left
    _ ≤ ‖h‖ * (K2 * ‖h‖) := by
        rw [sq, mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have hK2s : (∑' m : ℕ, (C * M ^ 2) * (((m : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ (m - 1))) ≤ K2 :=
          le_add_of_nonneg_left (zero_le_one' ℝ)
        calc ‖h‖ * ∑' m : ℕ, (C * M ^ 2) * (((m : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ (m - 1))
            ≤ ‖h‖ * K2 := mul_le_mul_of_nonneg_left hK2s (norm_nonneg h)
          _ = K2 * ‖h‖ := mul_comm _ _
    _ ≤ ε * ‖h‖ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right
          ((le_div_iff₀' hK2pos).mp (lt_of_lt_of_le hh (min_le_right _ _)).le) (norm_nonneg _)

lemma cauchy_product_mat {a b : ℕ → Mat3} {Ca Cb Ma Mb : ℝ}
    (_hCa : 0 ≤ Ca) (_hCb : 0 ≤ Cb) (hMa : 1 ≤ Ma) (hMb : 1 ≤ Mb)
    (ha : ∀ m, matNorm (a m) ≤ Ca * Ma ^ m) (hb : ∀ m, matNorm (b m) ≤ Cb * Mb ^ m)
    {h : ℂ} (hh : ‖h‖ < min (1 / (2 * Ma)) (1 / (2 * Mb))) :
    let A : Mat3 := Matrix.of fun p q => ∑' m : ℕ, h ^ m * a m p q
    let B : Mat3 := Matrix.of fun p q => ∑' m : ℕ, h ^ m * b m p q
    ∀ p q, (A * B) p q =
      ∑' m : ℕ, h ^ m * (∑ l ∈ Finset.range (m + 1), a (m - l) * b l) p q := by
  intro A B p q
  have hna : ∀ k : Fin 3, Summable (fun m : ℕ => ‖h ^ m * a m p k‖) := fun k => by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
      ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left Ca)
    have hlt : ‖h‖ < 1 / (2 * Ma) := lt_of_lt_of_le hh (min_le_left _ _)
    have hMr : Ma * (1 / (2 * Ma)) = 1 / 2 := by field_simp [show Ma ≠ 0 by linarith]
    calc ‖h ^ m * a m p k‖ = ‖h‖ ^ m * ‖a m p k‖ := by rw [norm_mul, norm_pow]
      _ ≤ (1 / (2 * Ma)) ^ m * (Ca * Ma ^ m) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hlt.le m)
            ((entry_le_matNorm _ p k).trans (ha m)) (norm_nonneg _) (by positivity)
      _ = Ca * (Ma * (1 / (2 * Ma))) ^ m := by rw [mul_pow]; ring
      _ = Ca * (1 / 2 : ℝ) ^ m := by rw [hMr]
  have hnb : ∀ k : Fin 3, Summable (fun m : ℕ => ‖h ^ m * b m k q‖) := fun k => by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
      ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left Cb)
    have hlt : ‖h‖ < 1 / (2 * Mb) := lt_of_lt_of_le hh (min_le_right _ _)
    have hMr : Mb * (1 / (2 * Mb)) = 1 / 2 := by field_simp [show Mb ≠ 0 by linarith]
    calc ‖h ^ m * b m k q‖ = ‖h‖ ^ m * ‖b m k q‖ := by rw [norm_mul, norm_pow]
      _ ≤ (1 / (2 * Mb)) ^ m * (Cb * Mb ^ m) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hlt.le m)
            ((entry_le_matNorm _ k q).trans (hb m)) (norm_nonneg _) (by positivity)
      _ = Cb * (Mb * (1 / (2 * Mb))) ^ m := by rw [mul_pow]; ring
      _ = Cb * (1 / 2 : ℝ) ^ m := by rw [hMr]
  have hant : ∀ (k : Fin 3) (m : ℕ),
      (∑ ij ∈ Finset.antidiagonal m, (h ^ ij.1 * a ij.1 p k) * (h ^ ij.2 * b ij.2 k q)) =
      h ^ m * ∑ l ∈ Finset.range (m + 1), a (m - l) p k * b l k q := fun k m => by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => (h ^ i * a i p k) * (h ^ j * b j k q)),
      ← Finset.sum_range_reflect, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hle : l ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
    simp only [Nat.add_one_sub_one, Nat.sub_sub_self hle]
    have hp : h ^ (m - l) * h ^ l = h ^ m := by rw [← pow_add, Nat.sub_add_cancel hle]
    calc (h ^ (m - l) * a (m - l) p k) * (h ^ l * b l k q)
        = (h ^ (m - l) * h ^ l) * (a (m - l) p k * b l k q) := by ring
      _ = h ^ m * (a (m - l) p k * b l k q) := by rw [hp]
  have hck : ∀ k : Fin 3,
      (∑' m : ℕ, h ^ m * a m p k) * (∑' m : ℕ, h ^ m * b m k q) =
      ∑' m : ℕ, h ^ m * ∑ l ∈ Finset.range (m + 1), a (m - l) p k * b l k q := fun k => by
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hna k) (hnb k)]
    exact tsum_congr (hant k)
  have hsum_ck : ∀ k : Fin 3,
      Summable (fun m : ℕ => h ^ m * ∑ l ∈ Finset.range (m + 1), a (m - l) p k * b l k q) := by
    intro k
    have hs12 : Summable (fun m : ℕ => (Ca * Cb) * (((m : ℝ) + 1) * (1 / 2 : ℝ) ^ m)) := by
      have s1 := summable_pow_mul_geometric_of_norm_lt_one 1 (r := (1 / 2 : ℝ)) (by norm_num)
      have s0 := summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      exact ((s1.add s0).congr fun m => by simp [pow_one, add_mul]).mul_left (Ca * Cb)
    refine Summable.of_norm_bounded hs12 fun m => ?_
    have hlta : ‖h‖ ≤ 1 / (2 * Ma) := (lt_of_lt_of_le hh (min_le_left _ _)).le
    have hltb : ‖h‖ ≤ 1 / (2 * Mb) := (lt_of_lt_of_le hh (min_le_right _ _)).le
    have hMaR : Ma * (1 / (2 * Ma)) = 1 / 2 := by field_simp [show Ma ≠ 0 by linarith]
    have hMbR : Mb * (1 / (2 * Mb)) = 1 / 2 := by field_simp [show Mb ≠ 0 by linarith]
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ l ∈ Finset.range (m + 1), ‖h ^ m * (a (m - l) p k * b l k q)‖
        ≤ ∑ _l ∈ Finset.range (m + 1), Ca * Cb * (1 / 2 : ℝ) ^ m := by
          refine Finset.sum_le_sum fun l hl => ?_
          have hle : l ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
          have hhm : ‖h ^ m‖ = ‖h‖ ^ (m - l) * ‖h‖ ^ l := by
            rw [norm_pow, ← pow_add, Nat.sub_add_cancel hle]
          rw [norm_mul, norm_mul, hhm]
          calc ‖h‖ ^ (m - l) * ‖h‖ ^ l * (‖a (m - l) p k‖ * ‖b l k q‖)
              = (‖h‖ ^ (m - l) * ‖a (m - l) p k‖) * (‖h‖ ^ l * ‖b l k q‖) := by ring
            _ ≤ ((1 / (2 * Ma)) ^ (m - l) * (Ca * Ma ^ (m - l))) *
                  ((1 / (2 * Mb)) ^ l * (Cb * Mb ^ l)) :=
                mul_le_mul
                  (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hlta _)
                    ((entry_le_matNorm _ p k).trans (ha _)) (norm_nonneg _) (by positivity))
                  (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hltb _)
                    ((entry_le_matNorm _ k q).trans (hb _)) (norm_nonneg _) (by positivity))
                  (by positivity) (by positivity)
            _ = Ca * Cb * ((Ma * (1 / (2 * Ma))) ^ (m - l) * (Mb * (1 / (2 * Mb))) ^ l) := by
                rw [mul_pow, mul_pow]; ring
            _ = Ca * Cb * (1 / 2 : ℝ) ^ m := by
                rw [hMaR, hMbR, ← pow_add, Nat.sub_add_cancel hle]
      _ = (Ca * Cb) * (((m : ℝ) + 1) * (1 / 2 : ℝ) ^ m) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  simp only [Matrix.mul_apply, A, B, Matrix.of_apply, hck,
    ← Summable.tsum_finsetSum (fun k _ => hsum_ck k)]
  refine tsum_congr fun m => ?_
  simp only [← Finset.mul_sum, Matrix.sum_apply, Matrix.mul_apply]
  rw [Finset.sum_comm]

noncomputable def odeCoeffL (a : ℕ → Mat3) : ℕ → Mat3
  | 0 => 1
  | m + 1 => (((m : ℂ) + 1)⁻¹) • ∑ l : Fin (m + 1), a (m - l.1) * odeCoeffL a l.1
termination_by m => m
decreasing_by exact l.2

noncomputable def odeCoeffR (a : ℕ → Mat3) : ℕ → Mat3
  | 0 => 1
  | m + 1 => -((((m : ℂ) + 1)⁻¹) • ∑ l : Fin (m + 1), odeCoeffR a l.1 * a (m - l.1))
termination_by m => m
decreasing_by exact l.2

lemma odeCoeffL_succ (a : ℕ → Mat3) (m : ℕ) :
    odeCoeffL a (m + 1) =
      (((m : ℂ) + 1)⁻¹) • ∑ l ∈ Finset.range (m + 1), a (m - l) * odeCoeffL a l := by
  rw [odeCoeffL, ← Fin.sum_univ_eq_sum_range]

lemma odeCoeffR_succ (a : ℕ → Mat3) (m : ℕ) :
    odeCoeffR a (m + 1) =
      -((((m : ℂ) + 1)⁻¹) • ∑ l ∈ Finset.range (m + 1), odeCoeffR a l * a (m - l)) := by
  rw [odeCoeffR, ← Fin.sum_univ_eq_sum_range]

lemma odeCoeff_bound (a : ℕ → Mat3) {K B : ℝ} (hK : 1 ≤ K) (hB : 1 ≤ B)
    (ha : ∀ m, matNorm (a m) ≤ K * B ^ m) (m : ℕ) :
    matNorm (odeCoeffL a m) ≤ 3 * (2 * K * B) ^ m ∧
    matNorm (odeCoeffR a m) ≤ 3 * (2 * K * B) ^ m := by
  let M : ℝ := 2 * K * B
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hMpos : 0 < M := by dsimp [M]; positivity
  have hstep : ∀ m : ℕ,
      (∑ l ∈ Finset.range (m + 1), (K * B ^ (m - l)) * (3 * M ^ l)) ≤ 3 * M ^ (m + 1) := by
    intro m
    have hgeom : ∑ l ∈ Finset.range (m + 1), (B / M) ^ (m - l) ≤ 2 := by
      rw [show (∑ l ∈ Finset.range (m + 1), (B / M) ^ (m - l)) = ∑ j ∈ Finset.range (m + 1),
        (B / M) ^ j from Finset.sum_range_reflect (fun x => (B / M) ^ x) (m + 1)]
      have h12 : B / M ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hMpos (by norm_num)]; dsimp [M]; nlinarith
      calc ∑ j ∈ Finset.range (m + 1), (B / M) ^ j
          ≤ ∑ j ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ j :=
            Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (div_nonneg hBpos.le hMpos.le) h12 j
        _ ≤ ∑' j : ℕ, (1 / 2 : ℝ) ^ j :=
            (summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum _
              (fun _ _ => by positivity)
        _ = 2 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    calc ∑ l ∈ Finset.range (m + 1), (K * B ^ (m - l)) * (3 * M ^ l)
        = 3 * K * M ^ m * ∑ l ∈ Finset.range (m + 1), (B / M) ^ (m - l) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l hl => ?_
          have hle : l ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
          have hMp : M ^ m = M ^ (m - l) * M ^ l := by rw [← pow_add, Nat.sub_add_cancel hle]
          rw [div_pow, hMp]; field_simp [ne_of_gt hMpos]
      _ ≤ 3 * K * M ^ m * 2 := mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 3 * M ^ m * (2 * K) := by ring
      _ ≤ 3 * M ^ m * M := mul_le_mul_of_nonneg_left (by dsimp [M]; nlinarith) (by positivity)
      _ = 3 * M ^ (m + 1) := by rw [pow_succ]; ring
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => exact ⟨by rw [odeCoeffL, pow_zero, mul_one, matNorm_one], by rw [odeCoeffR, pow_zero,
      mul_one, matNorm_one]⟩
    | succ m =>
      have hinv : ‖(((m : ℂ) + 1)⁻¹)‖ ≤ 1 := by
        rw [norm_inv, show ((m : ℂ) + 1) = (((m : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
      refine ⟨?_, ?_⟩
      · simp only [odeCoeffL_succ, matNorm_smul]
        exact (mul_le_mul hinv ((matNorm_sum _ _).trans (Finset.sum_le_sum fun l hl =>
          (matNorm_mul _ _).trans (mul_le_mul (ha (m - l)) (ih l (Finset.mem_range.mp hl)).1
            (matNorm_nonneg _) (by positivity)))) (matNorm_nonneg _) zero_le_one).trans
          (by rw [one_mul]; exact hstep m)
      · simp only [odeCoeffR_succ, matNorm_neg, matNorm_smul]
        exact (mul_le_mul hinv ((matNorm_sum _ _).trans (Finset.sum_le_sum fun l hl =>
          (matNorm_mul _ _).trans (by
            calc matNorm (odeCoeffR a l) * matNorm (a (m - l))
                ≤ (3 * M ^ l) * (K * B ^ (m - l)) :=
                  mul_le_mul (ih l (Finset.mem_range.mp hl)).2 (ha (m - l))
                    (matNorm_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg hMpos.le l))
              _ = (K * B ^ (m - l)) * (3 * M ^ l) :=
                mul_comm _ _))) (matNorm_nonneg _) zero_le_one).trans
          (by rw [one_mul]; exact hstep m)

lemma exists_local_fundamental {A : ℂ → Mat3} (z₀ : ℂ) (a : ℕ → Mat3) {K B : ℝ}
    (hK : 1 ≤ K) (hB : 1 ≤ B) (ha : ∀ m, matNorm (a m) ≤ K * B ^ m)
    (hAeq : ∀ z ∈ Metric.ball z₀ (1 / (4 * K * B)), ∀ p q,
      A z p q = ∑' m : ℕ, (z - z₀) ^ m * a m p q) :
    ∃ (r : ℝ) (F : ℂ → GL3),
      0 < r ∧ r ≤ 1 / (4 * K * B) ∧ F z₀ = 1 ∧
      (∀ z ∈ Metric.ball z₀ r, ∀ p q,
        HasDerivAt (fun w => (F w).1 p q) ((A z * (F z).1) p q) z) ∧
      (∀ z ∈ Metric.ball z₀ r, ∀ p q,
        HasDerivAt (fun w => ((F w)⁻¹).1 p q) (-((((F z)⁻¹).1 * A z) p q)) z) := by
  let M : ℝ := 2 * K * B
  have hM1 : 1 ≤ M := by dsimp [M]; nlinarith
  let r : ℝ := 1 / (2 * M)
  have hr_eq : r = 1 / (4 * K * B) := by dsimp [r, M]; ring
  have hrpos : 0 < r := by rw [hr_eq]; positivity
  let Fm : ℂ → Mat3 := fun w => Matrix.of fun p q => ∑' m : ℕ, (w - z₀) ^ m * odeCoeffL a m p q
  let Gm : ℂ → Mat3 := fun w => Matrix.of fun p q => ∑' m : ℕ, (w - z₀) ^ m * odeCoeffR a m p q
  have hF0 : Fm z₀ = 1 := by
    ext p q; simp only [Fm, Matrix.of_apply, sub_self]
    rw [tsum_eq_single 0 fun m hm => by simp [zero_pow hm]]; simp [odeCoeffL]
  have hG0 : Gm z₀ = 1 := by
    ext p q; simp only [Gm, Matrix.of_apply, sub_self]
    rw [tsum_eq_single 0 fun m hm => by simp [zero_pow hm]]; simp [odeCoeffR]
  have hF_deriv : ∀ z ∈ Metric.ball z₀ r, ∀ p q,
      HasDerivAt (fun w => Fm w p q) ((A z * Fm z) p q) z := by
    intro z hz p q
    have hd := (hasDerivAt_power_series_mat (odeCoeffL a) (by norm_num) hM1
      (fun m => (odeCoeff_bound a hK hB ha m).1) hz).2.2 p q
    have hz' : ‖z - z₀‖ < r := by simpa [mem_ball, dist_eq_norm] using hz
    have hlt : ‖z - z₀‖ < min (1 / (2 * B)) (1 / (2 * M)) := lt_min (lt_of_lt_of_le hz'
      (by rw [one_div_le_one_div (by positivity) (by positivity)]; dsimp [M]; nlinarith)) hz'
    have hcp := cauchy_product_mat (by linarith) (by norm_num) hB hM1
      ha (fun m => (odeCoeff_bound a hK hB ha m).1) hlt p q
    have hcp' : (A z * Fm z) p q = ∑' m : ℕ, (z - z₀) ^ m *
        (∑ l ∈ Finset.range (m + 1), a (m - l) * odeCoeffL a l) p q := by
      have hA' : (Matrix.of fun p' q' => ∑' m : ℕ, (z - z₀) ^ m * a m p' q') = A z := by
        ext p' q'; exact (hAeq z (hr_eq ▸ hz) p' q').symm
      simpa only [hA'] using hcp
    clear hcp; rename' hcp' => hcp
    refine hd.congr_deriv ?_
    rw [hcp]; symm; refine tsum_congr fun m => ?_
    have hm1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    simp only [odeCoeffL_succ, Matrix.smul_apply, smul_eq_mul]; field_simp [hm1]
  have hG_deriv : ∀ z ∈ Metric.ball z₀ r, ∀ p q,
      HasDerivAt (fun w => Gm w p q) (-((Gm z * A z) p q)) z := by
    intro z hz p q
    have hd := (hasDerivAt_power_series_mat (odeCoeffR a) (by norm_num) hM1
      (fun m => (odeCoeff_bound a hK hB ha m).2) hz).2.2 p q
    have hz' : ‖z - z₀‖ < r := by simpa [mem_ball, dist_eq_norm] using hz
    have hlt : ‖z - z₀‖ < min (1 / (2 * M)) (1 / (2 * B)) := lt_min hz' (lt_of_lt_of_le hz'
      (by rw [one_div_le_one_div (by positivity) (by positivity)]; dsimp [M]; nlinarith))
    have hcp := cauchy_product_mat (by norm_num) (by linarith) hM1 hB
      (fun m => (odeCoeff_bound a hK hB ha m).2) ha hlt p q
    have hcp' : (Gm z * A z) p q = ∑' m : ℕ, (z - z₀) ^ m *
        (∑ l ∈ Finset.range (m + 1), odeCoeffR a l * a (m - l)) p q := by
      have hA' : (Matrix.of fun p' q' => ∑' m : ℕ, (z - z₀) ^ m * a m p' q') = A z := by
        ext p' q'; exact (hAeq z (hr_eq ▸ hz) p' q').symm
      have hcp0 : (Gm z * A z) p q = ∑' m : ℕ, (z - z₀) ^ m *
          (∑ l ∈ Finset.range (m + 1), odeCoeffR a (m - l) * a l) p q := by
        rw [← hA']; exact hcp
      rw [hcp0]; refine tsum_congr fun m => ?_
      have href : (∑ l ∈ Finset.range (m + 1), odeCoeffR a (m - l) * a l) =
          ∑ l ∈ Finset.range (m + 1), odeCoeffR a l * a (m - l) := by
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun l hl => ?_
        have hle : l ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
        simp only [Nat.add_one_sub_one, Nat.sub_sub_self hle]
      rw [href]
    refine hd.congr_deriv ?_
    rw [hcp', ← tsum_neg]; symm; refine tsum_congr fun m => ?_
    have hm1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    simp only [odeCoeffR_succ, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; field_simp [hm1]
  have hGF : ∀ z ∈ Metric.ball z₀ r, Gm z * Fm z = 1 := by
    intro z hz
    have hconst := mat_const_of_deriv_zero (F := fun w => Gm w * Fm w)
      Metric.isOpen_ball (convex_ball z₀ r).isPreconnected
      (fun w hw p q => by
        have hm := hasDerivAt_mat_mul (hG_deriv w hw) (hF_deriv w hw) p q
        have hzero : (-(Gm w * A w)) * Fm w + Gm w * (A w * Fm w) = 0 := by
          rw [neg_mul, Matrix.mul_assoc, neg_add_cancel]
        exact hm.congr_deriv (congrFun (congrFun hzero p) q))
      hz (mem_ball_self hrpos)
    rwa [hG0, hF0, mul_one] at hconst
  classical
  let F : ℂ → GL3 := fun z =>
    if hz : z ∈ Metric.ball z₀ r then ⟨Fm z, Gm z, mul_eq_one_comm.mp (hGF z hz), hGF z hz⟩ else 1
  have hFeq : ∀ z ∈ Metric.ball z₀ r, (F z).1 = Fm z :=
    fun z hz => by dsimp only [F]; rw [dif_pos hz]
  have hGeq : ∀ z ∈ Metric.ball z₀ r, ((F z)⁻¹).1 = Gm z := fun z hz => by
    dsimp only [F]; rw [dif_pos hz]; rfl
  refine ⟨r, F, hrpos, hr_eq.le, ?_, fun z hz p q => ?_, fun z hz p q => ?_⟩
  · apply Units.ext; rw [hFeq z₀ (mem_ball_self hrpos), hF0]; rfl
  · rw [hFeq z hz]
    exact (hF_deriv z hz p q).congr_of_eventuallyEq
      (Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds hz) fun w hw => congrFun (congrFun (hFeq
        w hw) p) q)
  · rw [hGeq z hz]
    exact (hG_deriv z hz p q).congr_of_eventuallyEq
      (Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds hz) fun w hw => congrFun (congrFun (hGeq
        w hw) p) q)

lemma ode_overlap_const {A : ℂ → Mat3} {U : Set ℂ} (hU : IsOpen U) (hconn : IsPreconnected U)
    {F₁ F₂ : ℂ → GL3}
    (h₁ : ∀ z ∈ U, ∀ p q, HasDerivAt (fun w => ((F₁ w)⁻¹).1 p q) (-((((F₁ z)⁻¹).1 * A z) p q)) z)
    (h₂ : ∀ z ∈ U, ∀ p q, HasDerivAt (fun w => (F₂ w).1 p q) ((A z * (F₂ z).1) p q) z)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ U) (hz₂ : z₂ ∈ U) :
    (F₁ z₁)⁻¹ * F₂ z₁ = (F₁ z₂)⁻¹ * F₂ z₂ := by
  apply Units.ext
  exact mat_const_of_deriv_zero (F := fun w => ((F₁ w)⁻¹).1 * (F₂ w).1) hU hconn
    (fun w hw p q => by
      have hm := hasDerivAt_mat_mul (h₁ w hw) (h₂ w hw) p q
      have hz : (-(((F₁ w)⁻¹).1 * A w)) * (F₂ w).1 + ((F₁ w)⁻¹).1 * (A w * (F₂ w).1) = 0 := by
        rw [neg_mul, Matrix.mul_assoc, neg_add_cancel]
      exact hm.congr_deriv (congrFun (congrFun hz p) q))
    hz₁ hz₂

lemma sum_inv_expansion {z₀ h u : ℂ} (hzu : z₀ ≠ u) (hh : ‖h‖ < ‖z₀ - u‖) :
    (z₀ + h - u)⁻¹ = ∑' m : ℕ, h ^ m * (-(u - z₀)⁻¹ ^ (m + 1)) := by
  have hsub : u - z₀ ≠ 0 := sub_ne_zero.mpr hzu.symm
  have hnorm : ‖h * (u - z₀)⁻¹‖ < 1 := by
    rw [norm_mul, norm_inv, norm_sub_rev]
    exact (mul_inv_lt_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hzu))).mpr (by simpa using hh)
  have h1 : 1 - h * (u - z₀)⁻¹ ≠ 0 := fun he => by
    rw [← sub_eq_zero.mp he, norm_one] at hnorm; linarith
  have h2 : z₀ + h - u = -(u - z₀) * (1 - h * (u - z₀)⁻¹) := by field_simp [hsub]; ring
  have hrew : (z₀ + h - u)⁻¹ = -(u - z₀)⁻¹ * (1 - h * (u - z₀)⁻¹)⁻¹ := by
    rw [h2]; field_simp [hsub, h1]
  rw [hrew, ← (hasSum_geometric_of_norm_lt_one hnorm).tsum_eq, ← tsum_mul_left]
  exact tsum_congr fun m => by rw [mul_pow, pow_succ]; ring

lemma exists_finite_fundamental (z₀ : ℂ) (hz₀ : ∀ j : Fin 9, z₀ ≠ uCoord j) :
    ∃ (r : ℝ) (F : ℂ → GL3),
      0 < r ∧ (∀ j : Fin 9, uCoord j ∉ Metric.ball z₀ r) ∧ F z₀ = 1 ∧
      (∀ z ∈ Metric.ball z₀ r, ∀ p q,
        HasDerivAt (fun w => (F w).1 p q) ((mSys z * (F z).1) p q) z) ∧
      (∀ z ∈ Metric.ball z₀ r, ∀ p q,
        HasDerivAt (fun w => ((F w)⁻¹).1 p q) (-((((F z)⁻¹).1 * mSys z) p q)) z) := by
  have hd_pos : ∀ j : Fin 9, 0 < ‖z₀ - uCoord j‖ :=
    fun j => norm_pos_iff.mpr (sub_ne_zero.mpr (hz₀ j))
  let B : ℝ := 1 + ∑ j : Fin 9, ‖z₀ - uCoord j‖⁻¹
  have hB1 : 1 ≤ B :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => inv_nonneg.mpr (hd_pos j).le)
  have hinv_le : ∀ j : Fin 9, ‖z₀ - uCoord j‖⁻¹ ≤ B := fun j =>
    le_trans (Finset.single_le_sum (fun i _ => inv_nonneg.mpr (hd_pos i).le) (Finset.mem_univ j))
      (by dsimp [B]; linarith)
  let K : ℝ := 1 + B * ∑ j : Fin 9, matNorm (RMat j)
  have hK1 : 1 ≤ K := le_add_of_nonneg_right
    (mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ => matNorm_nonneg _))
  let a : ℕ → Mat3 := fun m => ∑ j : Fin 9, (-(uCoord j - z₀)⁻¹ ^ (m + 1)) • RMat j
  have ha : ∀ m, matNorm (a m) ≤ K * B ^ m := fun m => by
    calc matNorm (a m)
        ≤ ∑ j : Fin 9, ‖-(uCoord j - z₀)⁻¹ ^ (m + 1)‖ * matNorm (RMat j) :=
          (matNorm_sum _ _).trans (Finset.sum_le_sum fun j _ => (matNorm_smul _ _).le)
      _ ≤ ∑ j : Fin 9, B ^ (m + 1) * matNorm (RMat j) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (by
            rw [norm_neg, norm_pow, norm_inv, norm_sub_rev]
            exact pow_le_pow_left₀ (inv_nonneg.mpr (hd_pos j).le) (hinv_le j) (m + 1))
            (matNorm_nonneg _)
      _ = (B * ∑ j : Fin 9, matNorm (RMat j)) * B ^ m := by
          rw [← Finset.mul_sum, pow_succ]; ring
      _ ≤ K * B ^ m := mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (by positivity)
  have hdist : ∀ z ∈ Metric.ball z₀ (1 / (4 * K * B)), ∀ j : Fin 9,
      ‖z - z₀‖ < ‖z₀ - uCoord j‖ := fun z hz j => by
    rw [mem_ball, dist_eq_norm] at hz
    refine lt_of_lt_of_le hz (le_trans ?_ ((inv_le_comm₀ (by positivity) (hd_pos j)).mpr (hinv_le
      j)))
    rw [one_div, inv_le_inv₀ (by positivity) (by positivity)]; nlinarith
  have hAeq : ∀ z ∈ Metric.ball z₀ (1 / (4 * K * B)), ∀ p q,
      mSys z p q = ∑' m : ℕ, (z - z₀) ^ m * a m p q := by
    intro z hz p q
    have hzj : ∀ j : Fin 9, (z - uCoord j)⁻¹ =
        ∑' m : ℕ, (z - z₀) ^ m * (-(uCoord j - z₀)⁻¹ ^ (m + 1)) := fun j => by
      simpa [add_sub_cancel] using sum_inv_expansion (hz₀ j) (hdist z hz j)
    have hsumj : ∀ j : Fin 9,
        Summable (fun m : ℕ => (z - z₀) ^ m * (-(uCoord j - z₀)⁻¹ ^ (m + 1)) * RMat j p q) := by
      intro j
      have hn : ‖(z - z₀) * (uCoord j - z₀)⁻¹‖ < 1 := by
        rw [norm_mul, norm_inv, norm_sub_rev (uCoord j) z₀]
        exact calc ‖z - z₀‖ * ‖z₀ - uCoord j‖⁻¹ < ‖z₀ - uCoord j‖ * ‖z₀ - uCoord j‖⁻¹ :=
          mul_lt_mul_of_pos_right (hdist z hz j) (inv_pos.mpr (hd_pos j))
          _ = 1 := mul_inv_cancel₀ (ne_of_gt (hd_pos j))
      exact ((summable_geometric_of_norm_lt_one hn).mul_right
        (-(uCoord j - z₀)⁻¹ * RMat j p q)).congr fun m => by rw [mul_pow, pow_succ]; ring
    simp only [mSys, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, a]
    conv_lhs => arg 2; ext j; rw [hzj j, ← tsum_mul_right]
    rw [← Summable.tsum_finsetSum fun j _ => hsumj j]
    exact tsum_congr fun m => by simp [Finset.mul_sum, mul_assoc]
  rcases exists_local_fundamental z₀ a hK1 hB1 ha hAeq with ⟨r, F, hr, hrle, hF0, hFd, hGd⟩
  refine ⟨r, F, hr, fun j hj => ?_, hF0, hFd, hGd⟩
  have hlt := hdist (uCoord j) (Metric.ball_subset_ball hrle hj) j
  rw [norm_sub_rev] at hlt; exact lt_irrefl _ hlt

lemma exists_infty_fundamental :
    ∃ (r : ℝ) (F : ℂ → GL3),
      0 < r ∧ r < 1 / 4 ∧ F 0 = 1 ∧
      (∀ w ∈ Metric.ball 0 r, ∀ p q,
        HasDerivAt (fun u => (F u).1 p q) ((mInf w * (F w).1) p q) w) ∧
      (∀ w ∈ Metric.ball 0 r, ∀ p q,
        HasDerivAt (fun u => ((F u)⁻¹).1 p q) (-((((F w)⁻¹).1 * mInf w) p q)) w) := by
  let R : NNReal := ⟨1 / 5, by norm_num⟩
  have hRpos : (0 : ℝ) < (R : ℝ) := by change (0 : ℝ) < 1 / 5; norm_num
  have hsub : Metric.closedBall (0 : ℂ) R ⊆ Metric.ball 0 (1 / 4) :=
    Metric.closedBall_subset_ball (by change (1 / 5 : ℝ) < 1 / 4; norm_num)
  have hbdd : ∀ p q : Fin 3,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ Metric.sphere (0 : ℂ) R, ‖mInf w p q‖ ≤ C := fun p q => by
    rcases (isCompact_sphere (0 : ℂ) R).exists_bound_of_continuousOn
      ((differentiableOn_mInf p q).continuousOn.mono
        (Metric.sphere_subset_closedBall.trans hsub)) with ⟨C, hC⟩
    exact ⟨max C 0, le_max_right _ _, fun w hw => (hC w hw).trans (le_max_left _ _)⟩
  choose Cpq hCpq0 hCpq using hbdd
  let K : ℝ := 1 + ∑ p : Fin 3, ∑ q : Fin 3, Cpq p q
  have hK1 : 1 ≤ K := le_add_of_nonneg_right
    (Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => hCpq0 p q)
  let a : ℕ → Mat3 := fun m => Matrix.of fun p q =>
    cauchyPowerSeries (fun w => mInf w p q) 0 R m (fun _ => 1)
  have h2pi : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
    rw [norm_mul, Complex.norm_I, mul_one,
      show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.two_pi_pos]
  have ha : ∀ m, matNorm (a m) ≤ K * (5 : ℝ) ^ m := fun m => by
    have hRinv : ((R : ℝ)⁻¹) ^ m = (5 : ℝ) ^ m := by
      congr 1; change (1 / 5 : ℝ)⁻¹ = 5; norm_num
    calc matNorm (a m)
        ≤ ∑ p : Fin 3, ∑ q : Fin 3, Cpq p q * (5 : ℝ) ^ m := by
          refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
          rw [← hRinv]
          change ‖cauchyPowerSeries (fun w => mInf w p q) 0 R m (fun _ => 1)‖ ≤ _
          simp only [cauchyPowerSeries_apply, smul_eq_mul,
            norm_mul, norm_inv, sub_zero, one_div, h2pi]
          have hint := circleIntegral.norm_integral_le_of_norm_le_const (c := (0 : ℂ))
            (R := (R : ℝ)) hRpos.le
            (f := fun z : ℂ => (z⁻¹) ^ m * (z⁻¹ * mInf z p q))
            (C := ((R : ℝ)⁻¹) ^ (m + 1) * Cpq p q) fun z hz => by
              have hzn : ‖z‖ = (R : ℝ) := by simpa [mem_sphere_zero_iff_norm] using hz
              rw [norm_mul, norm_mul, norm_pow, norm_inv, hzn, pow_succ, mul_assoc]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hCpq p q z hz) (by positivity)) (by positivity)
          calc (2 * Real.pi)⁻¹ * ‖∮ z in C(0, R), (z⁻¹) ^ m * (z⁻¹ * mInf z p q)‖
              ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * (R : ℝ) * (((R : ℝ)⁻¹) ^ (m + 1) * Cpq p q)) :=
                mul_le_mul_of_nonneg_left (by simpa [smul_eq_mul] using hint)
                  (inv_nonneg.mpr Real.two_pi_pos.le)
            _ = Cpq p q * ((R : ℝ)⁻¹) ^ m := by
                rw [pow_succ]; field_simp [ne_of_gt Real.two_pi_pos, ne_of_gt hRpos]
      _ = (∑ p : Fin 3, ∑ q : Fin 3, Cpq p q) * (5 : ℝ) ^ m := by simp only [← Finset.sum_mul]
      _ ≤ K * (5 : ℝ) ^ m := mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (by positivity)
  have hAeq : ∀ w ∈ Metric.ball (0 : ℂ) (1 / (4 * K * 5)), ∀ p q,
      mInf w p q = ∑' m : ℕ, (w - 0) ^ m * a m p q := by
    intro w hw p q
    have hwR : w ∈ Metric.eball (0 : ℂ) R := by
      rw [Metric.mem_eball, edist_lt_coe]
      change dist w 0 < (R : ℝ); rw [← Metric.mem_ball]
      refine Metric.ball_subset_ball ?_ hw
      change 1 / (4 * K * 5) ≤ 1 / 5
      rw [one_div_le_one_div (by positivity) (by norm_num)]; nlinarith
    have hps : HasFPowerSeriesOnBall (fun u => mInf u p q)
        (cauchyPowerSeries (fun u => mInf u p q) 0 R) 0 R :=
      DifferentiableOn.hasFPowerSeriesOnBall ((differentiableOn_mInf p q).mono hsub) hRpos
    have hs : HasSum (fun m : ℕ => cauchyPowerSeries (fun u => mInf u p q) 0 R m (fun _ => w))
        (mInf w p q) := by simpa [zero_add] using hps.hasSum hwR
    rw [← hs.tsum_eq]; refine tsum_congr fun m => ?_
    have hsm := (cauchyPowerSeries (fun u => mInf u p q) 0 R m).map_smul_univ
      (fun _ : Fin m => w) (fun _ => (1 : ℂ))
    simp [a, sub_zero, Finset.prod_const, smul_eq_mul] at hsm ⊢
  rcases exists_local_fundamental 0 a hK1 (by norm_num) ha hAeq
    with ⟨r, F, hr, hrle, hF0, hFd, hGd⟩
  refine ⟨r, F, hr, lt_of_le_of_lt hrle ?_, hF0, hFd, hGd⟩
  rw [one_div_lt_one_div (by positivity) (by norm_num)]; nlinarith

noncomputable def invTm (j : Fin 9) (m : ℕ) (Y : Mat3) : Mat3 :=
  (((m : ℂ) + 1)⁻¹) • (PMat j * Y * PMat j + QMat j * Y * QMat j) +
  (((m : ℂ) + 4 / 3)⁻¹) • (PMat j * Y * QMat j) +
  (((m : ℂ) + 2 / 3)⁻¹) • (QMat j * Y * PMat j)

lemma invTm_spec (j : Fin 9) (m : ℕ) (Y : Mat3) :
    ((m : ℂ) + 1) • invTm j m Y + invTm j m Y * RMat j - RMat j * invTm j m Y = Y := by
  have hm1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hm43 : ((m : ℂ) + 4 / 3) ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hm23 : ((m : ℂ) + 2 / 3) ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hP := PMat_sq j; have hQ := QMat_sq j
  have hPQ := PMat_mul_QMat j; have hQP := QMat_mul_PMat j
  let A := PMat j * Y * PMat j
  let B := QMat j * Y * QMat j
  let C := PMat j * Y * QMat j
  let D := QMat j * Y * PMat j
  have hdecomp : Y = A + B + C + D := by
    calc Y = (PMat j + QMat j) * Y * (PMat j + QMat j) := by
          rw [PMat_add_QMat, one_mul, mul_one]
      _ = A + B + C + D := by
          simp only [A, B, C, D, add_mul, mul_add]; abel
  have hAP : A * PMat j = A := by simp [A, Matrix.mul_assoc, hP]
  have hPA : PMat j * A = A := by simp [A, ← Matrix.mul_assoc, hP]
  have hAQ : A * QMat j = 0 := by simp [A, Matrix.mul_assoc, hPQ]
  have hQA : QMat j * A = 0 := by simp [A, ← Matrix.mul_assoc, hQP]
  have hBP : B * PMat j = 0 := by simp [B, Matrix.mul_assoc, hQP]
  have hPB : PMat j * B = 0 := by simp [B, ← Matrix.mul_assoc, hPQ]
  have hBQ : B * QMat j = B := by simp [B, Matrix.mul_assoc, hQ]
  have hQB : QMat j * B = B := by simp [B, ← Matrix.mul_assoc, hQ]
  have hCP : C * PMat j = 0 := by simp [C, Matrix.mul_assoc, hQP]
  have hPC : PMat j * C = C := by simp [C, ← Matrix.mul_assoc, hP]
  have hCQ : C * QMat j = C := by simp [C, Matrix.mul_assoc, hQ]
  have hQC : QMat j * C = 0 := by simp [C, ← Matrix.mul_assoc, hQP]
  have hDP : D * PMat j = D := by simp [D, Matrix.mul_assoc, hP]
  have hPD : PMat j * D = 0 := by simp [D, ← Matrix.mul_assoc, hPQ]
  have hDQ : D * QMat j = 0 := by simp [D, Matrix.mul_assoc, hPQ]
  have hQD : QMat j * D = D := by simp [D, ← Matrix.mul_assoc, hQ]
  change ((m : ℂ) + 1) • ((((m : ℂ) + 1)⁻¹) • (A + B) + (((m : ℂ) + 4 / 3)⁻¹) • C +
      (((m : ℂ) + 2 / 3)⁻¹) • D) +
    ((((m : ℂ) + 1)⁻¹) • (A + B) + (((m : ℂ) + 4 / 3)⁻¹) • C +
      (((m : ℂ) + 2 / 3)⁻¹) • D) * RMat j -
    RMat j * ((((m : ℂ) + 1)⁻¹) • (A + B) + (((m : ℂ) + 4 / 3)⁻¹) • C +
      (((m : ℂ) + 2 / 3)⁻¹) • D) = Y
  rw [RMat_decomp j]
  simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul,
    hAP, hPA, hAQ, hQA, hBP, hPB, hBQ, hQB, hCP, hPC, hCQ, hQC, hDP, hPD, hDQ, hQD,
    smul_zero, add_zero, zero_add]
  have c1 : ((m : ℂ) + 1) * ((m : ℂ) + 1)⁻¹ = 1 := mul_inv_cancel₀ hm1
  have c2 : ((m : ℂ) + 1) * ((m : ℂ) + 4 / 3)⁻¹ + (2 / 3 : ℂ) * ((m : ℂ) + 4 / 3)⁻¹ -
      (1 / 3 : ℂ) * ((m : ℂ) + 4 / 3)⁻¹ = 1 := by
    rw [show ((m : ℂ) + 1) * ((m : ℂ) + 4 / 3)⁻¹ + (2 / 3 : ℂ) * ((m : ℂ) + 4 / 3)⁻¹ -
      (1 / 3 : ℂ) * ((m : ℂ) + 4 / 3)⁻¹ = ((m : ℂ) + 4 / 3) * ((m : ℂ) + 4 / 3)⁻¹ by ring]
    exact mul_inv_cancel₀ hm43
  have c3 : ((m : ℂ) + 1) * ((m : ℂ) + 2 / 3)⁻¹ + (1 / 3 : ℂ) * ((m : ℂ) + 2 / 3)⁻¹ -
      (2 / 3 : ℂ) * ((m : ℂ) + 2 / 3)⁻¹ = 1 := by
    rw [show ((m : ℂ) + 1) * ((m : ℂ) + 2 / 3)⁻¹ + (1 / 3 : ℂ) * ((m : ℂ) + 2 / 3)⁻¹ -
      (2 / 3 : ℂ) * ((m : ℂ) + 2 / 3)⁻¹ = ((m : ℂ) + 2 / 3) * ((m : ℂ) + 2 / 3)⁻¹ by ring]
    exact mul_inv_cancel₀ hm23
  conv_rhs => rw [hdecomp]
  ext p q
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination (A p q + B p q) * c1 + C p q * c2 + D p q * c3

noncomputable def cInvConst (j : Fin 9) : ℝ :=
  1 + (3 / 2 : ℝ) * (matNorm (PMat j) + matNorm (QMat j)) ^ 2

lemma invTm_bound (j : Fin 9) (m : ℕ) (Y : Mat3) :
    matNorm (invTm j m Y) ≤ cInvConst j * matNorm Y := by
  have hm1 : ‖(((m : ℂ) + 1)⁻¹)‖ ≤ 3 / 2 := by
    rw [norm_inv, show ((m : ℂ) + 1) = (((m : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])).trans (by norm_num)
  have hm43 : ‖(((m : ℂ) + 4 / 3)⁻¹)‖ ≤ 3 / 2 := by
    rw [norm_inv, show ((m : ℂ) + 4 / 3) = (((m : ℝ) + 4 / 3 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])).trans (by norm_num)
  have hm23 : ‖(((m : ℂ) + 2 / 3)⁻¹)‖ ≤ 3 / 2 := by
    rw [norm_inv, show ((m : ℂ) + 2 / 3) = (((m : ℝ) + 2 / 3 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      show (3 / 2 : ℝ) = (2 / 3 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hprod : ∀ U V : Mat3, matNorm (U * Y * V) ≤ matNorm U * matNorm V * matNorm Y :=
    fun U V => by
      calc matNorm (U * Y * V) ≤ matNorm (U * Y) * matNorm V := matNorm_mul _ _
        _ ≤ (matNorm U * matNorm Y) * matNorm V :=
            mul_le_mul_of_nonneg_right (matNorm_mul _ _) (matNorm_nonneg _)
        _ = matNorm U * matNorm V * matNorm Y := by ring
  unfold invTm
  have h1 : matNorm ((((m : ℂ) + 1)⁻¹) • (PMat j * Y * PMat j + QMat j * Y * QMat j) +
      (((m : ℂ) + 4 / 3)⁻¹) • (PMat j * Y * QMat j) +
      (((m : ℂ) + 2 / 3)⁻¹) • (QMat j * Y * PMat j)) ≤
      (3 / 2) * (matNorm (PMat j) * matNorm (PMat j) * matNorm Y +
        matNorm (QMat j) * matNorm (QMat j) * matNorm Y) +
      (3 / 2) * (matNorm (PMat j) * matNorm (QMat j) * matNorm Y) +
      (3 / 2) * (matNorm (QMat j) * matNorm (PMat j) * matNorm Y) :=
    by
      refine (matNorm_add _ _).trans (add_le_add ((matNorm_add _ _).trans (add_le_add ?_ ?_)) ?_)
      · rw [matNorm_smul]
        exact mul_le_mul hm1 ((matNorm_add _ _).trans
          (add_le_add (hprod (PMat j) (PMat j)) (hprod (QMat j) (QMat j))))
          (matNorm_nonneg _) (by norm_num)
      · rw [matNorm_smul]
        exact mul_le_mul hm43 (hprod (PMat j) (QMat j)) (matNorm_nonneg _) (by norm_num)
      · rw [matNorm_smul]
        exact mul_le_mul hm23 (hprod (QMat j) (PMat j)) (matNorm_nonneg _) (by norm_num)
  exact h1.trans (by have := matNorm_nonneg Y; dsimp [cInvConst]; nlinarith)

noncomputable def bRemCoeff (j : Fin 9) (m : ℕ) : Mat3 :=
  ∑ i ∈ Finset.univ.erase j, (-(uCoord i - uCoord j)⁻¹ ^ (m + 1)) • RMat i

noncomputable def fuchsCoeff (j : Fin 9) : ℕ → Mat3
  | 0 => 1
  | m + 1 => invTm j m (∑ l : Fin (m + 1), bRemCoeff j (m - l.1) * fuchsCoeff j l.1)
termination_by m => m
decreasing_by exact l.2

lemma fuchsCoeff_succ (j : Fin 9) (m : ℕ) :
    fuchsCoeff j (m + 1) =
      invTm j m (∑ l ∈ Finset.range (m + 1), bRemCoeff j (m - l) * fuchsCoeff j l) := by
  rw [fuchsCoeff, ← Fin.sum_univ_eq_sum_range]

noncomputable def kRem : ℝ := 1 + ∑ i : Fin 9, matNorm (RMat i)

lemma bRemCoeff_bound (j : Fin 9) (m : ℕ) : matNorm (bRemCoeff j m) ≤ kRem := by
  refine (matNorm_sum _ _).trans ?_
  calc ∑ i ∈ Finset.univ.erase j, matNorm ((-(uCoord i - uCoord j)⁻¹ ^ (m + 1)) • RMat i)
      ≤ ∑ i ∈ Finset.univ.erase j, matNorm (RMat i) := Finset.sum_le_sum fun i hi => by
        rw [matNorm_smul, norm_neg, norm_pow, norm_inv]
        exact mul_le_of_le_one_left (matNorm_nonneg _) (pow_le_one₀ (by positivity)
          (inv_le_one_of_one_le₀ (uCoord_dist_ge_one (Finset.ne_of_mem_erase hi))))
    _ ≤ ∑ i : Fin 9, matNorm (RMat i) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => matNorm_nonneg _
    _ ≤ kRem := by dsimp [kRem]; linarith

noncomputable def aFuchs (j : Fin 9) : ℝ := 2 * cInvConst j * kRem

lemma fuchsCoeff_bound (j : Fin 9) (m : ℕ) :
    matNorm (fuchsCoeff j m) ≤ 3 * (aFuchs j) ^ m := by
  let A := aFuchs j
  have hc1 : 1 ≤ cInvConst j := le_add_of_nonneg_right (by positivity)
  have hk1 : 1 ≤ kRem := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => matNorm_nonneg _)
  have hA2 : 2 ≤ A := by dsimp [A, aFuchs]; nlinarith
  have hApos : 0 < A := by linarith
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simp [fuchsCoeff, matNorm_one]
    | succ m =>
      have h12 : A⁻¹ ≤ 1 / 2 := (inv_le_comm₀ hApos (by norm_num)).mpr (by norm_num; linarith)
      have hgeom : ∑ l ∈ Finset.range (m + 1), A ^ l ≤ 2 * A ^ m := by
        calc ∑ l ∈ Finset.range (m + 1), A ^ l
            = A ^ m * ∑ l ∈ Finset.range (m + 1), (A⁻¹) ^ (m - l) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l hl => ?_
              have hle : l ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
              have hp : A ^ m = A ^ (m - l) * A ^ l := by rw [← pow_add, Nat.sub_add_cancel hle]
              rw [inv_pow, hp]; field_simp [ne_of_gt hApos]
          _ ≤ A ^ m * 2 := mul_le_mul_of_nonneg_left (by
              rw [show (∑ r ∈ Finset.range (m + 1), (A⁻¹) ^ (m - r)) = ∑ r ∈ Finset.range (m + 1),
                (A⁻¹) ^ r from Finset.sum_range_reflect (fun x => (A⁻¹) ^ x) (m + 1)]
              calc ∑ r ∈ Finset.range (m + 1), (A⁻¹) ^ r
                  ≤ ∑ r ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ r :=
                    Finset.sum_le_sum fun r _ => pow_le_pow_left₀ (by positivity) h12 r
                _ ≤ ∑' r : ℕ, (1 / 2 : ℝ) ^ r :=
                    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum _
                      (fun _ _ => by positivity)
                _ = 2 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num)
              (by positivity)
          _ = 2 * A ^ m := mul_comm _ _
      simp only [fuchsCoeff_succ]
      calc matNorm (invTm j m (∑ l ∈ Finset.range (m + 1), bRemCoeff j (m - l) * fuchsCoeff j l))
          ≤ cInvConst j * ∑ l ∈ Finset.range (m + 1), kRem * (3 * A ^ l) :=
            (invTm_bound _ _ _).trans (mul_le_mul_of_nonneg_left ((matNorm_sum _ _).trans
              (Finset.sum_le_sum fun l hl => (matNorm_mul _ _).trans
                (mul_le_mul (bRemCoeff_bound j (m - l)) (ih l (Finset.mem_range.mp hl))
                  (matNorm_nonneg _) (by positivity)))) (by positivity))
        _ = 3 * (cInvConst j * kRem) * ∑ l ∈ Finset.range (m + 1), A ^ l := by
            simp only [← Finset.mul_sum]; ring
        _ ≤ 3 * (cInvConst j * kRem) * (2 * A ^ m) :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = 3 * A ^ (m + 1) := by rw [pow_succ]; dsimp [A, aFuchs]; ring

lemma mat_isUnit_of_sub_one_le {H : Mat3} (h : matNorm (1 - H) ≤ 1 / 2) :
    ∃ G : Mat3, H * G = 1 ∧ G * H = 1 := by
  let D : Mat3 := 1 - H
  have hD : ∀ k : ℕ, matNorm (D ^ k) ≤ 3 * (1 / 2 : ℝ) ^ k := fun k => by
    induction k with
    | zero => simp [matNorm_one]
    | succ k ih =>
      rw [pow_succ]
      calc matNorm (D ^ k * D) ≤ matNorm (D ^ k) * matNorm D := matNorm_mul _ _
        _ ≤ (3 * (1 / 2 : ℝ) ^ k) * (1 / 2) := mul_le_mul ih h (matNorm_nonneg _) (by positivity)
        _ = 3 * (1 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
  have hsum : ∀ p q, Summable (fun k : ℕ => (D ^ k) p q) := fun p q =>
    Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 3)
      (fun k => (entry_le_matNorm _ p q).trans (hD k))
  let G : Mat3 := Matrix.of fun p q => ∑' k : ℕ, (D ^ k) p q
  have hDG : D * G = Matrix.of fun p q => ∑' k : ℕ, (D ^ (k + 1)) p q := by
    ext p q; simp only [Matrix.mul_apply, G, Matrix.of_apply, ← tsum_mul_left]
    rw [← Summable.tsum_finsetSum fun l _ => (hsum l q).mul_left (D p l)]
    exact tsum_congr fun k => by rw [pow_succ']; rfl
  have hHG : H * G = 1 := by
    rw [show H = 1 - D by simp [D], sub_mul, one_mul, hDG]
    ext p q; simp only [Matrix.sub_apply, G, Matrix.of_apply]
    rw [(hsum p q).tsum_eq_zero_add, pow_zero]; ring
  exact ⟨G, hHG, mul_eq_one_comm.mp hHG⟩

noncomputable def rFuchs (j : Fin 9) : ℝ := min (1 / 3) (1 / (14 * aFuchs j))

noncomputable def hGauge (j : Fin 9) (h : ℂ) : Mat3 :=
  Matrix.of fun p q => ∑' m : ℕ, h ^ m * fuchsCoeff j m p q

lemma hGauge_props (j : Fin 9) :
    0 < rFuchs j ∧ rFuchs j ≤ 1 / 3 ∧
    (∀ h : ℂ, ‖h‖ < rFuchs j →
      matNorm (hGauge j h) ≤ 4 ∧ (∃ G : Mat3, hGauge j h * G = 1 ∧ G * hGauge j h = 1)) ∧
    (∀ h : ℂ, 0 < ‖h‖ → ‖h‖ < rFuchs j → ∀ p q,
      HasDerivAt (fun u => hGauge j u p q)
        ((mSys (uCoord j + h) * hGauge j h - h⁻¹ • (hGauge j h * RMat j)) p q) h) := by
  have hc1 : 1 ≤ cInvConst j := le_add_of_nonneg_right (by positivity)
  have hk1 : 1 ≤ kRem := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => matNorm_nonneg _)
  have hA2 : 2 ≤ aFuchs j := by dsimp [aFuchs]; nlinarith
  have hrpos : 0 < rFuchs j := lt_min (by norm_num) (by positivity)
  refine ⟨hrpos, min_le_left _ _, fun h hh => ?_, fun h hh0 hh p q => ?_⟩
  · have hhA : aFuchs j * ‖h‖ ≤ 1 / 14 := by
      have h1 := mul_le_mul_of_nonneg_left (lt_of_lt_of_le hh (min_le_right _ _)).le
        (show 0 ≤ aFuchs j by linarith)
      rwa [show aFuchs j * (1 / (14 * aFuchs j)) = 1 / 14 by
        field_simp [show aFuchs j ≠ 0 by linarith]] at h1
    have hbd_m : ∀ m : ℕ, ‖h‖ ^ m * matNorm (fuchsCoeff j m) ≤ 3 * (1 / 14 : ℝ) ^ m := fun m => by
      calc ‖h‖ ^ m * matNorm (fuchsCoeff j m)
          ≤ ‖h‖ ^ m * (3 * (aFuchs j) ^ m) :=
            mul_le_mul_of_nonneg_left (fuchsCoeff_bound j m) (by positivity)
        _ = 3 * (aFuchs j * ‖h‖) ^ m := by rw [mul_pow]; ring
        _ ≤ 3 * (1 / 14 : ℝ) ^ m :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hhA m) (by norm_num)
    have hgm : Summable (fun m : ℕ => 3 * (1 / 14 : ℝ) ^ (m + 1)) :=
      ((summable_nat_add_iff 1).mpr
        (summable_geometric_of_lt_one (by norm_num) (by norm_num))).mul_left 3
    have hsum : ∀ p q, Summable (fun m : ℕ => h ^ m * fuchsCoeff j m p q) := fun p q =>
      Summable.of_norm_bounded
        ((summable_geometric_of_lt_one (r := (1 / 14 : ℝ)) (by norm_num) (by norm_num)).mul_left 3)
        (fun m => by
          rw [norm_mul, norm_pow]
          exact (mul_le_mul_of_nonneg_left (entry_le_matNorm _ p q) (by positivity)).trans (hbd_m
            m))
    have hspq : ∀ p q, Summable (fun m : ℕ => ‖h ^ (m + 1) * fuchsCoeff j (m + 1) p q‖) :=
      fun p q => ((summable_nat_add_iff 1).mpr (hsum p q)).norm
    have hsub1 : matNorm (1 - hGauge j h) ≤ 1 / 2 := by
      have h1 : matNorm (1 - hGauge j h) ≤
          ∑ p : Fin 3, ∑ q : Fin 3, ∑' m : ℕ, ‖h ^ (m + 1) * fuchsCoeff j (m + 1) p q‖ :=
        Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => by
          have htail : (1 - hGauge j h) p q =
              -(∑' m : ℕ, h ^ (m + 1) * fuchsCoeff j (m + 1) p q) := by
            simp only [Matrix.sub_apply, hGauge, Matrix.of_apply]
            rw [(hsum p q).tsum_eq_zero_add]; simp [fuchsCoeff]
          rw [htail, norm_neg]; exact norm_tsum_le_tsum_norm (hspq p q)
      have h2 : (∑ p : Fin 3, ∑ q : Fin 3, ∑' m : ℕ, ‖h ^ (m + 1) * fuchsCoeff j (m + 1) p q‖) =
          ∑' m : ℕ, ‖h‖ ^ (m + 1) * matNorm (fuchsCoeff j (m + 1)) := by
        have hinner : ∀ p : Fin 3,
            (∑ q : Fin 3, ∑' m : ℕ, ‖h ^ (m + 1) * fuchsCoeff j (m + 1) p q‖) =
            ∑' m : ℕ, ∑ q : Fin 3, ‖h ^ (m + 1) * fuchsCoeff j (m + 1) p q‖ :=
          fun p => (Summable.tsum_finsetSum fun q _ => hspq p q).symm
        simp_rw [hinner]
        rw [← Summable.tsum_finsetSum fun p _ => summable_sum fun q _ => hspq p q]
        exact tsum_congr fun m => by simp [matNorm, norm_pow, Finset.mul_sum]
      have h3 : (∑' m : ℕ, ‖h‖ ^ (m + 1) * matNorm (fuchsCoeff j (m + 1))) ≤
          ∑' m : ℕ, 3 * (1 / 14 : ℝ) ^ (m + 1) :=
        Summable.tsum_le_tsum (fun m => hbd_m (m + 1))
          (Summable.of_nonneg_of_le (fun _ => mul_nonneg (pow_nonneg (norm_nonneg h) _)
            (matNorm_nonneg _)) (fun m => hbd_m (m + 1)) hgm) hgm
      have h4 : (∑' m : ℕ, 3 * (1 / 14 : ℝ) ^ (m + 1)) = 3 / 13 := by
        have heq : (fun m : ℕ => 3 * (1 / 14 : ℝ) ^ (m + 1)) =
            fun m : ℕ => (3 / 14 : ℝ) * (1 / 14 : ℝ) ^ m := by ext m; rw [pow_succ]; ring
        rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
      linarith
    refine ⟨?_, mat_isUnit_of_sub_one_le hsub1⟩
    calc matNorm (hGauge j h) = matNorm (1 + -(1 - hGauge j h)) := by simp
      _ ≤ matNorm 1 + matNorm (-(1 - hGauge j h)) := matNorm_add _ _
      _ ≤ 4 := by rw [matNorm_one, matNorm_neg]; linarith
  · have hh0_ne : h ≠ 0 := norm_pos_iff.mp hh0
    have hball : h ∈ Metric.ball (0 : ℂ) (1 / (2 * aFuchs j)) := by
      rw [mem_ball_zero_iff]
      refine lt_of_lt_of_le hh ((min_le_right _ _).trans ?_)
      rw [one_div_le_one_div (by positivity) (by positivity)]; linarith
    rcases hasDerivAt_power_series_mat (fuchsCoeff j) (by norm_num) (by linarith)
      (fuchsCoeff_bound j) hball with ⟨hsum0, hsum1, hderiv⟩
    have hd : HasDerivAt (fun u => hGauge j u p q)
        (∑' m : ℕ, (((m : ℂ) + 1) * h ^ m) * fuchsCoeff j (m + 1) p q) h := by
      simpa [hGauge, sub_zero] using hderiv p q
    convert hd using 1
    let Bj : Mat3 := Matrix.of fun p' q' => ∑' m : ℕ, h ^ m * bRemCoeff j m p' q'
    have hmSys_split : mSys (uCoord j + h) = h⁻¹ • RMat j + Bj := by
      ext p' q'; unfold mSys
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      simp only [add_sub_cancel_left, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
        smul_eq_mul, Bj, Matrix.of_apply]
      congr 1
      have hhi : ∀ i ∈ Finset.univ.erase j, ‖h‖ < ‖uCoord j - uCoord i‖ := fun i hi =>
        lt_of_lt_of_le hh ((min_le_left _ _).trans
          (le_trans (by norm_num) (uCoord_dist_ge_one (Finset.ne_of_mem_erase hi).symm)))
      have hsi : ∀ i ∈ Finset.univ.erase j,
          Summable (fun m : ℕ => h ^ m * (-(uCoord i - uCoord j)⁻¹ ^ (m + 1)) * RMat i p' q') := by
        intro i hi
        have hn : ‖h * (uCoord i - uCoord j)⁻¹‖ < 1 := by
          rw [norm_mul, norm_inv, norm_sub_rev]
          exact (mul_inv_lt_iff₀ (lt_of_lt_of_le zero_lt_one
            (uCoord_dist_ge_one (Finset.ne_of_mem_erase hi).symm))).mpr (by simpa using hhi i hi)
        exact ((summable_geometric_of_norm_lt_one hn).mul_right
          (-(uCoord i - uCoord j)⁻¹ * RMat i p' q')).congr fun m => by rw [mul_pow, pow_succ]; ring
      calc ∑ i ∈ Finset.univ.erase j, (uCoord j + h - uCoord i)⁻¹ * RMat i p' q'
          = ∑ i ∈ Finset.univ.erase j,
              ∑' m : ℕ, h ^ m * (-(uCoord i - uCoord j)⁻¹ ^ (m + 1)) * RMat i p' q' :=
            Finset.sum_congr rfl fun i hi => by
              rw [sum_inv_expansion
                (fun he => (Finset.ne_of_mem_erase hi).symm (uCoord_injective he)) (hhi i hi),
                ← tsum_mul_right]
        _ = ∑' m : ℕ, h ^ m * bRemCoeff j m p' q' := by
            rw [← Summable.tsum_finsetSum hsi]
            exact tsum_congr fun m => by simp [bRemCoeff, Matrix.sum_apply, Finset.mul_sum,
              mul_assoc]
    have hlt_cp : ‖h‖ < min (1 / (2 * (1 : ℝ))) (1 / (2 * aFuchs j)) :=
      lt_min (lt_of_lt_of_le hh ((min_le_left _ _).trans (by norm_num)))
        (mem_ball_zero_iff.mp hball)
    have hcp : (Bj * hGauge j h) p q = ∑' m : ℕ, h ^ m *
        (∑ l ∈ Finset.range (m + 1), bRemCoeff j (m - l) * fuchsCoeff j l) p q :=
      cauchy_product_mat (a := bRemCoeff j) (b := fuchsCoeff j)
        (Ca := kRem) (Cb := 3) (Ma := 1) (Mb := aFuchs j)
        (by linarith) (by norm_num) le_rfl (by linarith)
        (fun m => by rw [one_pow, mul_one]; exact bRemCoeff_bound j m)
        (fuchsCoeff_bound j) hlt_cp p q
    have hsL0 : Summable (fun m : ℕ => h ^ m * (RMat j * fuchsCoeff j m) p q) := by
      simp only [Matrix.mul_apply, Finset.mul_sum]
      exact summable_sum fun k _ => by
        simpa [sub_zero, mul_left_comm] using (hsum0 k q).mul_left (RMat j p k)
    have hsR0 : Summable (fun m : ℕ => h ^ m * (fuchsCoeff j m * RMat j) p q) := by
      simp only [Matrix.mul_apply, Finset.mul_sum]
      exact summable_sum fun k _ => by
        simpa [sub_zero, mul_assoc] using (hsum0 p k).mul_right (RMat j k q)
    have hcomm : (h⁻¹ • (RMat j * hGauge j h) - h⁻¹ • (hGauge j h * RMat j)) p q =
        ∑' m : ℕ, h ^ m * (RMat j * fuchsCoeff j (m + 1) - fuchsCoeff j (m + 1) * RMat j) p q := by
      have hL : (RMat j * hGauge j h) p q = ∑' m : ℕ, h ^ m * (RMat j * fuchsCoeff j m) p q := by
        simp only [Matrix.mul_apply, hGauge, Matrix.of_apply, ← tsum_mul_left]
        rw [← Summable.tsum_finsetSum fun k _ => by
          simpa [sub_zero] using (hsum0 k q).mul_left (RMat j p k)]
        exact tsum_congr fun m => by simp [Finset.mul_sum, mul_left_comm]
      have hR : (hGauge j h * RMat j) p q = ∑' m : ℕ, h ^ m * (fuchsCoeff j m * RMat j) p q := by
        simp only [Matrix.mul_apply, hGauge, Matrix.of_apply, ← tsum_mul_right]
        rw [← Summable.tsum_finsetSum fun k _ => by
          simpa [sub_zero] using (hsum0 p k).mul_right (RMat j k q)]
        exact tsum_congr fun m => by simp [Finset.mul_sum, mul_assoc]
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hL, hR]
      rw [← mul_sub, ← hsL0.tsum_sub hsR0, (hsL0.sub hsR0).tsum_eq_zero_add]
      simp only [pow_zero, one_mul, fuchsCoeff, Matrix.mul_one, sub_self,
        zero_add, ← tsum_mul_left]
      refine tsum_congr fun m => ?_
      rw [pow_succ, ← mul_sub]
      have hhh : h⁻¹ * (h ^ m * h) = h ^ m := by field_simp [hh0_ne]
      rw [← mul_assoc, hhh]
    rw [hmSys_split, add_mul, Matrix.smul_mul,
      show (h⁻¹ • (RMat j * hGauge j h) + Bj * hGauge j h - h⁻¹ • (hGauge j h * RMat j)) p q =
        (Bj * hGauge j h) p q + (h⁻¹ • (RMat j * hGauge j h) - h⁻¹ • (hGauge j h * RMat j)) p q by
        simp [Matrix.add_apply, Matrix.sub_apply]; ring,
      hcp, hcomm]
    have hrec : ∀ m : ℕ,
        (∑ l ∈ Finset.range (m + 1), bRemCoeff j (m - l) * fuchsCoeff j l) p q =
        (((m : ℂ) + 1) • fuchsCoeff j (m + 1) + fuchsCoeff j (m + 1) * RMat j -
          RMat j * fuchsCoeff j (m + 1)) p q := fun m =>
      by rw [fuchsCoeff_succ]; exact (congrFun (congrFun (invTm_spec j m _) p) q).symm
    have hs1 : Summable (fun m : ℕ => (((m : ℂ) + 1) * h ^ m) * fuchsCoeff j (m + 1) p q) := by
      simpa [sub_zero] using hsum1 p q
    have hs2 : Summable (fun m : ℕ =>
        h ^ m * (RMat j * fuchsCoeff j (m + 1) - fuchsCoeff j (m + 1) * RMat j) p q) :=
      ((((summable_nat_add_iff 1).mpr hsL0).sub ((summable_nat_add_iff 1).mpr hsR0)).mul_left
        h⁻¹).congr fun m => by
          simp only [Matrix.sub_apply]; rw [pow_succ, ← mul_sub]; field_simp [hh0_ne]
    have hs_cp : Summable (fun m : ℕ =>
        h ^ m * (∑ l ∈ Finset.range (m + 1), bRemCoeff j (m - l) * fuchsCoeff j l) p q) :=
      (hs1.sub hs2).congr fun m => by
        rw [hrec m]
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [← hs_cp.tsum_add hs2]
    refine tsum_congr fun m => ?_
    rw [hrec m]; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring

noncomputable def omega3 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

lemma omega3_cubed : omega3 ^ 3 = 1 := by
  rw [omega3, ← Complex.exp_nat_mul]
  rw [show ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I by
    push_cast; ring]
  exact Complex.exp_two_pi_mul_I

lemma cube_roots_of_one {z : ℂ} (hz : z ^ 3 = 1) : ∃ e : Fin 3, z = omega3 ^ (e.1 : ℕ) := by
  have h12 : omega3 + omega3 ^ 2 + 1 = 0 := by
    have hne : omega3 ≠ 1 := fun h => by
      rcases Complex.exp_eq_one_iff.mp h with ⟨n, hn⟩
      have him := congrArg Complex.im hn
      simp [div_eq_mul_inv] at him
      have h3n : (1 : ℝ) = 3 * (n : ℝ) := by
        rcases mul_eq_zero.mp (show Real.pi * (2 / 3 - 2 * (n : ℝ)) = 0 by linarith) with hp | h0
        · linarith [Real.pi_pos]
        · linarith
      have h3nz : (1 : ℤ) = 3 * n := by exact_mod_cast h3n
      omega
    have hfac : (omega3 - 1) * (omega3 + omega3 ^ 2 + 1) = 0 := by
      linear_combination omega3_cubed
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)
  have hprod : (z - 1) * (z - omega3) * (z - omega3 ^ 2) = 0 := by
    calc (z - 1) * (z - omega3) * (z - omega3 ^ 2)
        = (z ^ 3 - 1) - z ^ 2 * (omega3 + omega3 ^ 2 + 1) +
          z * omega3 * (omega3 + omega3 ^ 2 + 1) - (omega3 ^ 3 - 1) := by ring
      _ = 0 := by rw [hz, h12, omega3_cubed]; ring
  rcases mul_eq_zero.mp hprod with h12' | h3'
  · rcases mul_eq_zero.mp h12' with h1' | h2'
    · exact ⟨0, by simpa using sub_eq_zero.mp h1'⟩
    · exact ⟨1, by simpa using sub_eq_zero.mp h2'⟩
  · exact ⟨2, by simpa using sub_eq_zero.mp h3'⟩

noncomputable def eMat (j : Fin 9) : Mat3 := omega3 • PMat j + (omega3 ^ 2) • QMat j

lemma diagPQ_mul (j : Fin 9) (a₁ b₁ a₂ b₂ : ℂ) :
    (a₁ • PMat j + b₁ • QMat j) * (a₂ • PMat j + b₂ • QMat j) =
      (a₁ * a₂) • PMat j + (b₁ * b₂) • QMat j := by
  simp only [add_mul, mul_add, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul,
    PMat_sq, QMat_sq, PMat_mul_QMat, QMat_mul_PMat, smul_zero, add_zero, zero_add,
    mul_comm a₂ a₁, mul_comm b₂ b₁]

lemma eMat_cubed (j : Fin 9) : eMat j ^ 3 = 1 := by
  rw [pow_succ, pow_two, eMat, diagPQ_mul, diagPQ_mul,
    show omega3 * omega3 * omega3 = omega3 ^ 3 by ring,
    show omega3 ^ 2 * omega3 ^ 2 * omega3 ^ 2 = (omega3 ^ 3) ^ 2 by ring,
    omega3_cubed, one_pow, one_smul, one_smul, PMat_add_QMat]

noncomputable def eUnit (j : Fin 9) : GL3 :=
  matToUnit (show eMat j * eMat j ^ 2 = 1 by rw [← pow_succ', eMat_cubed])

lemma eUnit_cubed (j : Fin 9) : eUnit j ^ 3 = 1 := Units.ext (eMat_cubed j)

noncomputable def localCbrt (h₀ c₀ h : ℂ) : ℂ :=
  c₀ * Complex.exp ((1 / 3 : ℂ) * Complex.log (h * h₀⁻¹))

lemma div_re_pos {h₀ h : ℂ} (hh₀ : h₀ ≠ 0) (hh : h ∈ Metric.ball h₀ (‖h₀‖ / 2)) :
    0 < (h * h₀⁻¹).re := by
  have hp : 0 < ‖h₀‖ := norm_pos_iff.mpr hh₀
  have hn : ‖h * h₀⁻¹ - 1‖ < 1 / 2 := by
    rw [show h * h₀⁻¹ - 1 = (h - h₀) * h₀⁻¹ by field_simp [hh₀], norm_mul, norm_inv]
    rw [mem_ball, dist_eq_norm] at hh
    calc ‖h - h₀‖ * ‖h₀‖⁻¹ < (‖h₀‖ / 2) * ‖h₀‖⁻¹ := mul_lt_mul_of_pos_right hh (inv_pos.mpr hp)
      _ = 1 / 2 := by field_simp [ne_of_gt hp]
  have hre := Complex.abs_re_le_norm (h * h₀⁻¹ - 1)
  simp only [Complex.sub_re, Complex.one_re] at hre
  linarith [(abs_le.mp hre).1]

lemma localCbrt_props {h₀ c₀ : ℂ} (hh₀ : h₀ ≠ 0) (hc₀ : c₀ ^ 3 = h₀)
    {h : ℂ} (hh : h ∈ Metric.ball h₀ (‖h₀‖ / 2)) :
    h ≠ 0 ∧ localCbrt h₀ c₀ h ≠ 0 ∧ (localCbrt h₀ c₀ h) ^ 3 = h ∧
    ‖localCbrt h₀ c₀ h‖ = ‖h‖ ^ (1 / 3 : ℝ) ∧
    HasDerivAt (localCbrt h₀ c₀) ((1 / 3 : ℂ) * h⁻¹ * localCbrt h₀ c₀ h) h := by
  have hslit : h * h₀⁻¹ ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (div_re_pos hh₀ hh))
  have hh_ne : h ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hslit; exact Complex.slitPlane_ne_zero hslit rfl
  have hcub : (localCbrt h₀ c₀ h) ^ 3 = h := by
    rw [localCbrt, mul_pow, hc₀, ← Complex.exp_nat_mul,
      show ((3 : ℕ) : ℂ) * ((1 / 3 : ℂ) * Complex.log (h * h₀⁻¹)) = Complex.log (h *
        h₀⁻¹) by push_cast; ring,
      Complex.exp_log (mul_ne_zero hh_ne (inv_ne_zero hh₀))]
    field_simp [hh₀]
  have hlc_ne : localCbrt h₀ c₀ h ≠ 0 := fun h0 => by
    rw [h0, zero_pow (by omega)] at hcub; exact hh_ne hcub.symm
  have hnorm : ‖localCbrt h₀ c₀ h‖ = ‖h‖ ^ (1 / 3 : ℝ) := by
    rw [← show ‖localCbrt h₀ c₀ h‖ ^ (3 : ℕ) = ‖h‖ by rw [← norm_pow, hcub],
      ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; norm_num
  have h1 : HasDerivAt (fun u : ℂ => u * h₀⁻¹) h₀⁻¹ h := by
    simpa using (hasDerivAt_id h).mul_const h₀⁻¹
  have h3 := (((h1.clog hslit).const_mul (1 / 3 : ℂ)).cexp).const_mul c₀
  refine ⟨hh_ne, hlc_ne, hcub, hnorm, ?_⟩
  unfold localCbrt; refine h3.congr_deriv ?_; field_simp [hh₀, hh_ne]

lemma exists_cbrt (h₀ : ℂ) : ∃ c₀ : ℂ, c₀ ^ 3 = h₀ := by
  by_cases h0 : h₀ = 0
  · exact ⟨0, by simp [h0]⟩
  · refine ⟨Complex.exp ((1 / 3 : ℂ) * Complex.log h₀), ?_⟩
    rw [← Complex.exp_nat_mul,
      show ((3 : ℕ) : ℂ) * ((1 / 3 : ℂ) * Complex.log h₀) = Complex.log h₀ by push_cast; ring,
      Complex.exp_log h0]

noncomputable def fuchsFund (j : Fin 9) (h₀ c₀ z : ℂ) : GL3 := by
  classical
  exact if hz : z - uCoord j ∈ Metric.ball h₀ (‖h₀‖ / 2) ∧ ‖z - uCoord j‖ < rFuchs j ∧
      h₀ ≠ 0 ∧ c₀ ^ 3 = h₀ then
    let h := z - uCoord j
    let ζ := localCbrt h₀ c₀ h
    let G := Classical.choose ((hGauge_props j).2.2.1 h hz.2.1).2
    have hHG : hGauge j h * G = 1 := (Classical.choose_spec ((hGauge_props j).2.2.1 h hz.2.1).2).1
    have hζ : ζ ≠ 0 := (localCbrt_props hz.2.2.1 hz.2.2.2 hz.1).2.1
    matToUnit (X := hGauge j h * (ζ • PMat j + (ζ ^ 2) • QMat j))
      (Y := (ζ⁻¹ • PMat j + (ζ ^ 2)⁻¹ • QMat j) * G) (by
        have hmid : (ζ • PMat j + (ζ ^ 2) • QMat j) * (ζ⁻¹ • PMat j + (ζ ^ 2)⁻¹ • QMat j) = 1 := by
          rw [diagPQ_mul, mul_inv_cancel₀ hζ, mul_inv_cancel₀ (pow_ne_zero 2 hζ),
            one_smul, one_smul, PMat_add_QMat]
        calc hGauge j h * (ζ • PMat j + (ζ ^ 2) • QMat j) *
              ((ζ⁻¹ • PMat j + (ζ ^ 2)⁻¹ • QMat j) * G)
            = hGauge j h * ((ζ • PMat j + (ζ ^ 2) • QMat j) *
                (ζ⁻¹ • PMat j + (ζ ^ 2)⁻¹ • QMat j)) * G := by simp [Matrix.mul_assoc]
          _ = 1 := by rw [hmid, mul_one, hHG])
  else 1

lemma fuchsFund_spec (j : Fin 9) {h₀ c₀ : ℂ} (hh₀ : h₀ ≠ 0) (hc₀ : c₀ ^ 3 = h₀)
    {ρ : ℝ} (hρ1 : ρ ≤ ‖h₀‖ / 2) (hρ2 : ‖h₀‖ + ρ ≤ rFuchs j) :
    ∀ z ∈ Metric.ball (uCoord j + h₀) ρ,
      (fuchsFund j h₀ c₀ z).1 =
        hGauge j (z - uCoord j) *
          (localCbrt h₀ c₀ (z - uCoord j) • PMat j +
           (localCbrt h₀ c₀ (z - uCoord j) ^ 2) • QMat j) ∧
      matNorm (fuchsFund j h₀ c₀ z).1 ≤
        4 * (matNorm (PMat j) + matNorm (QMat j)) * ‖z - uCoord j‖ ^ (1 / 3 : ℝ) ∧
      (∀ p q, HasDerivAt (fun w => (fuchsFund j h₀ c₀ w).1 p q)
        ((mSys z * (fuchsFund j h₀ c₀ z).1) p q) z) ∧
      (∀ p q, HasDerivAt (fun w => ((fuchsFund j h₀ c₀ w)⁻¹).1 p q)
        (-((((fuchsFund j h₀ c₀ z)⁻¹).1 * mSys z) p q)) z) := by
  have hcond : ∀ w ∈ Metric.ball (uCoord j + h₀) ρ,
      w - uCoord j ∈ Metric.ball h₀ (‖h₀‖ / 2) ∧ ‖w - uCoord j‖ < rFuchs j ∧
        h₀ ≠ 0 ∧ c₀ ^ 3 = h₀ := fun w hw => by
    have hd : ‖(w - uCoord j) - h₀‖ < ρ := by
      rw [mem_ball, dist_eq_norm] at hw
      simpa [show w - uCoord j - h₀ = w - (uCoord j + h₀) by ring] using hw
    have hle : ‖w - uCoord j‖ ≤ ‖h₀‖ + ‖(w - uCoord j) - h₀‖ := by
      simpa [show h₀ + ((w - uCoord j) - h₀) = w - uCoord j by ring] using
        norm_add_le h₀ ((w - uCoord j) - h₀)
    exact ⟨by rw [mem_ball, dist_eq_norm]; exact lt_of_lt_of_le hd hρ1, by linarith, hh₀, hc₀⟩
  have hval : ∀ w ∈ Metric.ball (uCoord j + h₀) ρ,
      (fuchsFund j h₀ c₀ w).1 =
        hGauge j (w - uCoord j) *
          (localCbrt h₀ c₀ (w - uCoord j) • PMat j +
           (localCbrt h₀ c₀ (w - uCoord j) ^ 2) • QMat j) := fun w hw => by
    unfold fuchsFund; rw [dif_pos (hcond w hw)]; rfl
  have hderiv : ∀ w ∈ Metric.ball (uCoord j + h₀) ρ, ∀ p q,
      HasDerivAt (fun u => (fuchsFund j h₀ c₀ u).1 p q)
        ((mSys w * (fuchsFund j h₀ c₀ w).1) p q) w := by
    intro w hw
    rcases hcond w hw with ⟨hwb, hwr, _, _⟩
    rcases localCbrt_props hh₀ hc₀ hwb with ⟨hw_ne, _, _, _, hζ_d⟩
    let h := w - uCoord j
    let ζ := localCbrt h₀ c₀ h
    have hsh : HasDerivAt (fun u : ℂ => u - uCoord j) 1 w := by
      simpa using (hasDerivAt_id w).sub_const (uCoord j)
    have hdH : ∀ p q, HasDerivAt (fun u => hGauge j (u - uCoord j) p q)
        ((mSys w * hGauge j h - h⁻¹ • (hGauge j h * RMat j)) p q) w := fun p q => by
      have h0 := ((hGauge_props j).2.2.2 h (norm_pos_iff.mpr hw_ne) hwr p q).comp w hsh
      rw [mul_one, show uCoord j + h = w by dsimp [h]; ring] at h0; exact h0
    have hdζ : HasDerivAt (fun u => localCbrt h₀ c₀ (u - uCoord j)) ((1 / 3 : ℂ) * h⁻¹ * ζ) w := by
      have h0 := hζ_d.comp w hsh; rwa [mul_one] at h0
    have hdζ2 : HasDerivAt (fun u => localCbrt h₀ c₀ (u - uCoord j) ^ 2)
        ((2 / 3 : ℂ) * h⁻¹ * ζ ^ 2) w := by
      refine (hdζ.pow 2).congr_deriv ?_; push_cast; ring
    have hdD : ∀ p q, HasDerivAt
        (fun u => (localCbrt h₀ c₀ (u - uCoord j) • PMat j +
          (localCbrt h₀ c₀ (u - uCoord j) ^ 2) • QMat j) p q)
        ((h⁻¹ • (RMat j * (ζ • PMat j + (ζ ^ 2) • QMat j))) p q) w := fun p q => by
      have h1 := (hdζ.mul_const (PMat j p q)).add (hdζ2.mul_const (QMat j p q))
      rw [RMat_decomp j, diagPQ_mul]
      refine h1.congr_deriv ?_
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
    intro p q
    have hd' := (hasDerivAt_mat_mul hdH hdD p q).congr_of_eventuallyEq
      (Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds hw) fun u hu => congrFun (congrFun (hval
        u hu) p) q)
    refine hd'.congr_deriv ?_
    rw [hval w hw]
    have halg : (mSys w * hGauge j h - h⁻¹ • (hGauge j h * RMat j)) *
          (ζ • PMat j + (ζ ^ 2) • QMat j) +
        hGauge j h * (h⁻¹ • (RMat j * (ζ • PMat j + (ζ ^ 2) • QMat j))) =
        mSys w * (hGauge j h * (ζ • PMat j + (ζ ^ 2) • QMat j)) := by
      rw [sub_mul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Matrix.mul_assoc,
        Matrix.mul_assoc, sub_add_cancel]
    exact congrFun (congrFun halg p) q
  intro z hz
  refine ⟨hval z hz, ?_, hderiv z hz, fun p q => ?_⟩
  · rw [hval z hz]
    rcases hcond z hz with ⟨hzb, hzr, _, _⟩
    have hH : matNorm (hGauge j (z - uCoord j)) ≤ 4 := ((hGauge_props j).2.2.1 _ hzr).1
    have hζn := (localCbrt_props hh₀ hc₀ hzb).2.2.2.1
    have hc1 : ‖z - uCoord j‖ ^ (1 / 3 : ℝ) ≤ 1 := Real.rpow_le_one (norm_nonneg _)
      ((hzr.le.trans (hGauge_props j).2.1).trans (by norm_num)) (by norm_num)
    have hsq_le : (‖z - uCoord j‖ ^ (1 / 3 : ℝ)) ^ 2 ≤ ‖z - uCoord j‖ ^ (1 / 3 : ℝ) := by
      rw [pow_two]; exact mul_le_of_le_one_right (by positivity) hc1
    calc matNorm (hGauge j (z - uCoord j) * _)
        ≤ 4 * (‖localCbrt h₀ c₀ (z - uCoord j)‖ * matNorm (PMat j) +
            ‖localCbrt h₀ c₀ (z - uCoord j)‖ ^ 2 * matNorm (QMat j)) :=
          (matNorm_mul _ _).trans (mul_le_mul hH
            ((matNorm_add _ _).trans (by simp only [matNorm_smul, norm_pow]; exact le_rfl))
            (matNorm_nonneg _) (by norm_num))
      _ ≤ 4 * (‖z - uCoord j‖ ^ (1 / 3 : ℝ) * matNorm (PMat j) +
            ‖z - uCoord j‖ ^ (1 / 3 : ℝ) * matNorm (QMat j)) := by
          rw [hζn]
          exact mul_le_mul_of_nonneg_left (add_le_add_right
            (mul_le_mul_of_nonneg_right hsq_le (matNorm_nonneg _)) _) (by norm_num)
      _ = 4 * (matNorm (PMat j) + matNorm (QMat j)) * ‖z - uCoord j‖ ^ (1 / 3 : ℝ) := by ring
  · have hz_ne : ∀ i : Fin 9, z ≠ uCoord i := fun i he => by
      rcases hcond z hz with ⟨hzb, hzr, _, _⟩
      by_cases hij : i = j
      · subst hij; exact (localCbrt_props hh₀ hc₀ hzb).1 (by simp [he])
      · have h1 := uCoord_dist_ge_one hij
        rw [← he] at h1; linarith [hzr.trans_le (hGauge_props j).2.1]
    rcases exists_finite_fundamental z hz_ne with ⟨r₂, F₂, hr₂, _, hF₂0, _, hG₂d⟩
    let ρ' := min r₂ (ρ - dist z (uCoord j + h₀))
    have hρ' : 0 < ρ' := lt_min hr₂ (sub_pos.mpr (mem_ball.mp hz))
    have hsub1 : Metric.ball z ρ' ⊆ Metric.ball (uCoord j + h₀) ρ := fun w hw => by
      rw [mem_ball] at hw ⊢
      linarith [dist_triangle w z (uCoord j + h₀), min_le_right r₂ (ρ - dist z (uCoord j + h₀))]
    have hsub2 : Metric.ball z ρ' ⊆ Metric.ball z r₂ := Metric.ball_subset_ball (min_le_left _ _)
    let C : GL3 := fuchsFund j h₀ c₀ z
    have heq_inv : ∀ w ∈ Metric.ball z ρ',
        ((fuchsFund j h₀ c₀ w)⁻¹).1 = (C⁻¹).1 * ((F₂ w)⁻¹).1 := fun w hw => by
      have hov := ode_overlap_const Metric.isOpen_ball (convex_ball z ρ').isPreconnected
        (fun u hu => hG₂d u (hsub2 hu)) (fun u hu => hderiv u (hsub1 hu)) hw (mem_ball_self hρ')
      rw [hF₂0, inv_one, one_mul] at hov
      have hfw : fuchsFund j h₀ c₀ w = F₂ w * C := eq_mul_of_inv_mul_eq hov
      rw [hfw, _root_.mul_inv_rev]; rfl
    have hd0 := (hasDerivAt_mat_mul (f := fun _ => (C⁻¹).1) (g := fun w => ((F₂ w)⁻¹).1)
      (f' := 0) (fun _ _ => hasDerivAt_const z _) (hG₂d z (mem_ball_self hr₂)) p
        q).congr_of_eventuallyEq
      (Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds (mem_ball_self hρ')) fun w hw =>
        congrFun (congrFun (heq_inv w hw) p) q)
    refine hd0.congr_deriv ?_
    have hneg : (fun a b => -(((F₂ z)⁻¹).1 * mSys z) a b) = -mSys z := by ext a b; simp [hF₂0]
    rw [zero_mul, zero_add, hneg, Matrix.mul_neg]; rfl

lemma fuchsFund_branch_ratio (j : Fin 9) {h₁ c₁ h₂ c₂ z : ℂ}
    (hh₁ : h₁ ≠ 0) (hc₁ : c₁ ^ 3 = h₁) (hh₂ : h₂ ≠ 0) (hc₂ : c₂ ^ 3 = h₂)
    {ρ₁ ρ₂ : ℝ} (hρ₁a : ρ₁ ≤ ‖h₁‖ / 2) (hρ₁b : ‖h₁‖ + ρ₁ ≤ rFuchs j)
    (hρ₂a : ρ₂ ≤ ‖h₂‖ / 2) (hρ₂b : ‖h₂‖ + ρ₂ ≤ rFuchs j)
    (hz₁ : z ∈ Metric.ball (uCoord j + h₁) ρ₁) (hz₂ : z ∈ Metric.ball (uCoord j + h₂) ρ₂) :
    ∃ e : Fin 3, (fuchsFund j h₂ c₂ z)⁻¹ * fuchsFund j h₁ c₁ z = eUnit j ^ (e.1 : ℕ) := by
  have h1 := (fuchsFund_spec j hh₁ hc₁ hρ₁a hρ₁b z hz₁).1
  have h2 := (fuchsFund_spec j hh₂ hc₂ hρ₂a hρ₂b z hz₂).1
  have hb1 : z - uCoord j ∈ Metric.ball h₁ (‖h₁‖ / 2) := by
    rw [mem_ball, dist_eq_norm] at hz₁ ⊢
    refine lt_of_lt_of_le ?_ hρ₁a
    simpa [show z - uCoord j - h₁ = z - (uCoord j + h₁) by ring] using hz₁
  have hb2 : z - uCoord j ∈ Metric.ball h₂ (‖h₂‖ / 2) := by
    rw [mem_ball, dist_eq_norm] at hz₂ ⊢
    refine lt_of_lt_of_le ?_ hρ₂a
    simpa [show z - uCoord j - h₂ = z - (uCoord j + h₂) by ring] using hz₂
  rcases localCbrt_props hh₁ hc₁ hb1 with ⟨hz_ne, _, hcub1, _, _⟩
  rcases localCbrt_props hh₂ hc₂ hb2 with ⟨_, hζ2_ne, hcub2, _, _⟩
  let ζ₁ := localCbrt h₁ c₁ (z - uCoord j)
  let ζ₂ := localCbrt h₂ c₂ (z - uCoord j)
  have hrat : (ζ₁ * ζ₂⁻¹) ^ 3 = 1 := by rw [mul_pow, inv_pow, hcub1, hcub2, mul_inv_cancel₀ hz_ne]
  rcases cube_roots_of_one hrat with ⟨e, he⟩
  have hζ1 : ζ₁ = omega3 ^ (e.1 : ℕ) * ζ₂ := by
    rw [← he, mul_assoc, inv_mul_cancel₀ hζ2_ne, mul_one]
  have hepow : (eUnit j ^ (e.1 : ℕ)).1 =
      (omega3 ^ (e.1 : ℕ)) • PMat j + ((omega3 ^ 2) ^ (e.1 : ℕ)) • QMat j := by
    change (eMat j ^ (e.1 : ℕ)) = _
    induction e.1 with
    | zero => simp [PMat_add_QMat]
    | succ k ih => rw [pow_succ, ih, eMat, diagPQ_mul, ← pow_succ, ← pow_succ]
  refine ⟨e, inv_mul_eq_iff_eq_mul.mpr (Units.ext ?_)⟩
  change (fuchsFund j h₁ c₁ z).1 = (fuchsFund j h₂ c₂ z).1 * (eUnit j ^ (e.1 : ℕ)).1
  rw [h1, h2, hepow, Matrix.mul_assoc, diagPQ_mul]
  change hGauge j (z - uCoord j) * (ζ₁ • PMat j + (ζ₁ ^ 2) • QMat j) =
    hGauge j (z - uCoord j) *
      ((ζ₂ * omega3 ^ e.1) • PMat j + (ζ₂ ^ 2 * (omega3 ^ 2) ^ e.1) • QMat j)
  rw [hζ1, mul_comm ζ₂, show (omega3 ^ e.1 * ζ₂) ^ 2 = ζ₂ ^ 2 * (omega3 ^ 2) ^ e.1 by ring]

lemma isPreconnected_exterior (r : ℝ) (hr : 0 < r) :
    IsPreconnected {z : ℂ | r⁻¹ < ‖z‖} := by
  have hpc : IsPathConnected {z : ℂ | r⁻¹ < ‖z‖} :=
    ⟨((r⁻¹ + 1 : ℝ) : ℂ), by
      change r⁻¹ < ‖((r⁻¹ + 1 : ℝ) : ℂ)‖
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith,
      by
        have hjoin : ∀ (z₁ z₂ : ℂ), r⁻¹ < ‖z₁‖ → r⁻¹ < ‖z₂‖ →
            JoinedIn {z : ℂ | r⁻¹ < ‖z‖} z₁ z₂ := fun z₁ z₂ hz₁ hz₂ => by
          have hr0 : 0 < r⁻¹ := inv_pos.mpr hr
          let R : ℝ := max ‖z₁‖ ‖z₂‖
          have hR : r⁻¹ < R := lt_of_lt_of_le hz₁ (le_max_left _ _)
          have hray : ∀ z : ℂ, r⁻¹ < ‖z‖ →
              JoinedIn {w : ℂ | r⁻¹ < ‖w‖} z ((R : ℂ) * Complex.exp (Complex.arg z * Complex.I)) :=
                by
            intro z hz
            let e := Complex.exp (Complex.arg z * Complex.I)
            refine ⟨{ toFun := fun t : unitInterval =>
                        ((((1 - (t : ℝ)) * ‖z‖ + (t : ℝ) * R : ℝ) : ℂ)) * e
                      continuous_toFun := by fun_prop
                      source' := by simp [e, Complex.norm_mul_exp_arg_mul_I]
                      target' := by simp [e] }, fun t => ?_⟩
            change r⁻¹ < ‖((((1 - (t : ℝ)) * ‖z‖ + (t : ℝ) * R : ℝ) : ℂ)) * e‖
            have hlin : r⁻¹ < (1 - (t : ℝ)) * ‖z‖ + (t : ℝ) * R := by
              have h1 := mul_le_mul_of_nonneg_left hz.le (sub_nonneg.mpr t.2.2)
              by_cases htz : (t : ℝ) = 0
              · simp [htz, hz]
              · linarith [mul_lt_mul_of_pos_left hR (lt_of_le_of_ne t.2.1 (Ne.symm htz))]
            simp only [norm_mul, show ‖e‖ = 1 from by simp [e, Complex.norm_exp_ofReal_mul_I],
              mul_one, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (hr0.trans hlin)]
            exact hlin
          have harc : JoinedIn {w : ℂ | r⁻¹ < ‖w‖}
              ((R : ℂ) * Complex.exp (Complex.arg z₁ * Complex.I))
              ((R : ℂ) * Complex.exp (Complex.arg z₂ * Complex.I)) :=
            ⟨{ toFun := fun t : unitInterval => (R : ℂ) * Complex.exp
                 ((((1 - (t : ℝ)) * Complex.arg z₁ + (t : ℝ) * Complex.arg z₂ : ℝ) : ℂ) * Complex.I)
               continuous_toFun := by fun_prop
               source' := by simp
               target' := by simp }, fun _ => by
              change r⁻¹ < _
              simp only [Path.coe_mk_mk, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
                Complex.norm_real, Real.norm_eq_abs,
                abs_of_pos (hr0.trans hR)]
              exact hR⟩
          exact (hray z₁ hz₁).trans (harc.trans (hray z₂ hz₂).symm)
        intro y hy
        refine hjoin _ y ?_ hy
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith⟩
  exact hpc.isConnected.isPreconnected

structure FundChart where
  V : Set CP1
  row0 : CP1 → Vec3
  mat : ℂ → GL3
  isOpen_V : IsOpen V
  sub_U : V ⊆ uSet
  holo_row0 : IsHolomorphicOnCP1 row0 V
  row0_coe : ∀ z : ℂ, (z : CP1) ∈ V → row0 (z : CP1) = fun i => (mat z).1 0 i
  mat_deriv : ∀ z : ℂ, (z : CP1) ∈ V → ∀ p q,
    HasDerivAt (fun w => (mat w).1 p q) ((mSys z * (mat z).1) p q) z
  inv_deriv : ∀ z : ℂ, (z : CP1) ∈ V → ∀ p q,
    HasDerivAt (fun w => ((mat w)⁻¹).1 p q) (-((((mat z)⁻¹).1 * mSys z) p q)) z

noncomputable def glTranspose (C : GL3) : GL3 :=
  ⟨C.1ᵀ, (C⁻¹).1ᵀ,
    by rw [← Matrix.transpose_mul]; simp,
    by rw [← Matrix.transpose_mul]; simp⟩

lemma glTranspose_one : glTranspose 1 = 1 := by ext p q; simp [glTranspose]
lemma glTranspose_mul (A B : GL3) : glTranspose (A * B) = glTranspose B * glTranspose A := by
  ext p q; simp [glTranspose, Matrix.transpose_mul]
lemma glTranspose_inv (A : GL3) : glTranspose A⁻¹ = (glTranspose A)⁻¹ :=
  (mul_eq_one_iff_inv_eq.mp (by rw [← glTranspose_mul, inv_mul_cancel, glTranspose_one])).symm
lemma glTranspose_pow (A : GL3) (m : ℕ) : glTranspose (A ^ m) = glTranspose A ^ m := by
  induction m with
  | zero => simp [glTranspose_one]
  | succ m ih => rw [pow_succ, glTranspose_mul, ih, pow_succ']

noncomputable def chartRow (K : FundChart) (C : GL3) (q : CP1) : Vec3 :=
  (glTranspose C).1.mulVec (K.row0 q)

lemma chartRow_holo (K : FundChart) (C : GL3) : IsHolomorphicOnCP1 (chartRow K C) K.V := by
  refine ⟨K.isOpen_V, fun q hq => ?_⟩
  have hq0 := K.holo_row0.2 q hq
  unfold IsHolomorphicAtCP1 at hq0; unfold IsHolomorphicAtCP1 chartRow
  rw [differentiableAt_pi] at hq0 ⊢
  intro i
  change DifferentiableAt ℂ (fun w => ∑ l : Fin 3, C.1 l i * K.row0 (localChart q w) l) 0
  exact DifferentiableAt.fun_sum fun l _ => (hq0 l).const_mul (C.1 l i)

lemma chartRow_coe (K : FundChart) (C : GL3) {z : ℂ} (hz : (z : CP1) ∈ K.V) :
    chartRow K C (z : CP1) = fun i => (K.mat z * C).1 0 i := by
  ext i
  simp [chartRow, glTranspose, K.row0_coe z hz, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    mul_comm]

lemma chartRow_one_act (K : FundChart) (C : GL3) (q : CP1) :
    (chartRow K C : Filter.Germ (nhds q) Vec3) =
      germAct (glTranspose C) (K.row0 : Filter.Germ (nhds q) Vec3) := rfl

noncomputable def finite_fundChart (z₀ : ℂ) (r : ℝ) (F : ℂ → GL3)
    (hno : ∀ j : Fin 9, uCoord j ∉ Metric.ball z₀ r)
    (hFd : ∀ z ∈ Metric.ball z₀ r, ∀ p q,
      HasDerivAt (fun w => (F w).1 p q) ((mSys z * (F z).1) p q) z)
    (hGd : ∀ z ∈ Metric.ball z₀ r, ∀ p q,
      HasDerivAt (fun w => ((F w)⁻¹).1 p q) (-((((F z)⁻¹).1 * mSys z) p q)) z) :
    FundChart where
  V := (fun z : ℂ => (z : CP1)) '' Metric.ball z₀ r
  row0 q := OnePoint.rec 0 (fun z i => (F z).1 0 i) q
  mat := F
  isOpen_V := isOpen_coe_image Metric.isOpen_ball
  sub_U := by rintro _ ⟨z, hz, rfl⟩ ⟨j, hj⟩; exact hno j (OnePoint.coe_injective hj ▸ hz)
  holo_row0 := ⟨isOpen_coe_image Metric.isOpen_ball, by
    rintro _ ⟨z, hz, rfl⟩
    rw [isHolomorphicAtCP1_coe, differentiableAt_pi]
    exact fun i => (hFd z hz 0 i).differentiableAt⟩
  row0_coe _ _ := rfl
  mat_deriv z hz := hFd z (by simpa using hz)
  inv_deriv z hz := hGd z (by simpa using hz)

lemma exists_infty_fundChart : ∃ K : FundChart, OnePoint.infty ∈ K.V := by
  classical
  let r := Classical.choose exists_infty_fundamental
  let F := Classical.choose (Classical.choose_spec exists_infty_fundamental)
  rcases Classical.choose_spec (Classical.choose_spec exists_infty_fundamental)
    with ⟨hr, hr4, _, hFd, hGd⟩
  let matFn : ℂ → GL3 := fun z =>
    if hz : z ≠ 0 then matToUnit (gDiagInv_mul (inv_ne_zero hz)) * F z⁻¹ else 1
  have hfin_set : {z : ℂ | (z : CP1) ∈ invChart '' Metric.ball 0 r} = {z : ℂ | r⁻¹ < ‖z‖} := by
    ext z; rw [invChart_ball_eq r hr]; simp
  refine ⟨
    { V := invChart '' Metric.ball 0 r
      row0 := fun q => OnePoint.rec (fun i => (F 0).1 0 i) (fun z i => (F z⁻¹).1 0 i) q
      mat := matFn
      isOpen_V := isOpen_invChart_image Metric.isOpen_ball
      sub_U := ?_
      holo_row0 := ?_
      row0_coe := ?_
      mat_deriv := ?_
      inv_deriv := ?_ },
    ⟨0, mem_ball_self hr, if_pos rfl⟩⟩
  · rw [invChart_ball_eq r hr]
    rintro q (rfl | ⟨z, hz, rfl⟩) ⟨j, hj⟩
    · exact absurd hj (OnePoint.coe_ne_infty _)
    · have hzj : uCoord j = z := OnePoint.coe_injective hj
      rw [← hzj] at hz
      have h4 : (4 : ℝ) < r⁻¹ := by
        simpa only [show ((1 / 4 : ℝ)⁻¹) = (4 : ℝ) by norm_num] using inv_strictAnti₀ hr hr4
      linarith [uCoord_norm_le j, show r⁻¹ < ‖uCoord j‖ from hz]
  · refine ⟨isOpen_invChart_image Metric.isOpen_ball, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    by_cases hw0 : w = 0
    · subst hw0
      simp only [invChart, ↓reduceIte, IsHolomorphicAtCP1, differentiableAt_pi]
      intro i
      have hfn : (fun u : ℂ => OnePoint.rec (fun i => (F 0).1 0 i) (fun z i => (F z⁻¹).1 0 i)
          (localChart OnePoint.infty u) i) = fun u => (F u).1 0 i := by
        ext u; change OnePoint.rec (fun i => (F 0).1 0 i) (fun z i => (F z⁻¹).1 0 i) (invChart u) i
          = (F u).1 0 i
        by_cases hu : u = 0
        · subst hu; rw [show invChart 0 = OnePoint.infty from if_pos rfl]; rfl
        · rw [show invChart u = ((u⁻¹ : ℂ) : CP1) from if_neg hu]
          change (F (u⁻¹)⁻¹).1 0 i = (F u).1 0 i; rw [inv_inv]
      rw [hfn]; exact (hFd 0 (mem_ball_self hr) 0 i).differentiableAt
    · simp only [invChart, if_neg hw0]
      rw [isHolomorphicAtCP1_coe, differentiableAt_pi]
      intro i
      have hwi : (w⁻¹)⁻¹ ∈ Metric.ball (0 : ℂ) r := by rwa [inv_inv]
      exact (hFd _ hwi 0 i).differentiableAt.comp w⁻¹
        (differentiableAt_inv (inv_ne_zero hw0))
  · intro z hz
    have hzr : r⁻¹ < ‖z‖ := by
      change z ∈ {u : ℂ | (u : CP1) ∈ invChart '' Metric.ball 0 r} at hz; rwa [hfin_set] at hz
    have hz0 : z ≠ 0 := norm_pos_iff.mp ((inv_pos.mpr hr).trans hzr)
    ext i; have hm : (matFn z).1 = gDiagInv z⁻¹ * (F z⁻¹).1 := by
      dsimp only [matFn]; rw [dif_pos hz0]; rfl
    change (F z⁻¹).1 0 i = (matFn z).1 0 i
    rw [hm, gDiagInv, Matrix.diagonal_mul]; simp
  · intro z hz p q
    have hzr : r⁻¹ < ‖z‖ := by
      change z ∈ {u : ℂ | (u : CP1) ∈ invChart '' Metric.ball 0 r} at hz; rwa [hfin_set] at hz
    have hzp : 0 < ‖z‖ := (inv_pos.mpr hr).trans hzr
    have hz0 : z ≠ 0 := norm_pos_iff.mp hzp
    have hzi : z⁻¹ ∈ Metric.ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff, norm_inv]; exact (inv_lt_comm₀ hr hzp).mp hzr
    have hzi4 : ‖z⁻¹‖ < 1 / 4 := (mem_ball_zero_iff.mp hzi).trans hr4
    have hzi0 : z⁻¹ ≠ 0 := inv_ne_zero hz0
    have hev : (fun u => (matFn u).1 p q) =ᶠ[nhds z]
        (fun u => (gDiagInv u⁻¹ * (F u⁻¹).1) p q) :=
      Filter.Eventually.mono (isOpen_ne.mem_nhds hz0) fun u hu => by simp [matFn, hu, matToUnit]
    have hd_inv : HasDerivAt (fun u : ℂ => u⁻¹) (-(z ^ 2)⁻¹) z := hasDerivAt_inv hz0
    have hd_gI : ∀ a b, HasDerivAt (fun u : ℂ => gDiagInv u⁻¹ a b)
        (((z ^ 2)⁻¹ • (gDiagInv z⁻¹ * gDiagDeriv z⁻¹ * gDiagInv z⁻¹)) a b) z := by
      intro a b
      have h6 : HasDerivAt (fun u : ℂ => ((u⁻¹) ^ 6)⁻¹) (6 * z ^ 5) z := by
        simpa using (hasDerivAt_pow 6 z).congr_of_eventuallyEq
          (Filter.Eventually.mono (isOpen_ne.mem_nhds hz0) fun u _ => show (u⁻¹ ^ 6)⁻¹ =
            u ^ 6 by rw [inv_pow, inv_inv])
      fin_cases a <;> fin_cases b <;>
        simp only [gDiagInv, gDiagDeriv, Matrix.smul_apply, smul_eq_mul,
          Matrix.mul_diagonal, Matrix.diagonal_apply]
      · simpa using hasDerivAt_const z (1 : ℂ)
      · simpa using hasDerivAt_const z (0 : ℂ)
      · simpa using hasDerivAt_const z (0 : ℂ)
      · simpa using hasDerivAt_const z (0 : ℂ)
      · refine h6.congr_deriv ?_; simp only [↓reduceIte]
        change 6 * z ^ 5 = (z ^ 2)⁻¹ * ((z⁻¹ ^ 6)⁻¹ * (6 * z⁻¹ ^ 5) * (z⁻¹ ^ 6)⁻¹); field_simp [hz0]
      · simpa using hasDerivAt_const z (0 : ℂ)
      · simpa using hasDerivAt_const z (0 : ℂ)
      · simpa using hasDerivAt_const z (0 : ℂ)
      · refine h6.congr_deriv ?_; simp only [↓reduceIte]
        change 6 * z ^ 5 = (z ^ 2)⁻¹ * ((z⁻¹ ^ 6)⁻¹ * (6 * z⁻¹ ^ 5) * (z⁻¹ ^ 6)⁻¹); field_simp [hz0]
    have hd_F : ∀ a b, HasDerivAt (fun u : ℂ => (F u⁻¹).1 a b)
        ((-(z ^ 2)⁻¹ • (mInf z⁻¹ * (F z⁻¹).1)) a b) z := fun a b => by
      refine ((hFd z⁻¹ hzi a b).comp z hd_inv).congr_deriv ?_
      simp [Matrix.smul_apply, smul_eq_mul]; ring
    have hd' := (hasDerivAt_mat_mul hd_gI hd_F p q).congr_of_eventuallyEq hev
    refine hd'.congr_deriv ?_
    have hmF : (matFn z).1 = gDiagInv z⁻¹ * (F z⁻¹).1 := by simp [matFn, hz0, matToUnit]
    rw [hmF]
    have hgauge := mInf_gauge_eq hzi0 hzi4
    rw [inv_inv, inv_pow, inv_inv] at hgauge
    have hmI : mInf z⁻¹ = gDiagDeriv z⁻¹ * gDiagInv z⁻¹ -
        z ^ 2 • (gDiag z⁻¹ * mSys z * gDiagInv z⁻¹) := by
      have := congrArg (· * gDiagInv z⁻¹) hgauge
      simp only [sub_mul, Algebra.smul_mul_assoc, Matrix.mul_assoc, gDiag_mul_inv hzi0,
        mul_one] at this
      simpa only [Matrix.mul_assoc] using this.symm
    have halg : ((z ^ 2)⁻¹ • (gDiagInv z⁻¹ * gDiagDeriv z⁻¹ * gDiagInv z⁻¹)) * (F z⁻¹).1 +
        gDiagInv z⁻¹ * (-(z ^ 2)⁻¹ • (mInf z⁻¹ * (F z⁻¹).1)) =
        mSys z * (gDiagInv z⁻¹ * (F z⁻¹).1) := by
      have h1 : gDiagInv z⁻¹ * gDiag z⁻¹ = 1 := gDiagInv_mul hzi0
      have h2 : (z ^ 2)⁻¹ * z ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hz0)
      have hsub : gDiagInv z⁻¹ * (mInf z⁻¹ * (F z⁻¹).1) =
          gDiagInv z⁻¹ * gDiagDeriv z⁻¹ * gDiagInv z⁻¹ * (F z⁻¹).1 -
          z ^ 2 • (mSys z * (gDiagInv z⁻¹ * (F z⁻¹).1)) := by
        rw [hmI, sub_mul, Matrix.mul_sub]
        simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← Matrix.mul_assoc, h1, one_mul]
      rw [Algebra.mul_smul_comm, neg_smul, hsub,
        smul_sub, smul_smul, h2, one_smul, Algebra.smul_mul_assoc]
      abel
    exact congrFun (congrFun halg p) q
  · intro z hz p q
    have hzr : r⁻¹ < ‖z‖ := by
      change z ∈ {u : ℂ | (u : CP1) ∈ invChart '' Metric.ball 0 r} at hz; rwa [hfin_set] at hz
    have hzp : 0 < ‖z‖ := (inv_pos.mpr hr).trans hzr
    have hz0 : z ≠ 0 := norm_pos_iff.mp hzp
    have hzi : z⁻¹ ∈ Metric.ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff, norm_inv]; exact (inv_lt_comm₀ hr hzp).mp hzr
    have hzi4 : ‖z⁻¹‖ < 1 / 4 := (mem_ball_zero_iff.mp hzi).trans hr4
    have hzi0 : z⁻¹ ≠ 0 := inv_ne_zero hz0
    have hev : (fun u => ((matFn u)⁻¹).1 p q) =ᶠ[nhds z]
        (fun u => (((F u⁻¹)⁻¹).1 * gDiag u⁻¹) p q) :=
      Filter.Eventually.mono (isOpen_ne.mem_nhds hz0) fun u hu => by
        simp only [matFn, dif_pos hu, _root_.mul_inv_rev]; rfl
    have hd_inv : HasDerivAt (fun u : ℂ => u⁻¹) (-(z ^ 2)⁻¹) z := hasDerivAt_inv hz0
    have hd_G : ∀ a b, HasDerivAt (fun u : ℂ => ((F u⁻¹)⁻¹).1 a b)
        (((z ^ 2)⁻¹ • (((F z⁻¹)⁻¹).1 * mInf z⁻¹)) a b) z := fun a b => by
      refine ((hGd z⁻¹ hzi a b).comp z hd_inv).congr_deriv ?_
      simp [Matrix.smul_apply, smul_eq_mul]; ring
    have hd_g : ∀ a b, HasDerivAt (fun u : ℂ => gDiag u⁻¹ a b)
        ((-(z ^ 2)⁻¹ • gDiagDeriv z⁻¹) a b) z := by
      intro a b
      have h6 : HasDerivAt (fun u : ℂ => (u⁻¹) ^ 6) (-(z ^ 2)⁻¹ * (6 * (z⁻¹) ^ 5)) z := by
        refine (hd_inv.pow 6).congr_deriv ?_; push_cast; ring
      fin_cases a <;> fin_cases b <;>
        simp only [gDiag, gDiagDeriv, Matrix.smul_apply, smul_eq_mul]
      · simpa using hasDerivAt_const z (1 : ℂ)
      · simpa using hasDerivAt_const z (0 : ℂ)
      · simpa using hasDerivAt_const z (0 : ℂ)
      · simpa using hasDerivAt_const z (0 : ℂ)
      · simpa using h6
      · simpa using hasDerivAt_const z (0 : ℂ)
      · simpa using hasDerivAt_const z (0 : ℂ)
      · simpa using hasDerivAt_const z (0 : ℂ)
      · simpa using h6
    have hd' := (hasDerivAt_mat_mul hd_G hd_g p q).congr_of_eventuallyEq hev
    refine hd'.congr_deriv ?_
    have hinv_eq : ((matFn z)⁻¹).1 = ((F z⁻¹)⁻¹).1 * gDiag z⁻¹ := by
      simp only [matFn, dif_pos hz0, _root_.mul_inv_rev]; rfl
    rw [hinv_eq]
    have hgauge := mInf_gauge_eq hzi0 hzi4
    rw [inv_inv, inv_pow, inv_inv] at hgauge
    have halg : ((z ^ 2)⁻¹ • (((F z⁻¹)⁻¹).1 * mInf z⁻¹)) * gDiag z⁻¹ +
        ((F z⁻¹)⁻¹).1 * (-(z ^ 2)⁻¹ • gDiagDeriv z⁻¹) =
        -((((F z⁻¹)⁻¹).1 * gDiag z⁻¹) * mSys z) := by
      have hsub : mInf z⁻¹ * gDiag z⁻¹ =
          gDiagDeriv z⁻¹ - z ^ 2 • (gDiag z⁻¹ * mSys z) := hgauge.symm
      simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, neg_smul, Matrix.mul_neg,
        Matrix.mul_assoc, hsub, Matrix.mul_sub, smul_sub, smul_smul,
        inv_mul_cancel₀ (pow_ne_zero 2 hz0), one_smul]
      abel
    exact congrFun (congrFun halg p) q

lemma fundChart_overlap (K₁ K₂ : FundChart) {q : CP1} (hq₁ : q ∈ K₁.V) (hq₂ : q ∈ K₂.V) :
    ∃ (T : GL3) (W : Set CP1),
      IsOpen W ∧ q ∈ W ∧ W ⊆ K₁.V ∩ K₂.V ∧
      (∀ z : ℂ, (z : CP1) ∈ W → K₁.mat z = K₂.mat z * T) ∧
      (∀ C : GL3, ∀ x ∈ W, chartRow K₁ C x = chartRow K₂ (T * C) x) := by
  have hop : IsOpen (localChart q ⁻¹' (K₁.V ∩ K₂.V)) :=
    (K₁.isOpen_V.inter K₂.isOpen_V).preimage (continuous_localChart q)
  rcases Metric.isOpen_iff.mp hop 0 (by simpa [localChart_zero] using And.intro hq₁ hq₂)
    with ⟨r, hr, hsub⟩
  let W : Set CP1 := localChart q '' Metric.ball 0 r
  have hWop : IsOpen W := isOpen_localChart_image q Metric.isOpen_ball
  have hqW : q ∈ W := ⟨0, mem_ball_self hr, localChart_zero q⟩
  have hWsub : W ⊆ K₁.V ∩ K₂.V := fun _ ⟨w, hw, he⟩ => he ▸ hsub hw
  let Wfin : Set ℂ := {z : ℂ | (z : CP1) ∈ W}
  have hWfin_op : IsOpen Wfin := hWop.preimage OnePoint.continuous_coe
  have hWfin_conn : IsPreconnected Wfin := by
    induction q using OnePoint.rec with
    | coe z₀ =>
      have heq : Wfin = Metric.ball z₀ r := by
        ext z; simp only [Wfin, W, localChart_coe, mem_image, mem_ball_zero_iff,
          OnePoint.coe_eq_coe]
        exact ⟨by rintro ⟨w, hw, rfl⟩; simpa [dist_eq_norm] using hw,
          fun hz => ⟨z - z₀, by simpa [dist_eq_norm] using hz, by ring⟩⟩
      rw [heq]; exact (convex_ball z₀ r).isPreconnected
    | infty =>
      have heq : Wfin = {z : ℂ | r⁻¹ < ‖z‖} := by
        ext z; change (z : CP1) ∈ invChart '' Metric.ball 0 r ↔ r⁻¹ < ‖z‖
        rw [invChart_ball_eq r hr]; simp
      rw [heq]; exact isPreconnected_exterior r hr
  let w₁ : ℂ := ((r / 2 : ℝ) : ℂ)
  have hw₁ : w₁ ∈ Metric.ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  have hw₁_ne : w₁ ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (half_pos hr))
  have hex_fin : ∃ z₀ : ℂ, z₀ ∈ Wfin := by
    induction q using OnePoint.rec with
    | coe z => exact ⟨z + w₁, ⟨w₁, hw₁, rfl⟩⟩
    | infty => exact ⟨w₁⁻¹, ⟨w₁, hw₁, by simp [localChart_top, invChart, hw₁_ne]⟩⟩
  rcases hex_fin with ⟨z₀, hz₀⟩
  let T : GL3 := (K₂.mat z₀)⁻¹ * K₁.mat z₀
  have hmat : ∀ z ∈ Wfin, K₁.mat z = K₂.mat z * T := fun z hz => by
    have hov := ode_overlap_const hWfin_op hWfin_conn
      (fun u hu => K₂.inv_deriv u (hWsub hu).2)
      (fun u hu => K₁.mat_deriv u (hWsub hu).1) hz hz₀
    change _ = K₂.mat z * ((K₂.mat z₀)⁻¹ * K₁.mat z₀)
    rw [← hov]; group
  refine ⟨T, W, hWop, hqW, hWsub, hmat, fun C x hx => ?_⟩
  have hco : ∀ z ∈ Wfin, chartRow K₁ C (z : CP1) = chartRow K₂ (T * C) (z : CP1) := fun z hz => by
    rw [chartRow_coe K₁ C (hWsub hz).1, chartRow_coe K₂ (T * C) (hWsub hz).2, hmat z hz, mul_assoc]
  induction x using OnePoint.rec with
  | coe z => exact hco z hx
  | infty =>
    have hq_top : q = OnePoint.infty := by
      rcases hx with ⟨w, _, hw⟩
      induction q using OnePoint.rec with
      | infty => rfl
      | coe z => exact absurd hw (OnePoint.coe_ne_infty _)
    subst hq_top
    have hc1 : ContinuousAt (fun w : ℂ => chartRow K₁ C (invChart w)) 0 :=
      ((chartRow_holo K₁ C).2 OnePoint.infty (hWsub hx).1).continuousAt
    have hc2 : ContinuousAt (fun w : ℂ => chartRow K₂ (T * C) (invChart w)) 0 :=
      ((chartRow_holo K₂ (T * C)).2 OnePoint.infty (hWsub hx).2).continuousAt
    let wn : ℕ → ℂ := fun n => ((r / ((n : ℝ) + 2) : ℝ) : ℂ)
    have hwn_tend : Filter.Tendsto wn Filter.atTop (nhds 0) := by
      have hreal : Filter.Tendsto (fun n : ℕ => r / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right _ (2 : ℝ) tendsto_natCast_atTop_atTop)
      exact (Complex.continuous_ofReal.continuousAt (x := 0)).tendsto.comp hreal
    have hwn_eq : (fun n => chartRow K₁ C (invChart (wn n))) =
        (fun n => chartRow K₂ (T * C) (invChart (wn n))) := by
      funext n
      have hpos : 0 < r / ((n : ℝ) + 2) := div_pos hr (by positivity)
      have hlt : r / ((n : ℝ) + 2) < r :=
        div_lt_self hr (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hne : wn n ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
      have hb : wn n ∈ Metric.ball (0 : ℂ) r := by
        rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
      rw [show invChart (wn n) = (((wn n)⁻¹ : ℂ) : CP1) from if_neg hne]
      exact hco (wn n)⁻¹ ⟨wn n, hb, by simp [localChart_top, invChart, hne]⟩
    have hl1 : Filter.Tendsto (fun n => chartRow K₁ C (invChart (wn n))) Filter.atTop
        (nhds (chartRow K₁ C (invChart 0))) := hc1.tendsto.comp hwn_tend
    have hl2 : Filter.Tendsto (fun n => chartRow K₂ (T * C) (invChart (wn n))) Filter.atTop
        (nhds (chartRow K₂ (T * C) (invChart 0))) := hc2.tendsto.comp hwn_tend
    rw [hwn_eq] at hl1
    have heq0 := tendsto_nhds_unique hl1 hl2
    simpa only [show invChart 0 = OnePoint.infty from if_pos rfl] using heq0

lemma chartAt_U (q : CP1) (hq : q ∈ uSet) : ∃ K : FundChart, q ∈ K.V := by
  induction q using OnePoint.rec with
  | infty => exact exists_infty_fundChart
  | coe z =>
    rcases exists_finite_fundamental z (fun j he => hq ⟨j, by simp [uPt, he]⟩)
      with ⟨r, F, hr, hno, _, hFd, hGd⟩
    exact ⟨finite_fundChart z r F hno hFd hGd, ⟨z, mem_ball_self hr, rfl⟩⟩

lemma path_uniform_subdivision {γ : ℝ → CP1} {ι : Type*} [Nonempty ι] (V : ι → Set CP1)
    (hopen : ∀ i, IsOpen (V i)) (hcont : ContinuousOn γ (Icc 0 1))
    (hcov : ∀ t ∈ Icc (0 : ℝ) 1, ∃ i, γ t ∈ V i) :
    ∃ (N : ℕ) (idx : ℕ → ι), 1 ≤ N ∧
      ∀ m < N, ∀ u ∈ Icc (0 : ℝ) 1, γ (((m : ℝ) + u) / (N : ℝ)) ∈ V (idx m) := by
  classical
  have hδ : ∀ t : ℝ, ∃ (i : ι) (δ : ℝ), (t ∈ Icc (0 : ℝ) 1 → 0 < δ) ∧
      (t ∈ Icc (0 : ℝ) 1 → ∀ s ∈ Icc (0 : ℝ) 1, dist s t < δ → γ s ∈ V i) := fun t => by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · rcases hcov t ht with ⟨i, hi⟩
      rcases Metric.mem_nhdsWithin_iff.mp ((hcont t ht).eventually ((hopen i).mem_nhds hi))
        with ⟨δ, hδ, hs⟩
      exact ⟨i, δ, fun _ => hδ, fun _ s hsi hst => hs ⟨hst, hsi⟩⟩
    · exact ⟨Classical.arbitrary ι, 0, fun h => absurd h ht, fun h => absurd h ht⟩
  choose iFn δFn hδpos hδsub using hδ
  classical
  let dFn : ℝ → ℝ := fun t => if t ∈ Icc (0 : ℝ) 1 then δFn t / 2 else 0
  rcases isCompact_Icc.elim_finite_subcover (fun t : ℝ => Metric.ball t (dFn t))
    (fun _ => Metric.isOpen_ball)
    (fun t ht => Set.mem_iUnion.mpr ⟨t, mem_ball_self (by
      dsimp only [dFn]; rw [if_pos ht]; exact half_pos (hδpos t ht))⟩)
    with ⟨T, hTcov⟩
  let T' := T.filter (fun t => t ∈ Icc (0 : ℝ) 1)
  have hmemT' : ∀ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ T', dist s t < δFn t / 2 := fun s hs => by
    have hc := hTcov hs; simp only [mem_iUnion, mem_ball] at hc
    rcases hc with ⟨t, htT, hd⟩
    by_cases hti : t ∈ Icc (0 : ℝ) 1
    · simp only [dFn, if_pos hti] at hd; exact ⟨t, Finset.mem_filter.mpr ⟨htT, hti⟩, hd⟩
    · simp only [dFn, if_neg hti] at hd; linarith [dist_nonneg (x := s) (y := t)]
  have hT'ne : T'.Nonempty := by
    rcases hmemT' 0 ⟨le_rfl, zero_le_one⟩ with ⟨t, ht, _⟩; exact ⟨t, ht⟩
  let δmin : ℝ := (T'.image (fun t => δFn t / 2)).min' (hT'ne.image _)
  have hδmin : 0 < δmin := by
    exact (Finset.lt_min'_iff _ _).mpr fun y hy => by
      rcases Finset.mem_image.mp hy with ⟨t, ht, hteq⟩
      rw [← hteq]; exact half_pos (hδpos t (Finset.mem_filter.mp ht).2)
  obtain ⟨N, hNgt⟩ := exists_nat_gt (1 / δmin)
  let N' := max N 1
  have hN'pos : (0 : ℝ) < (N' : ℝ) := by positivity
  have hN'step : (1 : ℝ) / (N' : ℝ) < δmin :=
    (one_div_lt hN'pos hδmin).mpr (lt_of_lt_of_le hNgt (by exact_mod_cast le_max_left N 1))
  have hex : ∀ m : ℕ, ∃ i : ι, m < N' →
      ∀ u ∈ Icc (0 : ℝ) 1, γ (((m : ℝ) + u) / (N' : ℝ)) ∈ V i := fun m => by
    by_cases hm : m < N'
    · rcases hmemT' ((m : ℝ) / (N' : ℝ))
        ⟨by positivity, (div_le_one hN'pos).mpr (by exact_mod_cast hm.le)⟩ with ⟨t, htT', hdt⟩
      have hti : t ∈ Icc (0 : ℝ) 1 := (Finset.mem_filter.mp htT').2
      have hle : δmin ≤ δFn t / 2 := Finset.min'_le _ _ (Finset.mem_image_of_mem _ htT')
      refine ⟨iFn t,
        fun _ u hu => hδsub t hti _ ⟨div_nonneg (add_nonneg (Nat.cast_nonneg m) hu.1) hN'pos.le,
        (div_le_one hN'pos).mpr
        (by have : (m : ℝ) + 1 ≤ (N' : ℝ) := by exact_mod_cast hm
            linarith [hu.2])⟩ ?_⟩
      have hd1 : dist (((m : ℝ) + u) / (N' : ℝ)) ((m : ℝ) / (N' : ℝ)) ≤ 1 / (N' : ℝ) := by
        rw [Real.dist_eq, show ((m : ℝ) + u) / (N' : ℝ) - (m : ℝ) / (N' : ℝ) =
          u / (N' : ℝ) by ring, abs_of_nonneg (div_nonneg hu.1 hN'pos.le)]
        exact div_le_div_of_nonneg_right hu.2 hN'pos.le
      linarith [dist_triangle (((m : ℝ) + u) / (N' : ℝ)) ((m : ℝ) / (N' : ℝ)) t]
    · exact ⟨Classical.arbitrary ι, fun h => absurd h hm⟩
  choose idx hidx using hex
  exact ⟨N', idx, le_max_right _ _, hidx⟩

lemma continue_between_charts (K₀ K₁ : FundChart) {γ : ℝ → CP1}
    (hpath : IsPathIn uSet γ) (h0 : γ 0 ∈ K₀.V) (h1 : γ 1 ∈ K₁.V) (C₀ : GL3) :
    ∃ C₁ : GL3, ContAlong uSet γ
      (chartRow K₀ C₀ : Filter.Germ (nhds (γ 0)) Vec3)
      (chartRow K₁ C₁ : Filter.Germ (nhds (γ 1)) Vec3) := by
  have : Nonempty FundChart := ⟨K₀⟩
  obtain ⟨N, Kstep, hN, hKstep⟩ := path_uniform_subdivision (fun K : FundChart => K.V)
    (fun K => K.isOpen_V) hpath.1 (fun t ht => chartAt_U (γ t) (hpath.2 t ht))
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have h0_mem : γ 0 ∈ (Kstep 0).V := by simpa using hKstep 0 (by omega) 0 ⟨le_rfl, zero_le_one⟩
  rcases fundChart_overlap K₀ (Kstep 0) h0 h0_mem
    with ⟨T_init, W_init, hWiop, h0Wi, _, _, hrow_init⟩
  have htrans : ∀ m : ℕ, ∃ T : GL3, m + 1 < N →
      ∀ C : GL3,
        (chartRow (Kstep m) C : Filter.Germ (nhds (γ (((m + 1 : ℕ) : ℝ) / (N : ℝ)))) Vec3) =
        (chartRow (Kstep (m + 1)) (T * C) :
          Filter.Germ (nhds (γ (((m + 1 : ℕ) : ℝ) / (N : ℝ)))) Vec3) := fun m => by
    by_cases hm : m + 1 < N
    · have hm1 : γ (((m + 1 : ℕ) : ℝ) / (N : ℝ)) ∈ (Kstep m).V := by
        simpa [Nat.cast_add, Nat.cast_one] using hKstep m (by omega) 1 ⟨zero_le_one, le_rfl⟩
      have hm2 : γ (((m + 1 : ℕ) : ℝ) / (N : ℝ)) ∈ (Kstep (m + 1)).V := by
        simpa [Nat.cast_add, Nat.cast_one] using hKstep (m + 1) hm 0 ⟨le_rfl, zero_le_one⟩
      rcases fundChart_overlap (Kstep m) (Kstep (m + 1)) hm1 hm2
        with ⟨T, W, hWop, hqW, _, _, hrow⟩
      exact ⟨T, fun _ C => Filter.Germ.coe_eq.mpr
        (Filter.mem_of_superset (hWop.mem_nhds hqW) (hrow C))⟩
    · exact ⟨1, fun h => absurd h hm⟩
  choose Tstep hTstep using htrans
  let Cstep : ℕ → GL3 := fun m => Nat.rec (T_init * C₀) (fun k ck => Tstep k * ck) m
  let Gpt : (m : ℕ) → Filter.Germ (nhds (γ ((m : ℝ) / (N : ℝ)))) Vec3 := fun m =>
    if m < N then (chartRow (Kstep m) (Cstep m) : Filter.Germ (nhds _) Vec3)
    else (chartRow (Kstep (N - 1)) (Cstep (N - 1)) : Filter.Germ (nhds _) Vec3)
  have hca := contAlong_reparam_subinterval hpath hN Gpt fun m hm => by
    let σ : ℝ → CP1 := fun u => γ (((m : ℝ) + u) / (N : ℝ))
    have hσc : ContinuousOn σ (Icc 0 1) :=
      hpath.1.comp ((continuousOn_const.add continuousOn_id).div_const _) fun u hu =>
        ⟨div_nonneg (add_nonneg (Nat.cast_nonneg m) hu.1) hNpos.le, (div_le_one hNpos).mpr
          (by have : (m : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hm
              linarith [hu.2])⟩
    have hsingle := contAlong_of_single (chartRow_holo (Kstep m) (Cstep m)) (Kstep m).sub_U
      hσc (hKstep m hm)
    have hg0 : Gpt m = (chartRow (Kstep m) (Cstep m) : Filter.Germ (nhds _) Vec3) := if_pos hm
    have hg1 : Gpt (m + 1) =
        (chartRow (Kstep m) (Cstep m) :
          Filter.Germ (nhds (γ (((m + 1 : ℕ) : ℝ) / (N : ℝ)))) Vec3) := by
      dsimp only [Gpt]
      by_cases hm' : m + 1 < N
      · rw [if_pos hm']; exact (hTstep m hm' (Cstep m)).symm
      · rw [if_neg hm', show m = N - 1 by omega]
    rw [hg0, hg1]
    rcases hsingle with ⟨_, _, hp, G, hG0, hG1, hloc⟩
    exact ⟨by dsimp [σ]; rw [add_zero], by dsimp [σ]; push_cast; rfl, hp, G,
      hG0.trans (germ_cast_eq _ _).symm, hG1.trans (germ_cast_eq _ _).symm, hloc⟩
  have h1_mem : γ 1 ∈ (Kstep (N - 1)).V := by
    have := hKstep (N - 1) (by omega) 1 ⟨zero_le_one, le_rfl⟩
    rwa [show (((N - 1 : ℕ) : ℝ) + 1) = (N : ℝ) by exact_mod_cast Nat.sub_add_cancel hN,
      div_self hNne] at this
  rcases fundChart_overlap (Kstep (N - 1)) K₁ h1_mem h1
    with ⟨T_end, W_end, hWeop, h1We, _, _, hrow_end⟩
  refine ⟨T_end * Cstep (N - 1), ?_⟩
  have hinit_eq : (chartRow K₀ C₀ : Filter.Germ (nhds (γ 0)) Vec3) =
      (chartRow (Kstep 0) (Cstep 0) : Filter.Germ (nhds (γ 0)) Vec3) :=
    Filter.Germ.coe_eq.mpr (Filter.mem_of_superset (hWiop.mem_nhds h0Wi) (hrow_init C₀))
  have hend_eq : (chartRow (Kstep (N - 1)) (Cstep (N - 1)) : Filter.Germ (nhds (γ 1)) Vec3) =
      (chartRow K₁ (T_end * Cstep (N - 1)) : Filter.Germ (nhds (γ 1)) Vec3) :=
    Filter.Germ.coe_eq.mpr
      (Filter.mem_of_superset (hWeop.mem_nhds h1We) (hrow_end (Cstep (N - 1))))
  rcases hca with ⟨a0, a1, hp, G, hG0, hG1, hloc⟩
  refine ⟨rfl, rfl, hp, G, ?_, ?_, hloc⟩
  · rw [hG0, hinit_eq]; dsimp only [Gpt]; rw [if_pos (by omega), germ_cast_eq]
  · rw [hG1, ← hend_eq]; dsimp only [Gpt]; rw [if_neg (lt_irrefl N), germ_cast_eq]

noncomputable def fuchsFundChart (j : Fin 9) {h₀ c₀ : ℂ} (hh₀ : h₀ ≠ 0) (hc₀ : c₀ ^ 3 = h₀)
    (hhr : ‖h₀‖ < rFuchs j) : FundChart :=
  let ρ : ℝ := min (‖h₀‖ / 2) ((rFuchs j - ‖h₀‖) / 2)
  have hsp := fuchsFund_spec j hh₀ hc₀ (min_le_left _ _)
    (by linarith [min_le_right (‖h₀‖ / 2) ((rFuchs j - ‖h₀‖) / 2)])
  finite_fundChart (uCoord j + h₀) ρ (fuchsFund j h₀ c₀)
    (fun i hi => by
      rw [mem_ball, dist_eq_norm] at hi
      by_cases hij : i = j
      · rw [hij] at hi; simp only [sub_add_cancel_left, norm_neg] at hi
        linarith [min_le_left (‖h₀‖ / 2) ((rFuchs j - ‖h₀‖) / 2), norm_nonneg h₀]
      · have h1 := uCoord_dist_ge_one hij
        have h2 : ‖uCoord i - uCoord j‖ ≤ ‖uCoord i - (uCoord j + h₀)‖ + ‖h₀‖ := by
          simpa [show (uCoord i - (uCoord j + h₀)) + h₀ = uCoord i - uCoord j by ring] using
            norm_add_le (uCoord i - (uCoord j + h₀)) h₀
        linarith [(hGauge_props j).2.1, min_le_right (‖h₀‖ / 2) ((rFuchs j - ‖h₀‖) / 2)])
    (fun z hz => (hsp z hz).2.2.1)
    (fun z hz => (hsp z hz).2.2.2)

lemma mem_fuchsFundChart (j : Fin 9) {h₀ c₀ : ℂ} (hh₀ : h₀ ≠ 0) (hc₀ : c₀ ^ 3 = h₀)
    (hhr : ‖h₀‖ < rFuchs j) :
    ((uCoord j + h₀ : ℂ) : CP1) ∈ (fuchsFundChart j hh₀ hc₀ hhr).V :=
  ⟨uCoord j + h₀,
    mem_ball_self (lt_min (half_pos (norm_pos_iff.mpr hh₀)) (half_pos (sub_pos.mpr hhr))), rfl⟩

lemma punctDisk_fuchs_sub (j : Fin 9) : punctDisk (uPt j) (rFuchs j) ⊆ uSet := by
  rintro _ ⟨w, ⟨hw0, hwr⟩, rfl⟩ ⟨i, hi⟩
  have heq : uCoord i = uCoord j + w := OnePoint.coe_injective hi
  by_cases hij : i = j
  · subst hij; simp [show w = 0 by linear_combination -heq] at hw0
  · have h1 := uCoord_dist_ge_one hij
    rw [show uCoord i - uCoord j = w by linear_combination heq] at h1
    linarith [(hGauge_props j).2.1]

lemma circleLoop_isPathIn (j : Fin 9) {r : ℝ} (hr0 : 0 < r) (hrr : r < rFuchs j) :
    IsPathIn uSet (circleLoop (uPt j) r) := by
  have hcont : Continuous (circleLoop (uPt j) r) :=
    (continuous_localChart (uPt j)).comp (continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
  have hn : ∀ t : ℝ, ‖(r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))‖ = r := fun t => by
    rw [norm_mul, show 2 * Real.pi * Complex.I * (t : ℂ) =
      (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
  exact ⟨hcont.continuousOn, fun t _ => punctDisk_fuchs_sub j
    ⟨_, ⟨by rw [hn]; exact hr0, by rw [hn]; exact hrr⟩, rfl⟩⟩

lemma circleLoop_monodromy (j : Fin 9) {r : ℝ} (hr0 : 0 < r) (hrr : r < rFuchs j) (C : GL3)
    (hh₀ : (r : ℂ) ≠ 0) (hc₀ : (((r ^ (1 / 3 : ℝ) : ℝ) : ℂ)) ^ 3 = (r : ℂ))
    (hhr : ‖(r : ℂ)‖ < rFuchs j) :
    ContAlong uSet (circleLoop (uPt j) r)
      (chartRow (fuchsFundChart j hh₀ hc₀ hhr) C :
        Filter.Germ (nhds (circleLoop (uPt j) r 0)) Vec3)
      (chartRow (fuchsFundChart j hh₀ hc₀ hhr) (eUnit j * C) :
        Filter.Germ (nhds (circleLoop (uPt j) r 0)) Vec3) := by
  let h₀ : ℂ := (r : ℂ)
  let c₀ : ℂ := ((r ^ (1 / 3 : ℝ) : ℝ) : ℂ)
  let K := fuchsFundChart j hh₀ hc₀ hhr
  let hfn : ℝ → ℂ := fun t => (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))
  let cfn : ℝ → ℂ := fun t => c₀ * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) / 3)
  have hhfn_norm : ∀ t : ℝ, ‖hfn t‖ = r := fun t => by
    dsimp [hfn]
    rw [norm_mul, show 2 * Real.pi * Complex.I * (t : ℂ) =
      (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
  have hhfn_ne : ∀ t : ℝ, hfn t ≠ 0 := fun t => norm_pos_iff.mp ((hhfn_norm t).symm ▸ hr0)
  have hcfn_cub : ∀ t : ℝ, (cfn t) ^ 3 = hfn t := fun t => by
    dsimp [cfn, hfn]; rw [mul_pow, hc₀, ← Complex.exp_nat_mul]; congr 2; ring
  have hhfn_lt : ∀ t : ℝ, ‖hfn t‖ < rFuchs j := fun t => (hhfn_norm t).symm ▸ hrr
  let Kt : ℝ → FundChart := fun t => fuchsFundChart j (hhfn_ne t) (hcfn_cub t) (hhfn_lt t)
  let γ := circleLoop (uPt j) r
  have hcir := circleLoop_isPathIn j hr0 hrr
  let ρ : ℝ := min (r / 2) ((rFuchs j - r) / 2)
  have hρ : 0 < ρ := lt_min (half_pos hr0) (half_pos (sub_pos.mpr hrr))
  have hsame : ∀ s t : ℝ, |s - t| < 1 / 8 → ‖hfn s - hfn t‖ < ρ / 2 →
      (chartRow (Kt s) C : Filter.Germ (nhds (γ s)) Vec3) =
      (chartRow (Kt t) C : Filter.Germ (nhds (γ s)) Vec3) := by
    intro s t hst hdist
    refine Filter.Germ.coe_eq.mpr ?_
    let W := (fun z : ℂ => (z : CP1)) '' Metric.ball (uCoord j + hfn s) (ρ / 2)
    refine Filter.mem_of_superset ((isOpen_coe_image Metric.isOpen_ball).mem_nhds
      ⟨uCoord j + hfn s, mem_ball_self (half_pos hρ), rfl⟩) ?_
    rintro _ ⟨z, hz, rfl⟩
    have hzs : z ∈ Metric.ball (uCoord j + hfn s) ρ :=
      Metric.ball_subset_ball (half_le_self hρ.le) hz
    have hzt : z ∈ Metric.ball (uCoord j + hfn t) ρ := by
      rw [mem_ball, dist_eq_norm] at hz ⊢
      have hle : ‖z - (uCoord j + hfn t)‖ ≤ ‖z - (uCoord j + hfn s)‖ + ‖hfn s - hfn t‖ := by
        simpa [show (z - (uCoord j + hfn s)) + (hfn s - hfn t) = z - (uCoord j + hfn t) by ring]
          using norm_add_le (z - (uCoord j + hfn s)) (hfn s - hfn t)
      linarith
    have hms : (z : CP1) ∈ (Kt s).V := ⟨z, by simpa [hhfn_norm, ρ] using hzs, rfl⟩
    have hmt : (z : CP1) ∈ (Kt t).V := ⟨z, by simpa [hhfn_norm, ρ] using hzt, rfl⟩
    change chartRow (Kt s) C (z : CP1) = chartRow (Kt t) C (z : CP1)
    rw [chartRow_coe (Kt s) C hms, chartRow_coe (Kt t) C hmt]
    suffices hmeq : (Kt s).mat z = (Kt t).mat z by rw [hmeq]
    apply Units.ext
    have hsp_s := (fuchsFund_spec j (hhfn_ne s) (hcfn_cub s)
      (by rw [hhfn_norm]; exact min_le_left _ _)
      (by rw [hhfn_norm]; linarith [min_le_right (r / 2) ((rFuchs j - r) / 2)]) z hzs).1
    have hsp_t := (fuchsFund_spec j (hhfn_ne t) (hcfn_cub t)
      (by rw [hhfn_norm]; exact min_le_left _ _)
      (by rw [hhfn_norm]; linarith [min_le_right (r / 2) ((rFuchs j - r) / 2)]) z hzt).1
    change (fuchsFund j (hfn s) (cfn s) z).1 = (fuchsFund j (hfn t) (cfn t) z).1
    rw [hsp_s, hsp_t]
    let h := z - uCoord j
    suffices hlc : localCbrt (hfn s) (cfn s) h = localCbrt (hfn t) (cfn t) h by
      change hGauge j h * (localCbrt (hfn s) (cfn s) h • PMat j +
        (localCbrt (hfn s) (cfn s) h ^ 2) • QMat j) = _
      rw [hlc]
    have hlog_st : Complex.log (hfn s * (hfn t)⁻¹) =
        2 * Real.pi * Complex.I * ((s - t : ℝ) : ℂ) := by
      have hrat : hfn s * (hfn t)⁻¹ =
          Complex.exp (2 * Real.pi * Complex.I * ((s - t : ℝ) : ℂ)) := by
        dsimp [hfn]; rw [_root_.mul_inv_rev, ← Complex.exp_neg]
        calc (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (s : ℂ)) *
              (Complex.exp (-(2 * Real.pi * Complex.I * (t : ℂ))) * (r : ℂ)⁻¹)
            = ((r : ℂ) * (r : ℂ)⁻¹) * (Complex.exp (2 * Real.pi * Complex.I * (s : ℂ)) *
                Complex.exp (-(2 * Real.pi * Complex.I * (t : ℂ)))) := by ring
          _ = Complex.exp (2 * Real.pi * Complex.I * ((s - t : ℝ) : ℂ)) := by
              rw [mul_inv_cancel₀ hh₀, one_mul, ← Complex.exp_add]; congr 1; push_cast; ring
      have him : (2 * Real.pi * Complex.I * ((s - t : ℝ) : ℂ)).im = 2 * Real.pi * (s - t) := by
        rw [show 2 * Real.pi * Complex.I * ((s - t : ℝ) : ℂ) =
          (((2 * Real.pi * (s - t) : ℝ) : ℂ) * Complex.I) by push_cast; ring]
        simp
      rw [hrat]
      exact Complex.log_exp (by rw [him]; nlinarith [(abs_lt.mp hst).1, Real.pi_pos])
        (by rw [him]; nlinarith [(abs_lt.mp hst).2, Real.pi_pos])
    have hbs : h ∈ Metric.ball (hfn s) (‖hfn s‖ / 2) := by
      rw [hhfn_norm, mem_ball, dist_eq_norm]
      have hd : ‖h - hfn s‖ < ρ / 2 := by
        rw [mem_ball, dist_eq_norm] at hz
        simpa [h, show z - uCoord j - hfn s = z - (uCoord j + hfn s) by ring] using hz
      linarith [min_le_left (r / 2) ((rFuchs j - r) / 2)]
    have harg1 : |Complex.arg (h * (hfn s)⁻¹)| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (div_re_pos (hhfn_ne s) hbs))
    have harg2 : Complex.arg (hfn s * (hfn t)⁻¹) = 2 * Real.pi * (s - t) := by
      have := congrArg Complex.im hlog_st
      rw [Complex.log_im] at this
      simpa [show 2 * Real.pi * Complex.I * ((s - t : ℝ) : ℂ) =
        (((2 * Real.pi * (s - t) : ℝ) : ℂ) * Complex.I) by push_cast; ring] using this
    have hexp : Complex.exp (Complex.log (h * (hfn s)⁻¹) + Complex.log (hfn s * (hfn t)⁻¹)) =
        h * (hfn t)⁻¹ := by
      have hh_ne : h ≠ 0 := (localCbrt_props (hhfn_ne s) (hcfn_cub s) hbs).1
      rw [Complex.exp_add, Complex.exp_log (mul_ne_zero hh_ne (inv_ne_zero (hhfn_ne s))),
        Complex.exp_log (mul_ne_zero (hhfn_ne s) (inv_ne_zero (hhfn_ne t)))]
      field_simp [hhfn_ne s, hhfn_ne t]
    have hlog_add : Complex.log (h * (hfn t)⁻¹) =
        Complex.log (h * (hfn s)⁻¹) + Complex.log (hfn s * (hfn t)⁻¹) := by
      conv_lhs => rw [← hexp]
      exact Complex.log_exp
        (by simp only [Complex.add_im, Complex.log_im, harg2]
            nlinarith [(abs_lt.mp harg1).1, (abs_lt.mp hst).1, Real.pi_pos])
        (by simp only [Complex.add_im, Complex.log_im, harg2]
            nlinarith [(abs_lt.mp harg1).2, (abs_lt.mp hst).2, Real.pi_pos])
    dsimp only [localCbrt, cfn]
    rw [hlog_add, hlog_st, mul_add, Complex.exp_add]
    calc c₀ * Complex.exp (2 * Real.pi * Complex.I * (s : ℂ) / 3) *
          Complex.exp (1 / 3 * Complex.log (h * (hfn s)⁻¹))
        = c₀ * (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) / 3) *
            Complex.exp (1 / 3 * (2 * Real.pi * Complex.I * ((s - t : ℝ) : ℂ)))) *
          Complex.exp (1 / 3 * Complex.log (h * (hfn s)⁻¹)) := by
            rw [← Complex.exp_add]; congr 3; push_cast; ring
      _ = _ := by ring
  let G : (t : ℝ) → Filter.Germ (nhds (γ t)) Vec3 :=
    fun t => (chartRow (Kt t) C : Filter.Germ (nhds (γ t)) Vec3)
  have h10 : γ 1 = γ 0 := by simp [γ, circleLoop, Complex.exp_two_pi_mul_I]
  have hG0 : G 0 = (chartRow K C : Filter.Germ (nhds (γ 0)) Vec3) := by
    have hh0 : hfn 0 = h₀ := by simp [hfn, h₀]
    have hc0 : cfn 0 = c₀ := by simp [cfn]
    have hK0 : Kt 0 = K :=
      (fun (a b : ℂ) (ea : a = h₀) (eb : b = c₀) (p1 : a ≠ 0) (p2 : b ^ 3 = a)
        (p3 : ‖a‖ < rFuchs j) => by cases ea; cases eb; rfl :
        ∀ (a b : ℂ) (ea : a = h₀) (eb : b = c₀) (p1 : a ≠ 0) (p2 : b ^ 3 = a)
          (p3 : ‖a‖ < rFuchs j),
          fuchsFundChart j p1 p2 p3 = fuchsFundChart j hh₀ hc₀ hhr)
        (hfn 0) (cfn 0) hh0 hc0 (hhfn_ne 0) (hcfn_cub 0) (hhfn_lt 0)
    dsimp only [G]; rw [hK0]
  have hG1 : G 1 = h10.symm ▸ (chartRow K (eUnit j * C) : Filter.Germ (nhds (γ 0)) Vec3) := by
    rw [germ_cast_eq]
    refine Filter.Germ.coe_eq.mpr ?_
    have hh1 : hfn 1 = h₀ := by simp [hfn, h₀, Complex.exp_two_pi_mul_I]
    have hc1 : cfn 1 = omega3 * c₀ := by
      dsimp [cfn, omega3]; rw [mul_comm]; congr 2; ring
    have hn0 : ‖h₀‖ = r := by dsimp [h₀]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    refine Filter.mem_of_superset ((isOpen_coe_image Metric.isOpen_ball).mem_nhds
      ⟨uCoord j + h₀, mem_ball_self hρ, show ((uCoord j + h₀ : ℂ) : CP1) = γ 1 by
        change _ = ((uCoord j + hfn 1 : ℂ) : CP1); rw [hh1]⟩) ?_
    rintro _ ⟨z, hz, rfl⟩
    have hm1 : (z : CP1) ∈ (Kt 1).V :=
      ⟨z, by
        change z ∈ Metric.ball (uCoord j + hfn 1) (min (‖hfn 1‖ / 2) ((rFuchs j - ‖hfn 1‖) / 2))
        rwa [hh1, hn0], rfl⟩
    have hm0 : (z : CP1) ∈ K.V :=
      ⟨z, by
        change z ∈ Metric.ball (uCoord j + h₀) (min (‖h₀‖ / 2) ((rFuchs j - ‖h₀‖) / 2))
        rwa [hn0], rfl⟩
    change chartRow (Kt 1) C (z : CP1) = chartRow K (eUnit j * C) (z : CP1)
    rw [chartRow_coe (Kt 1) C hm1, chartRow_coe K (eUnit j * C) hm0, ← mul_assoc]
    suffices hmeq : (Kt 1).mat z = K.mat z * eUnit j by rw [hmeq]
    apply Units.ext
    have hs1 := (fuchsFund_spec j (hhfn_ne 1) (hcfn_cub 1)
      (by rw [hhfn_norm]; exact min_le_left _ _)
      (by rw [hhfn_norm]; linarith [min_le_right (r / 2) ((rFuchs j - r) / 2)]) z (hh1.symm ▸ hz)).1
    have hs0 := (fuchsFund_spec j hh₀ hc₀ (by rw [hn0]; exact min_le_left _ _)
      (by rw [hn0]; linarith [min_le_right (r / 2) ((rFuchs j - r) / 2)]) z hz).1
    change (fuchsFund j (hfn 1) (cfn 1) z).1 = (fuchsFund j h₀ c₀ z).1 * eMat j
    rw [hs1, hs0, Matrix.mul_assoc, eMat, diagPQ_mul]
    have hlc : localCbrt (hfn 1) (cfn 1) (z - uCoord j) =
        omega3 * localCbrt h₀ c₀ (z - uCoord j) := by simp only [localCbrt, hh1, hc1, mul_assoc]
    rw [hlc, mul_comm omega3, show (localCbrt h₀ c₀ (z - uCoord j) * omega3) ^ 2 =
      localCbrt h₀ c₀ (z - uCoord j) ^ 2 * omega3 ^ 2 by ring]
  refine ⟨rfl, h10, hcir, G, hG0, hG1, fun t ht => ?_⟩
  have hct : ContinuousAt hfn t := (continuous_const.mul (Complex.continuous_exp.comp
    (continuous_const.mul Complex.continuous_ofReal))).continuousAt
  rcases Metric.continuousAt_iff.mp hct (ρ / 2) (half_pos hρ) with ⟨δ₁, hδ₁, h₁s⟩
  rcases Metric.mem_nhdsWithin_iff.mp ((hcir.1 t ht).eventually
    ((Kt t).isOpen_V.mem_nhds (mem_fuchsFundChart j (hhfn_ne t) (hcfn_cub t) (hhfn_lt t))))
    with ⟨δ₂, hδ₂, h₂s⟩
  refine ⟨(Kt t).V, chartRow (Kt t) C, chartRow_holo (Kt t) C, (Kt t).sub_U,
    min (1 / 8) (min δ₁ δ₂), lt_min (by norm_num) (lt_min hδ₁ hδ₂), fun s hsi hst =>
    ⟨h₂s ⟨by simpa [Real.dist_eq] using
        lt_of_lt_of_le hst ((min_le_right _ _).trans (min_le_right _ _)), hsi⟩,
     hsame s t (lt_of_lt_of_le hst (min_le_left _ _))
       (by
         have hd1 : s ∈ Metric.ball t δ₁ := by
           rw [mem_ball, Real.dist_eq]
           exact lt_of_lt_of_le hst ((min_le_right _ _).trans (min_le_left _ _))
         have hd2 : dist (hfn s) (hfn t) < ρ / 2 := h₁s hd1
         rwa [dist_eq_norm] at hd2)⟩⟩

noncomputable def upperPath (z₁ : ℂ) (t : ℝ) : CP1 :=
  (((if t ≤ 1 / 3 then (5 : ℂ) + ((3 * t : ℝ) : ℂ) * Complex.I
     else if t ≤ 2 / 3 then
       ((2 - 3 * t : ℝ) : ℂ) * (5 + Complex.I) + ((3 * t - 1 : ℝ) : ℂ) * (z₁ + Complex.I)
     else z₁ + ((3 - 3 * t : ℝ) : ℂ) * Complex.I) : ℂ) : CP1)

lemma basepoint_ne_u (j : Fin 9) : (5 : ℂ) ≠ uCoord j := fun h => by
  have := uCoord_norm_le j; rw [← h] at this; norm_num at this

lemma upperPath_props (j : Fin 9) {r : ℝ} (hr0 : 0 < r) (hrr : r < rFuchs j) :
    IsPathIn uSet (upperPath (uCoord j + (r : ℂ))) ∧
    upperPath (uCoord j + (r : ℂ)) 0 = ((5 : ℂ) : CP1) ∧
    upperPath (uCoord j + (r : ℂ)) 1 = circleLoop (uPt j) r 0 := by
  let z₁ : ℂ := uCoord j + (r : ℂ)
  have hz₁_im : z₁.im = 0 := by simp [z₁, uCoord]
  have hz₁_u : (z₁ : CP1) ∈ uSet := punctDisk_fuchs_sub j ⟨(r : ℂ),
    ⟨by simp [ne_of_gt hr0],
     by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]; exact hrr⟩, rfl⟩
  have h5_u : ((5 : ℂ) : CP1) ∈ uSet := fun ⟨i, hi⟩ =>
    basepoint_ne_u i (OnePoint.coe_injective hi).symm
  let f : ℝ → ℂ := fun t =>
    if t ≤ 1 / 3 then (5 : ℂ) + ((3 * t : ℝ) : ℂ) * Complex.I
    else if t ≤ 2 / 3 then
      ((2 - 3 * t : ℝ) : ℂ) * (5 + Complex.I) + ((3 * t - 1 : ℝ) : ℂ) * (z₁ + Complex.I)
    else z₁ + ((3 - 3 * t : ℝ) : ℂ) * Complex.I
  have h23 : Continuous (fun t : ℝ => if t ≤ 2 / 3 then
      ((2 - 3 * t : ℝ) : ℂ) * (5 + Complex.I) + ((3 * t - 1 : ℝ) : ℂ) * (z₁ + Complex.I)
      else z₁ + ((3 - 3 * t : ℝ) : ℂ) * Complex.I) :=
    Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
      (fun t ht => by subst ht; norm_num)
  have hf_cont : Continuous f :=
    Continuous.if_le (by fun_prop) h23 continuous_id continuous_const
      (fun t ht => by subst ht; rw [if_pos (by norm_num)]; norm_num)
  refine ⟨⟨(OnePoint.continuous_coe.comp hf_cont).continuousOn, fun t ht => ?_⟩, ?_, ?_⟩
  · change ((f t : ℂ) : CP1) ∈ uSet
    by_cases ht0 : t = 0
    · subst ht0; simpa [f] using h5_u
    · by_cases ht1 : t = 1
      · subst ht1; rwa [show f 1 = z₁ by dsimp [f]; norm_num]
      · have him : 0 < (f t).im := by
          dsimp [f]; split_ifs with c1 c2
          · simp; linarith [lt_of_le_of_ne ht.1 (Ne.symm ht0)]
          · simp [hz₁_im]
          · simp [hz₁_im]; linarith [lt_of_le_of_ne ht.2 ht1]
        rintro ⟨i, hi⟩
        have heq := congrArg Complex.im (OnePoint.coe_injective hi)
        simp [uCoord] at heq; linarith
  · simp [upperPath]
  · simp [upperPath, circleLoop, uPt, localChart_coe]; norm_num

theorem main_proof :
    ∃ (k n : ℕ) (u : Fin n → CP1) (A : Fin n → Matrix.GeneralLinearGroup (Fin k) ℂ)
      (p₀ : CP1) (g₀ : Filter.Germ (nhds p₀) (Fin k → ℂ)),
      1 ≤ k ∧ 1 ≤ n ∧ Function.Injective u ∧ g₀ ≠ 0 ∧
      IsMultivaluedHolomorphicWithMonodromies u A p₀ g₀ ∧
      (∀ j : Fin n, A j ^ 3 = 1) ∧
      HasLittleONearPunctures u p₀ g₀ := by
  rcases exists_finite_fundamental 5 basepoint_ne_u with ⟨rB, FB, hrB, hnoB, hFB0, hFBd, hGBd⟩
  let KB : FundChart := finite_fundChart 5 rB FB hnoB hFBd hGBd
  let p₀ : CP1 := ((5 : ℂ) : CP1)
  have hp₀KB : p₀ ∈ KB.V := ⟨5, mem_ball_self hrB, rfl⟩
  let g₀ : Filter.Germ (nhds p₀) Vec3 := (chartRow KB 1 : Filter.Germ (nhds p₀) Vec3)
  have hg₀_eq : g₀ = (KB.row0 : Filter.Germ (nhds p₀) Vec3) := by
    change (chartRow KB 1 : Filter.Germ (nhds p₀) Vec3) = _
    congr 1; ext q i; simp [chartRow, glTranspose]
  have hg₀_ne : g₀ ≠ 0 := fun h0 => by
    have hev := congrFun (congrArg germEval h0) 0
    have hval : germEval g₀ 0 = 1 := by
      change chartRow KB 1 p₀ 0 = 1; rw [chartRow_coe KB 1 hp₀KB, mul_one]
      change (FB 5).1 0 0 = 1; rw [hFB0]; rfl
    exact one_ne_zero (hval.symm.trans hev)
  have hlollipop : ∀ (j : Fin 9) {r : ℝ} (hr0 : 0 < r) (hrr : r < rFuchs j)
      (α : ℝ → CP1) (hα : IsPathIn uSet α) (hα0 : α 0 = p₀)
      (hα1 : α 1 = circleLoop (uPt j) r 0),
      ∃ D : GL3, ContAlong uSet (lollipopLoop α (uPt j) r) g₀
        (germAct (D * glTranspose (eUnit j) * D⁻¹) g₀) := by
    intro j r hr0 hrr α hα hα0 hα1
    have hh₀ : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr0)
    have hc₀ : (((r ^ (1 / 3 : ℝ) : ℝ) : ℂ)) ^ 3 = (r : ℂ) := by
      rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le]; norm_num
    have hhr : ‖(r : ℂ)‖ < rFuchs j := by
      rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    let Kj := fuchsFundChart j hh₀ hc₀ hhr
    have h1mem : α 1 ∈ Kj.V := by
      rw [hα1, show circleLoop (uPt j) r 0 = ((uCoord j + (r : ℂ) : ℂ) : CP1) by
        simp [circleLoop, uPt, localChart_coe]]
      exact mem_fuchsFundChart j hh₀ hc₀ hhr
    rcases continue_between_charts KB Kj hα (hα0.symm ▸ hp₀KB) h1mem 1 with ⟨Cα, hca1⟩
    have hca1' : ContAlong uSet α g₀
        (chartRow Kj Cα : Filter.Germ (nhds (circleLoop (uPt j) r 0)) Vec3) := by
      rcases hca1 with ⟨_, _, hp, G, hG0, hG1, hloc⟩
      exact ⟨hα0, hα1, hp, G, hG0.trans (germ_cast_eq hα0.symm _).symm,
        hG1.trans (germ_cast_eq hα1.symm _).symm, hloc⟩
    have hca2 := circleLoop_monodromy j hr0 hrr Cα hh₀ hc₀ hhr
    let M : GL3 := glTranspose (Cα⁻¹ * eUnit j * Cα)
    have hca3 := contAlong_germAct M (contAlong_symm hca1')
    have hact_Kj : germAct M (chartRow Kj Cα : Filter.Germ (nhds (circleLoop (uPt j) r 0)) Vec3) =
        (chartRow Kj (eUnit j * Cα) : Filter.Germ (nhds (circleLoop (uPt j) r 0)) Vec3) := by
      rw [chartRow_one_act Kj Cα, chartRow_one_act Kj (eUnit j * Cα), germAct_mul]
      have hM : M * glTranspose Cα = glTranspose (eUnit j * Cα) := by
        dsimp [M]; rw [← glTranspose_mul]; congr 1; group
      rw [hM]
    rw [hact_Kj] at hca3
    have hlol := contAlong_lollipop hα hα0 hα1 (circleLoop_isPathIn j hr0 hrr) hca1' hca2 hca3
    have hMeq : M = glTranspose Cα * glTranspose (eUnit j) * (glTranspose Cα)⁻¹ := by
      dsimp [M]; rw [glTranspose_mul, glTranspose_mul, glTranspose_inv, mul_assoc]
    exact ⟨glTranspose Cα, hMeq ▸ hlol⟩
  have hA_ex : ∀ j : Fin 9, ∃ Aj : GL3,
      (∃ D : GL3, Aj = D * glTranspose (eUnit j) * D⁻¹) ∧
      ContAlong uSet (lollipopLoop (upperPath (uCoord j + ((rFuchs j / 2 : ℝ) : ℂ)))
        (uPt j) (rFuchs j / 2)) g₀ (germAct Aj g₀) := fun j => by
    have hrj := (hGauge_props j).1
    have hup := upperPath_props j (half_pos hrj) (half_lt_self hrj)
    rcases hlollipop j (half_pos hrj) (half_lt_self hrj) _ hup.1 hup.2.1 hup.2.2 with ⟨D, hD⟩
    exact ⟨D * glTranspose (eUnit j) * D⁻¹, ⟨D, rfl⟩, hD⟩
  choose A hA_conj hA_cont using hA_ex
  refine ⟨3, 9, uPt, A, p₀, g₀, by omega, by omega, uPt_injective, hg₀_ne,
    ⟨KB.sub_U hp₀KB, ⟨KB.V, chartRow KB 1, chartRow_holo KB 1, hp₀KB, rfl⟩, ?_, ?_, ?_⟩,
    ?_, ?_⟩
  · intro γ hγ hγ0
    rcases chartAt_U (γ 1) (hγ.2 1 ⟨zero_le_one, le_rfl⟩) with ⟨K₁, h1K⟩
    rcases continue_between_charts KB K₁ hγ (hγ0.symm ▸ hp₀KB) h1K 1 with ⟨C₁, hca⟩
    rcases hca with ⟨_, _, hp, G, hG0, hG1, hloc⟩
    exact ⟨(chartRow K₁ C₁ : Filter.Germ (nhds (γ 1)) Vec3),
      hγ0, rfl, hp, G, hG0.trans (germ_cast_eq hγ0.symm _).symm, hG1, hloc⟩
  · intro γ hγ hγ0 hγ1
    rcases continue_between_charts KB KB hγ (hγ0.symm ▸ hp₀KB) (hγ1.symm ▸ hp₀KB) 1
      with ⟨C₁, hca⟩
    rcases hca with ⟨_, _, hp, G, hG0, hG1, hloc⟩
    refine ⟨glTranspose C₁, hγ0, hγ1, hp, G, hG0.trans (germ_cast_eq hγ0.symm _).symm, ?_, hloc⟩
    rw [hG1, hg₀_eq, ← chartRow_one_act KB C₁ p₀]; exact (germ_cast_eq hγ1.symm _).symm
  · intro j
    have hrj := (hGauge_props j).1
    have hup := upperPath_props j (half_pos hrj) (half_lt_self hrj)
    refine ⟨rFuchs j, hrj, punctDisk_fuchs_sub j,
      ⟨rFuchs j / 2, ⟨half_pos hrj, half_lt_self hrj⟩, _, hup.1, hup.2.1, hup.2.2, hA_cont j⟩,
      fun r hr α hα hα0 hα1 => ?_⟩
    rcases hA_conj j with ⟨D₀, hD₀⟩
    rcases hlollipop j hr.1 hr.2 α hα hα0 hα1 with ⟨D, hD⟩
    refine ⟨D * D₀⁻¹, ?_⟩
    rwa [show (D * D₀⁻¹) * A j * (D * D₀⁻¹)⁻¹ = D * glTranspose (eUnit j) * D⁻¹ by
      rw [hD₀]; group]
  · intro j
    rcases hA_conj j with ⟨D, hAD⟩; rw [hAD]
    calc (D * glTranspose (eUnit j) * D⁻¹) ^ 3
        = D * (glTranspose (eUnit j) ^ 3) * D⁻¹ := by simp [pow_succ, mul_assoc]
      _ = D * glTranspose (eUnit j ^ 3) * D⁻¹ := by rw [glTranspose_pow]
      _ = 1 := by rw [eUnit_cubed, glTranspose_one]; group
  · intro j
    refine ⟨rFuchs j, (hGauge_props j).1, punctDisk_fuchs_sub j,
      fun α g₁ hca_α hα1_pd ε hε => ?_⟩
    rcases hca_α with ⟨hα0, _, hα_ac⟩
    rcases hα1_pd with ⟨h₁, ⟨hh₁0, hh₁r⟩, hh₁_eq⟩
    have hh₁_ne : h₁ ≠ 0 := norm_pos_iff.mp hh₁0
    rcases exists_cbrt h₁ with ⟨c₁, hc₁⟩
    let K₁ := fuchsFundChart j hh₁_ne hc₁ hh₁r
    have hα1_K : α 1 ∈ K₁.V := hh₁_eq ▸ mem_fuchsFundChart j hh₁_ne hc₁ hh₁r
    rcases continue_between_charts KB K₁ hα_ac.1 (hα0.symm ▸ hp₀KB) hα1_K 1 with ⟨D₁, hca1⟩
    have hca1' : ContAlong uSet α g₀ (chartRow K₁ D₁ : Filter.Germ (nhds (α 1)) Vec3) := by
      rcases hca1 with ⟨_, _, hp, G, hG0, hG1, hloc⟩
      exact ⟨hα0, rfl, hp, G, hG0.trans (germ_cast_eq hα0.symm _).symm, hG1, hloc⟩
    have hg₁_eq : g₁ = (chartRow K₁ D₁ : Filter.Germ (nhds (α 1)) Vec3) :=
      contAlong_unique ⟨hα0, rfl, hα_ac⟩ hca1'
    let B_sheet : ℝ := 1 + ∑ e : Fin 3, matNorm (eUnit j ^ (e.1 : ℕ) * D₁).1
    have hBs_pos : 0 < B_sheet := lt_of_lt_of_le zero_lt_one
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => matNorm_nonneg _))
    let M_const : ℝ := 1 + 4 * (matNorm (PMat j) + matNorm (QMat j)) * B_sheet
    have hBs_nn : 0 ≤ B_sheet :=
      add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => matNorm_nonneg _)
    have hMc_pos : 0 < M_const :=
      lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right
        (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (matNorm_nonneg _) (matNorm_nonneg _)))
          hBs_nn))
    let δ : ℝ := (ε / (2 * M_const)) ^ (3 : ℕ)
    refine ⟨δ, by positivity, fun w hw0 hwr hwδ β g₂ hβ hβ0 hβ1 hca_β => ?_⟩
    let PIdx := {hc : ℂ × ℂ // hc.1 ≠ 0 ∧ hc.2 ^ 3 = hc.1 ∧ ‖hc.1‖ < rFuchs j}
    let p_start : PIdx := ⟨(h₁, c₁), hh₁_ne, hc₁, hh₁r⟩
    have : Nonempty PIdx := ⟨p_start⟩
    let Kpj : PIdx → FundChart := fun p => fuchsFundChart j p.2.1 p.2.2.1 p.2.2.2
    obtain ⟨N, pidx, hN, hpidx⟩ := path_uniform_subdivision (fun p : PIdx => (Kpj p).V)
      (fun p => (Kpj p).isOpen_V) hβ.1 (fun t ht => by
        rcases hβ.2 t ht with ⟨h, ⟨hh0, hhr⟩, hheq⟩
        rcases exists_cbrt h with ⟨c, hc⟩
        exact ⟨⟨(h, c), norm_pos_iff.mp hh0, hc, hhr⟩,
          hheq ▸ mem_fuchsFundChart j (norm_pos_iff.mp hh0) hc hhr⟩)
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
    have hball_mem : ∀ (p : PIdx) {z : ℂ}, (z : CP1) ∈ (Kpj p).V →
        z ∈ Metric.ball (uCoord j + p.1.1)
          (min (‖p.1.1‖ / 2) ((rFuchs j - ‖p.1.1‖) / 2)) := by
      rintro p z ⟨z', hz', hze⟩; rwa [← OnePoint.coe_injective hze]
    have hstep_e : ∀ (p₁ p₂ : PIdx) {z : ℂ},
        (z : CP1) ∈ (Kpj p₁).V → (z : CP1) ∈ (Kpj p₂).V →
        ∃ e : Fin 3, ∀ C : GL3,
          (chartRow (Kpj p₁) C : Filter.Germ (nhds (z : CP1)) Vec3) =
          (chartRow (Kpj p₂) (eUnit j ^ (e.1 : ℕ) * C) : Filter.Germ (nhds (z : CP1)) Vec3) := by
      intro p₁ p₂ z hz₁ hz₂
      rcases fuchsFund_branch_ratio j p₁.2.1 p₁.2.2.1 p₂.2.1 p₂.2.2.1
        (min_le_left _ _)
        (by linarith [p₁.2.2.2, min_le_right (‖p₁.1.1‖ / 2) ((rFuchs j - ‖p₁.1.1‖) / 2)])
        (min_le_left _ _)
        (by linarith [p₂.2.2.2, min_le_right (‖p₂.1.1‖ / 2) ((rFuchs j - ‖p₂.1.1‖) / 2)])
        (hball_mem p₁ hz₁) (hball_mem p₂ hz₂) with ⟨e, he⟩
      refine ⟨e, fun C => ?_⟩
      rcases fundChart_overlap (Kpj p₁) (Kpj p₂) hz₁ hz₂
        with ⟨T, W, hWop, hzW, _, hmat, hrow⟩
      have hTe : T = eUnit j ^ (e.1 : ℕ) := by
        have hm := hmat z hzW
        change fuchsFund j p₁.1.1 p₁.1.2 z = fuchsFund j p₂.1.1 p₂.1.2 z * T at hm
        rw [← he, hm]; group
      rw [← hTe]
      exact Filter.Germ.coe_eq.mpr (Filter.mem_of_superset (hWop.mem_nhds hzW) (hrow C))
    rcases exists_cbrt w with ⟨cw, hcw⟩
    let p_end : PIdx := ⟨(w, cw), norm_pos_iff.mp hw0, hcw, hwr⟩
    have h0_s : ((uCoord j + h₁ : ℂ) : CP1) ∈ (Kpj p_start).V :=
      mem_fuchsFundChart j hh₁_ne hc₁ hh₁r
    have h0_0 : ((uCoord j + h₁ : ℂ) : CP1) ∈ (Kpj (pidx 0)).V := by
      rw [← show β 0 = ((uCoord j + h₁ : ℂ) : CP1) from hβ0.trans hh₁_eq.symm]
      simpa using hpidx 0 (by omega) 0 ⟨le_rfl, zero_le_one⟩
    rcases hstep_e p_start (pidx 0) h0_s h0_0 with ⟨e_init, he_init⟩
    have hmid_e : ∀ m : ℕ, ∃ e : Fin 3, m + 1 < N →
        ∀ C : GL3,
          (chartRow (Kpj (pidx m)) C :
            Filter.Germ (nhds (β (((m + 1 : ℕ) : ℝ) / (N : ℝ)))) Vec3) =
          (chartRow (Kpj (pidx (m + 1))) (eUnit j ^ (e.1 : ℕ) * C) :
            Filter.Germ (nhds (β (((m + 1 : ℕ) : ℝ) / (N : ℝ)))) Vec3) := fun m => by
      by_cases hm : m + 1 < N
      · rcases hβ.2 (((m + 1 : ℕ) : ℝ) / (N : ℝ))
          ⟨div_nonneg (Nat.cast_nonneg (m + 1)) hNpos.le,
            (div_le_one hNpos).mpr (by exact_mod_cast hm.le)⟩ with ⟨h, _, hhe⟩
        have hz : β (((m + 1 : ℕ) : ℝ) / (N : ℝ)) = ((uCoord j + h : ℂ) : CP1) := hhe.symm
        have hm1 : ((uCoord j + h : ℂ) : CP1) ∈ (Kpj (pidx m)).V := by
          rw [← hz]; simpa [Nat.cast_add, Nat.cast_one] using
            hpidx m (by omega) 1 ⟨zero_le_one, le_rfl⟩
        have hm2 : ((uCoord j + h : ℂ) : CP1) ∈ (Kpj (pidx (m + 1))).V := by
          rw [← hz]; simpa [Nat.cast_add, Nat.cast_one] using
            hpidx (m + 1) hm 0 ⟨le_rfl, zero_le_one⟩
        rcases hstep_e (pidx m) (pidx (m + 1)) hm1 hm2 with ⟨e, he⟩
        exact ⟨e, fun _ C => hz.symm ▸ he C⟩
      · exact ⟨0, fun h => absurd h hm⟩
    choose emid hemid using hmid_e
    let esum : ℕ → ℕ := fun m => Nat.rec e_init.1 (fun k s => (emid k).1 + s) m
    let Gpt : (m : ℕ) → Filter.Germ (nhds (β ((m : ℝ) / (N : ℝ)))) Vec3 := fun m =>
      if m < N then
        (chartRow (Kpj (pidx m)) (eUnit j ^ esum m * D₁) : Filter.Germ (nhds _) Vec3)
      else
        (chartRow (Kpj (pidx (N - 1))) (eUnit j ^ esum (N - 1) * D₁) : Filter.Germ (nhds _) Vec3)
    have hca_mid := contAlong_reparam_subinterval
      ⟨hβ.1, fun t ht => punctDisk_fuchs_sub j (hβ.2 t ht)⟩ hN Gpt fun m hm => by
      let σ : ℝ → CP1 := fun u => β (((m : ℝ) + u) / (N : ℝ))
      have hσc : ContinuousOn σ (Icc 0 1) :=
        hβ.1.comp ((continuousOn_const.add continuousOn_id).div_const _) fun u hu =>
          ⟨div_nonneg (add_nonneg (Nat.cast_nonneg m) hu.1) hNpos.le, (div_le_one hNpos).mpr
            (by have : (m : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hm
                linarith [hu.2])⟩
      have hsingle := contAlong_of_single
        (chartRow_holo (Kpj (pidx m)) (eUnit j ^ esum m * D₁))
        (Kpj (pidx m)).sub_U hσc (hpidx m hm)
      have hgm0 : Gpt m =
          (chartRow (Kpj (pidx m)) (eUnit j ^ esum m * D₁) : Filter.Germ (nhds _) Vec3) :=
        if_pos hm
      have hgm1 : Gpt (m + 1) =
          (chartRow (Kpj (pidx m)) (eUnit j ^ esum m * D₁) :
            Filter.Germ (nhds (β (((m + 1 : ℕ) : ℝ) / (N : ℝ)))) Vec3) := by
        dsimp only [Gpt]
        by_cases hm' : m + 1 < N
        · rw [if_pos hm', show eUnit j ^ esum (m + 1) * D₁ =
            eUnit j ^ (emid m).1 * (eUnit j ^ esum m * D₁) by
              change eUnit j ^ ((emid m).1 + esum m) * D₁ = _; rw [pow_add, mul_assoc]]
          exact (hemid m hm' _).symm
        · rw [if_neg hm', show m = N - 1 by omega]
      rw [hgm0, hgm1]
      rcases hsingle with ⟨_, _, hp, G, hG0, hG1, hloc⟩
      exact ⟨by dsimp [σ]; rw [add_zero], by dsimp [σ]; push_cast; rfl, hp, G,
        hG0.trans (germ_cast_eq _ _).symm, hG1.trans (germ_cast_eq _ _).symm, hloc⟩
    have h1_last : ((uCoord j + w : ℂ) : CP1) ∈ (Kpj (pidx (N - 1))).V := by
      have h1e : β 1 = ((uCoord j + w : ℂ) : CP1) := hβ1
      rw [← h1e]
      have := hpidx (N - 1) (by omega) 1 ⟨zero_le_one, le_rfl⟩
      rwa [show (((N - 1 : ℕ) : ℝ) + 1) = (N : ℝ) by exact_mod_cast Nat.sub_add_cancel hN,
        div_self hNne] at this
    have h1_end : ((uCoord j + w : ℂ) : CP1) ∈ (Kpj p_end).V :=
      mem_fuchsFundChart j (norm_pos_iff.mp hw0) hcw hwr
    rcases hstep_e (pidx (N - 1)) p_end h1_last h1_end with ⟨e_end, he_end⟩
    let Mtot : ℕ := e_end.1 + esum (N - 1)
    let efin : Fin 3 := ⟨Mtot % 3, Nat.mod_lt _ (by omega)⟩
    have hefin_eq : eUnit j ^ Mtot = eUnit j ^ (efin.1 : ℕ) := by
      conv_lhs => rw [← Nat.div_add_mod Mtot 3]
      rw [pow_add, pow_mul, eUnit_cubed, one_pow, one_mul]
    have hca_β' : ContAlong uSet β g₁
        (chartRow (Kpj p_end) (eUnit j ^ (efin.1 : ℕ) * D₁) :
          Filter.Germ (nhds (localChart (uPt j) w)) Vec3) := by
      rw [hg₁_eq]
      rcases hca_mid with ⟨a0, a1, hp, G, hG0, hG1, hloc⟩
      refine ⟨hβ0, hβ1, hp, G, ?_, ?_, hloc⟩
      · rw [hG0]; dsimp only [Gpt]; rw [if_pos (by omega)]
        have hst' : (chartRow K₁ D₁ : Filter.Germ (nhds (α 1)) Vec3) =
            (chartRow (Kpj (pidx 0)) (eUnit j ^ esum 0 * D₁) : Filter.Germ (nhds (α 1)) Vec3) := by
          rw [← hh₁_eq]; exact he_init D₁
        rw [hst', germ_cast_eq, germ_cast_eq]
      · rw [hG1]; dsimp only [Gpt]; rw [if_neg (lt_irrefl N)]
        have hed : (chartRow (Kpj (pidx (N - 1))) (eUnit j ^ esum (N - 1) * D₁) :
              Filter.Germ (nhds (localChart (uPt j) w)) Vec3) =
            (chartRow (Kpj p_end) (eUnit j ^ (efin.1 : ℕ) * D₁) :
              Filter.Germ (nhds (localChart (uPt j) w)) Vec3) := by
          rw [← hefin_eq, show eUnit j ^ Mtot * D₁ =
            eUnit j ^ e_end.1 * (eUnit j ^ esum (N - 1) * D₁) by
              dsimp [Mtot]; rw [pow_add, mul_assoc]]
          exact he_end _
        rw [← hed, germ_cast_eq, germ_cast_eq]
    rw [contAlong_unique hca_β hca_β']
    change ‖chartRow (Kpj p_end) (eUnit j ^ (efin.1 : ℕ) * D₁) ((uCoord j + w : ℂ) : CP1)‖ < ε
    rw [chartRow_coe (Kpj p_end) _ h1_end, pi_norm_lt_iff hε]
    intro i
    have hF_bd := (fuchsFund_spec j (norm_pos_iff.mp hw0) hcw
      (min_le_left _ _) (by linarith [min_le_right (‖w‖ / 2) ((rFuchs j - ‖w‖) / 2)])
      (uCoord j + w) (hball_mem p_end h1_end)).2.1
    simp only [add_sub_cancel_left] at hF_bd
    have hD_bd : matNorm (eUnit j ^ (efin.1 : ℕ) * D₁).1 ≤ B_sheet :=
      le_trans (Finset.single_le_sum (f := fun e : Fin 3 => matNorm (eUnit j ^ (e.1 : ℕ) * D₁).1)
        (fun _ _ => matNorm_nonneg _) (Finset.mem_univ efin))
        (le_add_of_nonneg_left (zero_le_one' ℝ))
    have hw13 : ‖w‖ ^ (1 / 3 : ℝ) < ε / (2 * M_const) := by
      have h1 := Real.rpow_lt_rpow (norm_nonneg w) hwδ (by norm_num : (0 : ℝ) < 1 / 3)
      have h2 : δ ^ (1 / 3 : ℝ) = ε / (2 * M_const) := by
        dsimp [δ]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      rwa [h2] at h1
    calc ‖((Kpj p_end).mat (uCoord j + w) * (eUnit j ^ (efin.1 : ℕ) * D₁)).1 0 i‖
        ≤ matNorm (((Kpj p_end).mat (uCoord j + w)).1 * (eUnit j ^ (efin.1 : ℕ) * D₁).1) :=
          entry_le_matNorm _ 0 i
      _ ≤ matNorm ((Kpj p_end).mat (uCoord j + w)).1 * matNorm (eUnit j ^ (efin.1 : ℕ) * D₁).1 :=
          matNorm_mul _ _
      _ ≤ (4 * (matNorm (PMat j) + matNorm (QMat j)) * ‖w‖ ^ (1 / 3 : ℝ)) * B_sheet :=
          mul_le_mul hF_bd hD_bd (matNorm_nonneg _) (mul_nonneg (mul_nonneg (by norm_num)
            (add_nonneg (matNorm_nonneg _) (matNorm_nonneg _))) (Real.rpow_nonneg (norm_nonneg w)
            _))
      _ = (4 * (matNorm (PMat j) + matNorm (QMat j)) * B_sheet) * ‖w‖ ^ (1 / 3 : ℝ) := by ring
      _ ≤ M_const * ‖w‖ ^ (1 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_right (by simpa only [M_const,
            add_sub_cancel_left] using sub_le_self M_const zero_le_one) (Real.rpow_nonneg
            (norm_nonneg w) _)
      _ < M_const * (ε / (2 * M_const)) := mul_lt_mul_of_pos_left hw13 hMc_pos
      _ = ε / 2 := by field_simp [ne_of_gt hMc_pos]
      _ < ε := half_lt_self hε

end MO346513Proof

theorem OMA.solution : type_of% @OMA.S_mo_346513.main :=
  MO346513Proof.main_proof
