import OMAStatements.S_mo_231663
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `mo-231663`: Linear distance lower bound for Poisson solutions on `C^{1,1}` domains

Let `Ω ⊆ ℝⁿ` (`n > 0`) be a bounded open set satisfying uniform interior and exterior ball
conditions of radius `r > 0` at every boundary point `y ∈ frontier Ω`, and let `u` be
continuous on `closure Ω`, `C²` on `Ω`, zero on `frontier Ω`, with `Δ u = -K < 0` on `Ω`.

First, any `C²` function `f` attaining a local minimum at `x₀` satisfies `0 ≤ Δ f x₀`, proved
via the 1D second-derivative test along each coordinate axis of the standard orthonormal basis.
Applying this to `u` on the compact set `closure Ω` yields `0 ≤ u` everywhere on `closure Ω`.
Applying the same minimum principle to `u - b` on any ball `Metric.ball z ρ ⊆ Ω` with the
quadratic barrier `b w = (K / (4 * n)) * (ρ ^ 2 - ‖w - z‖ ^ 2)` (which satisfies
`Δ b = -K / 2`, so `Δ (u - b) = -K / 2 < 0` on `ball z ρ`) shows `b w ≤ u w` on
`Metric.closedBall z ρ`.

Now pick `R > 0` dominating `infDist x (frontier Ω)` on `Ω`, and set
`α = min (K * r / (4 * n)) (K * r ^ 2 / (4 * n * R)) > 0`. For any `x ∈ Ω` with
`d = infDist x (frontier Ω)`:
- If `r ≤ d`, then `ball x r ⊆ Ω` (by a segment-to-frontier argument), so the barrier on
  `ball x r` gives `u x ≥ (K / (4 * n)) * r ^ 2 ≥ α * d`.
- If `d < r`, pick a closest point `y ∈ frontier Ω` with `dist x y = d`. Disjointness of
  `ball x d ⊆ Ω` and the exterior ball `ball z' r ⊆ Ωᶜ` forces `x - y` to be a positive
  multiple of `y - z'`, and disjointness of the interior ball `ball z r ⊆ Ω` and `ball z' r`
  forces `z - y = y - z'`. Hence `‖x - z‖ = r - d`, so the barrier on `ball z r` gives
  `u x ≥ (K / (4 * n)) * (r ^ 2 - (r - d) ^ 2) ≥ (K * r / (4 * n)) * d ≥ α * d`.
-/

open scoped Topology RealInnerProductSpace

private lemma nonneg_of_isLocalMin_hasDerivAt_deriv {φ : ℝ → ℝ} {c : ℝ}
    (hmin : IsLocalMin φ 0)
    (hdiff : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ φ t)
    (h2 : HasDerivAt (deriv φ) c 0) : 0 ≤ c := by
  by_contra hc
  push Not at hc
  have hd0 : deriv φ 0 = 0 := hmin.deriv_eq_zero
  have hslope : Filter.Tendsto (slope (deriv φ) 0) (𝓝[≠] (0 : ℝ)) (𝓝 c) :=
    hasDerivAt_iff_tendsto_slope.mp h2
  have hneg_ev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), slope (deriv φ) 0 t < 0 :=
    hslope.eventually (isOpen_Iio.mem_nhds hc)
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.eventually_nhds_iff.mp (hmin.and hdiff)
  obtain ⟨δ₂, hδ₂, h2'⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hneg_ev)
  let δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  let b : ℝ := δ / 2
  have hb : 0 < b := by dsimp only [b]; linarith
  have hb_lt1 : b < δ₁ := lt_of_lt_of_le (by dsimp only [b]; linarith) (min_le_left δ₁ δ₂)
  have hb_lt2 : b < δ₂ := lt_of_lt_of_le (by dsimp only [b]; linarith) (min_le_right δ₁ δ₂)
  have hcont : ContinuousOn φ (Set.Icc 0 b) := by
    intro t ht
    have ht1 : dist t 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact lt_of_le_of_lt ht.2 hb_lt1
    exact (h1 ht1).2.continuousAt.continuousWithinAt
  have hdiff_on : DifferentiableOn ℝ φ (Set.Ioo 0 b) := by
    intro t ht
    have ht1 : dist t 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1.le]
      exact lt_trans ht.2 hb_lt1
    exact (h1 ht1).2.differentiableWithinAt
  obtain ⟨s, hs, hms⟩ := exists_deriv_eq_slope φ hb hcont hdiff_on
  have hb_ge : φ 0 ≤ φ b := by
    have hb1 : dist b 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hb]
      exact hb_lt1
    exact (h1 hb1).1
  have hderiv_nonneg : 0 ≤ deriv φ s := by
    rw [hms]
    exact div_nonneg (sub_nonneg.mpr hb_ge) (sub_nonneg.mpr hb.le)
  have hs_ne : s ≠ 0 := ne_of_gt hs.1
  have hs2 : dist s 0 < δ₂ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
    exact lt_trans hs.2 hb_lt2
  have hsl : slope (deriv φ) 0 s < 0 := h2' hs2 hs_ne
  rw [slope_def_field, hd0, sub_zero, sub_zero] at hsl
  have hderiv_neg : deriv φ s < 0 := by
    have hmul := mul_lt_mul_of_pos_right hsl hs.1
    rw [div_mul_cancel₀ _ hs_ne, zero_mul] at hmul
    exact hmul
  linarith

private lemma second_deriv_nonneg_of_isLocalMin {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f x₀) (hmin : IsLocalMin f x₀) (w : EuclideanSpace ℝ (Fin n)) :
    0 ≤ iteratedFDeriv ℝ 2 f x₀ ![w, w] := by
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t => x₀ + t • w
  let φ : ℝ → ℝ := fun t => f (γ t)
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hγ0 : γ 0 = x₀ := by dsimp only [γ]; rw [zero_smul, add_zero]
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ w t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => x₀ + s • w) ((1 : ℝ) • w) t :=
      ((hasDerivAt_id t).smul_const w).const_add x₀
    rwa [one_smul] at h1
  have hφ_min : IsLocalMin φ 0 := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), f x₀ ≤ f (γ t) :=
      (hγ_cont.tendsto 0).eventually (by rwa [hγ0])
    simpa only [IsLocalMin, IsMinFilter, φ, hγ0] using h1
  have hf_ev : ∀ᶠ y in 𝓝 x₀, ContDiffAt ℝ 2 f y := hf.eventually (by simp)
  have hγ_ev : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 f (γ t) :=
    (hγ_cont.tendsto 0).eventually (by rwa [hγ0])
  have hφ_diff : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ φ t :=
    hγ_ev.mono fun t ht =>
      ((ht.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)).differentiableAt
  have hderiv_ev : ∀ᶠ t in 𝓝 (0 : ℝ), deriv φ t = fderiv ℝ f (γ t) w :=
    hγ_ev.mono fun t ht =>
      ((ht.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)).deriv
  have hf'_diff : DifferentiableAt ℝ (fderiv ℝ f) (γ 0) := by
    rw [hγ0]
    exact (hf.fderiv_right (m := 1) (by exact_mod_cast (show 1 + 1 ≤ 2 by omega))).differentiableAt
      one_ne_zero
  have h1 : HasDerivAt (fun t => fderiv ℝ f (γ t)) (fderiv ℝ (fderiv ℝ f) x₀ w) 0 := by
    have h := hf'_diff.hasFDerivAt.comp_hasDerivAt 0 (hγ_deriv 0)
    rwa [hγ0] at h
  have h2_aux : HasDerivAt (fun t => fderiv ℝ f (γ t) w) (fderiv ℝ (fderiv ℝ f) x₀ w w) 0 := by
    have h := h1.clm_apply (hasDerivAt_const (0 : ℝ) w)
    simpa only [map_zero, add_zero] using h
  have h2 : HasDerivAt (deriv φ) (fderiv ℝ (fderiv ℝ f) x₀ w w) 0 :=
    h2_aux.congr_of_eventuallyEq hderiv_ev
  rw [iteratedFDeriv_two_apply]
  exact nonneg_of_isLocalMin_hasDerivAt_deriv hφ_min hφ_diff h2

private lemma laplacian_nonneg_of_isLocalMin {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f x₀) (hmin : IsLocalMin f x₀) :
    0 ≤ Laplacian.laplacian f x₀ := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
  exact Finset.sum_nonneg fun i _ => second_deriv_nonneg_of_isLocalMin hf hmin (b i)

private lemma laplacian_norm_sq_sub {n : ℕ} (z x : EuclideanSpace ℝ (Fin n)) :
    Laplacian.laplacian (fun w : EuclideanSpace ℝ (Fin n) => ‖w - z‖ ^ 2) x = 2 * (n : ℝ) := by
  let E := EuclideanSpace ℝ (Fin n)
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hfderiv_eq :
      fderiv ℝ (fun w : E => ‖w - z‖ ^ 2) = fun y : E => (2 : ℝ) • innerSL ℝ (y - z) := by
    ext1 y
    ext v
    have h1 := ((hasFDerivAt_id y).sub_const z).norm_sq
    change fderiv ℝ (fun x : E => ‖id x - z‖ ^ 2) y v = _
    rw [h1.fderiv]
    simp [nsmul_eq_mul]
  have hfderiv2 : HasFDerivAt (fun y : E => (2 : ℝ) • innerSL ℝ (y - z))
      ((2 : ℝ) • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)) x := by
    have hL : HasFDerivAt (fun y : E => ((2 : ℝ) • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)) (y - z))
        (((2 : ℝ) • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)).comp (ContinuousLinearMap.id ℝ E)) x :=
      ((2 : ℝ) • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).sub_const z)
    rw [ContinuousLinearMap.comp_id] at hL
    exact hL
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  have hterm : ∀ i : Fin n,
      iteratedFDeriv ℝ 2 (fun w : E => ‖w - z‖ ^ 2) x ![b i, b i] = 2 := by
    intro i
    rw [iteratedFDeriv_two_apply, hfderiv_eq, hfderiv2.fderiv]
    change (2 : ℝ) * inner ℝ (b i) (b i) = 2
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
  calc
    ∑ i : Fin n, iteratedFDeriv ℝ 2 (fun w : E => ‖w - z‖ ^ 2) x ![b i, b i]
      = ∑ _i : Fin n, (2 : ℝ) := Finset.sum_congr rfl fun i _ => hterm i
    _ = 2 * (n : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

private lemma laplacian_barrier {n : ℕ} (hn : 0 < n) (K ρ : ℝ)
    (z x : EuclideanSpace ℝ (Fin n)) :
    Laplacian.laplacian ((fun w : EuclideanSpace ℝ (Fin n) =>
      (K / (4 * (n : ℝ))) * (ρ ^ 2 - ‖w - z‖ ^ 2)) : EuclideanSpace ℝ (Fin n) → ℝ) x =
      -(K / 2) := by
  let E := EuclideanSpace ℝ (Fin n)
  let c : ℝ := K / (4 * (n : ℝ))
  let g₁ : E → ℝ := fun _ => ρ ^ 2
  let g₂ : E → ℝ := fun w => ‖w - z‖ ^ 2
  have hg₁_cd : ContDiffAt ℝ 2 g₁ x := contDiffAt_const
  have hg₂_cd : ContDiffAt ℝ 2 g₂ x :=
    ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contDiffAt
  have heq : (fun w : E => c * (ρ ^ 2 - ‖w - z‖ ^ 2)) = c • (g₁ - g₂) := by
    ext w
    rfl
  have hsub_cd : ContDiffAt ℝ 2 (g₁ - g₂) x := hg₁_cd.sub hg₂_cd
  change Laplacian.laplacian (fun w : E => c * (ρ ^ 2 - ‖w - z‖ ^ 2)) x = -(K / 2)
  rw [heq, InnerProductSpace.laplacian_smul c hsub_cd,
    ContDiffAt.laplacian_sub hg₁_cd hg₂_cd]
  have h1 : Laplacian.laplacian g₁ x = 0 := by
    dsimp only [g₁]
    rw [InnerProductSpace.laplacian_const]
    rfl
  have h2 : Laplacian.laplacian g₂ x = 2 * (n : ℝ) := laplacian_norm_sq_sub z x
  rw [h1, h2, smul_eq_mul]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn)
  dsimp only [c]
  field_simp [hn_ne]
  ring

private lemma exists_frontier_on_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} (hΩ : IsOpen Ω) {x w : E} (hx : x ∈ Ω) (hw : w ∉ Ω) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, x + t • (w - x) ∈ frontier Ω := by
  let γ : ℝ → E := fun t => x + t • (w - x)
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  let S : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ γ ⁻¹' Ωᶜ
  have hS_closed : IsClosed S := isClosed_Icc.inter (hΩ.isClosed_compl.preimage hγ_cont)
  have h1_mem : (1 : ℝ) ∈ S := by
    refine ⟨⟨zero_le_one, le_refl 1⟩, ?_⟩
    change γ 1 ∉ Ω
    have hγ1 : γ 1 = w := by dsimp only [γ]; rw [one_smul, add_sub_cancel]
    rwa [hγ1]
  have hS_ne : S.Nonempty := ⟨1, h1_mem⟩
  have hS_bdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
  let t₀ : ℝ := sInf S
  have ht₀_mem : t₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ht₀_pos : 0 < t₀ := by
    rcases eq_or_lt_of_le ht₀_mem.1.1 with h0 | hpos
    · exfalso
      have hγ0 : γ t₀ = x := by dsimp only [γ]; rw [← h0, zero_smul, add_zero]
      exact ht₀_mem.2 (hγ0.symm ▸ hx)
    · exact hpos
  have hcl : γ t₀ ∈ closure Ω := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := ε / (2 * (‖w - x‖ + 1))
    have hδ_pos : 0 < δ := by positivity
    let t : ℝ := max 0 (t₀ - δ)
    have ht_lt : t < t₀ := max_lt ht₀_pos (by linarith)
    have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_max_left 0 _, le_trans ht_lt.le ht₀_mem.1.2⟩
    have ht_notS : t ∉ S := fun htS => not_le_of_gt ht_lt (csInf_le hS_bdd htS)
    have hγt_mem : γ t ∈ Ω := by
      by_contra hnot
      exact ht_notS ⟨ht_Icc, hnot⟩
    refine ⟨γ t, hγt_mem, ?_⟩
    have hsub : γ t₀ - γ t = (t₀ - t) • (w - x) := by
      dsimp only [γ]
      rw [sub_smul]
      abel
    have hdiff_nonneg : 0 ≤ t₀ - t := sub_nonneg.mpr ht_lt.le
    have hdiff_le : t₀ - t ≤ δ := by
      have : t₀ - δ ≤ t := le_max_right 0 (t₀ - δ)
      linarith
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hdiff_nonneg]
    calc
      (t₀ - t) * ‖w - x‖ ≤ δ * ‖w - x‖ :=
        mul_le_mul_of_nonneg_right hdiff_le (norm_nonneg _)
      _ < δ * (‖w - x‖ + 1) := mul_lt_mul_of_pos_left (by linarith) hδ_pos
      _ = ε / 2 := by
        dsimp only [δ]
        have hpos : (0 : ℝ) < ‖w - x‖ + 1 := by positivity
        field_simp [hpos.ne']
      _ < ε := by linarith
  refine ⟨t₀, ht₀_mem.1, hcl, ?_⟩
  rw [hΩ.interior_eq]
  exact ht₀_mem.2

private lemma ball_subset_of_le_infDist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} (hΩ : IsOpen Ω) {x : E} (hx : x ∈ Ω) {ρ : ℝ}
    (hρ : ρ ≤ Metric.infDist x (frontier Ω)) :
    Metric.ball x ρ ⊆ Ω := by
  intro w hw
  by_contra hw_not
  obtain ⟨t, ht, hfr⟩ := exists_frontier_on_segment hΩ hx hw_not
  have hle : Metric.infDist x (frontier Ω) ≤ dist x (x + t • (w - x)) :=
    Metric.infDist_le_dist_of_mem hfr
  have hdist : dist x (x + t • (w - x)) = t * dist w x := by
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1, ← dist_eq_norm]
  rw [hdist] at hle
  have hw_lt : dist w x < ρ := Metric.mem_ball.mp hw
  have hmul : t * dist w x ≤ 1 * dist w x :=
    mul_le_mul_of_nonneg_right ht.2 dist_nonneg
  linarith

private lemma collinear_of_disjoint_balls {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a b y : E} {ra rb : ℝ} (hra : 0 < ra) (hrb : 0 < rb)
    (hda : dist a y = ra) (hdb : dist b y = rb)
    (hdisj : Disjoint (Metric.ball a ra) (Metric.ball b rb)) :
    rb • (a - y) = ra • (y - b) := by
  have hge : ra + rb ≤ dist a b := by
    by_contra hlt
    push Not at hlt
    let t : ℝ := ra / (ra + rb)
    have ht0 : 0 < t := by positivity
    have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    let p : E := (1 - t) • a + t • b
    have hpa : p - a = t • (b - a) := by
      dsimp only [p]
      module
    have hpb : p - b = (1 - t) • (a - b) := by
      dsimp only [p]
      module
    have hpa_mem : p ∈ Metric.ball a ra := by
      rw [Metric.mem_ball, dist_eq_norm, hpa, norm_smul, Real.norm_eq_abs, abs_of_pos ht0,
        ← dist_eq_norm, dist_comm]
      calc
        t * dist a b < t * (ra + rb) := mul_lt_mul_of_pos_left hlt ht0
        _ = ra := by
          dsimp only [t]
          exact div_mul_cancel₀ ra (by linarith)
    have hpb_mem : p ∈ Metric.ball b rb := by
      rw [Metric.mem_ball, dist_eq_norm, hpb, norm_smul, Real.norm_eq_abs,
        abs_of_pos (sub_pos.mpr ht1), ← dist_eq_norm]
      have h1mt : 1 - t = rb / (ra + rb) := by
        dsimp only [t]
        field_simp [show ra + rb ≠ 0 by linarith]
        ring
      calc
        (1 - t) * dist a b < (1 - t) * (ra + rb) :=
          mul_lt_mul_of_pos_left hlt (sub_pos.mpr ht1)
        _ = rb := by
          rw [h1mt]
          exact div_mul_cancel₀ rb (by linarith)
    exact Set.disjoint_left.mp hdisj hpa_mem hpb_mem
  have hle : dist a b ≤ ra + rb := by
    calc
      dist a b ≤ dist a y + dist y b := dist_triangle a y b
      _ = ra + rb := by rw [hda, dist_comm y b, hdb]
  have hab : ‖a - b‖ = ra + rb := by
    rw [← dist_eq_norm]
    exact le_antisymm hle hge
  have hna : ‖a - y‖ = ra := by rwa [← dist_eq_norm]
  have hnb : ‖y - b‖ = rb := by rw [← dist_eq_norm, dist_comm]; exact hdb
  have hsum_eq : (a - y) + (y - b) = a - b := by abel
  have hinner : ⟪a - y, y - b⟫ = ra * rb := by
    have hsq := norm_add_sq_real (a - y) (y - b)
    rw [hsum_eq, hab, hna, hnb] at hsq
    linarith
  have hdiff_sq : ‖rb • (a - y) - ra • (y - b)‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hrb, abs_of_pos hra, hna, hnb, real_inner_smul_left, real_inner_smul_right,
      hinner]
    ring
  have hdiff0 : ‖rb • (a - y) - ra • (y - b)‖ = 0 := by
    nlinarith [norm_nonneg (rb • (a - y) - ra • (y - b))]
  exact sub_eq_zero.mp (norm_eq_zero.mp hdiff0)

theorem OMA.solution : type_of% @OMA.S_mo_231663.main := by
  intro n hn Ω K r hK hr hΩ_open hΩ_bdd hball u hu_cont hu_cd hu_zero hu_lap
  let E := EuclideanSpace ℝ (Fin n)
  by_cases hΩ_empty : Ω = ∅
  · refine ⟨1, zero_lt_one, fun x hx => ?_⟩
    rw [hΩ_empty] at hx
    exact False.elim hx
  have hΩ_ne : Ω.Nonempty := Set.nonempty_iff_ne_empty.mpr hΩ_empty
  have hcl_compact : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  have hcl_ne : (closure Ω).Nonempty := hΩ_ne.closure
  obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hΩ_bdd
  have hfr_ne : (frontier Ω).Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hΩ_ne
    let e₀ : E := EuclideanSpace.basisFun (Fin n) ℝ ⟨0, hn⟩
    let p : E := (max M 0 + 1) • e₀
    have hp_not : p ∉ Ω := by
      intro hp
      have hpm : dist p 0 ≤ M := Metric.mem_closedBall.mp (hM hp)
      have hp_norm : dist p 0 = max M 0 + 1 := by
        rw [dist_eq_norm, sub_zero]
        dsimp only [p]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
          (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 _, mul_one]
      linarith [le_max_left M 0]
    obtain ⟨t, _, hfr⟩ := exists_frontier_on_segment hΩ_open hx₀ hp_not
    exact ⟨_, hfr⟩
  have hfr_compact : IsCompact (frontier Ω) :=
    hcl_compact.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hu_nonneg : ∀ x ∈ closure Ω, 0 ≤ u x := by
    obtain ⟨x₀, hx₀_cl, hx₀_min⟩ := hcl_compact.exists_isMinOn hcl_ne hu_cont
    have hx₀_nonneg : 0 ≤ u x₀ := by
      by_cases hx₀_fr : x₀ ∈ frontier Ω
      · rw [hu_zero x₀ hx₀_fr]
      · have hx₀_mem : x₀ ∈ Ω := by
          by_contra hnot
          exact hx₀_fr ⟨hx₀_cl, by rwa [hΩ_open.interior_eq]⟩
        have hloc : IsLocalMin u x₀ :=
          hx₀_min.isLocalMin (Filter.mem_of_superset (hΩ_open.mem_nhds hx₀_mem) subset_closure)
        have hcd : ContDiffAt ℝ 2 u x₀ := hu_cd.contDiffAt (hΩ_open.mem_nhds hx₀_mem)
        have hlap := laplacian_nonneg_of_isLocalMin hcd hloc
        rw [hu_lap x₀ hx₀_mem] at hlap
        linarith
    intro x hx
    exact le_trans hx₀_nonneg (hx₀_min hx)
  have hbarrier : ∀ (z : E) (ρ : ℝ), 0 < ρ → Metric.ball z ρ ⊆ Ω →
      ∀ w ∈ Metric.closedBall z ρ,
        (K / (4 * (n : ℝ))) * (ρ ^ 2 - ‖w - z‖ ^ 2) ≤ u w := by
    intro z ρ hρ hsub
    let b : E → ℝ := fun w => (K / (4 * (n : ℝ))) * (ρ ^ 2 - ‖w - z‖ ^ 2)
    have hcl_sub : Metric.closedBall z ρ ⊆ closure Ω := by
      rw [← closure_ball z hρ.ne']
      exact closure_mono hsub
    have hb_cd : ContDiff ℝ 2 b :=
      contDiff_const.mul (contDiff_const.sub ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)))
    have hdiff_cont : ContinuousOn (u - b) (Metric.closedBall z ρ) :=
      (hu_cont.mono hcl_sub).sub hb_cd.continuous.continuousOn
    have hcb_ne : (Metric.closedBall z ρ).Nonempty := ⟨z, Metric.mem_closedBall_self hρ.le⟩
    obtain ⟨x₀, hx₀_cb, hx₀_min⟩ :=
      (isCompact_closedBall z ρ).exists_isMinOn hcb_ne hdiff_cont
    have hx₀_ge : 0 ≤ (u - b) x₀ := by
      by_cases hx₀_ball : x₀ ∈ Metric.ball z ρ
      · exfalso
        have hloc : IsLocalMin (u - b) x₀ :=
          hx₀_min.isLocalMin
            (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hx₀_ball)
              Metric.ball_subset_closedBall)
        have hu_at : ContDiffAt ℝ 2 u x₀ := hu_cd.contDiffAt (hΩ_open.mem_nhds (hsub hx₀_ball))
        have hb_at : ContDiffAt ℝ 2 b x₀ := hb_cd.contDiffAt
        have hsub_at : ContDiffAt ℝ 2 (u - b) x₀ := hu_at.sub hb_at
        have hlap := laplacian_nonneg_of_isLocalMin hsub_at hloc
        have hblap : Laplacian.laplacian b x₀ = -(K / 2) := laplacian_barrier hn K ρ z x₀
        rw [ContDiffAt.laplacian_sub hu_at hb_at, hu_lap x₀ (hsub hx₀_ball), hblap] at hlap
        linarith
      · have hnorm_eq : ‖x₀ - z‖ = ρ := by
          have hle : ‖x₀ - z‖ ≤ ρ := by
            rw [← dist_eq_norm]
            exact Metric.mem_closedBall.mp hx₀_cb
          have hge : ρ ≤ ‖x₀ - z‖ := by
            rw [← dist_eq_norm]
            exact not_lt.mp (by simpa only [Metric.mem_ball] using hx₀_ball)
          exact le_antisymm hle hge
        have hbx₀ : b x₀ = 0 := by
          dsimp only [b]
          rw [hnorm_eq, sub_self, mul_zero]
        have hux₀ : 0 ≤ u x₀ := hu_nonneg x₀ (hcl_sub hx₀_cb)
        change 0 ≤ u x₀ - b x₀
        linarith
    intro w hw
    have hle := hx₀_min hw
    change u x₀ - b x₀ ≤ u w - b w at hle
    change 0 ≤ u x₀ - b x₀ at hx₀_ge
    change b w ≤ u w
    linarith
  have ⟨y₀, hy₀_fr⟩ := hfr_ne
  let R : ℝ := max (2 * max M 0) 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
  have hinf_le_R : ∀ x ∈ Ω, Metric.infDist x (frontier Ω) ≤ R := by
    intro x hx
    have hxm : dist x 0 ≤ max M 0 :=
      le_trans (Metric.mem_closedBall.mp (hM hx)) (le_max_left M 0)
    have hy0_cl : y₀ ∈ Metric.closedBall (0 : E) M :=
      (Metric.isClosed_closedBall.closure_subset_iff.mpr hM) (frontier_subset_closure hy₀_fr)
    have hym : dist y₀ 0 ≤ max M 0 :=
      le_trans (Metric.mem_closedBall.mp hy0_cl) (le_max_left M 0)
    calc
      Metric.infDist x (frontier Ω) ≤ dist x y₀ := Metric.infDist_le_dist_of_mem hy₀_fr
      _ ≤ dist x 0 + dist 0 y₀ := dist_triangle x 0 y₀
      _ = dist x 0 + dist y₀ 0 := by rw [dist_comm 0 y₀]
      _ ≤ 2 * max M 0 := by linarith
      _ ≤ R := le_max_left _ 1
  let α : ℝ := min (K * r / (4 * (n : ℝ))) (K * r ^ 2 / (4 * (n : ℝ) * R))
  have hα_pos : 0 < α := lt_min (by positivity) (by positivity)
  refine ⟨α, hα_pos, ?_⟩
  intro x hx
  let d : ℝ := Metric.infDist x (frontier Ω)
  have hd_pos : 0 < d := by
    refine (isClosed_frontier.notMem_iff_infDist_pos hfr_ne).mp ?_
    intro hfr
    exact hfr.2 (hΩ_open.interior_eq.symm ▸ hx)
  by_cases hrd : r ≤ d
  · have hsub : Metric.ball x r ⊆ Ω := ball_subset_of_le_infDist hΩ_open hx hrd
    have hux := hbarrier x r hr hsub x (Metric.mem_closedBall_self hr.le)
    rw [sub_self, norm_zero, zero_pow two_ne_zero, sub_zero] at hux
    have hdR : d ≤ R := hinf_le_R x hx
    have hα_le : α ≤ K * r ^ 2 / (4 * (n : ℝ) * R) := min_le_right _ _
    calc
      α * d ≤ (K * r ^ 2 / (4 * (n : ℝ) * R)) * d :=
        mul_le_mul_of_nonneg_right hα_le hd_pos.le
      _ ≤ (K * r ^ 2 / (4 * (n : ℝ) * R)) * R :=
        mul_le_mul_of_nonneg_left hdR (by positivity)
      _ = (K / (4 * (n : ℝ))) * r ^ 2 := by
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn)
        field_simp [hn_ne, hR_pos.ne']
      _ ≤ u x := hux
  · push Not at hrd
    obtain ⟨y, hy_fr, hyd⟩ := hfr_compact.exists_infDist_eq_dist hfr_ne x
    have hdist_xy : dist x y = d := hyd.symm
    have hball_xd : Metric.ball x d ⊆ Ω := ball_subset_of_le_infDist hΩ_open hx (le_refl d)
    obtain ⟨⟨z, hzy, hz_sub⟩, ⟨z', hz'y, hz'_sub⟩⟩ := hball y hy_fr
    have hdisj_x : Disjoint (Metric.ball x d) (Metric.ball z' r) :=
      Set.disjoint_left.mpr fun p hpx hpz' => hz'_sub hpz' (hball_xd hpx)
    have hdisj_z : Disjoint (Metric.ball z r) (Metric.ball z' r) :=
      Set.disjoint_left.mpr fun p hpz hpz' => hz'_sub hpz' (hz_sub hpz)
    have hcol_x : r • (x - y) = d • (y - z') :=
      collinear_of_disjoint_balls hd_pos hr hdist_xy hz'y hdisj_x
    have hcol_z : r • (z - y) = r • (y - z') :=
      collinear_of_disjoint_balls hr hr hzy hz'y hdisj_z
    have hzy_eq : z - y = y - z' := by
      have h1 := congrArg (fun v : E => r⁻¹ • v) hcol_z
      rwa [smul_smul, smul_smul, inv_mul_cancel₀ hr.ne', one_smul, one_smul] at h1
    have hxy_eq : x - y = (d / r) • (z - y) := by
      have h1 : r • (x - y) = d • (z - y) := hcol_x.trans (by rw [hzy_eq])
      have h2 := congrArg (fun v : E => r⁻¹ • v) h1
      rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul, smul_smul, inv_mul_eq_div] at h2
      exact h2
    have hxz_eq : x - z = -((r - d) / r) • (z - y) := by
      have hsub_eq : x - z = (x - y) - (z - y) := by abel
      rw [hsub_eq, hxy_eq]
      have hcoeff : d / r - 1 = -((r - d) / r) := by
        field_simp [hr.ne']
        ring
      calc
        (d / r) • (z - y) - (z - y) = (d / r) • (z - y) - (1 : ℝ) • (z - y) := by rw [one_smul]
        _ = (d / r - 1) • (z - y) := (sub_smul (d / r) 1 (z - y)).symm
        _ = -((r - d) / r) • (z - y) := by rw [hcoeff]
    have hxz_norm : ‖x - z‖ = r - d := by
      rw [hxz_eq, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_pos (div_pos (sub_pos.mpr hrd) hr), ← dist_eq_norm, hzy, div_mul_cancel₀ _ hr.ne']
    have hx_cb : x ∈ Metric.closedBall z r := by
      rw [Metric.mem_closedBall, dist_eq_norm, hxz_norm]
      linarith
    have hux := hbarrier z r hr hz_sub x hx_cb
    rw [hxz_norm] at hux
    have hα_le : α ≤ K * r / (4 * (n : ℝ)) := min_le_left _ _
    have hpoly : r ^ 2 - (r - d) ^ 2 = d * (2 * r - d) := by ring
    have h2r : r ≤ 2 * r - d := by linarith
    calc
      α * d ≤ (K * r / (4 * (n : ℝ))) * d := mul_le_mul_of_nonneg_right hα_le hd_pos.le
      _ = (K / (4 * (n : ℝ))) * (d * r) := by ring
      _ ≤ (K / (4 * (n : ℝ))) * (d * (2 * r - d)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2r hd_pos.le) (by positivity)
      _ = (K / (4 * (n : ℝ))) * (r ^ 2 - (r - d) ^ 2) := by rw [hpoly]
      _ ≤ u x := hux
