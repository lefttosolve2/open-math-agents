import OMAStatements.S_mo_464402

/-!
# Proof for MathOverflow #464402
Distributional proof: extend `v` by `0` outside `Ω` to `vt`, show `L = {Y ∈ C^∞ | ∫ vt · Y^* φ = 0}`
is a Lie subalgebra containing `X`, invert `n` locally spanning brackets via `Matrix.mul_adjugate`
to get `∫ vt · ∂_r ψ = 0` locally, cover `closedBall 0 (R+2)` finitely to prove `fderiv (ρ_k ⋆ vt) = 0`
on `ball 0 (R+2)`, conclude `ρ_k ⋆ vt = 0` there, and pass `k → ∞` via `ContDiffBump`.
-/

open OMA.S_mo_464402 MeasureTheory Filter Metric Set
open scoped Topology ENNReal BigOperators Convolution ContDiff

namespace OMA.P464402

private lemma integral_fderiv_single_eq_zero {m : ℕ} (r : Fin (m + 1))
    {f : (Fin (m + 1) → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (hsupp : HasCompactSupport f) :
    ∫ x, fderiv ℝ f x (Pi.single r 1) = 0 := by
  let e : ℝ × (Fin m → ℝ) ≃ᵐ (Fin (m + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) r).symm
  have he : MeasurePreserving e (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) r).symm
  rw [← he.integral_comp']
  have hint_prod : Integrable (fun p : ℝ × (Fin m → ℝ) => fderiv ℝ f (e p) (Pi.single r 1)) (volume.prod volume) := by
    change Integrable ((fun x => fderiv ℝ f x (Pi.single r 1)) ∘ e) (volume.prod volume)
    rw [he.integrable_comp_emb e.measurableEmbedding]
    exact ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      ((hsupp.fderiv ℝ).mono fun x hx h0 => hx (by simp [h0]))
  rw [integral_prod_symm _ hint_prod]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
  let g : ℝ → (Fin (m + 1) → ℝ) := fun s => r.insertNth (α := fun _ => ℝ) s y
  have hins_eq : ∀ s : ℝ, e (s, y) = g s := fun _ => rfl
  simp_rw [hins_eq]
  have hins : ∀ t : ℝ, HasDerivAt g (Pi.single r 1) t := fun t => by
    rw [hasDerivAt_pi]; intro i
    refine Fin.succAboveCases r ?_ ?_ i
    · simp only [g, Fin.insertNth_apply_same, Pi.single_eq_same]; exact hasDerivAt_id t
    · intro j; simp only [g, Fin.insertNth_apply_succAbove]
      rw [Pi.single_eq_of_ne (Fin.succAbove_ne r j)]; exact hasDerivAt_const t (y j)
  have h1 : ∀ t : ℝ, HasDerivAt (fun s => f (g s)) (fderiv ℝ f (g t) (Pi.single r 1)) t :=
    fun t => (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t (hins t)
  obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_ball (0 : Fin (m + 1) → ℝ)
  let R1 : ℝ := max R 0 + 1; let R2 : ℝ := R1 + 1
  have hR1_pos : 0 < R1 := by positivity
  have hvanish : ∀ s : ℝ, R1 ≤ |s| → f (g s) = 0 := fun s hs => by
    by_contra hne
    have hmem : g s ∈ ball (0 : Fin (m + 1) → ℝ) R := hR (subset_tsupport f hne)
    rw [mem_ball_zero_iff] at hmem
    have hle : |s| ≤ ‖g s‖ := by simpa [g, Fin.insertNth_apply_same, Real.norm_eq_abs] using norm_le_pi_norm (g s) r
    linarith [le_max_left R 0]
  have hzero_out : ∀ s : ℝ, s ∉ Ioc (-R2) R2 → fderiv ℝ f (g s) (Pi.single r 1) = 0 := fun s hs => by
    have hlt : R1 < |s| := by
      rw [mem_Ioc, not_and_or, not_lt, not_le] at hs
      rcases hs with h | h <;> [exact lt_of_lt_of_le (by linarith) (neg_le_abs s);
        exact lt_of_lt_of_le (by linarith) (le_abs_self s)]
    have hnbhd : ∀ᶠ u in 𝓝 s, f (g u) = 0 :=
      Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_abs).mem_nhds hlt) fun u hu => hvanish u hu.le
    exact (h1 s).unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hnbhd)
  calc ∫ s : ℝ, fderiv ℝ f (g s) (Pi.single r 1)
      = ∫ s in Ioc (-R2) R2, fderiv ℝ f (g s) (Pi.single r 1) :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out).symm
    _ = ∫ s in (-R2)..R2, fderiv ℝ f (g s) (Pi.single r 1) := (intervalIntegral.integral_of_le (by linarith)).symm
    _ = f (g R2) - f (g (-R2)) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h1 t) ?_
        exact (((hf.continuous_fderiv one_ne_zero).comp (continuous_iff_continuousAt.mpr fun t =>
          (hins t).continuousAt)).clm_apply continuous_const).intervalIntegrable _ _
    _ = 0 := by
        rw [hvanish R2 (by rw [abs_of_nonneg (by linarith)]; linarith),
          hvanish (-R2) (by rw [abs_neg, abs_of_nonneg (by linarith)]; linarith), sub_self]

private noncomputable def vfAdj {n : ℕ} (Y : (Fin n → ℝ) → (Fin n → ℝ))
    (φ : (Fin n → ℝ) → ℝ) : (Fin n → ℝ) → ℝ :=
  fun x => - ∑ r : Fin n, fderiv ℝ (fun y => Y y r * φ y) x (Pi.single r 1)

private lemma contDiff_lieBracket {n : ℕ} {Y Z : (Fin n → ℝ) → (Fin n → ℝ)}
    (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z) : ContDiff ℝ ∞ (lieBracket Y Z) :=
  ((hZ.fderiv_right (by simp)).clm_apply hY).sub ((hY.fderiv_right (by simp)).clm_apply hZ)

private lemma contDiff_vfAdj {n : ℕ} {Y : (Fin n → ℝ) → (Fin n → ℝ)} {φ : (Fin n → ℝ) → ℝ}
    (hY : ContDiff ℝ ∞ Y) (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (vfAdj Y φ) :=
  (ContDiff.sum fun r _ =>
    (((contDiff_apply ℝ ℝ r).comp hY).mul hφ |>.fderiv_right (by simp)).clm_apply contDiff_const).neg

private lemma hasCompactSupport_vfAdj {n : ℕ} (Y : (Fin n → ℝ) → (Fin n → ℝ))
    {φ : (Fin n → ℝ) → ℝ} (hφ : HasCompactSupport φ) : HasCompactSupport (vfAdj Y φ) := by
  refine HasCompactSupport.of_support_subset_isCompact hφ.isCompact fun x hx => ?_
  by_contra h0
  have hnbhd : ∀ᶠ y in 𝓝 x, ∀ r, Y y r * φ y = 0 :=
    Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds h0) fun y hy r => by
      rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
  simp only [vfAdj, Function.mem_support, ne_eq, neg_eq_zero] at hx
  exact hx (Finset.sum_eq_zero fun r _ => by
    rw [((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq (hnbhd.mono fun y hy => hy r)).fderiv]; simp)

private lemma vfAdj_add {n : ℕ} {Y Z : (Fin n → ℝ) → (Fin n → ℝ)} {φ : (Fin n → ℝ) → ℝ}
    (hY : ContDiff ℝ 1 Y) (hZ : ContDiff ℝ 1 Z) (hφ : ContDiff ℝ 1 φ) :
    vfAdj (Y + Z) φ = vfAdj Y φ + vfAdj Z φ := by
  ext x; simp only [vfAdj, Pi.add_apply]
  have hsum : ∀ r : Fin n, fderiv ℝ (fun y => (Y y r + Z y r) * φ y) x (Pi.single r 1) =
      fderiv ℝ (fun y => Y y r * φ y) x (Pi.single r 1) + fderiv ℝ (fun y => Z y r * φ y) x (Pi.single r 1) := fun r => by
    have hYr := (((contDiff_apply ℝ ℝ r).comp hY).mul hφ).differentiable one_ne_zero x
    have hZr := (((contDiff_apply ℝ ℝ r).comp hZ).mul hφ).differentiable one_ne_zero x
    simpa [add_mul] using congr_arg (· (Pi.single r 1)) (fderiv_fun_add hYr hZr)
  simp_rw [hsum, Finset.sum_add_distrib, neg_add]

private lemma vfAdj_smul_const {n : ℕ} (c : ℝ) {Y : (Fin n → ℝ) → (Fin n → ℝ)}
    {φ : (Fin n → ℝ) → ℝ} (hY : ContDiff ℝ 1 Y) (hφ : ContDiff ℝ 1 φ) :
    vfAdj (c • Y) φ = c • vfAdj Y φ := by
  ext x; simp only [vfAdj, Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ r : Fin n, fderiv ℝ (fun y => c * Y y r * φ y) x (Pi.single r 1) =
      c * fderiv ℝ (fun y => Y y r * φ y) x (Pi.single r 1) := fun r => by
    have hYr := (((contDiff_apply ℝ ℝ r).comp hY).mul hφ).differentiable one_ne_zero x
    change DifferentiableAt ℝ (fun y => Y y r * φ y) x at hYr
    have heq : (fun y => c * Y y r * φ y) = fun y => c * (Y y r * φ y) := by ext y; ring
    rw [heq, (hYr.hasFDerivAt.const_mul c).fderiv, smul_apply, smul_eq_mul]
  simp_rw [hterm, ← Finset.mul_sum]; ring

private lemma integral_vf_mul_eq {m : ℕ} {Y : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ)}
    {u φ : (Fin (m + 1) → ℝ) → ℝ} (hY : ContDiff ℝ ∞ Y) (hu : ContDiff ℝ ∞ u)
    (hφ : ContDiff ℝ ∞ φ) (hsu : HasCompactSupport u) (hsφ : HasCompactSupport φ) :
    ∫ x, fderiv ℝ u x (Y x) * φ x = ∫ x, u x * vfAdj Y φ x := by
  have hprod : ∀ r : Fin (m + 1), ∀ x, fderiv ℝ (fun y => u y * (Y y r * φ y)) x (Pi.single r 1) =
      fderiv ℝ u x (Pi.single r 1) * (Y x r * φ x) + u x * fderiv ℝ (fun y => Y y r * φ y) x (Pi.single r 1) := by
    intro r x
    have hu' := (hu.differentiable (by simp) x).hasFDerivAt
    have hYφ' := ((((contDiff_apply ℝ ℝ r).comp hY).mul hφ).differentiable (by simp) x).hasFDerivAt
    change fderiv ℝ (u * fun y => ((fun f => f r) ∘ Y) y * φ y) x (Pi.single r 1) = _
    rw [(hu'.mul hYφ').fderiv]; simp [smul_eq_mul]; ring
  have ha : ∀ r, Integrable (fun x => fderiv ℝ u x (Pi.single r 1) * (Y x r * φ x)) := fun r =>
    (((hu.fderiv_right (by simp)).clm_apply contDiff_const).mul
      (((contDiff_apply ℝ ℝ r).comp hY).mul hφ)).continuous.integrable_of_hasCompactSupport hsφ.mul_left.mul_left
  have hb : ∀ r, Integrable (fun x => u x * fderiv ℝ (fun y => Y y r * φ y) x (Pi.single r 1)) := fun r =>
    (hu.mul ((((contDiff_apply ℝ ℝ r).comp hY).mul hφ).fderiv_right (by simp) |>.clm_apply
      contDiff_const)).continuous.integrable_of_hasCompactSupport hsu.mul_right
  have hsum_int : ∑ r : Fin (m + 1), ((∫ x, fderiv ℝ u x (Pi.single r 1) * (Y x r * φ x)) +
      (∫ x, u x * fderiv ℝ (fun y => Y y r * φ y) x (Pi.single r 1))) = 0 := by
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [← integral_add (ha r) (hb r)]; simp_rw [← hprod r]
    exact integral_fderiv_single_eq_zero r
      ((hu.of_le (by simp)).mul ((((contDiff_apply ℝ ℝ r).comp hY).mul hφ).of_le (by simp))) hsu.mul_right
  have h1 : ∫ x, fderiv ℝ u x (Y x) * φ x = ∑ r : Fin (m + 1), ∫ x, fderiv ℝ u x (Pi.single r 1) * (Y x r * φ x) := by
    rw [← MeasureTheory.integral_finsetSum _ fun r _ => ha r]; congr 1; ext x
    have hYsum : Y x = ∑ r : Fin (m + 1), Y x r • Pi.single r (1 : ℝ) := by ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hYsum, map_sum]
    simp only [map_smul, smul_eq_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ => by ring
  have h2 : ∫ x, u x * vfAdj Y φ x = - ∑ r : Fin (m + 1), ∫ x, u x * fderiv ℝ (fun y => Y y r * φ y) x (Pi.single r 1) := by
    simp_rw [vfAdj, mul_neg, integral_neg, Finset.mul_sum]; rw [MeasureTheory.integral_finsetSum _ fun r _ => hb r]
  rw [Finset.sum_add_distrib] at hsum_int; rw [h1, h2]; linarith

private lemma lieBracket_apply {n : ℕ} {Y Z : (Fin n → ℝ) → (Fin n → ℝ)}
    {u : (Fin n → ℝ) → ℝ} (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z) (hu : ContDiff ℝ ∞ u) (x : Fin n → ℝ) :
    fderiv ℝ u x (lieBracket Y Z x) =
      fderiv ℝ (fun y => fderiv ℝ u y (Z y)) x (Y x) - fderiv ℝ (fun y => fderiv ℝ u y (Y y)) x (Z x) := by
  have hdu : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)).differentiable one_ne_zero x
  have hs : fderiv ℝ (fderiv ℝ u) x (Y x) (Z x) = fderiv ℝ (fderiv ℝ u) x (Z x) (Y x) :=
    (hu.contDiffAt.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr le_top)).eq (Y x) (Z x)
  have hclm1 : fderiv ℝ (fun y => fderiv ℝ u y (Z y)) x (Y x) =
      fderiv ℝ (fderiv ℝ u) x (Y x) (Z x) + fderiv ℝ u x (fderiv ℝ Z x (Y x)) := by
    rw [(hdu.hasFDerivAt.clm_apply (hZ.differentiable (by simp) x).hasFDerivAt).fderiv]; simp; ring
  have hclm2 : fderiv ℝ (fun y => fderiv ℝ u y (Y y)) x (Z x) =
      fderiv ℝ (fderiv ℝ u) x (Z x) (Y x) + fderiv ℝ u x (fderiv ℝ Y x (Z x)) := by
    rw [(hdu.hasFDerivAt.clm_apply (hY.differentiable (by simp) x).hasFDerivAt).fderiv]; simp; ring
  rw [hclm1, hclm2, hs, lieBracket, map_sub]; ring

private lemma vfAdj_bracket {m : ℕ} {Y Z : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ)}
    {φ : (Fin (m + 1) → ℝ) → ℝ} (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z)
    (hφ : ContDiff ℝ ∞ φ) (hsφ : HasCompactSupport φ) :
    vfAdj (lieBracket Y Z) φ = vfAdj Z (vfAdj Y φ) - vfAdj Y (vfAdj Z φ) := by
  let g := vfAdj (lieBracket Y Z) φ - (vfAdj Z (vfAdj Y φ) - vfAdj Y (vfAdj Z φ))
  have hg_cont : Continuous g := ((contDiff_vfAdj (contDiff_lieBracket hY hZ) hφ).sub
    ((contDiff_vfAdj hZ (contDiff_vfAdj hY hφ)).sub (contDiff_vfAdj hY (contDiff_vfAdj hZ hφ)))).continuous
  have hg_zero : ∀ x₀, g x₀ = 0 := fun x₀ => by
    by_contra hne
    have hint_zero : ∀ u : (Fin (m + 1) → ℝ) → ℝ, ContDiff ℝ ∞ u → HasCompactSupport u → ∫ x, u x * g x = 0 := by
      intro u hu hsu
      have hZu := (hu.fderiv_right (by simp)).clm_apply hZ; have hYu := (hu.fderiv_right (by simp)).clm_apply hY
      have hsZu : HasCompactSupport (fun y => fderiv ℝ u y (Z y)) := (hsu.fderiv ℝ).mono (fun x hx h0 => hx (by simp [h0]))
      have hsYu : HasCompactSupport (fun y => fderiv ℝ u y (Y y)) := (hsu.fderiv ℝ).mono (fun x hx h0 => hx (by simp [h0]))
      have hL : ∫ x, u x * vfAdj (lieBracket Y Z) φ x =
          (∫ x, fderiv ℝ (fun y => fderiv ℝ u y (Z y)) x (Y x) * φ x) -
          (∫ x, fderiv ℝ (fun y => fderiv ℝ u y (Y y)) x (Z x) * φ x) := by
        rw [← integral_vf_mul_eq (contDiff_lieBracket hY hZ) hu hφ hsu hsφ]; simp_rw [lieBracket_apply hY hZ hu, sub_mul]
        exact integral_sub ((((hZu.fderiv_right (by simp)).clm_apply hY).mul hφ).continuous.integrable_of_hasCompactSupport hsφ.mul_left)
          ((((hYu.fderiv_right (by simp)).clm_apply hZ).mul hφ).continuous.integrable_of_hasCompactSupport hsφ.mul_left)
      have hR1 : ∫ x, u x * vfAdj Z (vfAdj Y φ) x = ∫ x, fderiv ℝ (fun y => fderiv ℝ u y (Z y)) x (Y x) * φ x := by
        rw [← integral_vf_mul_eq hZ hu (contDiff_vfAdj hY hφ) hsu (hasCompactSupport_vfAdj Y hsφ),
          ← integral_vf_mul_eq hY hZu hφ hsZu hsφ]
      have hR2 : ∫ x, u x * vfAdj Y (vfAdj Z φ) x = ∫ x, fderiv ℝ (fun y => fderiv ℝ u y (Y y)) x (Z x) * φ x := by
        rw [← integral_vf_mul_eq hY hu (contDiff_vfAdj hZ hφ) hsu (hasCompactSupport_vfAdj Z hsφ),
          ← integral_vf_mul_eq hZ hYu hφ hsYu hsφ]
      have hi1 : Integrable (fun x => u x * vfAdj (lieBracket Y Z) φ x) volume :=
        (hu.mul (contDiff_vfAdj (contDiff_lieBracket hY hZ) hφ)).continuous.integrable_of_hasCompactSupport hsu.mul_right
      have hi2 : Integrable (fun x => u x * vfAdj Z (vfAdj Y φ) x) volume :=
        (hu.mul (contDiff_vfAdj hZ (contDiff_vfAdj hY hφ))).continuous.integrable_of_hasCompactSupport hsu.mul_right
      have hi3 : Integrable (fun x => u x * vfAdj Y (vfAdj Z φ) x) volume :=
        (hu.mul (contDiff_vfAdj hY (contDiff_vfAdj hZ hφ))).continuous.integrable_of_hasCompactSupport hsu.mul_right
      have h23 : Integrable (fun x => u x * vfAdj Z (vfAdj Y φ) x - u x * vfAdj Y (vfAdj Z φ) x) volume :=
        (hi2.sub hi3).congr (ae_of_all _ fun _ => rfl)
      have hint_eq : ∫ x, u x * g x = ∫ x, u x * vfAdj (lieBracket Y Z) φ x -
          (u x * vfAdj Z (vfAdj Y φ) x - u x * vfAdj Y (vfAdj Z φ) x) :=
        integral_congr_ae (ae_of_all _ fun x => by dsimp [g]; ring)
      rw [hint_eq, integral_sub hi1 h23, integral_sub hi2 hi3, hL, hR1, hR2, sub_self]
    let c : ℝ := if 0 < g x₀ then 1 else -1
    have hcg_pos : 0 < c * g x₀ := by
      dsimp [c]; split_ifs with h
      · simpa using h
      · have : g x₀ < 0 := lt_of_le_of_ne (not_lt.mp h) hne; linarith
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
      (((continuous_const (y := c)).mul hg_cont).continuousAt (x := x₀)) ((c * g x₀) / 2) (by linarith)
    let b : ContDiffBump x₀ := ⟨δ / 2, δ, by positivity, by linarith⟩
    let ρ := b.normed volume
    have hlow : ∀ x, ρ x * ((c * g x₀) / 2) ≤ ρ x * (c * g x) := fun x => by
      by_cases hx : x ∈ ball x₀ δ
      · have h1 := hδ hx; rw [Real.dist_eq, abs_lt] at h1; dsimp only [Pi.mul_apply] at h1
        exact mul_le_mul_of_nonneg_left (by linarith) (b.nonneg_normed x)
      · have h0 : ρ x = 0 := by rw [← Function.notMem_support, b.support_normed_eq]; exact hx
        simp [h0]
    have hmono := integral_mono (((b.contDiff_normed (n := 1)).continuous.integrable_of_hasCompactSupport
      (μ := volume) b.hasCompactSupport_normed).mul_const _)
      (((b.contDiff_normed (n := 1)).continuous.mul ((continuous_const (y := c)).mul hg_cont)).integrable_of_hasCompactSupport
        (μ := volume) b.hasCompactSupport_normed.mul_right) hlow
    rw [integral_mul_const, b.integral_normed, one_mul] at hmono
    change c * g x₀ / 2 ≤ ∫ x, ρ x * (c * g x) at hmono
    have hzero : ∫ x, ρ x * (c * g x) = 0 := by
      simp_rw [mul_left_comm (ρ _), integral_const_mul]
      rw [hint_zero ρ (b.contDiff_normed (n := ⊤)) b.hasCompactSupport_normed, mul_zero]
    linarith
  ext x; exact sub_eq_zero.mp (hg_zero x)

private lemma exists_basis_subset_of_span_eq_top {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : Submodule.span ℝ S = ⊤) : ∃ v : Fin n → (Fin n → ℝ), (∀ j, v j ∈ S) ∧ LinearIndependent ℝ v := by
  obtain ⟨t, htS, htspan, htli⟩ := exists_linearIndependent ℝ S
  let b := Module.Basis.mk htli (by simp [Subtype.range_coe_subtype, htspan, hS])
  let _ : Fintype t := b.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 ℝ (Fin n → ℝ))
  have hcard : Fintype.card t = n := by
    have := Module.finrank_eq_card_basis b; rw [Module.finrank_fin_fun] at this; exact this.symm
  let e : Fin n ≃ t := (Fintype.equivFinOfCardEq hcard).symm
  exact ⟨fun j => (e j).1, fun j => htS (e j).2, htli.comp e e.injective⟩

private lemma lp_to_compact_l1_tendsto {n : ℕ} {f : ℕ → (Fin n → ℝ) → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hf_meas : ∀ k, AEStronglyMeasurable (f k) volume)
    (hf_tends : Tendsto (fun k => eLpNorm (f k) (ENNReal.ofReal p) volume) atTop (𝓝 0))
    {ψ : (Fin n → ℝ) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hsψ : HasCompactSupport ψ) :
    Tendsto (fun k => ∫ x, f k x * ψ x) atTop (𝓝 0) := by
  let K := tsupport ψ
  have hK_fin : volume K < ⊤ := hsψ.measure_lt_top
  obtain ⟨C, hC⟩ := hsψ.exists_bound_of_continuousOn hψ.continuous.continuousOn
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using hp
  have hrpow_nn : 0 ≤ 1 - (ENNReal.ofReal p).toReal⁻¹ := by
    rw [ENNReal.toReal_ofReal (by linarith)]; linarith [inv_le_one_of_one_le₀ hp]
  have hbound : ∀ᶠ k in atTop, ‖∫ x, f k x * ψ x‖ ≤
      max C 0 * ((volume K) ^ (1 - (ENNReal.ofReal p).toReal⁻¹)).toReal * (eLpNorm (f k) (ENNReal.ofReal p) volume).toReal := by
    filter_upwards [hf_tends.eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))] with k hk1
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (f := fun x => f k x * ψ x) fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]]
    have hl1 : eLpNorm (f k) 1 (volume.restrict K) ≤
        eLpNorm (f k) (ENNReal.ofReal p) volume * (volume K) ^ (1 - (ENNReal.ofReal p).toReal⁻¹) := by
      have h1 : eLpNorm (f k) 1 (volume.restrict K) ≤ eLpNorm (f k) (ENNReal.ofReal p) (volume.restrict K) *
          ((volume.restrict K) univ) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal p).toReal) :=
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp_ge1 (hf_meas k).restrict
      simp only [Measure.restrict_apply_univ, one_div, ENNReal.toReal_one, inv_one] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (eLpNorm_mono_measure (f k) Measure.restrict_le_self) (by positivity))
    have h_int_f : Integrable (f k) (volume.restrict K) :=
      memLp_one_iff_integrable.mp ⟨(hf_meas k).restrict,
        hl1.trans_lt (ENNReal.mul_lt_top (hk1.trans_le le_top) (ENNReal.rpow_lt_top_of_nonneg hrpow_nn hK_fin.ne))⟩
    calc ‖∫ x in K, f k x * ψ x‖
        ≤ ∫ x in K, ‖f k x * ψ x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in K, max C 0 * ‖f k x‖ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (h_int_f.norm.const_mul _) ?_
          filter_upwards with x
          by_cases hx : x ∈ K
          · rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right ((hC x hx).trans (le_max_left _ _)) (norm_nonneg _)
          · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, norm_zero]; positivity
      _ = max C 0 * (eLpNorm (f k) 1 (volume.restrict K)).toReal := by
          rw [integral_const_mul, eLpNorm_one_eq_lintegral_enorm, ← integral_norm_eq_lintegral_enorm (hf_meas k).restrict]
      _ ≤ max C 0 * ((volume K) ^ (1 - (ENNReal.ofReal p).toReal⁻¹)).toReal *
            (eLpNorm (f k) (ENNReal.ofReal p) volume).toReal := by
          have htoR : (eLpNorm (f k) 1 (volume.restrict K)).toReal ≤
              (eLpNorm (f k) (ENNReal.ofReal p) volume).toReal * ((volume K) ^ (1 - (ENNReal.ofReal p).toReal⁻¹)).toReal := by
            rw [← ENNReal.toReal_mul]
            exact ENNReal.toReal_mono (ENNReal.mul_lt_top (hk1.trans_le le_top)
              (ENNReal.rpow_lt_top_of_nonneg hrpow_nn hK_fin.ne)).ne hl1
          nlinarith [le_max_right C 0]
  have hr_tends : Tendsto (fun k => max C 0 * ((volume K) ^ (1 - (ENNReal.ofReal p).toReal⁻¹)).toReal *
      (eLpNorm (f k) (ENNReal.ofReal p) volume).toReal) atTop (𝓝 0) := by
    have h0 := (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp hf_tends
    simpa using h0.const_mul (max C 0 * ((volume K) ^ (1 - (ENNReal.ofReal p).toReal⁻¹)).toReal)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound hr_tends)

private lemma contDiff_matrix_det {n : ℕ} {M : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j, ContDiff ℝ ∞ (fun x => M x i j)) : ContDiff ℝ ∞ (fun x => (M x).det) := by
  simp_rw [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => hM (σ i) i)

private lemma contDiff_matrix_adjugate {n : ℕ} {M : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j, ContDiff ℝ ∞ (fun x => M x i j)) (j r : Fin n) : ContDiff ℝ ∞ (fun x => (M x).adjugate j r) := by
  simp_rw [Matrix.adjugate_apply]
  refine contDiff_matrix_det fun a b => ?_
  by_cases ha : a = r
  · subst ha; simpa [Matrix.updateRow_self] using contDiff_const
  · simpa [Matrix.updateRow_ne ha] using hM a b

end OMA.P464402

open OMA.P464402 in
theorem OMA.solution : type_of% @OMA.S_mo_464402.main := by
  classical
  intro n m hn X hX hHorm Ω hΩ_open hΩ_bdd p hp v hv ⟨uSeq, hu_c, hu_v, hu_X⟩
  obtain ⟨n', hn'⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
  subst hn'
  let vt : (Fin (n' + 1) → ℝ) → ℝ := Ω.indicator v
  have hvt_meas : AEStronglyMeasurable vt volume := (aestronglyMeasurable_indicator_iff hΩ_open.measurableSet).mpr hv.aestronglyMeasurable
  have hvt_memLp : MemLp vt (ENNReal.ofReal p) volume := by
    obtain ⟨k0, hk0⟩ := (hu_v.eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))).exists
    have heq : eLpNorm (uSeq k0 - vt) (ENNReal.ofReal p) volume = eLpNorm (uSeq k0 - v) (ENNReal.ofReal p) (volume.restrict Ω) := by
      rw [← eLpNorm_restrict_eq_of_support_subset (f := uSeq k0 - vt) (s := Ω) (fun x hx => by
        by_contra hxΩ; exact hx (by simp [vt, hxΩ, image_eq_zero_of_notMem_tsupport fun hm => hxΩ ((hu_c k0).2.2 hm)]))]
      exact eLpNorm_congr_ae (ae_restrict_of_forall_mem hΩ_open.measurableSet fun x hx => by simp [vt, hx])
    have hsk_mem : MemLp (uSeq k0) (ENNReal.ofReal p) volume := (hu_c k0).1.continuous.memLp_of_hasCompactSupport (hu_c k0).2.1
    have hsub_mem : MemLp (uSeq k0 - vt) (ENNReal.ofReal p) volume :=
      ⟨(hu_c k0).1.continuous.aestronglyMeasurable.sub hvt_meas, heq ▸ hk0.trans_le le_top⟩
    simpa using hsk_mem.sub hsub_mem
  have hvt_loc : LocallyIntegrable vt volume := hvt_memLp.locallyIntegrable (by simpa using hp)
  have hint_vf : ∀ {ψ : (Fin (n' + 1) → ℝ) → ℝ}, Continuous ψ → HasCompactSupport ψ → Integrable (fun x => vt x * ψ x) :=
    fun hψ hsψ => by simpa [smul_eq_mul] using hvt_loc.integrable_smul_right_of_hasCompactSupport hψ hsψ
  let L : Set ((Fin (n' + 1) → ℝ) → (Fin (n' + 1) → ℝ)) :=
    {Y | ContDiff ℝ ∞ Y ∧ ∀ φ : (Fin (n' + 1) → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∫ x, vt x * vfAdj Y φ x = 0}
  have hX_in_L : ∀ i : Fin m, X i ∈ L := fun i => ⟨hX i, fun φ hφ hsφ => by
    let ψ := vfAdj (X i) φ
    have hψc : ContDiff ℝ ∞ ψ := contDiff_vfAdj (hX i) hφ
    have hsψ : HasCompactSupport ψ := hasCompactSupport_vfAdj (X i) hsφ
    have hseq_eq : ∀ k, ∫ x, vt x * ψ x = (∫ x, (vt x - uSeq k x) * ψ x) + (∫ x, fderiv ℝ (uSeq k) x (X i x) * φ x) := fun k => by
      have hi1 := hint_vf hψc.continuous hsψ
      have hi2 : Integrable (fun x => uSeq k x * ψ x) :=
        ((hu_c k).1.continuous.mul hψc.continuous).integrable_of_hasCompactSupport hsψ.mul_left
      have hsplit : ∫ x, vt x * ψ x = (∫ x, (vt x - uSeq k x) * ψ x) + (∫ x, uSeq k x * ψ x) := by
        rw [← integral_add ((hi1.sub hi2).congr (ae_of_all _ fun x => by dsimp only [Pi.sub_apply]; ring)) hi2]
        congr 1; ext x; ring
      rw [hsplit]; congr 1; exact (integral_vf_mul_eq (hX i) (hu_c k).1 hφ (hu_c k).2.1 hsφ).symm
    have ht1 : Tendsto (fun k => ∫ x, (vt x - uSeq k x) * ψ x) atTop (𝓝 0) := by
      refine lp_to_compact_l1_tendsto hp (fun k => hvt_meas.sub (hu_c k).1.continuous.aestronglyMeasurable) ?_ hψc hsψ
      have heq_norm : ∀ k, eLpNorm (vt - uSeq k) (ENNReal.ofReal p) volume =
          eLpNorm (uSeq k - v) (ENNReal.ofReal p) (volume.restrict Ω) := fun k => by
        rw [show vt - uSeq k = -(uSeq k - vt) by ext x; simp, eLpNorm_neg,
          ← eLpNorm_restrict_eq_of_support_subset (f := uSeq k - vt) (s := Ω) (fun x hx => by
            by_contra hxΩ; exact hx (by simp [vt, hxΩ, image_eq_zero_of_notMem_tsupport fun hm => hxΩ ((hu_c k).2.2 hm)]))]
        exact eLpNorm_congr_ae (ae_restrict_of_forall_mem hΩ_open.measurableSet fun x hx => by simp [vt, hx])
      exact hu_v.congr' (Eventually.of_forall fun k => (heq_norm k).symm)
    have ht2 : Tendsto (fun k => ∫ x, fderiv ℝ (uSeq k) x (X i x) * φ x) atTop (𝓝 0) := by
      refine lp_to_compact_l1_tendsto hp (fun k =>
        (((hu_c k).1.fderiv_right (by simp)).clm_apply (hX i)).continuous.aestronglyMeasurable) ?_ hφ hsφ
      have heq_norm : ∀ k, eLpNorm (fun x => fderiv ℝ (uSeq k) x (X i x)) (ENNReal.ofReal p) volume =
          eLpNorm (fun x => fderiv ℝ (uSeq k) x (X i x)) (ENNReal.ofReal p) (volume.restrict Ω) := fun k =>
        (eLpNorm_restrict_eq_of_support_subset (s := Ω) (fun x hx => by
          by_contra hxΩ
          have hzero_nhds : ∀ᶠ y in 𝓝 x, uSeq k y = 0 :=
            Filter.eventually_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds (fun hm => hxΩ ((hu_c k).2.2 hm)))
              fun _ hy => image_eq_zero_of_notMem_tsupport hy
          exact hx (by simp [((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hzero_nhds).fderiv]))).symm
      exact (hu_X i).congr' (Eventually.of_forall fun k => (heq_norm k).symm)
    have ht_sum := ht1.add ht2; rw [add_zero] at ht_sum
    exact tendsto_const_nhds_iff.mp (ht_sum.congr fun k => (hseq_eq k).symm)⟩
  have hLie_in_L : ∀ Y, InLieGen X Y → Y ∈ L := fun Y hY => by
    induction hY with
    | gen i => exact hX_in_L i
    | add _ _ ih1 ih2 =>
      refine ⟨ih1.1.add ih2.1, fun φ hφ hsφ => ?_⟩
      simp_rw [vfAdj_add (ih1.1.of_le (by simp)) (ih2.1.of_le (by simp)) (hφ.of_le (by simp)), Pi.add_apply, mul_add]
      rw [integral_add (hint_vf (contDiff_vfAdj ih1.1 hφ).continuous (hasCompactSupport_vfAdj _ hsφ))
        (hint_vf (contDiff_vfAdj ih2.1 hφ).continuous (hasCompactSupport_vfAdj _ hsφ)), ih1.2 φ hφ hsφ, ih2.2 φ hφ hsφ, add_zero]
    | smul c _ ih =>
      refine ⟨ih.1.const_smul c, fun φ hφ hsφ => ?_⟩
      simp_rw [vfAdj_smul_const c (ih.1.of_le (by simp)) (hφ.of_le (by simp)), Pi.smul_apply, smul_eq_mul,
        mul_left_comm (vt _), integral_const_mul, ih.2 φ hφ hsφ, mul_zero]
    | bracket _ _ ih1 ih2 =>
      refine ⟨contDiff_lieBracket ih1.1 ih2.1, fun φ hφ hsφ => ?_⟩
      rw [vfAdj_bracket ih1.1 ih2.1 hφ hsφ]; simp_rw [Pi.sub_apply, mul_sub]
      rw [integral_sub
        (hint_vf (contDiff_vfAdj ih2.1 (contDiff_vfAdj ih1.1 hφ)).continuous (hasCompactSupport_vfAdj _ (hasCompactSupport_vfAdj _ hsφ)))
        (hint_vf (contDiff_vfAdj ih1.1 (contDiff_vfAdj ih2.1 hφ)).continuous (hasCompactSupport_vfAdj _ (hasCompactSupport_vfAdj _ hsφ))),
        ih2.2 _ (contDiff_vfAdj ih1.1 hφ) (hasCompactSupport_vfAdj _ hsφ), ih1.2 _ (contDiff_vfAdj ih2.1 hφ) (hasCompactSupport_vfAdj _ hsφ), sub_self]
  have h_loc : ∀ x₀ : Fin (n' + 1) → ℝ, ∃ δ > 0, ∀ ψ : (Fin (n' + 1) → ℝ) → ℝ,
      ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ ball x₀ δ →
      ∀ r : Fin (n' + 1), ∫ x, vt x * fderiv ℝ ψ x (Pi.single r 1) = 0 := fun x₀ => by
    obtain ⟨Y_fin, hY_gen, hY_li⟩ := exists_basis_subset_of_span_eq_top (hHorm x₀)
    have hY_mem : ∀ j, ∃ Y, InLieGen X Y ∧ Y_fin j = Y x₀ := fun j => by obtain ⟨Y, h1, h2⟩ := hY_gen j; exact ⟨Y, h1, h2.symm⟩
    choose Yf hYf_gen hYf_eq using hY_mem
    have hYf_L : ∀ j, Yf j ∈ L := fun j => hLie_in_L (Yf j) (hYf_gen j)
    let A : (Fin (n' + 1) → ℝ) → Matrix (Fin (n' + 1)) (Fin (n' + 1)) ℝ := fun x r j => Yf j x r
    have hdet0 : (A x₀).det ≠ 0 := fun hd => by
      obtain ⟨w, hw0, hAw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd; apply hw0; ext j
      have hsum : ∑ k, w k • Y_fin k = 0 := by ext r; simpa [A, hYf_eq, Matrix.mulVec, dotProduct, mul_comm] using congr_fun hAw r
      exact Fintype.linearIndependent_iff.mp hY_li w hsum j
    have hA_c : ∀ r j, ContDiff ℝ ∞ (fun x => A x r j) := fun r j => (contDiff_apply ℝ ℝ r).comp (hYf_L j).1
    have hdet_c : ContDiff ℝ ∞ (fun x => (A x).det) := contDiff_matrix_det hA_c
    obtain ⟨δ, hδ_pos, hδ⟩ := isOpen_iff.mp (isOpen_ne_fun hdet_c.continuous continuous_const) x₀ hdet0
    refine ⟨δ, hδ_pos, fun ψ hψ hsψ hsub r => ?_⟩
    let η : Fin (n' + 1) → (Fin (n' + 1) → ℝ) → ℝ := fun j x => if x ∈ ball x₀ δ then (A x).adjugate j r / (A x).det * ψ x else 0
    have hη_c : ∀ j, ContDiff ℝ ∞ (η j) := fun j => contDiff_iff_contDiffAt.mpr fun x => by
      by_cases hx : x ∈ ball x₀ δ
      · exact (((contDiff_matrix_adjugate hA_c j r).contDiffAt.div hdet_c.contDiffAt (hδ hx)).mul hψ.contDiffAt).congr_of_eventuallyEq
          (Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy => by simp only [η, if_pos hy, Pi.div_apply])
      · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
          (Filter.eventually_of_mem ((isClosed_tsupport ψ).isOpen_compl.mem_nhds (fun hm => hx (hsub hm)))
            fun y hy => by simp only [η, image_eq_zero_of_notMem_tsupport hy, mul_zero, ite_self])
    have hη_supp : ∀ j, HasCompactSupport (η j) := fun j =>
      hsψ.mono (fun x hx => by by_contra h0; exact hx (by simp only [η, Function.notMem_support.mp h0, mul_zero, ite_self]))
    have hsum_vf : ∀ x, ∑ j, vfAdj (Yf j) (η j) x = - fderiv ℝ ψ x (Pi.single r 1) := fun x => by
      simp_rw [vfAdj]; rw [Finset.sum_neg_distrib, Finset.sum_comm]
      have hterm : ∀ s : Fin (n' + 1), ∑ j : Fin (n' + 1), fderiv ℝ (fun y => Yf j y s * η j y) x (Pi.single s 1) =
            fderiv ℝ (fun y => if s = r then ψ y else 0) x (Pi.single s 1) := fun s => by
        have hd_j : ∀ j, DifferentiableAt ℝ (fun y => Yf j y s * η j y) x := fun j =>
          (((contDiff_apply ℝ ℝ s).comp (hYf_L j).1).mul (hη_c j)).differentiable (by simp) x
        rw [← sum_apply, ← fderiv_fun_sum (fun j _ => hd_j j)]
        congr 2; ext y
        by_cases hy : y ∈ ball x₀ δ
        · have hmul : ∑ j : Fin (n' + 1), A y s j * (A y).adjugate j r = if s = r then (A y).det else 0 := by
            simpa [Matrix.mul_apply, Matrix.one_apply] using congr_fun (congr_fun (Matrix.mul_adjugate (A y)) s) r
          calc ∑ j, Yf j y s * η j y
              = ∑ j, (A y s j * (A y).adjugate j r) / (A y).det * ψ y :=
                  Finset.sum_congr rfl fun j _ => by simp only [η, if_pos hy, A]; ring
            _ = (∑ j, A y s j * (A y).adjugate j r) / (A y).det * ψ y := by rw [← Finset.sum_mul, ← Finset.sum_div]
            _ = (if s = r then (A y).det else 0) / (A y).det * ψ y := by rw [hmul]
            _ = if s = r then ψ y else 0 := by
              by_cases hsr : s = r
              · simp [hsr, div_self (hδ hy)]
              · simp [hsr]
        · simp [η, image_eq_zero_of_notMem_tsupport (fun hm => hy (hsub hm))]
      simp_rw [hterm, neg_inj]
      trans ∑ s : Fin (n' + 1), if s = r then fderiv ℝ ψ x (Pi.single r 1) else 0
      · exact Finset.sum_congr rfl fun s _ => by by_cases hsr : s = r; { subst hsr; simp }; { simp [hsr] }
      · simp
    have hzero_sum : ∫ x, vt x * ∑ j, vfAdj (Yf j) (η j) x = 0 := by
      simp_rw [Finset.mul_sum]
      rw [MeasureTheory.integral_finsetSum _ fun j _ =>
        hint_vf (contDiff_vfAdj (hYf_L j).1 (hη_c j)).continuous (hasCompactSupport_vfAdj _ (hη_supp j))]
      exact Finset.sum_eq_zero fun j _ => (hYf_L j).2 (η j) (hη_c j) (hη_supp j)
    have hneg : ∫ x, vt x * (- fderiv ℝ ψ x (Pi.single r 1)) = 0 := by simpa only [hsum_vf] using hzero_sum
    simpa [mul_neg, integral_neg, neg_eq_zero] using hneg
  choose δ hδ_pos hδ_int using h_loc
  obtain ⟨R0, hR0⟩ := hΩ_bdd.subset_ball (0 : Fin (n' + 1) → ℝ)
  let R : ℝ := max R0 0 + 1
  have hΩ_ball : Ω ⊆ ball (0 : Fin (n' + 1) → ℝ) R := hR0.trans (ball_subset_ball (by linarith [le_max_left R0 0]))
  have hcov : closedBall (0 : Fin (n' + 1) → ℝ) (R + 2) ⊆ ⋃ x₀, ball x₀ (δ x₀ / 2) :=
    fun x _ => mem_iUnion.mpr ⟨x, mem_ball_self (half_pos (hδ_pos x))⟩
  obtain ⟨t, ht_cov⟩ := (isCompact_closedBall (0 : Fin (n' + 1) → ℝ) (R + 2)).elim_finite_subcover
    (fun x₀ => ball x₀ (δ x₀ / 2)) (fun _ => isOpen_ball) hcov
  have ht_ne : t.Nonempty := by
    obtain ⟨x₀, hx₀t, _⟩ := mem_iUnion₂.mp (ht_cov (mem_closedBall_self (by positivity)))
    exact ⟨x₀, hx₀t⟩
  let ε₀ : ℝ := min (1 / 2) (t.inf' ht_ne (fun x₀ => δ x₀ / 2))
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) ((Finset.lt_inf'_iff ht_ne).mpr fun x₀ _ => half_pos (hδ_pos x₀))
  let b : ℕ → ContDiffBump (0 : Fin (n' + 1) → ℝ) := fun k =>
    ⟨1 / (2 * ((k : ℝ) + 1)), 1 / ((k : ℝ) + 1), by positivity, by
      rw [show (1 : ℝ) / (2 * ((k : ℝ) + 1)) = (1 / ((k : ℝ) + 1)) / 2 by field_simp]
      exact half_lt_self (by positivity)⟩
  let f : ℕ → (Fin (n' + 1) → ℝ) → ℝ := fun k => (b k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] vt
  have hf_zero_Ω : ∀ᶠ k in atTop, ∀ x ∈ Ω, f k x = 0 := by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε₀_pos
    filter_upwards [eventually_ge_atTop N] with k hk
    have hk_lt : (1 : ℝ) / ((k : ℝ) + 1) < ε₀ :=
      lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by gcongr)) hN
    have hdiff : ∀ y, HasFDerivAt (f k)
        ((fderiv ℝ ((b k).normed volume) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompL _, volume] vt) y) y :=
      fun y => (b k).hasCompactSupport_normed.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
        ((b k).contDiff_normed (n := 1)) hvt_loc y
    have hconst : ∀ y ∈ ball (0 : Fin (n' + 1) → ℝ) (R + 2), fderiv ℝ (f k) y = 0 := fun y hy => by
      obtain ⟨x₀, hx₀t, hyx₀⟩ := mem_iUnion₂.mp (ht_cov (ball_subset_closedBall hy))
      have hk_dx₀ : (1 : ℝ) / ((k : ℝ) + 1) < δ x₀ / 2 := hk_lt.trans_le ((min_le_right _ _).trans (Finset.inf'_le _ hx₀t))
      let ψ : (Fin (n' + 1) → ℝ) → ℝ := fun x => (b k).normed volume (y - x)
      have hψ_c : ContDiff ℝ ∞ ψ := ((b k).contDiff_normed (n := ⊤)).comp (contDiff_const.sub contDiff_id)
      have hsψ : HasCompactSupport ψ := (b k).hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft y)
      have hsub : tsupport ψ ⊆ ball x₀ (δ x₀) := by
        refine (closure_minimal (t := closedBall y (1 / ((k : ℝ) + 1))) (fun x hx => ?_) isClosed_closedBall).trans (fun z hz => ?_)
        · by_contra hnx; rw [mem_closedBall, not_le] at hnx
          exact hx (by
            change (b k).normed volume (y - x) = 0
            rw [← Function.notMem_support, (b k).support_normed_eq, mem_ball,
              dist_zero_right, not_lt, ← dist_eq_norm, dist_comm]
            exact hnx.le)
        · rw [mem_closedBall] at hz; rw [mem_ball] at hyx₀ ⊢; linarith [dist_triangle z y x₀]
      have hvt_sub : LocallyIntegrable (fun t => vt (y - t)) volume :=
        (hvt_memLp.comp_measurePreserving (Measure.measurePreserving_sub_left volume y)).locallyIntegrable (by simpa using hp)
      have hint_L : Integrable (fun t =>
          ((ContinuousLinearMap.lsmul ℝ ℝ).precompL (Fin (n' + 1) → ℝ)) (fderiv ℝ ((b k).normed volume) t) (vt (y - t))) volume := by
        have h_eq : (fun t => ((ContinuousLinearMap.lsmul ℝ ℝ).precompL (Fin (n' + 1) → ℝ))
            (fderiv ℝ ((b k).normed volume) t) (vt (y - t))) = fun t => vt (y - t) • fderiv ℝ ((b k).normed volume) t := by
          ext t v; simp [mul_comm]
        rw [h_eq]
        exact hvt_sub.integrable_smul_right_of_hasCompactSupport
          (((b k).contDiff_normed (n := 1)).continuous_fderiv one_ne_zero) ((b k).hasCompactSupport_normed.fderiv ℝ)
      rw [(hdiff y).fderiv]; ext v'
      have hcomp_zero : ∀ r' : Fin (n' + 1),
          ((fderiv ℝ ((b k).normed volume) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompL _, volume] vt) y) (Pi.single r' 1) = 0 := by
        intro r'
        change (∫ t, ((ContinuousLinearMap.lsmul ℝ ℝ).precompL (Fin (n' + 1) → ℝ))
          (fderiv ℝ ((b k).normed volume) t) (vt (y - t))) (Pi.single r' 1) = 0
        rw [ContinuousLinearMap.integral_apply hint_L]
        simp_rw [ContinuousLinearMap.precompL_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_comm _ (vt (y - _))]
        have hch : ∫ t, vt (y - t) * fderiv ℝ ((b k).normed volume) t (Pi.single r' 1) =
            ∫ x, vt x * fderiv ℝ ((b k).normed volume) (y - x) (Pi.single r' 1) := by
          simpa [sub_sub_cancel] using integral_sub_left_eq_self
            (fun u => vt u * fderiv ℝ ((b k).normed volume) (y - u) (Pi.single r' 1)) volume y
        have hderiv : ∀ x, fderiv ℝ ((b k).normed volume) (y - x) (Pi.single r' 1) = - fderiv ℝ ψ x (Pi.single r' 1) := by
          intro x
          have h1 : HasFDerivAt ψ
              ((fderiv ℝ ((b k).normed volume) (y - x)).comp ((0 : _ →L[ℝ] _) - ContinuousLinearMap.id ℝ _)) x :=
            (((b k).contDiff_normed (n := 1)).differentiable one_ne_zero (y - x)).hasFDerivAt.comp x
              ((hasFDerivAt_const y x).sub (hasFDerivAt_id x))
          rw [h1.fderiv]
          simp
        rw [hch]; simp_rw [hderiv, mul_neg, integral_neg, hδ_int x₀ ψ hψ_c hsψ hsub r', neg_zero]
      have hv' : v' = ∑ r', v' r' • Pi.single r' (1 : ℝ) := by ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv', map_sum]
      simp_rw [map_smul, hcomp_zero, smul_zero, Finset.sum_const_zero, zero_apply]
    let z : Fin (n' + 1) → ℝ := (R + 3 / 2) • Pi.single (M := fun _ => ℝ) (0 : Fin (n' + 1)) 1
    have hz_norm : ‖z‖ = R + 3 / 2 := by
      have h1 : ‖Pi.single (M := fun _ => ℝ) (0 : Fin (n' + 1)) (1 : ℝ)‖ = 1 := by simp [Pi.norm_single]
      rw [norm_smul, h1, mul_one, Real.norm_of_nonneg (by positivity)]
    have hf_const : ∀ x ∈ ball (0 : Fin (n' + 1) → ℝ) (R + 2), f k x = f k z := fun x hx =>
      isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball _ _).isPreconnected
        (fun y _ => (hdiff y).differentiableAt.differentiableWithinAt) hconst hx (by rw [mem_ball_zero_iff, hz_norm]; linarith)
    have hfz : f k z = 0 := by
      change ∫ t, ContinuousLinearMap.lsmul ℝ ℝ ((b k).normed volume t) (vt (z - t)) = 0
      refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
      simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      by_cases ht : ‖t‖ < 1 / ((k : ℝ) + 1)
      · have ht_half : ‖t‖ < 1 / 2 := ht.trans (hk_lt.trans_le (min_le_left _ _))
        have hzt : R < ‖z - t‖ := by linarith [norm_sub_norm_le z t, hz_norm]
        have hnotΩ : z - t ∉ Ω := fun hm => by have := hΩ_ball hm; rw [mem_ball_zero_iff] at this; linarith
        simp [vt, hnotΩ]
      · have h0 : (b k).normed volume t = 0 := by
          rw [← Function.notMem_support, (b k).support_normed_eq, mem_ball, dist_zero_right]; exact ht
        simp [h0]
    intro x hx; rw [hf_const x (hΩ_ball.trans (ball_subset_ball (by linarith)) hx), hfz]
  have hae : ∀ᵐ x ∂volume, Tendsto (fun k => f k x) atTop (𝓝 (vt x)) :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2)
      tendsto_one_div_add_atTop_nhds_zero_nat
      (Eventually.of_forall fun k => by
        dsimp [b]; have : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        rw [show 2 * (1 / (2 * ((k : ℝ) + 1))) = 1 / ((k : ℝ) + 1) by field_simp]) hvt_loc
  filter_upwards [ae_restrict_mem hΩ_open.measurableSet, ae_restrict_of_ae hae] with x hxΩ hx_tend
  have hvt0 : vt x = 0 := tendsto_nhds_unique hx_tend
    (tendsto_const_nhds.congr' ((hf_zero_Ω.mono fun k hk => hk x hxΩ).mono fun _ h => h.symm))
  simpa [vt, hxΩ] using hvt0
