import OMAStatements.S_mo_466095
import Mathlib

open Filter Topology

namespace OMA.S_mo_466095

private def φOf (z : ℂ) : Multiplicative ℕ →* ℂ where
  toFun m := z ^ (Multiplicative.toAdd m)
  map_one' := by simp
  map_mul' a b := by simp [pow_add]

private def ΦExt : Set (Multiplicative ℕ →* ℂ) :=
  {φ | ∃ z : ℂ, 1 ≤ ‖z‖ ∧ φ = φOf z}

private lemma psum_eq_sum (f : Multiplicative ℕ → ℂ) (z : ℂ) (N : ℕ) :
    psum f (φOf z) (Multiplicative.ofAdd N) =
      ∑ k ∈ Finset.range (N + 1), f (Multiplicative.ofAdd k) * z ^ k := by
  unfold psum
  have hset : Set.Iic (Multiplicative.ofAdd N) =
      ((Finset.range (N + 1)).image Multiplicative.ofAdd : Set (Multiplicative ℕ)) := by
    ext m
    simp only [Set.mem_Iic, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
    constructor
    · intro hm
      refine ⟨Multiplicative.toAdd m, ?_, rfl⟩
      have : Multiplicative.toAdd m ≤ N := hm
      omega
    · rintro ⟨k, hk, rfl⟩
      change k ≤ N
      omega
  rw [hset, finsum_mem_coe_finset, Finset.sum_image (fun a _ b _ h => Multiplicative.ofAdd.injective h)]
  rfl

private lemma tendsto_term_zero_of_seriesTo {f : Multiplicative ℕ → ℂ} {z s : ℂ}
    (h : SeriesTo f (φOf z) s) :
    Tendsto (fun k : ℕ => f (Multiplicative.ofAdd k) * z ^ k) atTop (𝓝 0) := by
  have hnat : Tendsto (fun N : ℕ => psum f (φOf z) (Multiplicative.ofAdd N)) atTop (𝓝 s) :=
    h.comp (tendsto_atTop_atTop.mpr fun b => ⟨Multiplicative.toAdd b, fun n hn => hn⟩)
  simp_rw [psum_eq_sum] at hnat
  have hshift : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (N + 2),
      f (Multiplicative.ofAdd k) * z ^ k) atTop (𝓝 s) :=
    hnat.comp (tendsto_add_atTop_nat 1)
  have hsub := hshift.sub hnat
  rw [sub_self] at hsub
  have hdiff : ∀ N : ℕ,
      (∑ k ∈ Finset.range (N + 2), f (Multiplicative.ofAdd k) * z ^ k) -
      (∑ k ∈ Finset.range (N + 1), f (Multiplicative.ofAdd k) * z ^ k) =
      f (Multiplicative.ofAdd (N + 1)) * z ^ (N + 1) := by
    intro N
    rw [Finset.sum_range_succ, add_sub_cancel_left]
  simp_rw [hdiff] at hsub
  exact (tendsto_add_atTop_iff_nat 1).mp hsub

private lemma isGFS_ΦExt : IsGFS ΦExt := by
  refine ⟨Nat.lt_wfRel.wf, fun a b => Set.finite_Icc a b,
    ⟨φOf 1, 1, by simp, rfl⟩, ?_⟩
  intro f U hUopen hUne hU0
  let ψ : {z : ℂ // 1 ≤ ‖z‖} → ↥ΦExt := fun z => ⟨φOf z.1, z.1, z.2, rfl⟩
  let _ : TopologicalSpace ↥ΦExt := ptTop ΦExt
  have hψcont : @Continuous _ _ inferInstance (ptTop ΦExt) ψ := by
    rw [ptTop, continuous_induced_rng]
    exact continuous_pi fun m => continuous_subtype_val.pow _
  have hVopen : IsOpen (ψ ⁻¹' U) := hUopen.preimage hψcont
  rcases hUne with ⟨⟨φ₀, z₀, hz₀, rfl⟩, hφ₀U⟩
  have hz₀V : (⟨z₀, hz₀⟩ : {z : ℂ // 1 ≤ ‖z‖}) ∈ ψ ⁻¹' U := hφ₀U
  rw [Metric.isOpen_iff] at hVopen
  rcases hVopen ⟨z₀, hz₀⟩ hz₀V with ⟨ε, hεpos, hball⟩
  have hz₀pos : 0 < ‖z₀‖ := lt_of_lt_of_le zero_lt_one hz₀
  let c : ℂ := ((1 + ε / (2 * ‖z₀‖) : ℝ) : ℂ) * z₀
  let w₀ : ℂ := ((1 + 3 * ε / (4 * ‖z₀‖) : ℝ) : ℂ) * z₀
  have hc_norm : ‖c‖ = ‖z₀‖ + ε / 2 := by
    dsimp [c]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    field_simp [ne_of_gt hz₀pos]
  have hw₀_norm : ‖w₀‖ = ‖z₀‖ + 3 * ε / 4 := by
    dsimp [w₀]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    field_simp [ne_of_gt hz₀pos]
  have hw₀_dist : ‖w₀ - z₀‖ = 3 * ε / 4 := by
    have heq : w₀ - z₀ = ((3 * ε / (4 * ‖z₀‖) : ℝ) : ℂ) * z₀ := by
      dsimp [w₀]; push_cast; ring
    rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    field_simp [ne_of_gt hz₀pos]
  have hc_dist : ‖c - z₀‖ = ε / 2 := by
    have heq : c - z₀ = ((ε / (2 * ‖z₀‖) : ℝ) : ℂ) * z₀ := by
      dsimp [c]; push_cast; ring
    rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    field_simp [ne_of_gt hz₀pos]
  have hw₀_ge1 : 1 ≤ ‖w₀‖ := by linarith
  have hw₀_mem : ψ ⟨w₀, hw₀_ge1⟩ ∈ U := by
    apply hball
    change dist w₀ z₀ < ε
    rw [dist_eq_norm, hw₀_dist]
    linarith
  have hterm0 := tendsto_term_zero_of_seriesTo (hU0 (ψ ⟨w₀, hw₀_ge1⟩) hw₀_mem)
  have hbdd : ∃ C : ℝ, ∀ k : ℕ, ‖f (Multiplicative.ofAdd k)‖ * ‖w₀‖ ^ k ≤ C := by
    have hnorm : Tendsto (fun k => ‖f (Multiplicative.ofAdd k) * w₀ ^ k‖) atTop (𝓝 0) := by
      simpa using hterm0.norm
    rcases (Metric.tendsto_atTop.mp hnorm 1 zero_lt_one) with ⟨N, hN⟩
    refine ⟨1 + ∑ k ∈ Finset.range N, ‖f (Multiplicative.ofAdd k)‖ * ‖w₀‖ ^ k, fun k => ?_⟩
    by_cases hk : k < N
    · have hle : ‖f (Multiplicative.ofAdd k)‖ * ‖w₀‖ ^ k ≤
          ∑ j ∈ Finset.range N, ‖f (Multiplicative.ofAdd j)‖ * ‖w₀‖ ^ j :=
        Finset.single_le_sum (f := fun j => ‖f (Multiplicative.ofAdd j)‖ * ‖w₀‖ ^ j)
          (fun _ _ => by positivity) (Finset.mem_range.mpr hk)
      linarith
    · have hlt := hN k (not_lt.mp hk)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_mul, norm_pow] at hlt
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range N, ‖f (Multiplicative.ofAdd j)‖ * ‖w₀‖ ^ j :=
        Finset.sum_nonneg (fun _ _ => by positivity)
      linarith
  rcases hbdd with ⟨C, hC⟩
  let gseq : ℕ → ℂ := fun k => f (Multiplicative.ofAdd k)
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ gseq
  have hrad : (‖w₀‖₊ : ENNReal) ≤ p.radius := by
    apply p.le_radius_of_bound C
    intro k
    rw [FormalMultilinearSeries.ofScalars_norm]
    exact hC k
  have hrpos : 0 < p.radius :=
    lt_of_lt_of_le (ENNReal.coe_pos.mpr (lt_of_lt_of_le zero_lt_one hw₀_ge1)) hrad
  have hfps : HasFPowerSeriesOnBall p.sum p 0 p.radius := p.hasFPowerSeriesOnBall hrpos
  have hana : AnalyticOnNhd ℂ p.sum (Metric.eball 0 p.radius) := hfps.analyticOnNhd
  have hball_sub : Metric.ball c (ε / 4) ⊆ Metric.eball 0 p.radius := by
    intro z hz
    rw [Metric.mem_eball, edist_zero_right]
    refine lt_of_lt_of_le ?_ hrad
    rw [enorm_eq_nnnorm, ENNReal.coe_lt_coe]
    have hz_lt : ‖z‖ < ‖w₀‖ := by
      have h1 : ‖z - c‖ < ε / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have h2 : ‖z‖ ≤ ‖z - c‖ + ‖c‖ := by
        simpa using norm_add_le (z - c) c
      linarith
    exact_mod_cast hz_lt
  have hzero_on : ∀ z ∈ Metric.ball c (ε / 4), p.sum z = 0 := by
    intro z hz
    have h1 : ‖z - c‖ < ε / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hz_ge1 : 1 ≤ ‖z‖ := by
      have htri : ‖c‖ ≤ ‖z‖ + ‖z - c‖ := by
        have h := norm_add_le z (c - z)
        rw [add_sub_cancel, norm_sub_rev] at h
        exact h
      linarith
    have hz_mem : ψ ⟨z, hz_ge1⟩ ∈ U := by
      apply hball
      change dist z z₀ < ε
      rw [dist_eq_norm]
      have htri : ‖z - z₀‖ ≤ ‖z - c‖ + ‖c - z₀‖ := by
        simpa using norm_add_le (z - c) (c - z₀)
      linarith
    have hser : SeriesTo f (φOf z) 0 := hU0 (ψ ⟨z, hz_ge1⟩) hz_mem
    have hnat : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (N + 1), gseq k * z ^ k) atTop (𝓝 0) := by
      have h' : Tendsto (fun N : ℕ => psum f (φOf z) (Multiplicative.ofAdd N)) atTop (𝓝 0) :=
        hser.comp (tendsto_atTop_atTop.mpr fun b => ⟨Multiplicative.toAdd b, fun n hn => hn⟩)
      simpa only [psum_eq_sum] using h'
    have hsum : HasSum (fun k => p k (fun _ => z)) (p.sum z) := p.hasSum (hball_sub hz)
    have hsum' : HasSum (fun k => gseq k * z ^ k) (p.sum z) := by
      convert hsum using 1
      ext k
      simp [p, smul_eq_mul, mul_comm]
    have hlim : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (N + 1), gseq k * z ^ k)
        atTop (𝓝 (p.sum z)) :=
      hsum'.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique hlim hnat
  have hev_c : p.sum =ᶠ[𝓝 c] 0 := by
    filter_upwards [Metric.ball_mem_nhds c (by positivity : 0 < ε / 4)] with z hz
    exact hzero_on z hz
  have hc_mem : c ∈ Metric.eball 0 p.radius := hball_sub (Metric.mem_ball_self (by positivity))
  have hpreconn : IsPreconnected (Metric.eball (0 : ℂ) p.radius) :=
    (convex_eball (0 : ℂ) p.radius).isPreconnected
  have heq0 : Set.EqOn p.sum 0 (Metric.eball 0 p.radius) :=
    hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero hpreconn hc_mem hev_c
  have hev0 : p.sum =ᶠ[𝓝 0] 0 := by
    filter_upwards [Metric.eball_mem_nhds (0 : ℂ) hrpos] with z hz
    exact heq0 hz
  have hp0 : p = 0 := hfps.hasFPowerSeriesAt.eq_zero_of_eventually hev0
  have hg0 : gseq = 0 := (FormalMultilinearSeries.ofScalars_series_eq_zero (E := ℂ)).mp hp0
  ext m
  exact congr_fun hg0 (Multiplicative.toAdd m)

private noncomputable def fCounter (m : Multiplicative ℕ) : ℂ :=
  (((1 : ℝ) / (((Multiplicative.toAdd m : ℕ) : ℝ) + 1) ^ 2 : ℝ) : ℂ)

private lemma convSet_fCounter_eq :
    convSet ΦExt fCounter = {φ : ↥ΦExt | ∃ z : ℂ, ‖z‖ = 1 ∧ (φ : Multiplicative ℕ →* ℂ) = φOf z} := by
  ext ⟨φ, z, hz1, rfl⟩
  simp only [convSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨z, ?_, rfl⟩
    by_contra hne
    have hgt : 1 < ‖z‖ := lt_of_le_of_ne hz1 (Ne.symm hne)
    have h0 : Tendsto (fun k : ℕ => ‖fCounter (Multiplicative.ofAdd k) * z ^ k‖) atTop (𝓝 0) := by
      simpa using (tendsto_term_zero_of_seriesTo hs).norm
    have hnorm_eq : ∀ k : ℕ, ‖fCounter (Multiplicative.ofAdd k) * z ^ k‖ =
        ‖z‖ ^ k / ((k : ℝ) + 1) ^ 2 := by
      intro k
      rw [norm_mul, norm_pow, fCounter, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      simp [div_eq_mul_inv, mul_comm]
    simp_rw [hnorm_eq] at h0
    have hdiv : Tendsto (fun k : ℕ => ((k : ℝ) + 1) ^ 2 / ‖z‖ ^ k) atTop (𝓝 0) := by
      have h1 := tendsto_pow_const_div_const_pow_of_one_lt 2 hgt
      have h2 : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ 2 / ‖z‖ ^ (k + 1)) atTop (𝓝 0) :=
        h1.comp (tendsto_add_atTop_nat 1)
      have h3 := h2.const_mul ‖z‖
      rw [mul_zero] at h3
      refine h3.congr fun k => ?_
      have hz0 : ‖z‖ ≠ 0 := ne_of_gt (lt_trans zero_lt_one hgt)
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      field_simp [hz0]
      ring
    have hmul := h0.mul hdiv
    rw [zero_mul] at hmul
    have hconst : ∀ k : ℕ, (‖z‖ ^ k / ((k : ℝ) + 1) ^ 2) * (((k : ℝ) + 1) ^ 2 / ‖z‖ ^ k) = 1 := by
      intro k
      have hz0 : ‖z‖ ^ k ≠ 0 := pow_ne_zero k (ne_of_gt (lt_trans zero_lt_one hgt))
      have hk0 : ((k : ℝ) + 1) ^ 2 ≠ 0 := by positivity
      field_simp [hz0, hk0]
    simp_rw [hconst] at hmul
    exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hmul).symm
  · rintro ⟨w, hw1, hφeq⟩
    have hzw : z = w := by
      have h1 := DFunLike.congr_fun hφeq (Multiplicative.ofAdd 1)
      simpa [φOf] using h1
    subst hzw
    have hsum : Summable (fun k : ℕ => fCounter (Multiplicative.ofAdd k) * z ^ k) := by
      refine Summable.of_norm ?_
      have hnorm : ∀ k : ℕ, ‖fCounter (Multiplicative.ofAdd k) * z ^ k‖ =
          1 / ((k + 1 : ℕ) : ℝ) ^ 2 := by
        intro k
        rw [norm_mul, norm_pow, hw1, one_pow, mul_one, fCounter, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        simp [Nat.cast_add, Nat.cast_one]
      simp_rw [hnorm]
      have h2 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
        (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
      exact h2.comp_injective Nat.succ_injective
    refine ⟨∑' k : ℕ, fCounter (Multiplicative.ofAdd k) * z ^ k, ?_⟩
    unfold SeriesTo
    have hlim : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (N + 1),
        fCounter (Multiplicative.ofAdd k) * z ^ k)
        atTop (𝓝 (∑' k : ℕ, fCounter (Multiplicative.ofAdd k) * z ^ k)) :=
      hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have hcomp : Tendsto (fun m : Multiplicative ℕ =>
        ∑ k ∈ Finset.range (Multiplicative.toAdd m + 1),
          fCounter (Multiplicative.ofAdd k) * z ^ k)
        atTop (𝓝 (∑' k : ℕ, fCounter (Multiplicative.ofAdd k) * z ^ k)) :=
      hlim.comp (tendsto_atTop_atTop.mpr fun N => ⟨Multiplicative.ofAdd N, fun m hm => hm⟩)
    refine hcomp.congr fun m => ?_
    simpa using (psum_eq_sum fCounter z (Multiplicative.toAdd m)).symm

end OMA.S_mo_466095

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_466095.main) := by
  intro hmain
  have hinter : @interior _ (OMA.S_mo_466095.ptTop OMA.S_mo_466095.ΦExt)
      (OMA.S_mo_466095.convSet OMA.S_mo_466095.ΦExt OMA.S_mo_466095.fCounter) = ∅ := by
    let _ : TopologicalSpace ↥OMA.S_mo_466095.ΦExt := OMA.S_mo_466095.ptTop OMA.S_mo_466095.ΦExt
    rw [Set.eq_empty_iff_forall_notMem]
    intro φ hφ
    rw [mem_interior] at hφ
    rcases hφ with ⟨U, hUsub, hUopen, hφU⟩
    rcases φ with ⟨_, z₀, hz₀, rfl⟩
    let ψ : {z : ℂ // 1 ≤ ‖z‖} → ↥OMA.S_mo_466095.ΦExt :=
      fun z => ⟨OMA.S_mo_466095.φOf z.1, z.1, z.2, rfl⟩
    have hψcont : @Continuous _ _ inferInstance (OMA.S_mo_466095.ptTop OMA.S_mo_466095.ΦExt) ψ := by
      rw [OMA.S_mo_466095.ptTop, continuous_induced_rng]
      exact continuous_pi fun m => continuous_subtype_val.pow _
    have hVopen : IsOpen (ψ ⁻¹' U) := hUopen.preimage hψcont
    rw [Metric.isOpen_iff] at hVopen
    rcases hVopen ⟨z₀, hz₀⟩ hφU with ⟨ε, hε, hball⟩
    have hz₀pos : 0 < ‖z₀‖ := lt_of_lt_of_le zero_lt_one hz₀
    let z₁ : ℂ := ((1 + ε / (2 * ‖z₀‖) : ℝ) : ℂ) * z₀
    have hz₁_norm : ‖z₁‖ = ‖z₀‖ + ε / 2 := by
      dsimp [z₁]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      field_simp [ne_of_gt hz₀pos]
    have hz₁_dist : ‖z₁ - z₀‖ = ε / 2 := by
      have heq : z₁ - z₀ = ((ε / (2 * ‖z₀‖) : ℝ) : ℂ) * z₀ := by
        dsimp [z₁]; push_cast; ring
      rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      field_simp [ne_of_gt hz₀pos]
    have hz₁_ge1 : 1 ≤ ‖z₁‖ := by linarith
    have hz₁U : ψ ⟨z₁, hz₁_ge1⟩ ∈ U := by
      apply hball
      change dist z₁ z₀ < ε
      rw [dist_eq_norm, hz₁_dist]
      linarith
    have hz₁C := hUsub hz₁U
    rw [OMA.S_mo_466095.convSet_fCounter_eq] at hz₁C
    rcases hz₁C with ⟨w, hw1, heq⟩
    have hzw : z₁ = w := by
      have := DFunLike.congr_fun heq (Multiplicative.ofAdd 1)
      simpa [ψ, OMA.S_mo_466095.φOf] using this
    rw [hzw, hw1] at hz₁_norm
    linarith
  have hres := hmain (Multiplicative ℕ) OMA.S_mo_466095.ΦExt OMA.S_mo_466095.isGFS_ΦExt
    OMA.S_mo_466095.fCounter hinter
  have h1mem : (⟨OMA.S_mo_466095.φOf 1, 1, by simp, rfl⟩ : ↥OMA.S_mo_466095.ΦExt) ∈
      OMA.S_mo_466095.convSet OMA.S_mo_466095.ΦExt OMA.S_mo_466095.fCounter := by
    rw [OMA.S_mo_466095.convSet_fCounter_eq]
    exact ⟨1, by simp, rfl⟩
  rcases hres with hemp | ⟨φ₀, hφ₀zero, hsing⟩
  · rw [hemp] at h1mem
    exact h1mem
  · rw [hsing, Set.mem_singleton_iff] at h1mem
    have hval := hφ₀zero (Multiplicative.ofAdd 1) (by decide)
    rw [← h1mem] at hval
    simp [OMA.S_mo_466095.φOf] at hval
