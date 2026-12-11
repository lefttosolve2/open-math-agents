import OMAStatements.S_mo_438325
import Mathlib

/-!
# Proof of `mo-438325`: Constructive Regularity Theorem for Tempered Distributions
and Explicit Continuous Representations of the 4D Light-Cone Distribution
-/

noncomputable section

open MeasureTheory Filter Topology SchwartzMap LineDeriv OMA.S_mo_438325
private abbrev ins {n : ℕ} (i : Fin (n + 1)) (s : ℝ) (y : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.insertNth (α := fun _ => ℝ) i s y

private abbrev snocR {n : ℕ} (y : Fin n → ℝ) (s : ℝ) : Fin (n + 1) → ℝ :=
  Fin.snoc (α := fun _ => ℝ) y s

private abbrev e4 (k : Fin 4) : Fin 4 → ℝ := stdBasis k

private lemma ofReal_integral_eq {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) :
    ((∫ x, f x ∂μ : ℝ) : ℂ) = ∫ x, (f x : ℂ) ∂μ := by
  simpa [RCLike.ofReal_eq_complex_ofReal] using (integral_ofReal (𝕜 := ℂ) (μ := μ) (f := f)).symm

/-! ### Section 1: Schwartz decay, slicing, 1D Fubini IBP, and multi-D kernel identity -/

private lemma schwartz_bound_one_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : 𝓢(E, ℂ)) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : E, (1 + ‖x‖) ^ N * ‖φ x‖ ≤ C := by
  obtain ⟨C₁, _, h1⟩ := φ.decay N 0
  obtain ⟨C₂, _, h2⟩ := φ.decay 0 0
  refine ⟨2 ^ N * (C₂ + C₁), by positivity, fun x => ?_⟩
  have hpow : (1 + ‖x‖) ^ N ≤ 2 ^ N * (1 + ‖x‖ ^ N) := by
    by_cases hx : ‖x‖ ≤ 1
    · calc (1 + ‖x‖) ^ N ≤ (1 + 1 : ℝ) ^ N :=
            pow_le_pow_left₀ (by positivity) (by linarith) N
        _ = 2 ^ N * 1 := by norm_num
        _ ≤ 2 ^ N * (1 + ‖x‖ ^ N) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            linarith [pow_nonneg (norm_nonneg x) N]
    · push Not at hx
      calc (1 + ‖x‖) ^ N ≤ (‖x‖ + ‖x‖) ^ N :=
            pow_le_pow_left₀ (by positivity) (by linarith) N
        _ = 2 ^ N * ‖x‖ ^ N := by rw [← two_mul, mul_pow]
        _ ≤ 2 ^ N * (1 + ‖x‖ ^ N) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            linarith
  have hnorm0 : ‖iteratedFDeriv ℝ 0 (⇑φ) x‖ = ‖φ x‖ := norm_iteratedFDeriv_zero
  have hb2 : ‖φ x‖ ≤ C₂ := by simpa [hnorm0] using h2 x
  have hb1 : ‖x‖ ^ N * ‖φ x‖ ≤ C₁ := by simpa [hnorm0] using h1 x
  calc (1 + ‖x‖) ^ N * ‖φ x‖
      ≤ (2 ^ N * (1 + ‖x‖ ^ N)) * ‖φ x‖ :=
        mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ = 2 ^ N * (‖φ x‖ + ‖x‖ ^ N * ‖φ x‖) := by ring
    _ ≤ 2 ^ N * (C₂ + C₁) :=
        mul_le_mul_of_nonneg_left (add_le_add hb2 hb1) (by positivity)

private lemma integrable_one_add_norm_pow_mul_schwartz {d : ℕ}
    (φ : 𝓢(Fin d → ℝ, ℂ)) (N : ℕ) :
    Integrable (fun x : Fin d → ℝ => (1 + ‖x‖) ^ N * ‖φ x‖) volume := by
  have hdom : Integrable (fun x : Fin d → ℝ => (2 : ℝ) ^ N * (‖φ x‖ + ‖x‖ ^ N * ‖φ x‖)) volume :=
    (φ.integrable.norm.add (φ.integrable_pow_mul volume N)).const_mul ((2 : ℝ) ^ N)
  refine hdom.mono'
    (((continuous_const.add continuous_norm).pow N).mul φ.continuous.norm).aestronglyMeasurable
    (Eventually.of_forall (fun x => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hpow : (1 + ‖x‖) ^ N ≤ 2 ^ N * (1 + ‖x‖ ^ N) := by
    by_cases hx : ‖x‖ ≤ 1
    · calc (1 + ‖x‖) ^ N ≤ (1 + 1 : ℝ) ^ N :=
            pow_le_pow_left₀ (by positivity) (by linarith) N
        _ = 2 ^ N * 1 := by norm_num
        _ ≤ 2 ^ N * (1 + ‖x‖ ^ N) :=
            mul_le_mul_of_nonneg_left (by linarith [pow_nonneg (norm_nonneg x) N]) (by positivity)
    · push Not at hx
      calc (1 + ‖x‖) ^ N ≤ (‖x‖ + ‖x‖) ^ N :=
            pow_le_pow_left₀ (by positivity) (by linarith) N
        _ = 2 ^ N * ‖x‖ ^ N := by rw [← two_mul, mul_pow]
        _ ≤ 2 ^ N * (1 + ‖x‖ ^ N) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc (1 + ‖x‖) ^ N * ‖φ x‖
      ≤ (2 ^ N * (1 + ‖x‖ ^ N)) * ‖φ x‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ = 2 ^ N * (‖φ x‖ + ‖x‖ ^ N * ‖φ x‖) := by ring

private lemma integrable_poly_mul_schwartz {d : ℕ} {g : (Fin d → ℝ) → ℂ}
    (hg_meas : AEStronglyMeasurable g volume) (hg_bd : IsPolyBounded g)
    (φ : 𝓢(Fin d → ℝ, ℂ)) :
    Integrable (fun x : Fin d → ℝ => g x * φ x) volume := by
  obtain ⟨C, N, hC, hbd⟩ := hg_bd
  refine ((integrable_one_add_norm_pow_mul_schwartz φ N).const_mul C).mono'
    (hg_meas.mul φ.continuous.aestronglyMeasurable) (Eventually.of_forall (fun x => ?_))
  rw [norm_mul]
  calc ‖g x‖ * ‖φ x‖ ≤ (C * (1 + ‖x‖) ^ N) * ‖φ x‖ :=
        mul_le_mul_of_nonneg_right (hbd x) (norm_nonneg _)
    _ = C * ((1 + ‖x‖) ^ N * ‖φ x‖) := by ring

private lemma integrable_rpow_neg_real_two :
    Integrable (fun t : ℝ => (1 + |t|) ^ (-2 : ℝ)) volume := by
  have hmid : IntegrableOn (fun t : ℝ => (1 + |t|) ^ (-2 : ℝ)) (Set.Icc (-1) 1) volume :=
    Continuous.integrableOn_Icc (by
      refine Continuous.rpow_const (continuous_const.add continuous_abs) (fun t => Or.inl ?_)
      linarith [abs_nonneg t])
  have hpos : IntegrableOn (fun t : ℝ => (1 + |t|) ^ (-2 : ℝ)) (Set.Ioi 1) volume := by
    have h1 : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Set.Ioi (1 : ℝ)) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
    have hmeas : AEStronglyMeasurable (fun t : ℝ => (1 + |t|) ^ (-2 : ℝ))
        (volume.restrict (Set.Ioi 1)) :=
      (Continuous.rpow_const (continuous_const.add continuous_abs)
        (fun t => Or.inl (by dsimp only [Pi.add_apply]; linarith [abs_nonneg t])))
      |>.aestronglyMeasurable
    refine h1.mono' hmeas ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall (fun t ht => ?_)
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_pos ht0]
    exact Real.rpow_le_rpow_of_nonpos ht0 (by linarith) (by norm_num)
  have hneg : IntegrableOn (fun t : ℝ => (1 + |t|) ^ (-2 : ℝ)) (Set.Iio (-1)) volume := by
    have hcomp := hpos.comp_neg
    have hset : -Set.Ioi (1 : ℝ) = Set.Iio (-1) := by
      ext t; simp [Set.mem_Iio]
    rw [hset] at hcomp
    simpa [abs_neg] using hcomp
  refine integrableOn_univ.mp ?_
  have huniv : (Set.univ : Set ℝ) = Set.Iio (-1) ∪ Set.Icc (-1) 1 ∪ Set.Ioi 1 := by
    ext t; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, true_iff]
    by_cases h1 : t < -1
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : t ≤ 1
      · exact Or.inl (Or.inr ⟨by linarith, h2⟩)
      · exact Or.inr (by linarith)
  rw [huniv]
  exact (hneg.union hmid).union hpos

private lemma insertNth_eq_add_smul {n : ℕ} (i : Fin (n + 1)) (y : Fin n → ℝ) (s : ℝ) :
    ins i s y = ins i 0 y + s • stdBasis i := by
  ext k
  by_cases hk : k = i
  · subst hk; simp [ins, stdBasis]
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
    simp [ins, stdBasis, Fin.succAbove_ne]

private lemma continuous_insertNth_left {n : ℕ} (i : Fin (n + 1)) (y : Fin n → ℝ) :
    Continuous (fun s : ℝ => ins i s y) := by
  have h : (fun s : ℝ => ins i s y) = fun s => ins i 0 y + s • stdBasis i :=
    funext (insertNth_eq_add_smul i y)
  rw [h]
  exact continuous_const.add (continuous_id.smul continuous_const)

private lemma hasDerivAt_insertNth_schwartz {n : ℕ} (φ : 𝓢(Fin (n + 1) → ℝ, ℂ))
    (i : Fin (n + 1)) (y : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => φ (ins i s y))
      ((∂_{stdBasis i} φ) (ins i t y)) t := by
  have hlin : HasDerivAt (fun s : ℝ => ins i s y) (stdBasis i) t := by
    have heq : (fun s : ℝ => ins i s y) =
        fun s => ins i 0 y + s • stdBasis i :=
      funext (insertNth_eq_add_smul i y)
    rw [heq]
    simpa using ((hasDerivAt_id t).smul_const (stdBasis i)).const_add (ins i 0 y)
  have hf := (φ.hasFDerivAt (ins i t y)).comp_hasDerivAt t hlin
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  exact hf

private lemma schwartz_insertNth_tendsto_zero {n : ℕ} (φ : 𝓢(Fin (n + 1) → ℝ, ℂ))
    (i : Fin (n + 1)) (y : Fin n → ℝ) :
    Tendsto (fun t : ℝ => φ (ins i t y)) atTop (nhds 0) ∧
    Tendsto (fun t : ℝ => φ (ins i t y)) atBot (nhds 0) := by
  obtain ⟨C, _, hbd⟩ := φ.decay 1 0
  have hb : ∀ t : ℝ, t ≠ 0 → ‖φ (ins i t y)‖ ≤ C / |t| := by
    intro t ht
    have h1 := hbd (ins i t y)
    rw [pow_one, norm_iteratedFDeriv_zero] at h1
    have hle : |t| ≤ ‖ins i t y‖ := by
      have := norm_le_pi_norm (ins i t y) i
      simpa [ins, Real.norm_eq_abs] using this
    exact (le_div_iff₀ (abs_pos.mpr ht)).mpr
      (by linarith [le_trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _)) h1])
  constructor
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := C)).div_atTop tendsto_id)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    have h := hb t (ne_of_gt ht)
    rwa [abs_of_pos ht] at h
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := C)).div_atTop tendsto_neg_atBot_atTop)
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    have h := hb t (ne_of_lt ht)
    rwa [abs_of_neg ht] at h

private lemma schwartz_insertNth_integrable_poly {n : ℕ} (φ : 𝓢(Fin (n + 1) → ℝ, ℂ))
    (i : Fin (n + 1)) (y : Fin n → ℝ) (N : ℕ) :
    Integrable (fun t : ℝ => (1 + |t|) ^ N * ‖φ (ins i t y)‖) volume := by
  obtain ⟨C, _, hbd⟩ := schwartz_bound_one_add φ (N + 2)
  refine (integrable_rpow_neg_real_two.const_mul C).mono'
    ((((continuous_const.add continuous_abs).pow N).mul
      (φ.continuous.comp (continuous_insertNth_left i y)).norm)).aestronglyMeasurable
    (Eventually.of_forall (fun t => ?_))
  have hpos : 0 < 1 + |t| := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hle : 1 + |t| ≤ 1 + ‖ins i t y‖ := by
    have := norm_le_pi_norm (ins i t y) i
    simp only [ins, Fin.insertNth_apply_same, Real.norm_eq_abs] at this
    linarith
  have hrp : (1 + |t|) ^ (-2 : ℝ) = ((1 + |t|) ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (le_of_lt hpos),
      Real.rpow_natCast]
  rw [hrp, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hpos 2)]
  have hpow : (1 + |t|) ^ N * ‖φ (ins i t y)‖ * (1 + |t|) ^ 2 =
      (1 + |t|) ^ (N + 2) * ‖φ (ins i t y)‖ := by rw [pow_add]; ring
  rw [hpow]
  exact le_trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hle (N + 2)) (norm_nonneg _))
    (hbd (ins i t y))

private lemma schwartz_insertNth_integrable {n : ℕ} (φ : 𝓢(Fin (n + 1) → ℝ, ℂ))
    (i : Fin (n + 1)) (y : Fin n → ℝ) :
    Integrable (fun t : ℝ => φ (ins i t y)) volume := by
  have h := schwartz_insertNth_integrable_poly φ i y 0
  refine h.mono' (φ.continuous.comp (continuous_insertNth_left i y)).aestronglyMeasurable
    (Eventually.of_forall (fun t => by simp))

/-- Split an integral over `Fin (n + 1) → ℝ` along coordinate `i` into `∫ y, ∫ t, f (ins i t y)`. -/
private lemma integral_fin_succ_split {n : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (i : Fin (n + 1)) (f : (Fin (n + 1) → ℝ) → G) (hf : Integrable f volume) :
    ∫ x : Fin (n + 1) → ℝ, f x =
      ∫ y : Fin n → ℝ, ∫ t : ℝ, f (ins i t y) := by
  have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have hcomp : ∫ x : Fin (n + 1) → ℝ, f x =
      ∫ p : ℝ × (Fin n → ℝ), f (ins i p.1 p.2) := by
    have h1 := hmp.integral_comp' (g := fun p : ℝ × (Fin n → ℝ) => f (ins i p.1 p.2))
    have hinv : ∀ x : Fin (n + 1) → ℝ,
        ins i (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i x).1
          (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i x).2 = x := by
      intro x
      exact (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm_apply_apply x
    simpa [hinv] using h1
  rw [hcomp]
  have hint_prod : Integrable (fun p : ℝ × (Fin n → ℝ) => f (ins i p.1 p.2)) volume := by
    have hinv_mp := hmp.symm
    exact (hinv_mp.integrable_comp_emb
      (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm.measurableEmbedding).mpr hf
  exact integral_prod_symm _ hint_prod

/-- 1D Fubini integration by parts for `∫_0^t h(u) du` against a `C^1` decaying test function. -/
private lemma integral_intervalIntegral_mul_deriv
    (h : ℝ → ℝ) (η η' : ℝ → ℂ)
    (_hh_loc : ∀ a b : ℝ, a ≤ b → IntegrableOn h (Set.Ioc a b) volume)
    (hη_deriv : ∀ t, HasDerivAt η (η' t) t)
    (hη_top : Tendsto η atTop (nhds 0))
    (hη_bot : Tendsto η atBot (nhds 0))
    (hη'_int : Integrable η' volume)
    (hprod_pos : Integrable (fun p : ℝ × ℝ =>
        if 0 < p.2 ∧ p.2 ≤ p.1 then (h p.2 : ℂ) * η' p.1 else 0) (volume.prod volume))
    (hprod_neg : Integrable (fun p : ℝ × ℝ =>
        if p.1 < p.2 ∧ p.2 ≤ 0 then (h p.2 : ℂ) * η' p.1 else 0) (volume.prod volume)) :
    -(∫ t : ℝ, ((∫ u in (0 : ℝ)..t, h u : ℝ) : ℂ) * η' t) = ∫ u : ℝ, (h u : ℂ) * η u := by
  have hIoi_deriv : ∀ u : ℝ, ∫ t in Set.Ici u, η' t = -η u := by
    intro u
    rw [integral_Ici_eq_integral_Ioi]
    simpa using integral_Ioi_of_hasDerivAt_of_tendsto
      ((hη_deriv u).continuousAt.continuousWithinAt)
      (fun s _ => hη_deriv s) hη'_int.integrableOn hη_top
  have hIio_deriv : ∀ u : ℝ, ∫ t in Set.Iio u, η' t = η u := by
    intro u
    rw [← integral_Iic_eq_integral_Iio]
    simpa using integral_Iic_of_hasDerivAt_of_tendsto
      ((hη_deriv u).continuousAt.continuousWithinAt)
      (fun s _ => hη_deriv s) hη'_int.integrableOn hη_bot
  have hpos_int : -(∫ t in Set.Ioi (0 : ℝ), ((∫ u in (0 : ℝ)..t, h u : ℝ) : ℂ) * η' t) =
      ∫ u in Set.Ioi (0 : ℝ), (h u : ℂ) * η u := by
    have hL : ∫ t in Set.Ioi (0 : ℝ), ((∫ u in (0 : ℝ)..t, h u : ℝ) : ℂ) * η' t =
        ∫ t : ℝ, ∫ u : ℝ, (if 0 < u ∧ u ≤ t then (h u : ℂ) * η' t else 0) := by
      rw [← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (Eventually.of_forall (fun t => ?_))
      dsimp only
      by_cases ht : 0 < t
      · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr ht),
          intervalIntegral.integral_of_le (le_of_lt ht),
          ofReal_integral_eq, ← integral_mul_const, ← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae (Eventually.of_forall (fun u => ?_))
        dsimp only
        by_cases hu : 0 < u ∧ u ≤ t
        · rw [if_pos hu, Set.indicator_of_mem (Set.mem_Ioc.mpr hu)]
        · rw [if_neg hu, Set.indicator_of_notMem (by simpa [Set.mem_Ioc] using hu)]
      · rw [Set.indicator_of_notMem (by simpa [Set.mem_Ioi] using ht)]
        have hzero : (fun u : ℝ => if 0 < u ∧ u ≤ t then (h u : ℂ) * η' t else 0) = fun _ => 0 := by
          funext u; rw [if_neg (by intro ⟨h1, h2⟩; exact ht (lt_of_lt_of_le h1 h2))]
        rw [hzero, integral_zero]
    rw [hL, integral_integral_swap hprod_pos, ← integral_neg,
      ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Eventually.of_forall (fun u => ?_))
    dsimp only
    by_cases hu : 0 < u
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hu)]
      have hinner : ∫ t : ℝ, (if 0 < u ∧ u ≤ t then (h u : ℂ) * η' t else 0) =
          (h u : ℂ) * ∫ t in Set.Ici u, η' t := by
        rw [← integral_const_mul, ← integral_indicator measurableSet_Ici]
        refine integral_congr_ae (Eventually.of_forall (fun t => ?_))
        dsimp only
        by_cases hut : u ≤ t
        · rw [if_pos ⟨hu, hut⟩, Set.indicator_of_mem (Set.mem_Ici.mpr hut)]
        · rw [if_neg (fun h => hut h.2), Set.indicator_of_notMem (by simpa [Set.mem_Ici] using hut)]
      rw [hinner, hIoi_deriv u]; ring
    · rw [Set.indicator_of_notMem (by simpa [Set.mem_Ioi] using hu)]
      have hzero : (fun t : ℝ => if 0 < u ∧ u ≤ t then (h u : ℂ) * η' t else 0) = fun _ => 0 := by
        funext t; rw [if_neg (fun h => hu h.1)]
      rw [hzero, integral_zero, neg_zero]
  have hneg_int : -(∫ t in Set.Iic (0 : ℝ), ((∫ u in (0 : ℝ)..t, h u : ℝ) : ℂ) * η' t) =
      ∫ u in Set.Iic (0 : ℝ), (h u : ℂ) * η u := by
    have hL : -(∫ t in Set.Iic (0 : ℝ), ((∫ u in (0 : ℝ)..t, h u : ℝ) : ℂ) * η' t) =
        ∫ t : ℝ, ∫ u : ℝ, (if t < u ∧ u ≤ 0 then (h u : ℂ) * η' t else 0) := by
      rw [← integral_neg, ← integral_indicator measurableSet_Iic]
      refine integral_congr_ae (Eventually.of_forall (fun t => ?_))
      dsimp only
      by_cases ht : t ≤ 0
      · rw [Set.indicator_of_mem (Set.mem_Iic.mpr ht), intervalIntegral.integral_of_ge ht,
          Complex.ofReal_neg, neg_mul, neg_neg, ofReal_integral_eq, ← integral_mul_const,
          ← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae (Eventually.of_forall (fun u => ?_))
        dsimp only
        by_cases hu : t < u ∧ u ≤ 0
        · rw [if_pos hu, Set.indicator_of_mem (Set.mem_Ioc.mpr hu)]
        · rw [if_neg hu, Set.indicator_of_notMem (by simpa [Set.mem_Ioc] using hu)]
      · rw [Set.indicator_of_notMem (by simpa [Set.mem_Iic] using ht)]
        have hzero : (fun u : ℝ => if t < u ∧ u ≤ 0 then (h u : ℂ) * η' t else 0) = fun _ => 0 := by
          funext u; rw [if_neg (by intro ⟨h1, h2⟩; exact ht (le_trans (le_of_lt h1) h2))]
        rw [hzero, integral_zero]
    rw [hL, integral_integral_swap hprod_neg, ← integral_indicator measurableSet_Iic]
    refine integral_congr_ae (Eventually.of_forall (fun u => ?_))
    dsimp only
    by_cases hu : u ≤ 0
    · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hu)]
      have hinner : ∫ t : ℝ, (if t < u ∧ u ≤ 0 then (h u : ℂ) * η' t else 0) =
          (h u : ℂ) * ∫ t in Set.Iio u, η' t := by
        rw [← integral_const_mul, ← integral_indicator measurableSet_Iio]
        refine integral_congr_ae (Eventually.of_forall (fun t => ?_))
        dsimp only
        by_cases htu : t < u
        · rw [if_pos ⟨htu, hu⟩, Set.indicator_of_mem (Set.mem_Iio.mpr htu)]
        · rw [if_neg (fun h => htu h.1), Set.indicator_of_notMem (by simpa [Set.mem_Iio] using htu)]
      rw [hinner, hIio_deriv u]
    · rw [Set.indicator_of_notMem (by simpa [Set.mem_Iic] using hu)]
      have hzero : (fun t : ℝ => if t < u ∧ u ≤ 0 then (h u : ℂ) * η' t else 0) = fun _ => 0 := by
        funext t; rw [if_neg (fun h => hu h.2)]
      rw [hzero, integral_zero]
  have hLHS_pos_int : IntegrableOn (fun t => ((∫ u in (0 : ℝ)..t, h u : ℝ) : ℂ) * η' t)
      (Set.Ioi 0) volume := by
    have h1 := hprod_pos.integral_prod_left
    rw [← integrable_indicator_iff measurableSet_Ioi]
    refine h1.congr (Eventually.of_forall (fun t => ?_))
    dsimp only
    by_cases ht : 0 < t
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr ht), intervalIntegral.integral_of_le (le_of_lt ht),
        ofReal_integral_eq, ← integral_mul_const, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (Eventually.of_forall (fun u => ?_))
      dsimp only
      by_cases hu : 0 < u ∧ u ≤ t
      · rw [if_pos hu, Set.indicator_of_mem (Set.mem_Ioc.mpr hu)]
      · rw [if_neg hu, Set.indicator_of_notMem (by simpa [Set.mem_Ioc] using hu)]
    · rw [Set.indicator_of_notMem (by simpa [Set.mem_Ioi] using ht)]
      have hzero : (fun u : ℝ => if 0 < u ∧ u ≤ t then (h u : ℂ) * η' t else 0) = fun _ => 0 := by
        funext u; rw [if_neg (by intro ⟨h1, h2⟩; exact ht (lt_of_lt_of_le h1 h2))]
      rw [hzero, integral_zero]
  have hLHS_neg_int : IntegrableOn (fun t => ((∫ u in (0 : ℝ)..t, h u : ℝ) : ℂ) * η' t)
      (Set.Iic 0) volume := by
    have h1 := hprod_neg.integral_prod_left.neg
    rw [← integrable_indicator_iff measurableSet_Iic]
    refine h1.congr (Eventually.of_forall (fun t => ?_))
    dsimp only [Pi.neg_apply]
    by_cases ht : t ≤ 0
    · rw [Set.indicator_of_mem (Set.mem_Iic.mpr ht), intervalIntegral.integral_of_ge ht,
        Complex.ofReal_neg, neg_mul, ofReal_integral_eq, ← integral_mul_const,
        ← integral_indicator measurableSet_Ioc]
      congr 1
      refine integral_congr_ae (Eventually.of_forall (fun u => ?_))
      dsimp only
      by_cases hu : t < u ∧ u ≤ 0
      · rw [if_pos hu, Set.indicator_of_mem (Set.mem_Ioc.mpr hu)]
      · rw [if_neg hu, Set.indicator_of_notMem (by simpa [Set.mem_Ioc] using hu)]
    · rw [Set.indicator_of_notMem (by simpa [Set.mem_Iic] using ht)]
      have hzero : (fun u : ℝ => if t < u ∧ u ≤ 0 then (h u : ℂ) * η' t else 0) = fun _ => 0 := by
        funext u; rw [if_neg (by intro ⟨h1, h2⟩; exact ht (le_trans (le_of_lt h1) h2))]
      rw [hzero, integral_zero, neg_zero]
  have hRHS_pos_int : IntegrableOn (fun u => (h u : ℂ) * η u) (Set.Ioi 0) volume := by
    have h1 := hprod_pos.integral_prod_right.neg
    rw [← integrable_indicator_iff measurableSet_Ioi]
    refine h1.congr (Eventually.of_forall (fun u => ?_))
    dsimp only [Pi.neg_apply]
    by_cases hu : 0 < u
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hu)]
      have hinner : ∫ t : ℝ, (if 0 < u ∧ u ≤ t then (h u : ℂ) * η' t else 0) =
          (h u : ℂ) * ∫ t in Set.Ici u, η' t := by
        rw [← integral_const_mul, ← integral_indicator measurableSet_Ici]
        refine integral_congr_ae (Eventually.of_forall (fun t => ?_))
        dsimp only
        by_cases hut : u ≤ t
        · rw [if_pos ⟨hu, hut⟩, Set.indicator_of_mem (Set.mem_Ici.mpr hut)]
        · rw [if_neg (fun h => hut h.2), Set.indicator_of_notMem (by simpa [Set.mem_Ici] using hut)]
      rw [hinner, hIoi_deriv u]; ring
    · rw [Set.indicator_of_notMem (by simpa [Set.mem_Ioi] using hu)]
      have hzero : (fun t : ℝ => if 0 < u ∧ u ≤ t then (h u : ℂ) * η' t else 0) = fun _ => 0 := by
        funext t; rw [if_neg (fun h => hu h.1)]
      rw [hzero, integral_zero, neg_zero]
  have hRHS_neg_int : IntegrableOn (fun u => (h u : ℂ) * η u) (Set.Iic 0) volume := by
    have h1 := hprod_neg.integral_prod_right
    rw [← integrable_indicator_iff measurableSet_Iic]
    refine h1.congr (Eventually.of_forall (fun u => ?_))
    dsimp only
    by_cases hu : u ≤ 0
    · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hu)]
      have hinner : ∫ t : ℝ, (if t < u ∧ u ≤ 0 then (h u : ℂ) * η' t else 0) =
          (h u : ℂ) * ∫ t in Set.Iio u, η' t := by
        rw [← integral_const_mul, ← integral_indicator measurableSet_Iio]
        refine integral_congr_ae (Eventually.of_forall (fun t => ?_))
        dsimp only
        by_cases htu : t < u
        · rw [if_pos ⟨htu, hu⟩, Set.indicator_of_mem (Set.mem_Iio.mpr htu)]
        · rw [if_neg (fun h => htu h.1), Set.indicator_of_notMem (by simpa [Set.mem_Iio] using htu)]
      rw [hinner, hIio_deriv u]
    · rw [Set.indicator_of_notMem (by simpa [Set.mem_Iic] using hu)]
      have hzero : (fun t : ℝ => if t < u ∧ u ≤ 0 then (h u : ℂ) * η' t else 0) = fun _ => 0 := by
        funext t; rw [if_neg (fun h => hu h.2)]
      rw [hzero, integral_zero]
  have hcompl : (Set.Ioi (0 : ℝ))ᶜ = Set.Iic 0 := Set.compl_Ioi
  have hLHS_int : Integrable (fun t => ((∫ u in (0 : ℝ)..t, h u : ℝ) : ℂ) * η' t) volume :=
    integrableOn_univ.mp (by
      rw [← Set.union_compl_self (Set.Ioi (0 : ℝ))]
      exact hLHS_pos_int.union (by rwa [← hcompl] at hLHS_neg_int))
  have hRHS_int : Integrable (fun u => (h u : ℂ) * η u) volume :=
    integrableOn_univ.mp (by
      rw [← Set.union_compl_self (Set.Ioi (0 : ℝ))]
      exact hRHS_pos_int.union (by rwa [← hcompl] at hRHS_neg_int))
  have hsplitL := integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hLHS_int
  have hsplitR := integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hRHS_int
  rw [hcompl] at hsplitL hsplitR
  rw [← hsplitL, ← hsplitR, neg_add, hpos_int, hneg_int]

/-- Right-sided `m`-th order ramp identity on `Ioi y` by 10-line induction on `m`. -/
private lemma integral_Ioi_ramp_mul_deriv (m : ℕ) (y : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    ∫ t in Set.Ioi y, (((t - y) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) *
      ((derivCLM ℂ ℂ)^[m + 1] φ) t = (-1 : ℂ) ^ (m + 1) * φ y := by
  induction m generalizing φ with
  | zero =>
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, Complex.ofReal_one, one_mul]
    have htop : Tendsto (fun t : ℝ => φ t) atTop (nhds 0) := by
      obtain ⟨C, _, hbd⟩ := φ.decay 1 0
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := C)).div_atTop tendsto_id)
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      have h1 := hbd t
      rw [pow_one, norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_pos ht] at h1
      exact (le_div_iff₀ ht).mpr (by linarith)
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto
      (f := fun t => φ t) (f' := fun t => derivCLM ℂ ℂ φ t) (a := y) (m := 0)
      φ.continuous.continuousWithinAt
      (fun t _ => by rw [derivCLM_apply]; exact φ.hasDerivAt t)
      (derivCLM ℂ ℂ φ).integrable.integrableOn htop
    simpa using hftc
  | succ m ih =>
    set ψ : 𝓢(ℝ, ℂ) := derivCLM ℂ ℂ φ
    have hiter : (derivCLM ℂ ℂ)^[m + 2] φ = (derivCLM ℂ ℂ)^[m + 1] ψ := by
      rw [Function.iterate_succ_apply]
    rw [hiter]
    have hstep : ∀ t : ℝ, y < t →
        ((t - y) ^ (m + 1) / ((m + 1).factorial : ℝ) : ℝ) =
          ∫ s in Set.Ioc y t, (s - y) ^ m / (m.factorial : ℝ) := by
      intro t ht
      rw [← intervalIntegral.integral_of_le (le_of_lt ht)]
      have hderiv : ∀ s ∈ Set.uIcc y t,
          HasDerivAt (fun r => (r - y) ^ (m + 1) / ((m + 1).factorial : ℝ))
            ((s - y) ^ m / (m.factorial : ℝ)) s := by
        intro s _
        have h1 : HasDerivAt (fun r => (r - y) ^ (m + 1))
            (((m + 1 : ℕ) : ℝ) * (s - y) ^ m) s := by
          simpa using ((hasDerivAt_id s).sub_const y).fun_pow (m + 1)
        have h2 := h1.div_const (((m + 1).factorial : ℝ))
        have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        exact h2.congr_deriv (by rw [hfac, mul_div_mul_left _ _ hne])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      simp
    have hprod_int : Integrable (fun p : ℝ × ℝ =>
        if y < p.2 ∧ p.2 ≤ p.1 then
          (((p.2 - y) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) *
            ((derivCLM ℂ ℂ)^[m + 1] ψ) p.1 else 0) (volume.prod volume) := by
      have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ =>
          if y < p.2 ∧ p.2 ≤ p.1 then
            (((p.2 - y) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) *
              ((derivCLM ℂ ℂ)^[m + 1] ψ) p.1 else 0) (volume.prod volume) := by
        have hs : MeasurableSet {p : ℝ × ℝ | y < p.2 ∧ p.2 ≤ p.1} :=
          (measurableSet_lt measurable_const measurable_snd).inter
            (measurableSet_le measurable_snd measurable_fst)
        exact Measurable.aestronglyMeasurable (Measurable.ite hs
          (((((measurable_snd.sub measurable_const).pow_const m).div_const _).complex_ofReal).mul
            (((derivCLM ℂ ℂ)^[m + 1] ψ).continuous.measurable.comp measurable_fst))
          measurable_const)
      rw [integrable_prod_iff hmeas]
      constructor
      · refine Eventually.of_forall (fun t => ?_)
        by_cases ht : y < t
        · have heq : (fun s : ℝ => if y < s ∧ s ≤ t then
              (((s - y) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) *
                ((derivCLM ℂ ℂ)^[m + 1] ψ) t else 0) =
              Set.indicator (Set.Ioc y t) (fun s =>
                (((s - y) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) *
                  ((derivCLM ℂ ℂ)^[m + 1] ψ) t) := by
            funext s; by_cases hs : y < s ∧ s ≤ t <;> simp [Set.indicator, hs]
          rw [heq, integrable_indicator_iff measurableSet_Ioc]
          exact Continuous.integrableOn_Ioc (by fun_prop)
        · have heq : (fun s : ℝ => if y < s ∧ s ≤ t then
              (((s - y) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) *
                ((derivCLM ℂ ℂ)^[m + 1] ψ) t else 0) = 0 := by
            funext s; rw [if_neg (fun ⟨h1, h2⟩ => ht (lt_of_lt_of_le h1 h2))]; rfl
          rw [heq]; exact integrable_zero _ _ _
      · have hbound : Integrable (fun t : ℝ =>
            (1 + |t - y|) ^ (m + 1) * ‖((derivCLM ℂ ℂ)^[m + 1] ψ) t‖) volume := by
          obtain ⟨C, _, hbd⟩ := schwartz_bound_one_add ((derivCLM ℂ ℂ)^[m + 1] ψ) (m + 3)
          refine (integrable_rpow_neg_real_two.const_mul
            (C * (1 + |y|) ^ (m + 1))).mono'
            (by fun_prop) (Eventually.of_forall (fun t => ?_))
          have hpos : 0 < 1 + |t| := by positivity
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          have htri : 1 + |t - y| ≤ (1 + |y|) * (1 + |t|) := by
            have := abs_sub t y
            nlinarith [abs_nonneg t, abs_nonneg y]
          have hrp : (1 + |t|) ^ (-2 : ℝ) = ((1 + |t|) ^ 2)⁻¹ := by
            rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (le_of_lt hpos),
              Real.rpow_natCast]
          rw [hrp, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hpos 2)]
          have hpow1 : (1 + |t - y|) ^ (m + 1) ≤ (1 + |y|) ^ (m + 1) * (1 + |t|) ^ (m + 1) := by
            rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) htri (m + 1)
          have h1 := hbd t
          simp only [Real.norm_eq_abs] at h1
          calc (1 + |t - y|) ^ (m + 1) * ‖((derivCLM ℂ ℂ)^[m + 1] ψ) t‖ * (1 + |t|) ^ 2
              ≤ (1 + |y|) ^ (m + 1) * (1 + |t|) ^ (m + 1) *
                  ‖((derivCLM ℂ ℂ)^[m + 1] ψ) t‖ * (1 + |t|) ^ 2 := by
                gcongr
            _ = (1 + |y|) ^ (m + 1) * ((1 + |t|) ^ (m + 3) * ‖((derivCLM ℂ ℂ)^[m + 1] ψ) t‖) := by
                rw [show m + 3 = (m + 1) + 2 by omega, pow_add]; ring
            _ ≤ (1 + |y|) ^ (m + 1) * C :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = C * (1 + |y|) ^ (m + 1) := mul_comm _ _
        refine hbound.mono' (AEStronglyMeasurable.integral_prod_right' hmeas.norm)
          (Eventually.of_forall (fun t => ?_))
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
        by_cases ht : y < t
        · have heq : (fun s : ℝ => ‖if y < s ∧ s ≤ t then
              (((s - y) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) *
                ((derivCLM ℂ ℂ)^[m + 1] ψ) t else 0‖) =
              Set.indicator (Set.Ioc y t) (fun s =>
                ((s - y) ^ m / (m.factorial : ℝ)) * ‖((derivCLM ℂ ℂ)^[m + 1] ψ) t‖) := by
            funext s
            by_cases hs : y < s ∧ s ≤ t
            · rw [if_pos hs, Set.indicator_of_mem (Set.mem_Ioc.mpr hs), norm_mul, Complex.norm_real,
                Real.norm_eq_abs, abs_of_nonneg (by
                  have : 0 ≤ s - y := le_of_lt (sub_pos.mpr hs.1)
                  positivity)]
            · rw [if_neg hs, Set.indicator_of_notMem (by simpa [Set.mem_Ioc] using hs), norm_zero]
          rw [heq, integral_indicator measurableSet_Ioc, integral_mul_const, ← hstep t ht]
          have hfac : (1 : ℝ) ≤ ((m + 1).factorial : ℝ) := by
            exact_mod_cast Nat.factorial_pos (m + 1)
          have hle1 : (t - y) ^ (m + 1) / ((m + 1).factorial : ℝ) ≤ (t - y) ^ (m + 1) :=
            div_le_self (pow_nonneg (le_of_lt (sub_pos.mpr ht)) _) hfac
          have hle2 : (t - y) ^ (m + 1) ≤ (1 + |t - y|) ^ (m + 1) :=
            pow_le_pow_left₀ (le_of_lt (sub_pos.mpr ht))
              (by linarith [le_abs_self (t - y)]) (m + 1)
          exact mul_le_mul_of_nonneg_right (le_trans hle1 hle2) (norm_nonneg _)
        · have heq : (fun s : ℝ => ‖if y < s ∧ s ≤ t then
              (((s - y) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) *
                ((derivCLM ℂ ℂ)^[m + 1] ψ) t else 0‖) = fun _ => 0 := by
            funext s
            rw [if_neg (fun ⟨h1, h2⟩ => ht (lt_of_lt_of_le h1 h2)), norm_zero]
          rw [heq, integral_zero]
          positivity
    have hL : ∫ t in Set.Ioi y,
          (((t - y) ^ (m + 1) / ((m + 1).factorial : ℝ) : ℝ) : ℂ) *
            ((derivCLM ℂ ℂ)^[m + 1] ψ) t =
        ∫ t : ℝ, ∫ s : ℝ,
          if y < s ∧ s ≤ t then
            (((s - y) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) *
              ((derivCLM ℂ ℂ)^[m + 1] ψ) t else 0 := by
      rw [← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (Eventually.of_forall (fun t => ?_))
      dsimp only
      by_cases ht : y < t
      · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr ht), hstep t ht, ofReal_integral_eq,
          ← integral_mul_const, ← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae (Eventually.of_forall (fun s => ?_))
        dsimp only
        by_cases hs : y < s ∧ s ≤ t
        · rw [if_pos hs, Set.indicator_of_mem (Set.mem_Ioc.mpr hs)]
        · rw [if_neg hs, Set.indicator_of_notMem (by simpa [Set.mem_Ioc] using hs)]
      · rw [Set.indicator_of_notMem (by simpa [Set.mem_Ioi] using ht)]
        have hzero : (fun s : ℝ => if y < s ∧ s ≤ t then
            (((s - y) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) *
              ((derivCLM ℂ ℂ)^[m + 1] ψ) t else 0) = fun _ => 0 := by
          funext s; rw [if_neg (fun ⟨h1, h2⟩ => ht (lt_of_lt_of_le h1 h2))]
        rw [hzero, integral_zero]
    rw [hL, integral_integral_swap hprod_int]
    -- Inner integral over `t ≥ s` gives `-((derivCLM)^[m] ψ) s`:
    have hinner_eq : ∀ s : ℝ,
        (∫ t : ℝ, if y < s ∧ s ≤ t then
            (((s - y) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) *
              ((derivCLM ℂ ℂ)^[m + 1] ψ) t else 0) =
          Set.indicator (Set.Ioi y) (fun s =>
            -(((s - y) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) *
              ((derivCLM ℂ ℂ)^[m + 1] φ) s) s := by
      intro s
      by_cases hs : y < s
      · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hs)]
        have h1 : (∫ t : ℝ, if y < s ∧ s ≤ t then
              (((s - y) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) *
                ((derivCLM ℂ ℂ)^[m + 1] ψ) t else 0) =
            (((s - y) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) *
              ∫ t in Set.Ioi s, ((derivCLM ℂ ℂ)^[m + 1] ψ) t := by
          rw [← integral_Ici_eq_integral_Ioi, ← integral_const_mul,
            ← integral_indicator measurableSet_Ici]
          refine integral_congr_ae (Eventually.of_forall (fun t => ?_))
          dsimp only
          by_cases hst : s ≤ t
          · rw [if_pos ⟨hs, hst⟩, Set.indicator_of_mem (Set.mem_Ici.mpr hst)]
          · rw [if_neg (fun h => hst h.2),
              Set.indicator_of_notMem (by simpa [Set.mem_Ici] using hst)]
        rw [h1]
        have htop : Tendsto (fun t : ℝ => ((derivCLM ℂ ℂ)^[m + 1] φ) t) atTop (nhds 0) := by
          obtain ⟨C, _, hbd⟩ := ((derivCLM ℂ ℂ)^[m + 1] φ).decay 1 0
          rw [tendsto_zero_iff_norm_tendsto_zero]
          refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := C)).div_atTop tendsto_id)
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          have hb := hbd t
          rw [pow_one, norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_pos ht] at hb
          exact (le_div_iff₀ ht).mpr (by linarith)
        have hnext : (derivCLM ℂ ℂ)^[m + 1] ψ = derivCLM ℂ ℂ ((derivCLM ℂ ℂ)^[m + 1] φ) := by
          rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
        have hftc := integral_Ioi_of_hasDerivAt_of_tendsto
          (f := fun t => ((derivCLM ℂ ℂ)^[m + 1] φ) t)
          (f' := fun t => ((derivCLM ℂ ℂ)^[m + 1] ψ) t) (a := s) (m := 0)
          ((derivCLM ℂ ℂ)^[m + 1] φ).continuous.continuousWithinAt
          (fun t _ => by rw [hnext, derivCLM_apply]; exact ((derivCLM ℂ ℂ)^[m + 1] φ).hasDerivAt t)
          ((derivCLM ℂ ℂ)^[m + 1] ψ).integrable.integrableOn htop
        rw [hftc, zero_sub]; ring
      · rw [Set.indicator_of_notMem (by simpa [Set.mem_Ioi] using hs)]
        have hzero : (fun t : ℝ => if y < s ∧ s ≤ t then
            (((s - y) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) *
              ((derivCLM ℂ ℂ)^[m + 1] ψ) t else 0) = fun _ => 0 := by
          funext t; rw [if_neg (fun h => hs h.1)]
        rw [hzero, integral_zero]
    simp_rw [hinner_eq, integral_indicator measurableSet_Ioi, neg_mul, integral_neg, ih φ]
    rw [pow_succ]; ring

/-- Left-sided `m`-th order ramp identity on `Iio y` by reflection `t ↦ -t`! -/
private lemma integral_Iio_ramp_mul_deriv (m : ℕ) (y : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    ∫ t in Set.Iio y, (((y - t) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) *
      ((derivCLM ℂ ℂ)^[m + 1] φ) t = φ y := by
  let negCLE : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.neg ℝ
  let φ_neg : 𝓢(ℝ, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ negCLE φ
  have hderiv_neg : ∀ k : ℕ, ∀ t : ℝ,
      ((derivCLM ℂ ℂ)^[k] φ_neg) t = (-1 : ℂ) ^ k * ((derivCLM ℂ ℂ)^[k] φ) (-t) := by
    intro k
    induction k with
    | zero => intro t; simp [φ_neg, negCLE]
    | succ k ih =>
      intro t
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', derivCLM_apply,
        derivCLM_apply]
      have h1 : HasDerivAt (fun s => ((derivCLM ℂ ℂ)^[k] φ_neg) s)
          ((-1 : ℂ) ^ (k + 1) * deriv (fun u => ((derivCLM ℂ ℂ)^[k] φ) u) (-t)) t := by
        have heq : (fun s => ((derivCLM ℂ ℂ)^[k] φ_neg) s) =
            fun s => (-1 : ℂ) ^ k * ((derivCLM ℂ ℂ)^[k] φ) (-s) := funext ih
        rw [heq]
        have hd := HasDerivAt.scomp t (((derivCLM ℂ ℂ)^[k] φ).hasDerivAt (-t)) (hasDerivAt_neg t)
        have hd2 := hd.const_mul ((-1 : ℂ) ^ k)
        exact hd2.congr_deriv (by
          simp only [neg_smul, one_smul, pow_succ]
          ring)
      exact h1.deriv
  have hIoi := integral_Ioi_ramp_mul_deriv m (-y) φ_neg
  have hchg : ∫ t in Set.Iio y, (((y - t) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) *
        ((derivCLM ℂ ℂ)^[m + 1] φ) t =
      (-1 : ℂ) ^ (m + 1) * ∫ s in Set.Ioi (-y),
        (((s - -y) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) * ((derivCLM ℂ ℂ)^[m + 1] φ_neg) s := by
    rw [← integral_const_mul, ← integral_indicator measurableSet_Iio,
      ← integral_indicator measurableSet_Ioi]
    rw [← integral_neg_eq_self (f := fun s =>
        Set.indicator (Set.Ioi (-y)) (fun s =>
          (-1 : ℂ) ^ (m + 1) * ((((s - -y) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) *
            ((derivCLM ℂ ℂ)^[m + 1] φ_neg) s)) s)]
    refine integral_congr_ae (Eventually.of_forall (fun t => ?_))
    dsimp only
    by_cases ht : t < y
    · have hnt : -y < -t := by linarith
      rw [Set.indicator_of_mem (Set.mem_Iio.mpr ht), Set.indicator_of_mem (Set.mem_Ioi.mpr hnt),
        hderiv_neg (m + 1) (-t), neg_neg, show -t - -y = y - t by ring]
      have hsq : (-1 : ℂ) ^ (m + 1) * (-1 : ℂ) ^ (m + 1) = 1 := by
        rw [← mul_pow]; norm_num
      calc (((y - t) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) * ((derivCLM ℂ ℂ)^[m + 1] φ) t
          = ((-1 : ℂ) ^ (m + 1) * (-1 : ℂ) ^ (m + 1)) *
              ((((y - t) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) * ((derivCLM ℂ ℂ)^[m + 1] φ) t) := by
            rw [hsq, one_mul]
        _ = (-1 : ℂ) ^ (m + 1) * ((((y - t) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) *
              ((-1 : ℂ) ^ (m + 1) * ((derivCLM ℂ ℂ)^[m + 1] φ) t)) := by ring
    · have hnt : (-t) ∉ Set.Ioi (-y) := by simp [Set.mem_Ioi]; linarith
      rw [Set.indicator_of_notMem (by simpa [Set.mem_Iio] using ht),
        Set.indicator_of_notMem hnt]
  rw [hchg, hIoi]
  have hsq : (-1 : ℂ) ^ (m + 1) * (-1 : ℂ) ^ (m + 1) = 1 := by
    rw [← mul_pow]; norm_num
  have hval : φ_neg (-y) = φ y := by simp [φ_neg, negCLE]
  rw [← mul_assoc, hsq, one_mul, hval]

/-- 1D Schwartz slice along coordinate `i` of `φ : 𝓢(Fin (n + 1) → ℝ, ℂ)`. -/
private def sliceCoord {n : ℕ} (φ : 𝓢(Fin (n + 1) → ℝ, ℂ))
    (i : Fin (n + 1)) (y : Fin n → ℝ) : 𝓢(ℝ, ℂ) where
  toFun t := φ (ins i t y)
  smooth' := by
    have heq : (fun t : ℝ => ins i t y) = fun t => ins i 0 y + t • stdBasis i :=
      funext (insertNth_eq_add_smul i y)
    have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => ins i t y) := by
      rw [heq]; fun_prop
    exact φ.smooth'.comp hsm
  decay' k m := by
    obtain ⟨C, _, hbd⟩ := φ.decay k m
    refine ⟨C, fun t => ?_⟩
    have heq : (fun s : ℝ => ins i s y) = fun s => ins i 0 y + s • stdBasis i :=
      funext (insertNth_eq_add_smul i y)
    let L : ℝ →L[ℝ] (Fin (n + 1) → ℝ) := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (stdBasis i)
    have hL_norm : ‖L‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun r => ?_)
      simp only [L, ContinuousLinearMap.smulRight_apply, one_apply_eq_self, norm_smul, one_mul]
      have hstd : ‖stdBasis i‖ = 1 := by
        apply le_antisymm
        · rw [pi_norm_le_iff_of_nonneg zero_le_one]
          intro j; by_cases hj : j = i <;> simp [stdBasis, hj]
        · have := norm_le_pi_norm (stdBasis i) i
          simpa [stdBasis] using this
      rw [hstd, mul_one]
    have hfun : (fun s : ℝ => φ (ins i s y)) =
        (fun z => φ (ins i 0 y + z)) ∘ L := by
      funext s
      change φ (ins i s y) = φ (ins i 0 y + s • stdBasis i)
      rw [insertNth_eq_add_smul]
    have hsm_shift : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin (n + 1) → ℝ => φ (ins i 0 y + z)) :=
      φ.smooth'.comp (contDiff_const.add contDiff_id)
    have hiter : ‖iteratedFDeriv ℝ m (fun s : ℝ => φ (ins i s y)) t‖ ≤
        ‖iteratedFDeriv ℝ m (⇑φ) (ins i t y)‖ := by
      rw [hfun, L.iteratedFDeriv_comp_right hsm_shift t (by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤))]
      calc ‖(iteratedFDeriv ℝ m (fun z => φ (ins i 0 y + z)) (L t)).compContinuousLinearMap
              (fun _ => L)‖
          ≤ ‖iteratedFDeriv ℝ m (fun z => φ (ins i 0 y + z)) (L t)‖ * ∏ _ : Fin m, ‖L‖ :=
            ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
        _ ≤ ‖iteratedFDeriv ℝ m (fun z => φ (ins i 0 y + z)) (L t)‖ * 1 := by
            gcongr
            exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => hL_norm)
        _ = ‖iteratedFDeriv ℝ m (⇑φ) (ins i t y)‖ := by
            rw [mul_one, iteratedFDeriv_comp_add_left]
            change ‖iteratedFDeriv ℝ m (⇑φ) (ins i 0 y + t • stdBasis i)‖ = _
            rw [← insertNth_eq_add_smul]
    have hle : ‖t‖ ≤ ‖ins i t y‖ := by
      have := norm_le_pi_norm (ins i t y) i
      simpa [ins] using this
    calc ‖t‖ ^ k * ‖iteratedFDeriv ℝ m (fun s : ℝ => φ (ins i s y)) t‖
        ≤ ‖ins i t y‖ ^ k * ‖iteratedFDeriv ℝ m (⇑φ) (ins i t y)‖ :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hle k) hiter (norm_nonneg _) (by positivity)
      _ ≤ C := hbd (ins i t y)

private lemma sliceCoord_deriv_iter {n : ℕ} (φ : 𝓢(Fin (n + 1) → ℝ, ℂ))
    (i : Fin (n + 1)) (y : Fin n → ℝ) (m : ℕ) (t : ℝ) :
    ((derivCLM ℂ ℂ)^[m] (sliceCoord φ i y)) t =
      ((LineDeriv.lineDerivOp (stdBasis i))^[m] φ) (ins i t y) := by
  induction m generalizing φ t with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have h1 : derivCLM ℂ ℂ (sliceCoord φ i y) = sliceCoord (∂_{stdBasis i} φ) i y := by
      ext s
      rw [derivCLM_apply]
      exact (hasDerivAt_insertNth_schwartz φ i y s).deriv
    rw [h1, ih]

/-- `d`-dimensional Schwartz slice fixing the last coordinate `Fin.last d` to `t : ℝ`. -/
private def sliceLast {d : ℕ} (φ : 𝓢(Fin (d + 1) → ℝ, ℂ)) (t : ℝ) : 𝓢(Fin d → ℝ, ℂ) where
  toFun y := φ (snocR y t)
  smooth' := by
    have hlin : (fun y : Fin d → ℝ => snocR y t) =
        fun y => ins (Fin.last d) t y := by
      funext y; ext k; refine Fin.lastCases ?_ ?_ k <;> simp [snocR, ins]
    have heq : (fun y : Fin d → ℝ => ins (Fin.last d) t y) =
        fun y => ins (Fin.last d) t 0 + ins (Fin.last d) 0 y := by
      funext y; ext k
      refine Fin.lastCases ?_ ?_ k <;> simp [ins]
    have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun y : Fin d → ℝ => snocR y t) := by
      rw [hlin, heq]
      refine contDiff_const.add ?_
      refine contDiff_pi.mpr (fun k => ?_)
      refine Fin.lastCases ?_ ?_ k
      · simpa [ins] using contDiff_const
      · intro j; simpa [ins] using contDiff_apply ℝ ℝ j
    exact φ.smooth'.comp hsm
  decay' k m := by
    obtain ⟨C, _, hbd⟩ := φ.decay k m
    refine ⟨C, fun y => ?_⟩
    let L : (Fin d → ℝ) →L[ℝ] (Fin (d + 1) → ℝ) :=
      ContinuousLinearMap.pi (fun j =>
        Fin.lastCases 0 (fun i => ContinuousLinearMap.proj (R := ℝ) i) j)
    have hL_apply : ∀ z : Fin d → ℝ, L z = ins (Fin.last d) 0 z := by
      intro z; ext j
      refine Fin.lastCases ?_ ?_ j <;> simp [L, ins]
    have hL_norm : ‖L‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z => ?_)
      rw [one_mul, hL_apply, pi_norm_le_iff_of_nonneg (norm_nonneg z)]
      intro j
      refine Fin.lastCases ?_ ?_ j
      · simp [ins]
      · intro i; simpa [ins] using norm_le_pi_norm z i
    have hfun : (fun z : Fin d → ℝ => φ (snocR z t)) =
        (fun w => φ (ins (Fin.last d) t 0 + w)) ∘ L := by
      funext z
      have heq : snocR z t = ins (Fin.last d) t 0 + ins (Fin.last d) 0 z := by
        ext j; refine Fin.lastCases ?_ ?_ j <;> simp [snocR, ins]
      change φ (snocR z t) = φ (ins (Fin.last d) t 0 + L z)
      rw [hL_apply, heq]
    have hsm_shift : ContDiff ℝ (⊤ : ℕ∞) (fun w : Fin (d + 1) → ℝ =>
        φ (ins (Fin.last d) t 0 + w)) :=
      φ.smooth'.comp (contDiff_const.add contDiff_id)
    have hiter : ‖iteratedFDeriv ℝ m (fun z : Fin d → ℝ => φ (snocR z t)) y‖ ≤
        ‖iteratedFDeriv ℝ m (⇑φ) (snocR y t)‖ := by
      rw [hfun, L.iteratedFDeriv_comp_right hsm_shift y (by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤))]
      calc ‖(iteratedFDeriv ℝ m (fun w => φ (ins (Fin.last d) t 0 + w)) (L y))
              |>.compContinuousLinearMap
              (fun _ => L)‖
          ≤ ‖iteratedFDeriv ℝ m (fun w => φ (ins (Fin.last d) t 0 + w)) (L y)‖ *
              ∏ _ : Fin m, ‖L‖ :=
            ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
        _ ≤ ‖iteratedFDeriv ℝ m (fun w => φ (ins (Fin.last d) t 0 + w)) (L y)‖ * 1 := by
            gcongr
            exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => hL_norm)
        _ = ‖iteratedFDeriv ℝ m (⇑φ) (snocR y t)‖ := by
            rw [mul_one, iteratedFDeriv_comp_add_left, hL_apply]
            have heq : ins (Fin.last d) t 0 + ins (Fin.last d) 0 y = snocR y t := by
              ext j; refine Fin.lastCases ?_ ?_ j <;> simp [snocR, ins]
            rw [heq]
    have hle : ‖y‖ ≤ ‖snocR y t‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro j
      have := norm_le_pi_norm (snocR y t) (Fin.castSucc j)
      simpa [snocR] using this
    calc ‖y‖ ^ k * ‖iteratedFDeriv ℝ m (fun z : Fin d → ℝ => φ (snocR z t)) y‖
        ≤ ‖snocR y t‖ ^ k * ‖iteratedFDeriv ℝ m (⇑φ) (snocR y t)‖ :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hle k) hiter (norm_nonneg _) (by positivity)
      _ ≤ C := hbd (snocR y t)

private lemma sliceLast_lineDeriv {d : ℕ} (φ : 𝓢(Fin (d + 1) → ℝ, ℂ)) (t : ℝ) (j : Fin d) :
    sliceLast (∂_{stdBasis (Fin.castSucc j)} φ) t = ∂_{stdBasis j} (sliceLast φ t) := by
  ext y
  change (∂_{stdBasis (Fin.castSucc j)} φ) (snocR y t) =
    (∂_{stdBasis j} (sliceLast φ t)) y
  have h1 : HasDerivAt (fun s : ℝ => φ (snocR (y + s • stdBasis j) t))
      ((∂_{stdBasis (Fin.castSucc j)} φ) (snocR y t)) 0 := by
    have heq : ∀ s : ℝ, snocR (y + s • stdBasis j) t =
        snocR y t + s • stdBasis (Fin.castSucc j) := by
      intro s; ext k
      refine Fin.lastCases ?_ ?_ k
      · simp [snocR, stdBasis]
      · intro i
        by_cases hi : i = j
        · subst hi; simp [snocR, stdBasis]
        · simp [snocR, stdBasis, hi, Fin.castSucc_inj]
    simp_rw [heq]
    have hlin : HasDerivAt (fun s : ℝ => snocR y t + s • stdBasis (Fin.castSucc j))
        (stdBasis (Fin.castSucc j)) 0 := by
      simpa only [one_smul, id_eq] using
        ((hasDerivAt_id (0 : ℝ)).smul_const (stdBasis (Fin.castSucc j))).const_add (snocR y t)
    have h0eq : snocR y t + (0 : ℝ) • stdBasis (Fin.castSucc j) = snocR y t := by simp
    have hf := (h0eq ▸ φ.hasFDerivAt (snocR y t)).comp_hasDerivAt (0 : ℝ) hlin
    exact hf.congr_deriv (by rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, h0eq])
  have h2 : HasDerivAt (fun s : ℝ => (sliceLast φ t) (y + s • stdBasis j))
      ((∂_{stdBasis j} (sliceLast φ t)) y) 0 := by
    have hlin : HasDerivAt (fun s : ℝ => y + s • stdBasis j) (stdBasis j) 0 := by
      simpa only [one_smul, id_eq] using
        ((hasDerivAt_id (0 : ℝ)).smul_const (stdBasis j)).const_add y
    have h0eq : y + (0 : ℝ) • stdBasis j = y := by simp
    have hf := (h0eq ▸ (sliceLast φ t).hasFDerivAt y).comp_hasDerivAt (0 : ℝ) hlin
    exact hf.congr_deriv (by rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, h0eq])
  exact h1.unique h2

private lemma sliceLast_partialDerivAux {d : ℕ} (α : Fin (d + 1) → ℕ)
    (k : ℕ) (hk : k ≤ d) (φ : 𝓢(Fin (d + 1) → ℝ, ℂ)) (t : ℝ) :
    sliceLast (partialDerivAux α k (Nat.le_trans hk (Nat.le_succ d)) φ) t =
      partialDerivAux (fun j : Fin d => α (Fin.castSucc j)) k hk (sliceLast φ t) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [partialDerivAux]
    have hiter : ∀ (r : ℕ) (ψ : 𝓢(Fin (d + 1) → ℝ, ℂ)),
        sliceLast ((LineDeriv.lineDerivOp (stdBasis (⟨k, Nat.le_trans hk (Nat.le_succ d)⟩ :
            Fin (d + 1))))^[r] ψ) t =
          (LineDeriv.lineDerivOp (stdBasis (⟨k, hk⟩ : Fin d)))^[r] (sliceLast ψ t) := by
      intro r ψ
      induction r generalizing ψ with
      | zero => rfl
      | succ r ihr =>
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ihr,
          show (⟨k, Nat.le_trans hk (Nat.le_succ d)⟩ : Fin (d + 1)) =
            Fin.castSucc (⟨k, hk⟩ : Fin d) from rfl,
          sliceLast_lineDeriv]
    rw [hiter, ih (Nat.le_of_succ_le hk)]
    rfl

/-- Universal multi-D kernel inversion identity: if a 1D kernel `K` inverts `(deriv)^m` with
polynomial growth in `t`, then `∏_j K(x_j, y_j)` inverts `partialDerivOp (fun _ => m)` on `ℝ^d`. -/
private lemma integral_prod_kernel_partialDerivOp {d : ℕ} (m : ℕ)
    (K : ℝ → ℝ → ℝ)
    (hK_meas : ∀ y, Measurable (fun t => K t y))
    (hK_bd : ∀ y, ∃ (C : ℝ) (p : ℕ), 0 ≤ C ∧ ∀ t, |K t y| ≤ C * (1 + |t|) ^ p)
    (hK_inv : ∀ (y : ℝ) (η : 𝓢(ℝ, ℂ)),
      (-1 : ℂ) ^ m * ∫ t : ℝ, (K t y : ℂ) * ((derivCLM ℂ ℂ)^[m] η) t = η y)
    (φ : 𝓢(Fin d → ℝ, ℂ)) (y : Fin d → ℝ) :
    (-1 : ℂ) ^ (d * m) *
      ∫ x : Fin d → ℝ,
        ((∏ j : Fin d, K (x j) (y j) : ℝ) : ℂ) * partialDerivOp (fun _ => m) φ x = φ y := by
  induction d with
  | zero =>
    simp only [zero_mul, pow_zero, one_mul, Finset.univ_eq_empty, Finset.prod_empty,
      Complex.ofReal_one]
    have hvol : ∫ x : Fin 0 → ℝ, φ x = φ y := by
      have hconst : (fun x : Fin 0 → ℝ => φ x) = fun _ => φ y := by
        funext x; congr 1; exact Subsingleton.elim x y
      rw [hconst, integral_const]
      have h1 : (volume : Measure (Fin 0 → ℝ)).real Set.univ = 1 := by
        show (Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ).toReal = 1
        rw [Measure.pi_univ, Finset.univ_eq_empty, Finset.prod_empty, ENNReal.toReal_one]
      rw [h1, one_smul]
    exact hvol
  | succ d ih =>
    have hpoly : IsPolyBounded (fun x : Fin (d + 1) → ℝ =>
        ((∏ j : Fin (d + 1), K (x j) (y j) : ℝ) : ℂ)) := by
      choose C p hC hbd using hK_bd
      refine ⟨∏ j : Fin (d + 1), C (y j), ∑ j : Fin (d + 1), p (y j),
        Finset.prod_nonneg (fun j _ => hC (y j)), fun x => ?_⟩
      rw [Complex.norm_real, Real.norm_eq_abs, Finset.abs_prod]
      calc ∏ j : Fin (d + 1), |K (x j) (y j)|
          ≤ ∏ j : Fin (d + 1), (C (y j) * (1 + |x j|) ^ p (y j)) :=
            Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun j _ => hbd (y j) (x j))
        _ = (∏ j : Fin (d + 1), C (y j)) * ∏ j : Fin (d + 1), (1 + |x j|) ^ p (y j) :=
            Finset.prod_mul_distrib
        _ ≤ (∏ j : Fin (d + 1), C (y j)) * ∏ j : Fin (d + 1), (1 + ‖x‖) ^ p (y j) := by
            refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg (fun j _ => hC (y j)))
            refine Finset.prod_le_prod (fun _ _ => by positivity) (fun j _ => ?_)
            refine pow_le_pow_left₀ (by positivity) ?_ _
            have := norm_le_pi_norm x j
            simpa [Real.norm_eq_abs] using this
        _ = (∏ j : Fin (d + 1), C (y j)) * (1 + ‖x‖) ^ (∑ j : Fin (d + 1), p (y j)) := by
            rw [Finset.prod_pow_eq_pow_sum]
    have hmeas : AEStronglyMeasurable (fun x : Fin (d + 1) → ℝ =>
        ((∏ j : Fin (d + 1), K (x j) (y j) : ℝ) : ℂ)) volume := by
      refine Measurable.aestronglyMeasurable ?_
      exact (Finset.measurable_prod _ (fun j _ =>
        (hK_meas (y j)).comp (measurable_pi_apply j))).complex_ofReal
    have hint := integrable_poly_mul_schwartz hmeas hpoly (partialDerivOp (fun _ => m) φ)
    rw [integral_fin_succ_split (Fin.last d) _ hint]
    set ψ : 𝓢(Fin (d + 1) → ℝ, ℂ) :=
      partialDerivAux (fun _ => m) d (Nat.le_succ d) φ
    have hpd : partialDerivOp (fun _ => m) φ =
        (LineDeriv.lineDerivOp (stdBasis (Fin.last d)))^[m] ψ := rfl
    have hinner : ∀ x' : Fin d → ℝ,
        (-1 : ℂ) ^ m * ∫ t : ℝ,
            ((∏ j : Fin (d + 1), K (ins (Fin.last d) t x' j) (y j) : ℝ) : ℂ) *
              partialDerivOp (fun _ => m) φ (ins (Fin.last d) t x') =
          ((∏ j : Fin d, K (x' j) (y (Fin.castSucc j)) : ℝ) : ℂ) *
            partialDerivOp (fun _ => m) (sliceLast φ (y (Fin.last d))) x' := by
      intro x'
      have hprod_split : ∀ t : ℝ,
          ((∏ j : Fin (d + 1), K (ins (Fin.last d) t x' j) (y j) : ℝ) : ℂ) =
            ((∏ j : Fin d, K (x' j) (y (Fin.castSucc j)) : ℝ) : ℂ) *
              (K t (y (Fin.last d)) : ℂ) := by
        intro t
        rw [Fin.prod_univ_castSucc, ← Complex.ofReal_mul]
        congr 1
        simp only [ins, Fin.insertNth_apply_same, ← Fin.succAbove_last,
          Fin.insertNth_apply_succAbove]
      simp_rw [hprod_split, mul_assoc, integral_const_mul, hpd,
        ← sliceCoord_deriv_iter ψ (Fin.last d) x' m]
      rw [← mul_assoc, mul_comm ((-1 : ℂ) ^ m), mul_assoc, hK_inv (y (Fin.last d)) _]
      congr 1
      change ψ (ins (Fin.last d) (y (Fin.last d)) x') = _
      have hls := sliceLast_partialDerivAux (fun _ : Fin (d + 1) => m) d (le_refl d) φ
        (y (Fin.last d))
      have hsnoc : ins (Fin.last d) (y (Fin.last d)) x' = snocR x' (y (Fin.last d)) := by
        ext j; refine Fin.lastCases ?_ ?_ j <;> simp [ins, snocR]
      rw [hsnoc]
      exact DFunLike.congr_fun hls x'
    calc (-1 : ℂ) ^ ((d + 1) * m) *
          ∫ x' : Fin d → ℝ, ∫ t : ℝ,
            ((∏ j : Fin (d + 1), K (ins (Fin.last d) t x' j) (y j) : ℝ) : ℂ) *
              partialDerivOp (fun _ => m) φ (ins (Fin.last d) t x')
        = (-1 : ℂ) ^ (d * m) *
            ∫ x' : Fin d → ℝ,
              (-1 : ℂ) ^ m * ∫ t : ℝ,
                ((∏ j : Fin (d + 1), K (ins (Fin.last d) t x' j) (y j) : ℝ) : ℂ) *
                  partialDerivOp (fun _ => m) φ (ins (Fin.last d) t x') := by
          rw [integral_const_mul, ← mul_assoc, ← pow_add, add_mul, one_mul]
      _ = (-1 : ℂ) ^ (d * m) *
            ∫ x' : Fin d → ℝ,
              ((∏ j : Fin d, K (x' j) (y (Fin.castSucc j)) : ℝ) : ℂ) *
                partialDerivOp (fun _ => m) (sliceLast φ (y (Fin.last d))) x' := by
          congr 1
          exact integral_congr_ae (Eventually.of_forall hinner)
      _ = (sliceLast φ (y (Fin.last d))) (fun j => y (Fin.castSucc j)) :=
          ih (sliceLast φ (y (Fin.last d))) (fun j => y (Fin.castSucc j))
      _ = φ y := by
          change φ (snocR (fun j => y (Fin.castSucc j)) (y (Fin.last d))) = φ y
          congr 1; ext j; refine Fin.lastCases ?_ ?_ j <;> simp [snocR]

/-! ### Section 2: Part (2) — General explicit centered-ramp procedure for tempered measures -/

private lemma centeredRamp_nonneg (x y : ℝ) : 0 ≤ centeredRamp x y := by
  unfold centeredRamp; split_ifs <;> exact le_max_right _ _

private lemma centeredRamp_le_abs (x y : ℝ) : centeredRamp x y ≤ |x| := by
  unfold centeredRamp
  split_ifs with hy
  · exact max_le (by linarith [le_abs_self x]) (abs_nonneg x)
  · push Not at hy
    exact max_le (by linarith [neg_le_abs x]) (abs_nonneg x)

private lemma centeredRamp_eq_zero_of_abs_le (x y : ℝ) (h : |x| ≤ |y|) :
    centeredRamp x y = 0 := by
  unfold centeredRamp
  split_ifs with hy
  · rw [abs_of_nonneg hy] at h
    exact max_eq_right (by linarith [le_abs_self x])
  · push Not at hy
    rw [abs_of_neg hy] at h
    exact max_eq_right (by linarith [neg_le_abs x])

private lemma centeredRamp_abs_sub_le (x₁ x₂ y : ℝ) :
    |centeredRamp x₁ y - centeredRamp x₂ y| ≤ |x₁ - x₂| := by
  unfold centeredRamp
  split_ifs with hy
  · simpa [sub_sub_sub_cancel_right] using abs_max_sub_max_le_abs (x₁ - y) (x₂ - y) 0
  · have h := abs_max_sub_max_le_abs (y - x₁) (y - x₂) 0
    have heq : (y - x₁) - (y - x₂) = -(x₁ - x₂) := by ring
    rwa [heq, abs_neg] at h

private lemma measurable_centeredRamp_right (x : ℝ) :
    Measurable (fun y : ℝ => centeredRamp x y) := by
  unfold centeredRamp
  exact Measurable.ite measurableSet_Ici
    ((measurable_const.sub measurable_id).max measurable_const)
    ((measurable_id.sub measurable_const).max measurable_const)

private lemma measurable_centeredRamp_left (y : ℝ) :
    Measurable (fun x : ℝ => centeredRamp x y) := by
  unfold centeredRamp
  split_ifs
  · exact (measurable_id.sub measurable_const).max measurable_const
  · exact (measurable_const.sub measurable_id).max measurable_const

private lemma measurable_centeredRamp_prod :
    Measurable (fun p : ℝ × ℝ => centeredRamp p.1 p.2) := by
  unfold centeredRamp
  exact Measurable.ite (measurableSet_Ici.preimage measurable_snd)
    ((measurable_fst.sub measurable_snd).max measurable_const)
    ((measurable_snd.sub measurable_fst).max measurable_const)

private lemma continuous_centeredRamp_left (y : ℝ) :
    Continuous (fun x : ℝ => centeredRamp x y) := by
  unfold centeredRamp
  split_ifs
  · exact (continuous_id.sub continuous_const).max continuous_const
  · exact (continuous_const.sub continuous_id).max continuous_const

private lemma centeredRamp_inv (y : ℝ) (η : 𝓢(ℝ, ℂ)) :
    (-1 : ℂ) ^ 2 * ∫ t : ℝ, (centeredRamp t y : ℂ) * ((derivCLM ℂ ℂ)^[2] η) t = η y := by
  have hsq : (-1 : ℂ) ^ 2 = 1 := by norm_num
  rw [hsq, one_mul]
  by_cases hy : 0 ≤ y
  · have h1 := integral_Ioi_ramp_mul_deriv 1 y η
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one,
      show (-1 : ℂ) ^ 2 = 1 by norm_num, one_mul] at h1
    rw [← h1, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Eventually.of_forall (fun t => ?_))
    dsimp only
    by_cases ht : y < t
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr ht)]
      simp only [centeredRamp, if_pos hy, max_eq_left (by linarith : 0 ≤ t - y)]
    · rw [Set.indicator_of_notMem (by simpa [Set.mem_Ioi] using ht)]
      simp only [centeredRamp, if_pos hy, max_eq_right (by linarith : t - y ≤ 0),
        Complex.ofReal_zero, zero_mul]
  · push Not at hy
    have h1 := integral_Iio_ramp_mul_deriv 1 y η
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at h1
    rw [← h1, ← integral_indicator measurableSet_Iio]
    refine integral_congr_ae (Eventually.of_forall (fun t => ?_))
    dsimp only
    by_cases ht : t < y
    · rw [Set.indicator_of_mem (Set.mem_Iio.mpr ht)]
      simp only [centeredRamp, if_neg (not_le.mpr hy), max_eq_left (by linarith : 0 ≤ y - t)]
    · rw [Set.indicator_of_notMem (by simpa [Set.mem_Iio] using ht)]
      simp only [centeredRamp, if_neg (not_le.mpr hy),
        max_eq_right (by linarith : y - t ≤ 0), Complex.ofReal_zero, zero_mul]

private lemma sigmaFinite_of_hasPolyBoxGrowth {d : ℕ} {μ : Measure (Fin d → ℝ)}
    (hμ : HasPolyBoxGrowth μ) : SigmaFinite μ := by
  obtain ⟨C, M, hC, hbd⟩ := hμ
  refine ⟨⟨{
    set := fun n : ℕ => Set.pi Set.univ (fun _ : Fin d => Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1))
    set_mem := fun _ => trivial
    finite := fun n => lt_of_le_of_lt (hbd ((n : ℝ) + 1) (by positivity)) ENNReal.ofReal_lt_top
    spanning := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
      refine ⟨n, fun j => ?_⟩
      have h1 : |x j| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x j
      rw [abs_le] at h1
      constructor <;> linarith
  }⟩⟩

private lemma measureAntideriv_isWeakPartialDeriv {d : ℕ}
    (μ : Measure (Fin d → ℝ)) (T : 𝓢'(Fin d → ℝ, ℂ))
    (hμ : HasPolyBoxGrowth μ)
    (hT : ∀ φ : 𝓢(Fin d → ℝ, ℂ), T φ = ∫ y : Fin d → ℝ, φ y ∂μ) :
    IsWeakPartialDeriv (fun _ : Fin d => 2) (measureAntideriv μ) T := by
  have : SigmaFinite μ := sigmaFinite_of_hasPolyBoxGrowth hμ
  obtain ⟨Cμ, Mμ, hCμ, hbdμ⟩ := hμ
  let box : ℝ → Set (Fin d → ℝ) := fun R => Set.pi Set.univ (fun _ => Set.Icc (-R) R)
  have hbox_meas : ∀ R, MeasurableSet (box R) := fun R =>
    MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
  have hsupp_box : ∀ (x y : Fin d → ℝ) (R : ℝ), ‖x‖ ≤ R → y ∉ box R →
      (∏ j : Fin d, centeredRamp (x j) (y j)) = 0 := by
    intro x y R hxR hy
    simp only [box, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies, not_forall] at hy
    obtain ⟨j, hj⟩ := hy
    have hxj : |x j| ≤ R := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x j) hxR
    have hyj : R < |y j| := by
      rw [not_and_or] at hj
      rcases hj with h1 | h2
      · push Not at h1; rw [abs_of_neg (by linarith [abs_nonneg (x j)])]; linarith
      · push Not at h2; rw [abs_of_nonneg (by linarith [abs_nonneg (x j)])]; linarith
    exact Finset.prod_eq_zero (Finset.mem_univ j)
      (centeredRamp_eq_zero_of_abs_le _ _ (le_trans hxj (le_of_lt hyj)))
  have hprod_le : ∀ (x y : Fin d → ℝ),
      0 ≤ (∏ j : Fin d, centeredRamp (x j) (y j)) ∧
      (∏ j : Fin d, centeredRamp (x j) (y j)) ≤ ‖x‖ ^ d := by
    intro x y
    constructor
    · exact Finset.prod_nonneg (fun j _ => centeredRamp_nonneg _ _)
    · calc ∏ j : Fin d, centeredRamp (x j) (y j)
          ≤ ∏ j : Fin d, ‖x‖ :=
            Finset.prod_le_prod (fun j _ => centeredRamp_nonneg _ _) (fun j _ =>
              le_trans (centeredRamp_le_abs _ _)
                (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x j))
        _ = ‖x‖ ^ d := by simp
  -- (1) Continuity of `measureAntideriv μ` via DCT on `box (‖x₀‖ + 1)`:
  have hcont : Continuous (measureAntideriv μ) := by
    rw [continuous_iff_continuousAt]
    intro x₀
    refine Complex.continuous_ofReal.continuousAt.comp ?_
    set R : ℝ := ‖x₀‖ + 1
    have hR0 : 0 ≤ R := by positivity
    have hbox_fin : μ (box R) < ⊤ :=
      lt_of_le_of_lt (hbdμ R hR0) ENNReal.ofReal_lt_top
    have hbound_int : Integrable (Set.indicator (box R) (fun _ => R ^ d)) μ :=
      (integrableOn_const (C := R ^ d) (hs := ne_of_lt hbox_fin)).integrable_indicator
        (hbox_meas R)
    refine continuousAt_of_dominated
      (F := fun (x : Fin d → ℝ) (y : Fin d → ℝ) => ∏ j : Fin d, centeredRamp (x j) (y j))
      (bound := Set.indicator (box R) (fun _ => R ^ d)) ?_ ?_ hbound_int ?_
    · refine Eventually.of_forall (fun x => ?_)
      exact (Finset.measurable_prod _ (fun j _ =>
        (measurable_centeredRamp_right (x j)).comp (measurable_pi_apply j))).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
      refine Eventually.of_forall (fun y => ?_)
      have hxR : ‖x‖ ≤ R := by
        have h1 : dist x x₀ < 1 := hx
        rw [dist_eq_norm] at h1
        have := norm_sub_norm_le x x₀
        linarith
      by_cases hy : y ∈ box R
      · rw [Set.indicator_of_mem hy, Real.norm_eq_abs, abs_of_nonneg (hprod_le x y).1]
        exact le_trans (hprod_le x y).2 (pow_le_pow_left₀ (norm_nonneg x) hxR d)
      · rw [Set.indicator_of_notMem hy, hsupp_box x y R hxR hy, norm_zero]
    · refine Eventually.of_forall (fun y => ?_)
      refine (continuous_finsetProd _ (fun j _ =>
        (continuous_centeredRamp_left (y j)).comp (continuous_apply j))).continuousAt
  -- (2) Polynomial bound of `measureAntideriv μ`:
  have hpoly : IsPolyBounded (measureAntideriv μ) := by
    refine ⟨Cμ, d + Mμ, hCμ, fun x => ?_⟩
    rw [measureAntideriv, Complex.norm_real, Real.norm_eq_abs]
    have hnonneg : 0 ≤ ∫ y, (∏ j : Fin d, centeredRamp (x j) (y j)) ∂μ :=
      integral_nonneg (fun y => (hprod_le x y).1)
    rw [abs_of_nonneg hnonneg]
    have hR0 : 0 ≤ ‖x‖ := norm_nonneg x
    have hbox_fin : μ (box ‖x‖) < ⊤ :=
      lt_of_le_of_lt (hbdμ ‖x‖ hR0) ENNReal.ofReal_lt_top
    have hint_f : Integrable (fun y : Fin d → ℝ => ∏ j : Fin d, centeredRamp (x j) (y j)) μ := by
      refine ((integrableOn_const (C := ‖x‖ ^ d) (hs := ne_of_lt hbox_fin)).integrable_indicator
        (hbox_meas ‖x‖)).mono'
        (Finset.measurable_prod _ (fun j _ =>
          (measurable_centeredRamp_right (x j)).comp (measurable_pi_apply j))).aestronglyMeasurable
        (Eventually.of_forall (fun y => ?_))
      by_cases hy : y ∈ box ‖x‖
      · rw [Set.indicator_of_mem hy, Real.norm_eq_abs, abs_of_nonneg (hprod_le x y).1]
        exact (hprod_le x y).2
      · rw [Set.indicator_of_notMem hy, hsupp_box x y ‖x‖ le_rfl hy, norm_zero]
    have hle_ind : ∫ y, (∏ j : Fin d, centeredRamp (x j) (y j)) ∂μ ≤
        ∫ y, Set.indicator (box ‖x‖) (fun _ => ‖x‖ ^ d) y ∂μ := by
      refine integral_mono hint_f
        ((integrableOn_const (C := ‖x‖ ^ d) (hs := ne_of_lt hbox_fin)).integrable_indicator
          (hbox_meas ‖x‖)) (fun y => ?_)
      by_cases hy : y ∈ box ‖x‖
      · rw [Set.indicator_of_mem hy]; exact (hprod_le x y).2
      · rw [Set.indicator_of_notMem hy, hsupp_box x y ‖x‖ le_rfl hy]
    calc ∫ y, (∏ j : Fin d, centeredRamp (x j) (y j)) ∂μ
        ≤ ∫ y, Set.indicator (box ‖x‖) (fun _ => ‖x‖ ^ d) y ∂μ := hle_ind
      _ = (μ (box ‖x‖)).toReal * ‖x‖ ^ d := by
          rw [integral_indicator_const _ (hbox_meas ‖x‖), smul_eq_mul, Measure.real]
      _ ≤ (Cμ * (1 + ‖x‖) ^ Mμ) * (1 + ‖x‖) ^ d := by
          refine mul_le_mul ?_ (pow_le_pow_left₀ (norm_nonneg x) (by linarith) d)
            (by positivity) (by positivity)
          have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbdμ ‖x‖ hR0)
          rwa [ENNReal.toReal_ofReal (by positivity)] at h1
      _ = Cμ * (1 + ‖x‖) ^ (d + Mμ) := by rw [pow_add]; ring
  -- (3) Exact weak partial derivative identity by Fubini on `volume.prod μ`:
  refine ⟨hcont, hpoly, fun φ => ?_⟩
  have hsum_even : (-1 : ℂ) ^ (∑ _j : Fin d, (2 : ℕ)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm, pow_mul]
    norm_num
  rw [hT φ, hsum_even, one_mul]
  set ψ : 𝓢(Fin d → ℝ, ℂ) := partialDerivOp (fun _ => 2) φ
  have hprod_int : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
      ((∏ j : Fin d, centeredRamp (p.1 j) (p.2 j) : ℝ) : ℂ) * ψ p.1) (volume.prod μ) := by
    have hmeas_prod : AEStronglyMeasurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
        ((∏ j : Fin d, centeredRamp (p.1 j) (p.2 j) : ℝ) : ℂ) * ψ p.1) (volume.prod μ) := by
      refine Measurable.aestronglyMeasurable ?_
      refine ((Finset.measurable_prod _ (fun j _ =>
        measurable_centeredRamp_prod.comp
          (((measurable_pi_apply j).comp measurable_fst).prodMk
            ((measurable_pi_apply j).comp measurable_snd)))).complex_ofReal).mul
        (ψ.continuous.measurable.comp measurable_fst)
    rw [integrable_prod_iff hmeas_prod]
    constructor
    · refine Eventually.of_forall (fun x => ?_)
      have hbox_fin : μ (box ‖x‖) < ⊤ :=
        lt_of_le_of_lt (hbdμ ‖x‖ (norm_nonneg x)) ENNReal.ofReal_lt_top
      have hmeas_x : AEStronglyMeasurable (fun y : Fin d → ℝ =>
          ((∏ j : Fin d, centeredRamp (x j) (y j) : ℝ) : ℂ) * ψ x) μ :=
        (((Finset.measurable_prod Finset.univ (fun j _ =>
          (measurable_centeredRamp_right (x j)).comp (measurable_pi_apply j))).complex_ofReal).mul
          measurable_const).aestronglyMeasurable
      refine (((integrableOn_const (C := (1 : ℝ)) (hs := ne_of_lt hbox_fin)).integrable_indicator
        (hbox_meas ‖x‖)).const_mul (‖x‖ ^ d * ‖ψ x‖)).mono' hmeas_x
        (Eventually.of_forall (fun y => ?_))
      dsimp only
      by_cases hy : y ∈ box ‖x‖
      · rw [Set.indicator_of_mem hy, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hprod_le x y).1, mul_one]
        exact mul_le_mul_of_nonneg_right (hprod_le x y).2 (norm_nonneg _)
      · rw [Set.indicator_of_notMem hy, hsupp_box x y ‖x‖ le_rfl hy, Complex.ofReal_zero,
          zero_mul, norm_zero, mul_zero]
    · refine ((integrable_one_add_norm_pow_mul_schwartz ψ (d + Mμ)).const_mul Cμ).mono'
        (AEStronglyMeasurable.integral_prod_right' hmeas_prod.norm)
        (Eventually.of_forall (fun x => ?_))
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
      have hbox_fin : μ (box ‖x‖) < ⊤ :=
        lt_of_le_of_lt (hbdμ ‖x‖ (norm_nonneg x)) ENNReal.ofReal_lt_top
      have hnorm_eq : (fun y : Fin d → ℝ =>
            ‖((∏ j : Fin d, centeredRamp (x j) (y j) : ℝ) : ℂ) * ψ x‖) =
          fun y : Fin d → ℝ => (∏ j : Fin d, centeredRamp (x j) (y j)) * ‖ψ x‖ := by
        funext y
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hprod_le x y).1]
      rw [hnorm_eq, integral_mul_const]
      have h1 : ∫ y, (∏ j : Fin d, centeredRamp (x j) (y j)) ∂μ ≤ Cμ * (1 + ‖x‖) ^ (d + Mμ) := by
        have hint_f : Integrable (fun y : Fin d → ℝ =>
            ∏ j : Fin d, centeredRamp (x j) (y j)) μ := by
          refine ((integrableOn_const (C := ‖x‖ ^ d) (hs := ne_of_lt hbox_fin)).integrable_indicator
            (hbox_meas ‖x‖)).mono'
            (Finset.measurable_prod Finset.univ (fun j _ =>
              (measurable_centeredRamp_right (x j)).comp
                (measurable_pi_apply j))).aestronglyMeasurable
            (Eventually.of_forall (fun y => ?_))
          by_cases hy : y ∈ box ‖x‖
          · rw [Set.indicator_of_mem hy, Real.norm_eq_abs, abs_of_nonneg (hprod_le x y).1]
            exact (hprod_le x y).2
          · rw [Set.indicator_of_notMem hy, hsupp_box x y ‖x‖ le_rfl hy, norm_zero]
        calc ∫ y, (∏ j : Fin d, centeredRamp (x j) (y j)) ∂μ
            ≤ ∫ y, Set.indicator (box ‖x‖) (fun _ => ‖x‖ ^ d) y ∂μ := by
              refine integral_mono hint_f
                ((integrableOn_const (C := ‖x‖ ^ d) (hs := ne_of_lt hbox_fin)).integrable_indicator
                  (hbox_meas ‖x‖)) (fun y => ?_)
              by_cases hy : y ∈ box ‖x‖
              · rw [Set.indicator_of_mem hy]; exact (hprod_le x y).2
              · rw [Set.indicator_of_notMem hy, hsupp_box x y ‖x‖ le_rfl hy]
          _ = (μ (box ‖x‖)).toReal * ‖x‖ ^ d := by
              rw [integral_indicator_const _ (hbox_meas ‖x‖), smul_eq_mul, Measure.real]
          _ ≤ (Cμ * (1 + ‖x‖) ^ Mμ) * (1 + ‖x‖) ^ d := by
              refine mul_le_mul ?_ (pow_le_pow_left₀ (norm_nonneg x) (by linarith) d)
                (by positivity) (by positivity)
              have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbdμ ‖x‖ (norm_nonneg x))
              rwa [ENNReal.toReal_ofReal (by positivity)] at hb
          _ = Cμ * (1 + ‖x‖) ^ (d + Mμ) := by rw [pow_add]; ring
      calc (∫ y, (∏ j : Fin d, centeredRamp (x j) (y j)) ∂μ) * ‖ψ x‖
          ≤ (Cμ * (1 + ‖x‖) ^ (d + Mμ)) * ‖ψ x‖ :=
            mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ = Cμ * ((1 + ‖x‖) ^ (d + Mμ) * ‖ψ x‖) := by ring
  have hLHS : ∫ x : Fin d → ℝ, measureAntideriv μ x * ψ x =
      ∫ x : Fin d → ℝ, ∫ y : Fin d → ℝ,
        ((∏ j : Fin d, centeredRamp (x j) (y j) : ℝ) : ℂ) * ψ x ∂μ := by
    refine integral_congr_ae (Eventually.of_forall (fun x => ?_))
    dsimp only
    rw [measureAntideriv, ofReal_integral_eq, ← integral_mul_const]
  rw [hLHS, integral_integral_swap hprod_int]
  refine integral_congr_ae (Eventually.of_forall (fun y => ?_))
  have hinv := integral_prod_kernel_partialDerivOp (d := d) 2 centeredRamp
    measurable_centeredRamp_left
    (fun r => ⟨1, 1, zero_le_one, fun t => by
      rw [abs_of_nonneg (centeredRamp_nonneg t r), one_mul, pow_one]
      exact le_trans (centeredRamp_le_abs t r) (by linarith)⟩)
    centeredRamp_inv φ y
  have hpow : (-1 : ℂ) ^ (d * 2) = 1 := by
    rw [mul_comm, pow_mul]; norm_num
  rw [hpow, one_mul] at hinv
  exact hinv.symm

private lemma measureAntideriv_dirac_one (x : Fin 1 → ℝ) :
    measureAntideriv (Measure.dirac (0 : Fin 1 → ℝ)) x = ((max (x 0) 0 : ℝ) : ℂ) := by
  simp [measureAntideriv, centeredRamp]

/-! ### Section 3: Part (3) — Concrete `ℝ⁴` light-cone distribution -/

private lemma inv_r3_le_amgm {u v w : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    (Real.sqrt (u ^ 2 + v ^ 2 + w ^ 2))⁻¹ ≤
      |u| ^ (-(1 / 3 : ℝ)) * |v| ^ (-(1 / 3 : ℝ)) * |w| ^ (-(1 / 3 : ℝ)) := by
  have hau : 0 < |u| := abs_pos.mpr hu
  have hav : 0 < |v| := abs_pos.mpr hv
  have haw : 0 < |w| := abs_pos.mpr hw
  have ham : (|u| * |v| * |w|) ^ (2 / 3 : ℝ) ≤ u ^ 2 + v ^ 2 + w ^ 2 := by
    have h1 : (|u| ^ 2 * |v| ^ 2 * |w| ^ 2) ^ (1 / 3 : ℝ) ≤ (|u| ^ 2 + |v| ^ 2 + |w| ^ 2) / 3 := by
      have h3 : (|u| ^ 2) ^ (1 / 3 : ℝ) * (|v| ^ 2) ^ (1 / 3 : ℝ) * (|w| ^ 2) ^ (1 / 3 : ℝ) ≤
          (1 / 3 : ℝ) * |u| ^ 2 + (1 / 3 : ℝ) * |v| ^ 2 + (1 / 3 : ℝ) * |w| ^ 2 := by
        exact Real.geom_mean_le_arith_mean3_weighted
          (w₁ := (1 / 3 : ℝ)) (w₂ := (1 / 3 : ℝ)) (w₃ := (1 / 3 : ℝ))
          (p₁ := |u| ^ 2) (p₂ := |v| ^ 2) (p₃ := |w| ^ 2)
          (by norm_num) (by norm_num) (by norm_num)
          (by positivity) (by positivity) (by positivity) (by norm_num)
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity)]
      linarith
    have h2 : (|u| * |v| * |w|) ^ (2 / 3 : ℝ) = (|u| ^ 2 * |v| ^ 2 * |w| ^ 2) ^ (1 / 3 : ℝ) := by
      rw [show |u| ^ 2 * |v| ^ 2 * |w| ^ 2 = (|u| * |v| * |w|) ^ (2 : ℕ) by ring,
        ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [h2]
    have hsq : |u| ^ 2 + |v| ^ 2 + |w| ^ 2 = u ^ 2 + v ^ 2 + w ^ 2 := by simp [sq_abs]
    rw [hsq] at h1
    nlinarith [sq_nonneg u, sq_nonneg v, sq_nonneg w]
  have hsqrt : |u| ^ (1 / 3 : ℝ) * |v| ^ (1 / 3 : ℝ) * |w| ^ (1 / 3 : ℝ) ≤
      Real.sqrt (u ^ 2 + v ^ 2 + w ^ 2) := by
    have hLHS : |u| ^ (1 / 3 : ℝ) * |v| ^ (1 / 3 : ℝ) * |w| ^ (1 / 3 : ℝ) =
        Real.sqrt ((|u| * |v| * |w|) ^ (2 / 3 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
        show (2 / 3 : ℝ) * (1 / 2 : ℝ) = (1 / 3 : ℝ) by norm_num,
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity)]
    rw [hLHS]
    exact Real.sqrt_le_sqrt ham
  have hinv := inv_anti₀ (by positivity) hsqrt
  calc (Real.sqrt (u ^ 2 + v ^ 2 + w ^ 2))⁻¹
      ≤ (|u| ^ (1 / 3 : ℝ) * |v| ^ (1 / 3 : ℝ) * |w| ^ (1 / 3 : ℝ))⁻¹ := hinv
    _ = |u| ^ (-(1 / 3 : ℝ)) * |v| ^ (-(1 / 3 : ℝ)) * |w| ^ (-(1 / 3 : ℝ)) := by
        rw [mul_inv, mul_inv, Real.rpow_neg (le_of_lt hau),
          Real.rpow_neg (le_of_lt hav), Real.rpow_neg (le_of_lt haw)]

private lemma integrable_abs_rpow_neg_third_Ioc (a b : ℝ) :
    IntegrableOn (fun t : ℝ => |t| ^ (-(1 / 3 : ℝ))) (Set.Ioc a b) volume := by
  have hIcc : IntervalIntegrable (fun t : ℝ => |t| ^ (-(1 / 3 : ℝ))) volume a b := by
    have h1 : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 3 : ℝ))) volume 0 (max |a| |b|) :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hpos_int : IntegrableOn (fun t : ℝ => |t| ^ (-(1 / 3 : ℝ)))
        (Set.Icc (-max |a| |b|) (max |a| |b|)) volume := by
      have hR : 0 ≤ max |a| |b| := le_max_of_le_left (abs_nonneg a)
      have h0R : IntegrableOn (fun t : ℝ => |t| ^ (-(1 / 3 : ℝ)))
          (Set.Icc 0 (max |a| |b|)) volume := by
        rw [← intervalIntegrable_iff_integrableOn_Icc_of_le hR]
        refine h1.congr_ae ?_
        change ∀ᵐ t ∂volume.restrict (Set.uIoc 0 (max |a| |b|)),
          t ^ (-(1 / 3 : ℝ)) = |t| ^ (-(1 / 3 : ℝ))
        rw [ae_restrict_iff' measurableSet_uIoc]
        refine Eventually.of_forall (fun t ht => ?_)
        rw [Set.uIoc_of_le hR] at ht
        simp [abs_of_pos ht.1]
      have hnegR : IntegrableOn (fun t : ℝ => |t| ^ (-(1 / 3 : ℝ)))
          (Set.Icc (-max |a| |b|) 0) volume := by
        have hcomp := h0R.comp_neg
        have hset : -Set.Icc (0 : ℝ) (max |a| |b|) = Set.Icc (-max |a| |b|) 0 := by
          ext t; simp [Set.mem_Icc]
        rw [hset] at hcomp
        simpa [abs_neg] using hcomp
      have hunion : Set.Icc (-max |a| |b|) (max |a| |b|) =
          Set.Icc (-max |a| |b|) 0 ∪ Set.Icc 0 (max |a| |b|) :=
        (Set.Icc_union_Icc_eq_Icc (by linarith) hR).symm
      rw [hunion]
      exact hnegR.union h0R
    exact (hpos_int.mono_set (by
      intro t ht
      rw [Set.mem_uIcc] at ht
      rw [Set.mem_Icc]
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · constructor <;>
          linarith [neg_abs_le a, le_abs_self b, le_max_left |a| |b|, le_max_right |a| |b|]
      · constructor <;>
          linarith [neg_abs_le b, le_abs_self a, le_max_left |a| |b|, le_max_right |a| |b|])
    ).intervalIntegrable
  by_cases hab : a ≤ b
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hIcc
  · rw [Set.Ioc_eq_empty (not_lt.mpr (le_of_not_ge hab))]; exact integrableOn_empty

private lemma integral_abs_rpow_neg_third_zero (a : ℝ) :
    ∫ t in (0 : ℝ)..|a|, |t| ^ (-(1 / 3 : ℝ)) = (3 / 2 : ℝ) * |a| ^ (2 / 3 : ℝ) := by
  have ha : 0 ≤ |a| := abs_nonneg a
  have hcongr : ∫ t in (0 : ℝ)..|a|, |t| ^ (-(1 / 3 : ℝ)) =
      ∫ t in (0 : ℝ)..|a|, t ^ (-(1 / 3 : ℝ)) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall (fun t ht => ?_))
    rw [Set.uIoc_of_le ha] at ht
    rw [abs_of_pos ht.1]
  rw [hcongr, integral_rpow (Or.inl (by norm_num))]
  rw [Real.zero_rpow (by norm_num)]
  norm_num
  ring

private lemma integrable_abs_rpow_neg_third_decay :
    Integrable (fun t : ℝ => |t| ^ (-(1 / 3 : ℝ)) * (1 + |t|) ^ (-2 : ℝ)) volume := by
  have hnear : IntegrableOn (fun t : ℝ => |t| ^ (-(1 / 3 : ℝ)) * (1 + |t|) ^ (-2 : ℝ))
      (Set.Ioc (-1) 1) volume := by
    refine (integrable_abs_rpow_neg_third_Ioc (-1) 1).mono'
      (by fun_prop) (Eventually.of_forall (fun t => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hle : (1 + |t|) ^ (-2 : ℝ) ≤ 1 := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
        Real.rpow_natCast]
      exact inv_le_one_of_one_le₀ (by nlinarith [abs_nonneg t])
    simpa using mul_le_mul_of_nonneg_left hle (by positivity)
  have hfar : IntegrableOn (fun t : ℝ => |t| ^ (-(1 / 3 : ℝ)) * (1 + |t|) ^ (-2 : ℝ))
      (Set.Ioc (-1) 1)ᶜ volume := by
    refine integrable_rpow_neg_real_two.integrableOn.mono' (by fun_prop) ?_
    rw [ae_restrict_iff' measurableSet_Ioc.compl]
    refine Eventually.of_forall (fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hge : 1 ≤ |t| := by
      simp only [Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
      rcases ht with h1 | h2
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hle : |t| ^ (-(1 / 3 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hge (by norm_num)
    simpa using mul_le_mul_of_nonneg_right hle (by positivity)
  exact integrableOn_univ.mp (by
    rw [← Set.union_compl_self (Set.Ioc (-1 : ℝ) 1)]
    exact hnear.union hfar)

private lemma integrable_prod_pi {d : ℕ} (f : Fin d → ℝ → ℝ)
    (hf : ∀ j, Integrable (f j) volume) :
    Integrable (fun y : Fin d → ℝ => ∏ j : Fin d, f j (y j)) volume := by
  induction d with
  | zero =>
    have hfin : IsFiniteMeasure (volume : Measure (Fin 0 → ℝ)) := by
      refine ⟨?_⟩
      show Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ < ⊤
      rw [Measure.pi_univ, Finset.univ_eq_empty, Finset.prod_empty]
      exact ENNReal.one_lt_top
    simp
  | succ d ih =>
    have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
    have hprod : Integrable (fun p : ℝ × (Fin d → ℝ) =>
        f 0 p.1 * ∏ j : Fin d, f j.succ (p.2 j)) (volume.prod volume) :=
      (hf 0).mul_prod (ih (fun j => f j.succ) (fun j => hf j.succ))
    have hcomp := (hmp.integrable_comp_emb
      (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).measurableEmbedding).mpr hprod
    refine hcomp.congr (Eventually.of_forall (fun y => ?_))
    dsimp only [Function.comp_apply]
    rw [Fin.prod_univ_succ]
    rfl

private lemma ae_coord_ne_zero {n : ℕ} (j : Fin (n + 1)) :
    ∀ᵐ y : Fin (n + 1) → ℝ ∂volume, y j ≠ 0 := by
  rw [ae_iff]
  have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) j
  have hpre : {y : Fin (n + 1) → ℝ | ¬ y j ≠ 0} =
      (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j) ⁻¹'
        (({0} : Set ℝ) ×ˢ (Set.univ : Set (Fin n → ℝ))) := by
    ext y
    simp only [Set.mem_ofPred_eq, not_not, Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff,
      Set.mem_univ, and_true]
    rfl
  rw [hpre, hmp.measure_preimage
    ((MeasurableSet.singleton (0 : ℝ)).prod MeasurableSet.univ).nullMeasurableSet]
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

private lemma integrable_inv_spatialRadius_decay :
    Integrable (fun y : Fin 3 → ℝ => (spatialRadius y)⁻¹ * (1 + ‖y‖) ^ (-6 : ℝ)) volume := by
  have hdom : Integrable (fun y : Fin 3 → ℝ =>
      ∏ j : Fin 3, (|y j| ^ (-(1 / 3 : ℝ)) * (1 + |y j|) ^ (-2 : ℝ))) volume :=
    integrable_prod_pi _ (fun _ => integrable_abs_rpow_neg_third_decay)
  have hmeas : AEStronglyMeasurable
      (fun y : Fin 3 → ℝ => (spatialRadius y)⁻¹ * (1 + ‖y‖) ^ (-6 : ℝ)) volume := by
    have hm1 : Measurable (fun y : Fin 3 → ℝ => (spatialRadius y)⁻¹) :=
      (Continuous.measurable (by unfold spatialRadius; fun_prop)).inv
    have hm2 : Measurable (fun y : Fin 3 → ℝ => (1 + ‖y‖) ^ (-6 : ℝ)) :=
      (Continuous.rpow_const (continuous_const.add continuous_norm)
        (fun y => Or.inl (by dsimp only [Pi.add_apply]; linarith [norm_nonneg y]))).measurable
    exact (hm1.mul hm2).aestronglyMeasurable
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_coord_ne_zero (0 : Fin 3), ae_coord_ne_zero (1 : Fin 3),
    ae_coord_ne_zero (2 : Fin 3)] with y hy0 hy1 hy2
  rw [Real.norm_eq_abs, abs_of_nonneg (by unfold spatialRadius; positivity)]
  have ham : (spatialRadius y)⁻¹ ≤
      |y 0| ^ (-(1 / 3 : ℝ)) * |y 1| ^ (-(1 / 3 : ℝ)) * |y 2| ^ (-(1 / 3 : ℝ)) :=
    inv_r3_le_amgm hy0 hy1 hy2
  have hdec : (1 + ‖y‖) ^ (-6 : ℝ) ≤
      (1 + |y 0|) ^ (-2 : ℝ) * (1 + |y 1|) ^ (-2 : ℝ) * (1 + |y 2|) ^ (-2 : ℝ) := by
    have hle : ∀ j : Fin 3, (1 + ‖y‖) ^ (-2 : ℝ) ≤ (1 + |y j|) ^ (-2 : ℝ) := fun j =>
      Real.rpow_le_rpow_of_nonpos (by positivity)
        (by have := norm_le_pi_norm y j; simp only [Real.norm_eq_abs] at this; linarith)
        (by norm_num)
    have h6 : (1 + ‖y‖) ^ (-6 : ℝ) =
        (1 + ‖y‖) ^ (-2 : ℝ) * (1 + ‖y‖) ^ (-2 : ℝ) * (1 + ‖y‖) ^ (-2 : ℝ) := by
      have hp : 0 < 1 + ‖y‖ := by linarith [norm_nonneg y]
      rw [← Real.rpow_add hp, ← Real.rpow_add hp]; norm_num
    rw [h6]
    exact mul_le_mul (mul_le_mul (hle 0) (hle 1) (by positivity) (by positivity))
      (hle 2) (by positivity) (by positivity)
  calc (spatialRadius y)⁻¹ * (1 + ‖y‖) ^ (-6 : ℝ)
      ≤ (|y 0| ^ (-(1 / 3 : ℝ)) * |y 1| ^ (-(1 / 3 : ℝ)) * |y 2| ^ (-(1 / 3 : ℝ))) *
          ((1 + |y 0|) ^ (-2 : ℝ) * (1 + |y 1|) ^ (-2 : ℝ) * (1 + |y 2|) ^ (-2 : ℝ)) :=
        mul_le_mul ham hdec (by positivity) (by positivity)
    _ = ∏ j : Fin 3, (|y j| ^ (-(1 / 3 : ℝ)) * (1 + |y j|) ^ (-2 : ℝ)) := by
        rw [Fin.prod_univ_three]; ring

private lemma integrable_one_add_norm_neg_six_fin3 :
    Integrable (fun y : Fin 3 → ℝ => (1 + ‖y‖) ^ (-6 : ℝ)) volume := by
  have hdom : Integrable (fun y : Fin 3 → ℝ =>
      ∏ j : Fin 3, (1 + |y j|) ^ (-2 : ℝ)) volume :=
    integrable_prod_pi _ (fun _ => integrable_rpow_neg_real_two)
  have hmeas : AEStronglyMeasurable (fun y : Fin 3 → ℝ => (1 + ‖y‖) ^ (-6 : ℝ)) volume :=
    (Continuous.rpow_const (continuous_const.add continuous_norm)
      (fun y => Or.inl (by dsimp only [Pi.add_apply]; linarith [norm_nonneg y])))
      |>.aestronglyMeasurable
  refine hdom.mono' hmeas (Eventually.of_forall (fun y => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hle : ∀ j : Fin 3, (1 + ‖y‖) ^ (-2 : ℝ) ≤ (1 + |y j|) ^ (-2 : ℝ) := fun j =>
    Real.rpow_le_rpow_of_nonpos (by positivity)
      (by have := norm_le_pi_norm y j; simp only [Real.norm_eq_abs] at this; linarith)
      (by norm_num)
  have h6 : (1 + ‖y‖) ^ (-6 : ℝ) =
      (1 + ‖y‖) ^ (-2 : ℝ) * (1 + ‖y‖) ^ (-2 : ℝ) * (1 + ‖y‖) ^ (-2 : ℝ) := by
    have hp : 0 < 1 + ‖y‖ := by linarith [norm_nonneg y]
    rw [← Real.rpow_add hp, ← Real.rpow_add hp]; norm_num
  rw [h6, Fin.prod_univ_three]
  exact mul_le_mul (mul_le_mul (hle 0) (hle 1) (by positivity) (by positivity))
    (hle 2) (by positivity) (by positivity)

private lemma coneVec_eq_ins (y : Fin 3 → ℝ) :
    (![spatialRadius y, y 0, y 1, y 2] : Fin 4 → ℝ) = ins 0 (spatialRadius y) y := by
  ext j; fin_cases j <;> rfl

private lemma norm_le_coneVec (y : Fin 3 → ℝ) :
    ‖y‖ ≤ ‖(![spatialRadius y, y 0, y 1, y 2] : Fin 4 → ℝ)‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro j
  fin_cases j
  · exact norm_le_pi_norm (![spatialRadius y, y 0, y 1, y 2] : Fin 4 → ℝ) 1
  · exact norm_le_pi_norm (![spatialRadius y, y 0, y 1, y 2] : Fin 4 → ℝ) 2
  · exact norm_le_pi_norm (![spatialRadius y, y 0, y 1, y 2] : Fin 4 → ℝ) 3

private lemma schwartz_six_seminorm_bound (φ : 𝓢(Fin 4 → ℝ, ℂ)) (x : Fin 4 → ℝ) :
    (1 + ‖x‖) ^ 6 * ‖φ x‖ ≤
      128 * (({(0, 0), (6, 0)} : Finset (ℕ × ℕ)).sup
        (fun k => SchwartzMap.seminorm ℂ k.1 k.2) φ) := by
  set S : ℝ := (({(0, 0), (6, 0)} : Finset (ℕ × ℕ)).sup
    (fun k => SchwartzMap.seminorm ℂ k.1 k.2) φ)
  have h0 : ‖φ x‖ ≤ S := by
    have h1 := SchwartzMap.le_seminorm ℂ 0 0 φ x
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h1
    exact le_trans h1 (Seminorm.le_def.mp
      (Finset.le_sup (f := fun k : ℕ × ℕ => SchwartzMap.seminorm ℂ k.1 k.2)
        (by simp : (0, 0) ∈ ({(0, 0), (6, 0)} : Finset (ℕ × ℕ)))) φ)
  have h6 : ‖x‖ ^ 6 * ‖φ x‖ ≤ S := by
    have h1 := SchwartzMap.le_seminorm ℂ 6 0 φ x
    simp only [norm_iteratedFDeriv_zero] at h1
    exact le_trans h1 (Seminorm.le_def.mp
      (Finset.le_sup (f := fun k : ℕ × ℕ => SchwartzMap.seminorm ℂ k.1 k.2)
        (by simp : (6, 0) ∈ ({(0, 0), (6, 0)} : Finset (ℕ × ℕ)))) φ)
  have hpow : (1 + ‖x‖) ^ 6 ≤ 64 * (1 + ‖x‖ ^ 6) := by
    by_cases hx : ‖x‖ ≤ 1
    · calc (1 + ‖x‖) ^ 6 ≤ (1 + 1 : ℝ) ^ 6 :=
            pow_le_pow_left₀ (by positivity) (by linarith) 6
        _ = 64 * 1 := by norm_num
        _ ≤ 64 * (1 + ‖x‖ ^ 6) := by nlinarith [pow_nonneg (norm_nonneg x) 6]
    · push Not at hx
      calc (1 + ‖x‖) ^ 6 ≤ (‖x‖ + ‖x‖) ^ 6 :=
            pow_le_pow_left₀ (by positivity) (by linarith) 6
        _ = 64 * ‖x‖ ^ 6 := by ring
        _ ≤ 64 * (1 + ‖x‖ ^ 6) := by linarith
  calc (1 + ‖x‖) ^ 6 * ‖φ x‖
      ≤ (64 * (1 + ‖x‖ ^ 6)) * ‖φ x‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ = 64 * (‖φ x‖ + ‖x‖ ^ 6 * ‖φ x‖) := by ring
    _ ≤ 64 * (S + S) := by linarith
    _ = 128 * S := by ring

private lemma lightCone_integrable (φ : 𝓢(Fin 4 → ℝ, ℂ)) :
    Integrable (fun y : Fin 3 → ℝ =>
      φ ![spatialRadius y, y 0, y 1, y 2] / (spatialRadius y : ℂ)) volume := by
  set S : ℝ := (({(0, 0), (6, 0)} : Finset (ℕ × ℕ)).sup
    (fun k => SchwartzMap.seminorm ℂ k.1 k.2) φ)
  have hcont_vec : Continuous (fun y : Fin 3 → ℝ =>
      (![spatialRadius y, y 0, y 1, y 2] : Fin 4 → ℝ)) := by
    refine continuous_pi (fun j => ?_)
    fin_cases j
    · unfold spatialRadius; fun_prop
    · exact continuous_apply 0
    · exact continuous_apply 1
    · exact continuous_apply 2
  have hmeas : AEStronglyMeasurable (fun y : Fin 3 → ℝ =>
      φ ![spatialRadius y, y 0, y 1, y 2] / (spatialRadius y : ℂ)) volume :=
    ((φ.continuous.comp hcont_vec).measurable.div
      ((Continuous.measurable (by unfold spatialRadius; fun_prop)).complex_ofReal))
      |>.aestronglyMeasurable
  refine (integrable_inv_spatialRadius_decay.const_mul (128 * S)).mono' hmeas
    (Eventually.of_forall (fun y => ?_))
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ spatialRadius y from Real.sqrt_nonneg _), div_eq_mul_inv]
  have hp : 0 < 1 + ‖y‖ := by linarith [norm_nonneg y]
  have hle : (1 + ‖y‖) ^ 6 * ‖φ ![spatialRadius y, y 0, y 1, y 2]‖ ≤ 128 * S :=
    le_trans
      (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by linarith [norm_le_coneVec y]) 6) (norm_nonneg _))
      (schwartz_six_seminorm_bound φ _)
  have hdiv : ‖φ ![spatialRadius y, y 0, y 1, y 2]‖ ≤ 128 * S * (1 + ‖y‖) ^ (-6 : ℝ) := by
    have hrp : (1 + ‖y‖) ^ (-6 : ℝ) = ((1 + ‖y‖) ^ 6)⁻¹ := by
      rw [show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg (le_of_lt hp),
        Real.rpow_natCast]
    rw [hrp, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hp 6)]
    linarith
  calc ‖φ ![spatialRadius y, y 0, y 1, y 2]‖ * (spatialRadius y)⁻¹
      ≤ (128 * S * (1 + ‖y‖) ^ (-6 : ℝ)) * (spatialRadius y)⁻¹ :=
        mul_le_mul_of_nonneg_right hdiv (inv_nonneg.mpr (Real.sqrt_nonneg _))
    _ = 128 * S * ((spatialRadius y)⁻¹ * (1 + ‖y‖) ^ (-6 : ℝ)) := by ring

private lemma existsUnique_isLightConeDist :
    ∃! T : 𝓢'(Fin 4 → ℝ, ℂ), IsLightConeDist T := by
  let L : 𝓢(Fin 4 → ℝ, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun φ => ∫ y : Fin 3 → ℝ,
        φ ![spatialRadius y, y 0, y 1, y 2] / (spatialRadius y : ℂ)
      map_add' := fun φ ψ => by
        have h : (fun y : Fin 3 → ℝ =>
            (φ + ψ) ![spatialRadius y, y 0, y 1, y 2] / (spatialRadius y : ℂ)) =
          fun y => φ ![spatialRadius y, y 0, y 1, y 2] / (spatialRadius y : ℂ) +
            ψ ![spatialRadius y, y 0, y 1, y 2] / (spatialRadius y : ℂ) := by
          funext y; simp [add_div]
        rw [h, integral_add (lightCone_integrable φ) (lightCone_integrable ψ)]
      map_smul' := fun c φ => by
        simp only [RingHom.id_apply, smul_eq_mul]
        have h : (fun y : Fin 3 → ℝ =>
            (c • φ) ![spatialRadius y, y 0, y 1, y 2] / (spatialRadius y : ℂ)) =
          fun y => c * (φ ![spatialRadius y, y 0, y 1, y 2] / (spatialRadius y : ℂ)) := by
          funext y; simp [mul_div_assoc]
        rw [h, integral_const_mul] }
  set M_lc : ℝ := ∫ y : Fin 3 → ℝ, (spatialRadius y)⁻¹ * (1 + ‖y‖) ^ (-6 : ℝ)
  have hM_nonneg : 0 ≤ M_lc :=
    integral_nonneg (fun y => by unfold spatialRadius; positivity)
  have hbd : ∀ φ : 𝓢(Fin 4 → ℝ, ℂ),
      ‖L φ‖ ≤ (128 * M_lc) * (({(0, 0), (6, 0)} : Finset (ℕ × ℕ)).sup
        (fun k => SchwartzMap.seminorm ℂ k.1 k.2) φ) := by
    intro φ
    set S : ℝ := (({(0, 0), (6, 0)} : Finset (ℕ × ℕ)).sup
      (fun k => SchwartzMap.seminorm ℂ k.1 k.2) φ)
    calc ‖L φ‖
        ≤ ∫ y : Fin 3 → ℝ, ‖φ ![spatialRadius y, y 0, y 1, y 2] / (spatialRadius y : ℂ)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y : Fin 3 → ℝ, (128 * S) * ((spatialRadius y)⁻¹ * (1 + ‖y‖) ^ (-6 : ℝ)) := by
          refine integral_mono (lightCone_integrable φ).norm
            (integrable_inv_spatialRadius_decay.const_mul (128 * S)) (fun y => ?_)
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (show 0 ≤ spatialRadius y from Real.sqrt_nonneg _), div_eq_mul_inv]
          have hp : 0 < 1 + ‖y‖ := by linarith [norm_nonneg y]
          have hle : (1 + ‖y‖) ^ 6 * ‖φ ![spatialRadius y, y 0, y 1, y 2]‖ ≤ 128 * S :=
            le_trans
              (mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (by positivity) (by linarith [norm_le_coneVec y]) 6)
                (norm_nonneg _))
              (schwartz_six_seminorm_bound φ _)
          have hdiv : ‖φ ![spatialRadius y, y 0, y 1, y 2]‖ ≤ 128 * S * (1 + ‖y‖) ^ (-6 : ℝ) := by
            have hrp : (1 + ‖y‖) ^ (-6 : ℝ) = ((1 + ‖y‖) ^ 6)⁻¹ := by
              rw [show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg (le_of_lt hp),
                Real.rpow_natCast]
            rw [hrp, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hp 6)]
            linarith
          calc ‖φ ![spatialRadius y, y 0, y 1, y 2]‖ * (spatialRadius y)⁻¹
              ≤ (128 * S * (1 + ‖y‖) ^ (-6 : ℝ)) * (spatialRadius y)⁻¹ :=
                mul_le_mul_of_nonneg_right hdiv (inv_nonneg.mpr (Real.sqrt_nonneg _))
            _ = 128 * S * ((spatialRadius y)⁻¹ * (1 + ‖y‖) ^ (-6 : ℝ)) := by ring
      _ = 128 * S * M_lc := integral_const_mul _ _
      _ = (128 * M_lc) * S := by ring
  have hcont : Continuous L := by
    refine WithSeminorms.continuous_of_isBounded (schwartz_withSeminorms ℂ (Fin 4 → ℝ) ℂ)
      (norm_withSeminorms ℂ ℂ) L ?_
    intro _
    refine ⟨{(0, 0), (6, 0)}, ⟨128 * M_lc, by positivity⟩, ?_⟩
    intro φ
    exact hbd φ
  let T : 𝓢'(Fin 4 → ℝ, ℂ) := ⟨L, hcont⟩
  refine ⟨T, fun φ => rfl, fun T' hT' => ?_⟩
  ext φ
  exact hT' φ

private def lcKernel (x0 u v w : ℝ) : ℝ :=
  max (x0 - Real.sqrt (u ^ 2 + v ^ 2 + w ^ 2)) 0 / Real.sqrt (u ^ 2 + v ^ 2 + w ^ 2)

private lemma lcKernel_nonneg (x0 u v w : ℝ) : 0 ≤ lcKernel x0 u v w := by
  unfold lcKernel; positivity

private lemma lcKernel_le_max_div (x0 u v w : ℝ) :
    lcKernel x0 u v w ≤ max x0 0 / Real.sqrt (u ^ 2 + v ^ 2 + w ^ 2) := by
  unfold lcKernel
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  exact max_le_max_right 0 (by linarith [Real.sqrt_nonneg (u ^ 2 + v ^ 2 + w ^ 2)])

private lemma lcKernel_abs_sub_le (x0 x0' u v w : ℝ) :
    |lcKernel x0 u v w - lcKernel x0' u v w| ≤
      |x0 - x0'| / Real.sqrt (u ^ 2 + v ^ 2 + w ^ 2) := by
  unfold lcKernel
  rw [← sub_div, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  exact le_trans
    (abs_max_sub_max_le_abs (x0 - Real.sqrt (u ^ 2 + v ^ 2 + w ^ 2))
      (x0' - Real.sqrt (u ^ 2 + v ^ 2 + w ^ 2)) 0)
    (by rw [sub_sub_sub_cancel_right])

private lemma abs_intervalIntegral_le_of_rpow {f : ℝ → ℝ} {a C : ℝ} (_hC : 0 ≤ C)
    (hf_int : IntervalIntegrable f volume 0 a)
    (hbd : ∀ᵐ u ∂volume.restrict (Set.uIoc 0 a), |f u| ≤ C * |u| ^ (-(1 / 3 : ℝ))) :
    |∫ u in (0 : ℝ)..a, f u| ≤ C * ((3 / 2 : ℝ) * |a| ^ (2 / 3 : ℝ)) := by
  by_cases ha : 0 ≤ a
  · calc |∫ u in (0 : ℝ)..a, f u|
        ≤ ∫ u in (0 : ℝ)..a, |f u| := intervalIntegral.abs_integral_le_integral_abs ha
      _ ≤ ∫ u in (0 : ℝ)..a, C * |u| ^ (-(1 / 3 : ℝ)) := by
          rw [intervalIntegral.integral_of_le ha, intervalIntegral.integral_of_le ha]
          rw [Set.uIoc_of_le ha] at hbd
          exact integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha).mp hf_int).abs
            ((integrable_abs_rpow_neg_third_Ioc 0 a).const_mul C) hbd
      _ = C * ∫ u in (0 : ℝ)..|a|, |u| ^ (-(1 / 3 : ℝ)) := by
          rw [abs_of_nonneg ha, intervalIntegral.integral_const_mul]
      _ = C * ((3 / 2 : ℝ) * |a| ^ (2 / 3 : ℝ)) := by rw [integral_abs_rpow_neg_third_zero]
  · push Not at ha
    rw [intervalIntegral.integral_symm, abs_neg]
    calc |∫ u in a..(0 : ℝ), f u|
        ≤ ∫ u in a..(0 : ℝ), |f u| := intervalIntegral.abs_integral_le_integral_abs (le_of_lt ha)
      _ ≤ ∫ u in a..(0 : ℝ), C * |u| ^ (-(1 / 3 : ℝ)) := by
          rw [intervalIntegral.integral_of_le (le_of_lt ha),
            intervalIntegral.integral_of_le (le_of_lt ha)]
          rw [Set.uIoc_of_ge (le_of_lt ha)] at hbd
          exact integral_mono_ae
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt ha)).mp hf_int.symm).abs
            ((integrable_abs_rpow_neg_third_Ioc a 0).const_mul C) hbd
      _ = C * ∫ u in a..(0 : ℝ), |u| ^ (-(1 / 3 : ℝ)) := intervalIntegral.integral_const_mul _ _
      _ = C * ∫ u in (0 : ℝ)..|a|, |u| ^ (-(1 / 3 : ℝ)) := by
          congr 1
          have hneg := intervalIntegral.integral_comp_neg (f := fun u : ℝ => |u| ^ (-(1 / 3 : ℝ)))
            (a := a) (b := 0)
          simp only [abs_neg, neg_zero] at hneg
          rw [hneg, abs_of_neg ha]
      _ = C * ((3 / 2 : ℝ) * |a| ^ (2 / 3 : ℝ)) := by rw [integral_abs_rpow_neg_third_zero]

private lemma abs_intervalIntegral_sub_le_of_rpow {f : ℝ → ℝ} {a b C : ℝ} (_hC : 0 ≤ C)
    (hf_int : IntervalIntegrable f volume a b)
    (hbd : ∀ᵐ u ∂volume.restrict (Set.uIoc a b), |f u| ≤ C * |u| ^ (-(1 / 3 : ℝ))) :
    |∫ u in a..b, f u| ≤ C * |∫ u in a..b, |u| ^ (-(1 / 3 : ℝ))| := by
  by_cases hab : a ≤ b
  · have hnn : 0 ≤ ∫ u in a..b, |u| ^ (-(1 / 3 : ℝ)) :=
      intervalIntegral.integral_nonneg hab (fun _ _ => by positivity)
    calc |∫ u in a..b, f u|
        ≤ ∫ u in a..b, |f u| := intervalIntegral.abs_integral_le_integral_abs hab
      _ ≤ ∫ u in a..b, C * |u| ^ (-(1 / 3 : ℝ)) := by
          rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
          rw [Set.uIoc_of_le hab] at hbd
          exact integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hf_int).abs
            ((integrable_abs_rpow_neg_third_Ioc a b).const_mul C) hbd
      _ = C * ∫ u in a..b, |u| ^ (-(1 / 3 : ℝ)) := intervalIntegral.integral_const_mul _ _
      _ = C * |∫ u in a..b, |u| ^ (-(1 / 3 : ℝ))| := by rw [abs_of_nonneg hnn]
  · push Not at hab
    rw [intervalIntegral.integral_symm b a, abs_neg,
      intervalIntegral.integral_symm (f := fun u : ℝ => |u| ^ (-(1 / 3 : ℝ))) b a, abs_neg]
    have hnn : 0 ≤ ∫ u in b..a, |u| ^ (-(1 / 3 : ℝ)) :=
      intervalIntegral.integral_nonneg (le_of_lt hab) (fun _ _ => by positivity)
    calc |∫ u in b..a, f u|
        ≤ ∫ u in b..a, |f u| := intervalIntegral.abs_integral_le_integral_abs (le_of_lt hab)
      _ ≤ ∫ u in b..a, C * |u| ^ (-(1 / 3 : ℝ)) := by
          rw [intervalIntegral.integral_of_le (le_of_lt hab),
            intervalIntegral.integral_of_le (le_of_lt hab)]
          rw [Set.uIoc_of_ge (le_of_lt hab)] at hbd
          exact integral_mono_ae
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hab)).mp hf_int.symm).abs
            ((integrable_abs_rpow_neg_third_Ioc b a).const_mul C) hbd
      _ = C * ∫ u in b..a, |u| ^ (-(1 / 3 : ℝ)) := intervalIntegral.integral_const_mul _ _
      _ = C * |∫ u in b..a, |u| ^ (-(1 / 3 : ℝ))| := by rw [abs_of_nonneg hnn]

private lemma ae_ne_zero_real : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
  rw [ae_iff]; simp

private lemma lcKernel_intervalIntegrable_w (x0 u v a b : ℝ) (hu : u ≠ 0) (hv : v ≠ 0) :
    IntervalIntegrable (fun w : ℝ => lcKernel x0 u v w) volume a b := by
  have hmeas : Measurable (fun w : ℝ => lcKernel x0 u v w) := by
    unfold lcKernel; fun_prop
  have hint : ∀ c d : ℝ, c ≤ d →
      IntegrableOn (fun w : ℝ => lcKernel x0 u v w) (Set.Ioc c d) volume := by
    intro c d _
    refine ((integrable_abs_rpow_neg_third_Ioc c d).const_mul
      (max x0 0 * |u| ^ (-(1 / 3 : ℝ)) * |v| ^ (-(1 / 3 : ℝ)))).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_of_ae ae_ne_zero_real] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (lcKernel_nonneg _ _ _ _)]
    calc lcKernel x0 u v w
        ≤ max x0 0 * (Real.sqrt (u ^ 2 + v ^ 2 + w ^ 2))⁻¹ := by
          simpa [div_eq_mul_inv] using lcKernel_le_max_div x0 u v w
      _ ≤ max x0 0 * (|u| ^ (-(1 / 3 : ℝ)) * |v| ^ (-(1 / 3 : ℝ)) * |w| ^ (-(1 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_left (inv_r3_le_amgm hu hv hw) (le_max_right _ _)
      _ = max x0 0 * |u| ^ (-(1 / 3 : ℝ)) * |v| ^ (-(1 / 3 : ℝ)) * |w| ^ (-(1 / 3 : ℝ)) := by ring
  by_cases hab : a ≤ b
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (hint a b hab)
  · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_not_ge hab)).mpr
      (hint b a (le_of_not_ge hab))).symm

private lemma lcKernel_int_w_bound (x0 u v c : ℝ) (hu : u ≠ 0) (hv : v ≠ 0) :
    |∫ w in (0 : ℝ)..c, lcKernel x0 u v w| ≤
      (max x0 0 * ((3 / 2 : ℝ) * |c| ^ (2 / 3 : ℝ)) * |u| ^ (-(1 / 3 : ℝ))) *
        |v| ^ (-(1 / 3 : ℝ)) := by
  have h1 := abs_intervalIntegral_le_of_rpow (a := c)
    (C := max x0 0 * |u| ^ (-(1 / 3 : ℝ)) * |v| ^ (-(1 / 3 : ℝ))) (by positivity)
    (lcKernel_intervalIntegrable_w x0 u v 0 c hu hv) (by
      filter_upwards [ae_restrict_of_ae ae_ne_zero_real] with w hw
      rw [abs_of_nonneg (lcKernel_nonneg _ _ _ _)]
      calc lcKernel x0 u v w
          ≤ max x0 0 * (Real.sqrt (u ^ 2 + v ^ 2 + w ^ 2))⁻¹ := by
            simpa [div_eq_mul_inv] using lcKernel_le_max_div x0 u v w
        _ ≤ max x0 0 * (|u| ^ (-(1 / 3 : ℝ)) * |v| ^ (-(1 / 3 : ℝ)) * |w| ^ (-(1 / 3 : ℝ))) :=
            mul_le_mul_of_nonneg_left (inv_r3_le_amgm hu hv hw) (le_max_right _ _)
        _ = max x0 0 * |u| ^ (-(1 / 3 : ℝ)) * |v| ^ (-(1 / 3 : ℝ)) * |w| ^ (-(1 / 3 : ℝ)) := by
            ring)
  linarith

private lemma measurable_lcKernel_int_w (x0 u c : ℝ) :
    Measurable (fun v : ℝ => ∫ w in (0 : ℝ)..c, lcKernel x0 u v w) := by
  have hm : StronglyMeasurable (fun p : ℝ × ℝ => lcKernel x0 u p.1 p.2) := by
    refine Measurable.stronglyMeasurable ?_
    unfold lcKernel; fun_prop
  by_cases hc : 0 ≤ c
  · simp_rw [intervalIntegral.integral_of_le hc]
    exact hm.integral_prod_right.measurable
  · push Not at hc
    simp_rw [intervalIntegral.integral_of_ge (le_of_lt hc)]
    exact hm.integral_prod_right.measurable.neg

private lemma lcKernel_intervalIntegrable_v (x0 u c a b : ℝ) (hu : u ≠ 0) :
    IntervalIntegrable (fun v : ℝ => ∫ w in (0 : ℝ)..c, lcKernel x0 u v w) volume a b := by
  have hint : ∀ r s : ℝ, r ≤ s →
      IntegrableOn (fun v : ℝ => ∫ w in (0 : ℝ)..c, lcKernel x0 u v w) (Set.Ioc r s) volume := by
    intro r s _
    refine ((integrable_abs_rpow_neg_third_Ioc r s).const_mul
      (max x0 0 * ((3 / 2 : ℝ) * |c| ^ (2 / 3 : ℝ)) * |u| ^ (-(1 / 3 : ℝ)))).mono'
      (measurable_lcKernel_int_w x0 u c).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_of_ae ae_ne_zero_real] with v hv
    rw [Real.norm_eq_abs]
    exact lcKernel_int_w_bound x0 u v c hu hv
  by_cases hab : a ≤ b
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (hint a b hab)
  · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_not_ge hab)).mpr
      (hint b a (le_of_not_ge hab))).symm

private lemma lcKernel_int_vw_bound (x0 u b c : ℝ) (hu : u ≠ 0) :
    |∫ v in (0 : ℝ)..b, ∫ w in (0 : ℝ)..c, lcKernel x0 u v w| ≤
      (max x0 0 * ((9 / 4 : ℝ) * |b| ^ (2 / 3 : ℝ) * |c| ^ (2 / 3 : ℝ))) *
        |u| ^ (-(1 / 3 : ℝ)) := by
  have h1 := abs_intervalIntegral_le_of_rpow (a := b)
    (C := max x0 0 * ((3 / 2 : ℝ) * |c| ^ (2 / 3 : ℝ)) * |u| ^ (-(1 / 3 : ℝ))) (by positivity)
    (lcKernel_intervalIntegrable_v x0 u c 0 b hu) (by
      filter_upwards [ae_restrict_of_ae ae_ne_zero_real] with v hv
      exact lcKernel_int_w_bound x0 u v c hu hv)
  linarith

private lemma measurable_lcKernel_int_vw (x0 b c : ℝ) :
    Measurable (fun u : ℝ => ∫ v in (0 : ℝ)..b, ∫ w in (0 : ℝ)..c, lcKernel x0 u v w) := by
  have hm_w : StronglyMeasurable (fun p : (ℝ × ℝ) × ℝ => lcKernel x0 p.1.1 p.1.2 p.2) := by
    refine Measurable.stronglyMeasurable ?_
    unfold lcKernel; fun_prop
  have hm_v : StronglyMeasurable (fun p : ℝ × ℝ => ∫ w in (0 : ℝ)..c, lcKernel x0 p.1 p.2 w) := by
    by_cases hc : 0 ≤ c
    · simp_rw [intervalIntegral.integral_of_le hc]
      exact hm_w.integral_prod_right
    · push Not at hc
      simp_rw [intervalIntegral.integral_of_ge (le_of_lt hc)]
      exact hm_w.integral_prod_right.neg
  by_cases hb : 0 ≤ b
  · simp_rw [intervalIntegral.integral_of_le hb]
    exact hm_v.integral_prod_right.measurable
  · push Not at hb
    simp_rw [intervalIntegral.integral_of_ge (le_of_lt hb)]
    exact hm_v.integral_prod_right.measurable.neg

private lemma lcKernel_intervalIntegrable_u (x0 b c a₁ a₂ : ℝ) :
    IntervalIntegrable
      (fun u : ℝ => ∫ v in (0 : ℝ)..b, ∫ w in (0 : ℝ)..c, lcKernel x0 u v w) volume a₁ a₂ := by
  have hint : ∀ r s : ℝ, r ≤ s →
      IntegrableOn (fun u : ℝ => ∫ v in (0 : ℝ)..b, ∫ w in (0 : ℝ)..c, lcKernel x0 u v w)
        (Set.Ioc r s) volume := by
    intro r s _
    refine ((integrable_abs_rpow_neg_third_Ioc r s).const_mul
      (max x0 0 * ((9 / 4 : ℝ) * |b| ^ (2 / 3 : ℝ) * |c| ^ (2 / 3 : ℝ)))).mono'
      (measurable_lcKernel_int_vw x0 b c).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_of_ae ae_ne_zero_real] with u hu
    rw [Real.norm_eq_abs]
    exact lcKernel_int_vw_bound x0 u b c hu
  by_cases hab : a₁ ≤ a₂
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (hint a₁ a₂ hab)
  · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_not_ge hab)).mpr
      (hint a₂ a₁ (le_of_not_ge hab))).symm

private lemma integral_intervalIntegral_mul_deriv_of_rpow_bound
    (h : ℝ → ℝ) (η η' : ℝ → ℂ) (A : ℝ) (hA : 0 ≤ A)
    (hh_meas : AEStronglyMeasurable h volume)
    (hh_bd : ∀ᵐ w ∂volume, |h w| ≤ A * |w| ^ (-(1 / 3 : ℝ)))
    (hη_deriv : ∀ t, HasDerivAt η (η' t) t)
    (hη_top : Tendsto η atTop (nhds 0))
    (hη_bot : Tendsto η atBot (nhds 0))
    (hη'_int : Integrable (fun t => (1 + |t|) * ‖η' t‖) volume) :
    -(∫ t : ℝ, ((∫ u in (0 : ℝ)..t, h u : ℝ) : ℂ) * η' t) = ∫ u : ℝ, (h u : ℂ) * η u := by
  have hh_loc : ∀ a b : ℝ, a ≤ b → IntegrableOn h (Set.Ioc a b) volume := by
    intro a b _
    refine ((integrable_abs_rpow_neg_third_Ioc a b).const_mul A).mono'
      hh_meas.restrict ?_
    filter_upwards [ae_restrict_of_ae hh_bd] with w hw
    rwa [Real.norm_eq_abs]
  have hη'_plain : Integrable η' volume := by
    refine hη'_int.mono' (by
      have hcont_η : Continuous η := continuous_iff_continuousAt.mpr
        (fun t => (hη_deriv t).continuousAt)
      have heq : η' = deriv η := funext (fun t => (hη_deriv t).deriv.symm)
      rw [heq]; exact measurable_deriv η |>.aestronglyMeasurable)
      (Eventually.of_forall (fun t => by
        have : (1 : ℝ) ≤ 1 + |t| := by linarith [abs_nonneg t]
        nlinarith [norm_nonneg (η' t)]))
  have hprod_pos : Integrable (fun p : ℝ × ℝ =>
      if 0 < p.2 ∧ p.2 ≤ p.1 then (h p.2 : ℂ) * η' p.1 else 0) (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ =>
        if 0 < p.2 ∧ p.2 ≤ p.1 then (h p.2 : ℂ) * η' p.1 else 0) (volume.prod volume) := by
      have hs : MeasurableSet {p : ℝ × ℝ | 0 < p.2 ∧ p.2 ≤ p.1} :=
        (measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_le measurable_snd measurable_fst)
      have hm1 : AEStronglyMeasurable (fun p : ℝ × ℝ => (h p.2 : ℂ)) (volume.prod volume) :=
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hh_meas).comp_snd
      have hm2 : AEStronglyMeasurable (fun p : ℝ × ℝ => η' p.1) (volume.prod volume) :=
        hη'_plain.aestronglyMeasurable.comp_fst
      have hind : (fun p : ℝ × ℝ => if 0 < p.2 ∧ p.2 ≤ p.1 then (h p.2 : ℂ) * η' p.1 else 0) =
          Set.indicator {p : ℝ × ℝ | 0 < p.2 ∧ p.2 ≤ p.1} (fun p => (h p.2 : ℂ) * η' p.1) := by
        funext p; by_cases hp : 0 < p.2 ∧ p.2 ≤ p.1 <;> simp [Set.indicator, hp]
      rw [hind]
      exact (hm1.mul hm2).indicator hs
    rw [integrable_prod_iff hmeas]
    constructor
    · refine Eventually.of_forall (fun t => ?_)
      by_cases ht : 0 < t
      · have heq : (fun u : ℝ => if 0 < u ∧ u ≤ t then (h u : ℂ) * η' t else 0) =
            Set.indicator (Set.Ioc 0 t) (fun u => (h u : ℂ) * η' t) := by
          funext u; by_cases hu : 0 < u ∧ u ≤ t <;> simp [Set.indicator, hu]
        rw [heq, integrable_indicator_iff measurableSet_Ioc]
        exact ((hh_loc 0 t (le_of_lt ht)).ofReal (𝕜 := ℂ)).mul_const (η' t)
      · have heq : (fun u : ℝ => if 0 < u ∧ u ≤ t then (h u : ℂ) * η' t else 0) = fun _ => 0 := by
          funext u; rw [if_neg (fun ⟨h1, h2⟩ => ht (lt_of_lt_of_le h1 h2))]
        rw [heq]; exact integrable_zero _ _ _
    · refine (hη'_int.const_mul ((3 / 2 : ℝ) * A)).mono'
        (AEStronglyMeasurable.integral_prod_right' hmeas.norm)
        (Eventually.of_forall (fun t => ?_))
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
      by_cases ht : 0 < t
      · have heq : (fun u : ℝ => ‖if 0 < u ∧ u ≤ t then (h u : ℂ) * η' t else 0‖) =
            Set.indicator (Set.Ioc 0 t) (fun u => |h u| * ‖η' t‖) := by
          funext u
          by_cases hu : 0 < u ∧ u ≤ t
          · rw [if_pos hu, Set.indicator_of_mem (Set.mem_Ioc.mpr hu), norm_mul,
              Complex.norm_real, Real.norm_eq_abs]
          · rw [if_neg hu, Set.indicator_of_notMem (by simpa [Set.mem_Ioc] using hu), norm_zero]
        rw [heq, integral_indicator measurableSet_Ioc, integral_mul_const]
        have hint_h : ∫ u in Set.Ioc 0 t, |h u| ≤ A * ((3 / 2 : ℝ) * |t| ^ (2 / 3 : ℝ)) := by
          calc ∫ u in Set.Ioc 0 t, |h u|
              ≤ ∫ u in Set.Ioc 0 t, A * |u| ^ (-(1 / 3 : ℝ)) :=
                integral_mono_ae (hh_loc 0 t (le_of_lt ht)).abs
                  ((integrable_abs_rpow_neg_third_Ioc 0 t).const_mul A)
                  (ae_restrict_of_ae hh_bd)
            _ = A * ∫ u in (0 : ℝ)..|t|, |u| ^ (-(1 / 3 : ℝ)) := by
                rw [integral_const_mul, abs_of_pos ht,
                  ← intervalIntegral.integral_of_le (le_of_lt ht)]
            _ = A * ((3 / 2 : ℝ) * |t| ^ (2 / 3 : ℝ)) := by rw [integral_abs_rpow_neg_third_zero]
        have hpow_le : |t| ^ (2 / 3 : ℝ) ≤ 1 + |t| := by
          by_cases h1 : |t| ≤ 1
          · exact le_trans (Real.rpow_le_one (abs_nonneg t) h1 (by norm_num))
              (by linarith [abs_nonneg t])
          · push Not at h1
            exact le_trans
              (Real.rpow_le_rpow_of_exponent_le (le_of_lt h1) (by norm_num : (2 / 3 : ℝ) ≤ 1))
              (by rw [Real.rpow_one]; linarith)
        calc (∫ u in Set.Ioc 0 t, |h u|) * ‖η' t‖
            ≤ (A * ((3 / 2 : ℝ) * |t| ^ (2 / 3 : ℝ))) * ‖η' t‖ :=
              mul_le_mul_of_nonneg_right hint_h (norm_nonneg _)
          _ ≤ (A * ((3 / 2 : ℝ) * (1 + |t|))) * ‖η' t‖ := by gcongr
          _ = (3 / 2 : ℝ) * A * ((1 + |t|) * ‖η' t‖) := by ring
      · have heq : (fun u : ℝ => ‖if 0 < u ∧ u ≤ t then (h u : ℂ) * η' t else 0‖) = fun _ => 0 := by
          funext u; rw [if_neg (fun ⟨h1, h2⟩ => ht (lt_of_lt_of_le h1 h2)), norm_zero]
        rw [heq, integral_zero]; positivity
  have hprod_neg : Integrable (fun p : ℝ × ℝ =>
      if p.1 < p.2 ∧ p.2 ≤ 0 then (h p.2 : ℂ) * η' p.1 else 0) (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ =>
        if p.1 < p.2 ∧ p.2 ≤ 0 then (h p.2 : ℂ) * η' p.1 else 0) (volume.prod volume) := by
      have hs : MeasurableSet {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 ≤ 0} :=
        (measurableSet_lt measurable_fst measurable_snd).inter
          (measurableSet_le measurable_snd measurable_const)
      have hm1 : AEStronglyMeasurable (fun p : ℝ × ℝ => (h p.2 : ℂ)) (volume.prod volume) :=
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hh_meas).comp_snd
      have hm2 : AEStronglyMeasurable (fun p : ℝ × ℝ => η' p.1) (volume.prod volume) :=
        hη'_plain.aestronglyMeasurable.comp_fst
      have hind : (fun p : ℝ × ℝ => if p.1 < p.2 ∧ p.2 ≤ 0 then (h p.2 : ℂ) * η' p.1 else 0) =
          Set.indicator {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 ≤ 0} (fun p => (h p.2 : ℂ) * η' p.1) := by
        funext p; by_cases hp : p.1 < p.2 ∧ p.2 ≤ 0 <;> simp [Set.indicator, hp]
      rw [hind]
      exact (hm1.mul hm2).indicator hs
    rw [integrable_prod_iff hmeas]
    constructor
    · refine Eventually.of_forall (fun t => ?_)
      by_cases ht : t < 0
      · have heq : (fun u : ℝ => if t < u ∧ u ≤ 0 then (h u : ℂ) * η' t else 0) =
            Set.indicator (Set.Ioc t 0) (fun u => (h u : ℂ) * η' t) := by
          funext u; by_cases hu : t < u ∧ u ≤ 0 <;> simp [Set.indicator, hu]
        rw [heq, integrable_indicator_iff measurableSet_Ioc]
        exact ((hh_loc t 0 (le_of_lt ht)).ofReal (𝕜 := ℂ)).mul_const (η' t)
      · have heq : (fun u : ℝ => if t < u ∧ u ≤ 0 then (h u : ℂ) * η' t else 0) = fun _ => 0 := by
          funext u; rw [if_neg (fun ⟨h1, h2⟩ => ht (lt_of_lt_of_le h1 h2))]
        rw [heq]; exact integrable_zero _ _ _
    · refine (hη'_int.const_mul ((3 / 2 : ℝ) * A)).mono'
        (AEStronglyMeasurable.integral_prod_right' hmeas.norm)
        (Eventually.of_forall (fun t => ?_))
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
      by_cases ht : t < 0
      · have heq : (fun u : ℝ => ‖if t < u ∧ u ≤ 0 then (h u : ℂ) * η' t else 0‖) =
            Set.indicator (Set.Ioc t 0) (fun u => |h u| * ‖η' t‖) := by
          funext u
          by_cases hu : t < u ∧ u ≤ 0
          · rw [if_pos hu, Set.indicator_of_mem (Set.mem_Ioc.mpr hu), norm_mul,
              Complex.norm_real, Real.norm_eq_abs]
          · rw [if_neg hu, Set.indicator_of_notMem (by simpa [Set.mem_Ioc] using hu), norm_zero]
        rw [heq, integral_indicator measurableSet_Ioc, integral_mul_const]
        have hint_h : ∫ u in Set.Ioc t 0, |h u| ≤ A * ((3 / 2 : ℝ) * |t| ^ (2 / 3 : ℝ)) := by
          calc ∫ u in Set.Ioc t 0, |h u|
              ≤ ∫ u in Set.Ioc t 0, A * |u| ^ (-(1 / 3 : ℝ)) :=
                integral_mono_ae (hh_loc t 0 (le_of_lt ht)).abs
                  ((integrable_abs_rpow_neg_third_Ioc t 0).const_mul A)
                  (ae_restrict_of_ae hh_bd)
            _ = A * ∫ u in t..(0 : ℝ), |u| ^ (-(1 / 3 : ℝ)) := by
                rw [integral_const_mul, ← intervalIntegral.integral_of_le (le_of_lt ht)]
            _ = A * ∫ u in (0 : ℝ)..|t|, |u| ^ (-(1 / 3 : ℝ)) := by
                congr 1
                have hneg := intervalIntegral.integral_comp_neg
                  (f := fun u : ℝ => |u| ^ (-(1 / 3 : ℝ))) (a := t) (b := 0)
                simp only [abs_neg, neg_zero] at hneg
                rw [hneg, abs_of_neg ht]
            _ = A * ((3 / 2 : ℝ) * |t| ^ (2 / 3 : ℝ)) := by rw [integral_abs_rpow_neg_third_zero]
        have hpow_le : |t| ^ (2 / 3 : ℝ) ≤ 1 + |t| := by
          by_cases h1 : |t| ≤ 1
          · exact le_trans (Real.rpow_le_one (abs_nonneg t) h1 (by norm_num))
              (by linarith [abs_nonneg t])
          · push Not at h1
            exact le_trans
              (Real.rpow_le_rpow_of_exponent_le (le_of_lt h1) (by norm_num : (2 / 3 : ℝ) ≤ 1))
              (by rw [Real.rpow_one]; linarith)
        calc (∫ u in Set.Ioc t 0, |h u|) * ‖η' t‖
            ≤ (A * ((3 / 2 : ℝ) * |t| ^ (2 / 3 : ℝ))) * ‖η' t‖ :=
              mul_le_mul_of_nonneg_right hint_h (norm_nonneg _)
          _ ≤ (A * ((3 / 2 : ℝ) * (1 + |t|))) * ‖η' t‖ := by gcongr
          _ = (3 / 2 : ℝ) * A * ((1 + |t|) * ‖η' t‖) := by ring
      · have heq : (fun u : ℝ => ‖if t < u ∧ u ≤ 0 then (h u : ℂ) * η' t else 0‖) = fun _ => 0 := by
          funext u; rw [if_neg (fun ⟨h1, h2⟩ => ht (lt_of_lt_of_le h1 h2)), norm_zero]
        rw [heq, integral_zero]; positivity
  exact integral_intervalIntegral_mul_deriv h η η' hh_loc hη_deriv hη_top hη_bot
    hη'_plain hprod_pos hprod_neg

private lemma lightConeAntideriv_polyBounded : IsPolyBounded lightConeAntideriv := by
  refine ⟨4, 4, by norm_num, fun x => ?_⟩
  rw [lightConeAntideriv, Complex.norm_real, Real.norm_eq_abs]
  have h1 := abs_intervalIntegral_le_of_rpow (a := x 1)
    (C := max (x 0) 0 * ((9 / 4 : ℝ) * |x 2| ^ (2 / 3 : ℝ) * |x 3| ^ (2 / 3 : ℝ))) (by positivity)
    (lcKernel_intervalIntegrable_u (x 0) (x 2) (x 3) 0 (x 1)) (by
      filter_upwards [ae_restrict_of_ae ae_ne_zero_real] with u hu
      exact lcKernel_int_vw_bound (x 0) u (x 2) (x 3) hu)
  have hcoord : ∀ j : Fin 4, |x j| ≤ ‖x‖ := fun j => by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm x j
  have hpow_le : ∀ t : ℝ, |t| ≤ ‖x‖ → |t| ^ (2 / 3 : ℝ) ≤ 1 + ‖x‖ := by
    intro t ht
    by_cases h : |t| ≤ 1
    · exact le_trans (Real.rpow_le_one (abs_nonneg t) h (by norm_num)) (by linarith [norm_nonneg x])
    · push Not at h
      exact le_trans
        (Real.rpow_le_rpow_of_exponent_le (le_of_lt h) (by norm_num : (2 / 3 : ℝ) ≤ 1))
        (by rw [Real.rpow_one]; linarith)
  have hmax : max (x 0) 0 ≤ 1 + ‖x‖ :=
    max_le (by linarith [le_abs_self (x 0), hcoord 0]) (by linarith [norm_nonneg x])
  have h01 : |x 1| ^ (2 / 3 : ℝ) ≤ 1 + ‖x‖ := hpow_le (x 1) (hcoord 1)
  have h02 : |x 2| ^ (2 / 3 : ℝ) ≤ 1 + ‖x‖ := hpow_le (x 2) (hcoord 2)
  have h03 : |x 3| ^ (2 / 3 : ℝ) ≤ 1 + ‖x‖ := hpow_le (x 3) (hcoord 3)
  have hprod4 : max (x 0) 0 * |x 1| ^ (2 / 3 : ℝ) * |x 2| ^ (2 / 3 : ℝ) * |x 3| ^ (2 / 3 : ℝ) ≤
      (1 + ‖x‖) ^ 4 := by
    calc max (x 0) 0 * |x 1| ^ (2 / 3 : ℝ) * |x 2| ^ (2 / 3 : ℝ) * |x 3| ^ (2 / 3 : ℝ)
        ≤ (1 + ‖x‖) * (1 + ‖x‖) * (1 + ‖x‖) * (1 + ‖x‖) := by gcongr
      _ = (1 + ‖x‖) ^ 4 := by ring
  calc |∫ u in (0 : ℝ)..x 1, ∫ v in (0 : ℝ)..x 2, ∫ w in (0 : ℝ)..x 3,
          lcKernel (x 0) u v w|
      ≤ max (x 0) 0 * ((9 / 4 : ℝ) * |x 2| ^ (2 / 3 : ℝ) * |x 3| ^ (2 / 3 : ℝ)) *
          ((3 / 2 : ℝ) * |x 1| ^ (2 / 3 : ℝ)) := h1
    _ = (27 / 8 : ℝ) * (max (x 0) 0 * |x 1| ^ (2 / 3 : ℝ) *
          |x 2| ^ (2 / 3 : ℝ) * |x 3| ^ (2 / 3 : ℝ)) := by ring
    _ ≤ (27 / 8 : ℝ) * (1 + ‖x‖) ^ 4 := by gcongr
    _ ≤ 4 * (1 + ‖x‖) ^ 4 := by nlinarith [pow_nonneg (by linarith [norm_nonneg x] : 0 ≤ 1 + ‖x‖) 4]

private lemma lightConeAntideriv_continuous : Continuous lightConeAntideriv := by
  let G : ℝ → ℝ → ℝ → ℝ → ℝ := fun x0 a b c =>
    ∫ u in (0 : ℝ)..a, ∫ v in (0 : ℝ)..b, ∫ w in (0 : ℝ)..c, lcKernel x0 u v w
  let P : ℝ → ℝ := fun a => ∫ t in (0 : ℝ)..a, |t| ^ (-(1 / 3 : ℝ))
  have hP_cont : Continuous P := by
    have hloc : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ => |t| ^ (-(1 / 3 : ℝ))) volume a b := by
      intro a b
      by_cases hab : a ≤ b
      · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
          (integrable_abs_rpow_neg_third_Ioc a b)
      · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_not_ge hab)).mpr
          (integrable_abs_rpow_neg_third_Ioc b a)).symm
    exact intervalIntegral.continuous_primitive hloc 0
  have hP_sub : ∀ a b : ℝ, |∫ t in a..b, |t| ^ (-(1 / 3 : ℝ))| = |P b - P a| := by
    intro a b
    have hloc : ∀ x y : ℝ, IntervalIntegrable (fun t : ℝ => |t| ^ (-(1 / 3 : ℝ))) volume x y := by
      intro x y
      by_cases hxy : x ≤ y
      · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mpr
          (integrable_abs_rpow_neg_third_Ioc x y)
      · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_not_ge hxy)).mpr
          (integrable_abs_rpow_neg_third_Ioc y x)).symm
    have hsub := intervalIntegral.integral_add_adjacent_intervals (hloc 0 a) (hloc a b)
    have : ∫ t in a..b, |t| ^ (-(1 / 3 : ℝ)) = P b - P a := by simp only [P]; linarith
    rw [this]
  have hstep0 : ∀ x0 x0' a b c : ℝ,
      |G x0 a b c - G x0' a b c| ≤
        (27 / 8 : ℝ) * |x0 - x0'| * |a| ^ (2 / 3 : ℝ) * |b| ^ (2 / 3 : ℝ) * |c| ^ (2 / 3 : ℝ) := by
    intro x0 x0' a b c
    dsimp only [G]
    rw [← intervalIntegral.integral_sub (lcKernel_intervalIntegrable_u x0 b c 0 a)
      (lcKernel_intervalIntegrable_u x0' b c 0 a)]
    have h1 := abs_intervalIntegral_le_of_rpow (a := a)
      (C := |x0 - x0'| * ((9 / 4 : ℝ) * |b| ^ (2 / 3 : ℝ) * |c| ^ (2 / 3 : ℝ))) (by positivity)
      ((lcKernel_intervalIntegrable_u x0 b c 0 a).sub
        (lcKernel_intervalIntegrable_u x0' b c 0 a)) (by
      filter_upwards [ae_restrict_of_ae ae_ne_zero_real] with u hu
      rw [← intervalIntegral.integral_sub (lcKernel_intervalIntegrable_v x0 u c 0 b hu)
        (lcKernel_intervalIntegrable_v x0' u c 0 b hu)]
      have hv := abs_intervalIntegral_le_of_rpow (a := b)
        (C := |x0 - x0'| * ((3 / 2 : ℝ) * |c| ^ (2 / 3 : ℝ)) * |u| ^ (-(1 / 3 : ℝ)))
        (by positivity)
        ((lcKernel_intervalIntegrable_v x0 u c 0 b hu).sub
          (lcKernel_intervalIntegrable_v x0' u c 0 b hu)) (by
        filter_upwards [ae_restrict_of_ae ae_ne_zero_real] with v hv
        rw [← intervalIntegral.integral_sub (lcKernel_intervalIntegrable_w x0 u v 0 c hu hv)
          (lcKernel_intervalIntegrable_w x0' u v 0 c hu hv)]
        have hw := abs_intervalIntegral_le_of_rpow (a := c)
          (C := |x0 - x0'| * |u| ^ (-(1 / 3 : ℝ)) * |v| ^ (-(1 / 3 : ℝ))) (by positivity)
          ((lcKernel_intervalIntegrable_w x0 u v 0 c hu hv).sub
            (lcKernel_intervalIntegrable_w x0' u v 0 c hu hv)) (by
          filter_upwards [ae_restrict_of_ae ae_ne_zero_real] with w hw
          calc |lcKernel x0 u v w - lcKernel x0' u v w|
              ≤ |x0 - x0'| * (Real.sqrt (u ^ 2 + v ^ 2 + w ^ 2))⁻¹ := by
                simpa [div_eq_mul_inv] using lcKernel_abs_sub_le x0 x0' u v w
            _ ≤ |x0 - x0'| * (|u| ^ (-(1 / 3 : ℝ)) * |v| ^ (-(1 / 3 : ℝ)) * |w| ^ (-(1 / 3 : ℝ))) :=
                mul_le_mul_of_nonneg_left (inv_r3_le_amgm hu hv hw) (abs_nonneg _)
            _ = |x0 - x0'| * |u| ^ (-(1 / 3 : ℝ)) * |v| ^ (-(1 / 3 : ℝ)) *
                  |w| ^ (-(1 / 3 : ℝ)) := by
                ring)
        linarith)
      linarith)
    linarith
  have hstep1 : ∀ x0 a a' b c : ℝ,
      |G x0 a b c - G x0 a' b c| ≤
        (9 / 4 : ℝ) * max x0 0 * |b| ^ (2 / 3 : ℝ) * |c| ^ (2 / 3 : ℝ) * |P a' - P a| := by
    intro x0 a a' b c
    dsimp only [G]
    have hsub := intervalIntegral.integral_add_adjacent_intervals
      (lcKernel_intervalIntegrable_u x0 b c 0 a) (lcKernel_intervalIntegrable_u x0 b c a a')
    have heq : (∫ u in (0 : ℝ)..a, ∫ v in (0 : ℝ)..b, ∫ w in (0 : ℝ)..c, lcKernel x0 u v w) -
        (∫ u in (0 : ℝ)..a', ∫ v in (0 : ℝ)..b, ∫ w in (0 : ℝ)..c, lcKernel x0 u v w) =
      -(∫ u in a..a', ∫ v in (0 : ℝ)..b, ∫ w in (0 : ℝ)..c, lcKernel x0 u v w) := by linarith
    rw [heq, abs_neg]
    have h1 := abs_intervalIntegral_sub_le_of_rpow
      (C := max x0 0 * ((9 / 4 : ℝ) * |b| ^ (2 / 3 : ℝ) * |c| ^ (2 / 3 : ℝ))) (by positivity)
      (lcKernel_intervalIntegrable_u x0 b c a a') (by
        filter_upwards [ae_restrict_of_ae ae_ne_zero_real] with u hu
        exact lcKernel_int_vw_bound x0 u b c hu)
    rw [hP_sub] at h1; linarith
  have hstep2 : ∀ x0 a b b' c : ℝ,
      |G x0 a b c - G x0 a b' c| ≤
        (9 / 4 : ℝ) * max x0 0 * |a| ^ (2 / 3 : ℝ) * |c| ^ (2 / 3 : ℝ) * |P b' - P b| := by
    intro x0 a b b' c
    dsimp only [G]
    rw [← intervalIntegral.integral_sub (lcKernel_intervalIntegrable_u x0 b c 0 a)
      (lcKernel_intervalIntegrable_u x0 b' c 0 a)]
    have h1 := abs_intervalIntegral_le_of_rpow (a := a)
      (C := max x0 0 * ((3 / 2 : ℝ) * |c| ^ (2 / 3 : ℝ)) * |P b' - P b|) (by positivity)
      ((lcKernel_intervalIntegrable_u x0 b c 0 a).sub
        (lcKernel_intervalIntegrable_u x0 b' c 0 a)) (by
      filter_upwards [ae_restrict_of_ae ae_ne_zero_real] with u hu
      have hsub := intervalIntegral.integral_add_adjacent_intervals
        (lcKernel_intervalIntegrable_v x0 u c 0 b hu)
        (lcKernel_intervalIntegrable_v x0 u c b b' hu)
      have heq : (∫ v in (0 : ℝ)..b, ∫ w in (0 : ℝ)..c, lcKernel x0 u v w) -
          (∫ v in (0 : ℝ)..b', ∫ w in (0 : ℝ)..c, lcKernel x0 u v w) =
        -(∫ v in b..b', ∫ w in (0 : ℝ)..c, lcKernel x0 u v w) := by linarith
      rw [heq, abs_neg]
      have hv := abs_intervalIntegral_sub_le_of_rpow
        (C := max x0 0 * ((3 / 2 : ℝ) * |c| ^ (2 / 3 : ℝ)) * |u| ^ (-(1 / 3 : ℝ)))
        (by positivity) (lcKernel_intervalIntegrable_v x0 u c b b' hu) (by
          filter_upwards [ae_restrict_of_ae ae_ne_zero_real] with v hv
          exact lcKernel_int_w_bound x0 u v c hu hv)
      rw [hP_sub] at hv; linarith)
    linarith
  have hstep3 : ∀ x0 a b c c' : ℝ,
      |G x0 a b c - G x0 a b c'| ≤
        (9 / 4 : ℝ) * max x0 0 * |a| ^ (2 / 3 : ℝ) * |b| ^ (2 / 3 : ℝ) * |P c' - P c| := by
    intro x0 a b c c'
    dsimp only [G]
    rw [← intervalIntegral.integral_sub (lcKernel_intervalIntegrable_u x0 b c 0 a)
      (lcKernel_intervalIntegrable_u x0 b c' 0 a)]
    have h1 := abs_intervalIntegral_le_of_rpow (a := a)
      (C := max x0 0 * ((3 / 2 : ℝ) * |b| ^ (2 / 3 : ℝ)) * |P c' - P c|) (by positivity)
      ((lcKernel_intervalIntegrable_u x0 b c 0 a).sub
        (lcKernel_intervalIntegrable_u x0 b c' 0 a)) (by
      filter_upwards [ae_restrict_of_ae ae_ne_zero_real] with u hu
      rw [← intervalIntegral.integral_sub (lcKernel_intervalIntegrable_v x0 u c 0 b hu)
        (lcKernel_intervalIntegrable_v x0 u c' 0 b hu)]
      have hv := abs_intervalIntegral_le_of_rpow (a := b)
        (C := max x0 0 * |u| ^ (-(1 / 3 : ℝ)) * |P c' - P c|) (by positivity)
        ((lcKernel_intervalIntegrable_v x0 u c 0 b hu).sub
          (lcKernel_intervalIntegrable_v x0 u c' 0 b hu)) (by
        filter_upwards [ae_restrict_of_ae ae_ne_zero_real] with v hv
        have hsub := intervalIntegral.integral_add_adjacent_intervals
          (lcKernel_intervalIntegrable_w x0 u v 0 c hu hv)
          (lcKernel_intervalIntegrable_w x0 u v c c' hu hv)
        have heq : (∫ w in (0 : ℝ)..c, lcKernel x0 u v w) -
            (∫ w in (0 : ℝ)..c', lcKernel x0 u v w) =
          -(∫ w in c..c', lcKernel x0 u v w) := by linarith
        rw [heq, abs_neg]
        have hw := abs_intervalIntegral_sub_le_of_rpow
          (C := max x0 0 * |u| ^ (-(1 / 3 : ℝ)) * |v| ^ (-(1 / 3 : ℝ))) (by positivity)
          (lcKernel_intervalIntegrable_w x0 u v c c' hu hv) (by
          filter_upwards [ae_restrict_of_ae ae_ne_zero_real] with w hw
          rw [abs_of_nonneg (lcKernel_nonneg _ _ _ _)]
          calc lcKernel x0 u v w
              ≤ max x0 0 * (Real.sqrt (u ^ 2 + v ^ 2 + w ^ 2))⁻¹ := by
                simpa [div_eq_mul_inv] using lcKernel_le_max_div x0 u v w
            _ ≤ max x0 0 * (|u| ^ (-(1 / 3 : ℝ)) * |v| ^ (-(1 / 3 : ℝ)) * |w| ^ (-(1 / 3 : ℝ))) :=
                mul_le_mul_of_nonneg_left (inv_r3_le_amgm hu hv hw) (le_max_right _ _)
            _ = max x0 0 * |u| ^ (-(1 / 3 : ℝ)) * |v| ^ (-(1 / 3 : ℝ)) * |w| ^ (-(1 / 3 : ℝ)) := by
                ring)
        rw [hP_sub] at hw; linarith)
      linarith)
    linarith
  rw [continuous_iff_continuousAt]
  intro x
  refine Complex.continuous_ofReal.continuousAt.comp ?_
  change ContinuousAt (fun x' : Fin 4 → ℝ => G (x' 0) (x' 1) (x' 2) (x' 3)) x
  rw [Metric.continuousAt_iff]
  intro ε hε
  set R : ℝ := 1 + ‖x‖ + 1
  have hR1 : 1 ≤ R := by linarith [norm_nonneg x]
  set M : ℝ := 4 * R ^ 3
  have hM : 0 < M := by positivity
  have hP1 := Metric.continuousAt_iff.mp (hP_cont.continuousAt (x := x 1))
    (ε / (4 * M)) (by positivity)
  have hP2 := Metric.continuousAt_iff.mp (hP_cont.continuousAt (x := x 2))
    (ε / (4 * M)) (by positivity)
  have hP3 := Metric.continuousAt_iff.mp (hP_cont.continuousAt (x := x 3))
    (ε / (4 * M)) (by positivity)
  obtain ⟨δ₁, hδ₁, h1⟩ := hP1
  obtain ⟨δ₂, hδ₂, h2⟩ := hP2
  obtain ⟨δ₃, hδ₃, h3⟩ := hP3
  refine ⟨min (min 1 (ε / (4 * M))) (min δ₁ (min δ₂ δ₃)), by positivity, fun x' hx' => ?_⟩
  have hdist1 : dist x' x < 1 := lt_of_lt_of_le hx' (le_trans (min_le_left _ _) (min_le_left _ _))
  have hdist0 : dist x' x < ε / (4 * M) :=
    lt_of_lt_of_le hx' (le_trans (min_le_left _ _) (min_le_right _ _))
  have hdist_d1 : dist x' x < δ₁ :=
    lt_of_lt_of_le hx' (le_trans (min_le_right _ _) (min_le_left _ _))
  have hdist_d2 : dist x' x < δ₂ :=
    lt_of_lt_of_le hx' (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hdist_d3 : dist x' x < δ₃ :=
    lt_of_lt_of_le hx'
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hcoord_diff : ∀ j : Fin 4, |x' j - x j| ≤ dist x' x := fun j => by
    rw [dist_eq_norm]; simpa [Real.norm_eq_abs] using norm_le_pi_norm (x' - x) j
  have hnx : ∀ j : Fin 4, |x j| ≤ R := fun j => by
    have := norm_le_pi_norm x j; simp only [Real.norm_eq_abs] at this; linarith
  have hnx' : ∀ j : Fin 4, |x' j| ≤ R := fun j => by
    have hnorm : ‖x'‖ ≤ ‖x‖ + 1 := by
      rw [dist_eq_norm] at hdist1; linarith [norm_sub_norm_le x' x]
    have := norm_le_pi_norm x' j; simp only [Real.norm_eq_abs] at this; linarith
  have hrpowR : ∀ t : ℝ, |t| ≤ R → |t| ^ (2 / 3 : ℝ) ≤ R := by
    intro t ht
    by_cases h : |t| ≤ 1
    · exact le_trans (Real.rpow_le_one (abs_nonneg t) h (by norm_num)) hR1
    · push Not at h
      exact le_trans
        (Real.rpow_le_rpow_of_exponent_le (le_of_lt h) (by norm_num : (2 / 3 : ℝ) ≤ 1))
        (by rw [Real.rpow_one]; exact ht)
  have hmaxR : max (x 0) 0 ≤ R := max_le (le_trans (le_abs_self _) (hnx 0)) (by linarith)
  have hbound0 : |G (x' 0) (x' 1) (x' 2) (x' 3) - G (x 0) (x' 1) (x' 2) (x' 3)| < ε / 4 := by
    have hs := hstep0 (x' 0) (x 0) (x' 1) (x' 2) (x' 3)
    have hle1 : |x' 1| ^ (2 / 3 : ℝ) ≤ R := hrpowR _ (hnx' 1)
    have hle2 : |x' 2| ^ (2 / 3 : ℝ) ≤ R := hrpowR _ (hnx' 2)
    have hle3 : |x' 3| ^ (2 / 3 : ℝ) ≤ R := hrpowR _ (hnx' 3)
    have hc : (27 / 8 : ℝ) * |x' 0 - x 0| * |x' 1| ^ (2 / 3 : ℝ) * |x' 2| ^ (2 / 3 : ℝ) *
        |x' 3| ^ (2 / 3 : ℝ) ≤ M * |x' 0 - x 0| := by
      have hp : |x' 1| ^ (2 / 3 : ℝ) * |x' 2| ^ (2 / 3 : ℝ) * |x' 3| ^ (2 / 3 : ℝ) ≤ R ^ 3 := by
        calc |x' 1| ^ (2 / 3 : ℝ) * |x' 2| ^ (2 / 3 : ℝ) * |x' 3| ^ (2 / 3 : ℝ)
            ≤ R * R * R := by gcongr
          _ = R ^ 3 := by ring
      nlinarith [abs_nonneg (x' 0 - x 0), pow_nonneg (by linarith : 0 ≤ R) 3]
    have hlt : M * |x' 0 - x 0| < ε / 4 := by
      have hdiff : |x' 0 - x 0| < ε / (4 * M) := lt_of_le_of_lt (hcoord_diff 0) hdist0
      calc M * |x' 0 - x 0| < M * (ε / (4 * M)) := mul_lt_mul_of_pos_left hdiff hM
        _ = ε / 4 := by field_simp
    exact lt_of_le_of_lt (le_trans hs hc) hlt
  have hbound1 : |G (x 0) (x' 1) (x' 2) (x' 3) - G (x 0) (x 1) (x' 2) (x' 3)| < ε / 4 := by
    have hs := hstep1 (x 0) (x' 1) (x 1) (x' 2) (x' 3)
    have hle2 : |x' 2| ^ (2 / 3 : ℝ) ≤ R := hrpowR _ (hnx' 2)
    have hle3 : |x' 3| ^ (2 / 3 : ℝ) ≤ R := hrpowR _ (hnx' 3)
    have hd : |P (x 1) - P (x' 1)| < ε / (4 * M) := by
      rw [abs_sub_comm]
      exact h1 (lt_of_le_of_lt (by simpa [Real.dist_eq] using hcoord_diff 1) hdist_d1)
    have hc : (9 / 4 : ℝ) * max (x 0) 0 * |x' 2| ^ (2 / 3 : ℝ) * |x' 3| ^ (2 / 3 : ℝ) ≤ M := by
      have hp : max (x 0) 0 * |x' 2| ^ (2 / 3 : ℝ) * |x' 3| ^ (2 / 3 : ℝ) ≤ R ^ 3 := by
        calc max (x 0) 0 * |x' 2| ^ (2 / 3 : ℝ) * |x' 3| ^ (2 / 3 : ℝ)
            ≤ R * R * R := by gcongr
          _ = R ^ 3 := by ring
      nlinarith [pow_nonneg (by linarith : 0 ≤ R) 3]
    calc |G (x 0) (x' 1) (x' 2) (x' 3) - G (x 0) (x 1) (x' 2) (x' 3)|
        ≤ M * |P (x 1) - P (x' 1)| :=
          le_trans hs (mul_le_mul_of_nonneg_right hc (abs_nonneg _))
      _ < M * (ε / (4 * M)) := mul_lt_mul_of_pos_left hd hM
      _ = ε / 4 := by field_simp
  have hbound2 : |G (x 0) (x 1) (x' 2) (x' 3) - G (x 0) (x 1) (x 2) (x' 3)| < ε / 4 := by
    have hs := hstep2 (x 0) (x 1) (x' 2) (x 2) (x' 3)
    have hle1 : |x 1| ^ (2 / 3 : ℝ) ≤ R := hrpowR _ (hnx 1)
    have hle3 : |x' 3| ^ (2 / 3 : ℝ) ≤ R := hrpowR _ (hnx' 3)
    have hd : |P (x 2) - P (x' 2)| < ε / (4 * M) := by
      rw [abs_sub_comm]
      exact h2 (lt_of_le_of_lt (by simpa [Real.dist_eq] using hcoord_diff 2) hdist_d2)
    have hc : (9 / 4 : ℝ) * max (x 0) 0 * |x 1| ^ (2 / 3 : ℝ) * |x' 3| ^ (2 / 3 : ℝ) ≤ M := by
      have hp : max (x 0) 0 * |x 1| ^ (2 / 3 : ℝ) * |x' 3| ^ (2 / 3 : ℝ) ≤ R ^ 3 := by
        calc max (x 0) 0 * |x 1| ^ (2 / 3 : ℝ) * |x' 3| ^ (2 / 3 : ℝ)
            ≤ R * R * R := by gcongr
          _ = R ^ 3 := by ring
      nlinarith [pow_nonneg (by linarith : 0 ≤ R) 3]
    calc |G (x 0) (x 1) (x' 2) (x' 3) - G (x 0) (x 1) (x 2) (x' 3)|
        ≤ M * |P (x 2) - P (x' 2)| :=
          le_trans hs (mul_le_mul_of_nonneg_right hc (abs_nonneg _))
      _ < M * (ε / (4 * M)) := mul_lt_mul_of_pos_left hd hM
      _ = ε / 4 := by field_simp
  have hbound3 : |G (x 0) (x 1) (x 2) (x' 3) - G (x 0) (x 1) (x 2) (x 3)| < ε / 4 := by
    have hs := hstep3 (x 0) (x 1) (x 2) (x' 3) (x 3)
    have hle1 : |x 1| ^ (2 / 3 : ℝ) ≤ R := hrpowR _ (hnx 1)
    have hle2 : |x 2| ^ (2 / 3 : ℝ) ≤ R := hrpowR _ (hnx 2)
    have hd : |P (x 3) - P (x' 3)| < ε / (4 * M) := by
      rw [abs_sub_comm]
      exact h3 (lt_of_le_of_lt (by simpa [Real.dist_eq] using hcoord_diff 3) hdist_d3)
    have hc : (9 / 4 : ℝ) * max (x 0) 0 * |x 1| ^ (2 / 3 : ℝ) * |x 2| ^ (2 / 3 : ℝ) ≤ M := by
      have hp : max (x 0) 0 * |x 1| ^ (2 / 3 : ℝ) * |x 2| ^ (2 / 3 : ℝ) ≤ R ^ 3 := by
        calc max (x 0) 0 * |x 1| ^ (2 / 3 : ℝ) * |x 2| ^ (2 / 3 : ℝ)
            ≤ R * R * R := by gcongr
          _ = R ^ 3 := by ring
      nlinarith [pow_nonneg (by linarith : 0 ≤ R) 3]
    calc |G (x 0) (x 1) (x 2) (x' 3) - G (x 0) (x 1) (x 2) (x 3)|
        ≤ M * |P (x 3) - P (x' 3)| :=
          le_trans hs (mul_le_mul_of_nonneg_right hc (abs_nonneg _))
      _ < M * (ε / (4 * M)) := mul_lt_mul_of_pos_left hd hM
      _ = ε / 4 := by field_simp
  rw [Real.dist_eq]
  set a0 := G (x' 0) (x' 1) (x' 2) (x' 3) - G (x 0) (x' 1) (x' 2) (x' 3)
  set a1 := G (x 0) (x' 1) (x' 2) (x' 3) - G (x 0) (x 1) (x' 2) (x' 3)
  set a2 := G (x 0) (x 1) (x' 2) (x' 3) - G (x 0) (x 1) (x 2) (x' 3)
  set a3 := G (x 0) (x 1) (x 2) (x' 3) - G (x 0) (x 1) (x 2) (x 3)
  have htri : G (x' 0) (x' 1) (x' 2) (x' 3) - G (x 0) (x 1) (x 2) (x 3) =
      ((a0 + a1) + a2) + a3 := by simp only [a0, a1, a2, a3]; ring
  rw [htri]
  calc |((a0 + a1) + a2) + a3|
      ≤ |(a0 + a1) + a2| + |a3| := abs_add_le _ _
    _ ≤ (|a0 + a1| + |a2|) + |a3| := by gcongr; exact abs_add_le _ _
    _ ≤ ((|a0| + |a1|) + |a2|) + |a3| := by gcongr; exact abs_add_le _ _
    _ < ((ε / 4 + ε / 4) + ε / 4) + ε / 4 := by linarith
    _ = ε := by ring

private lemma lightConeAntideriv_isWeakPartialDeriv (T : 𝓢'(Fin 4 → ℝ, ℂ))
    (hT : IsLightConeDist T) :
    IsWeakPartialDeriv ![2, 1, 1, 1] lightConeAntideriv T := by
  refine ⟨lightConeAntideriv_continuous, lightConeAntideriv_polyBounded, fun φ => ?_⟩
  have hsum : (∑ j : Fin 4, (![2, 1, 1, 1] : Fin 4 → ℕ) j) = 5 := by
    simp [Fin.sum_univ_four]
  rw [hT φ, hsum, show (-1 : ℂ) ^ 5 = -1 by norm_num, neg_one_mul]
  -- Define intermediate Schwartz functions:
  set ψ₁ : 𝓢(Fin 4 → ℝ, ℂ) := ∂_{e4 0} (∂_{e4 0} φ)
  set ψ₂ : 𝓢(Fin 4 → ℝ, ℂ) := ∂_{e4 1} ψ₁
  set ψ₃ : 𝓢(Fin 4 → ℝ, ℂ) := ∂_{e4 2} ψ₂
  have hpd : partialDerivOp ![2, 1, 1, 1] φ = ∂_{e4 3} ψ₃ := by
    rfl
  rw [hpd]
  -- Step 1: Peel `x 3` (coord 3)
  have hint3 : Integrable (fun x : Fin 4 → ℝ => lightConeAntideriv x * (∂_{e4 3} ψ₃) x)
      volume :=
    integrable_poly_mul_schwartz lightConeAntideriv_continuous.aestronglyMeasurable
      lightConeAntideriv_polyBounded (∂_{e4 3} ψ₃)
  rw [integral_fin_succ_split (3 : Fin 4) _ hint3, ← integral_neg]
  have hstep3_eq : (fun z : Fin 3 → ℝ =>
      -(∫ w : ℝ, lightConeAntideriv (ins 3 w z) * (∂_{e4 3} ψ₃) (ins 3 w z))) =
      fun z => ∫ w : ℝ,
        ((∫ u in (0 : ℝ)..z 1, ∫ v in (0 : ℝ)..z 2, lcKernel (z 0) u v w : ℝ) : ℂ) *
          ψ₃ (ins 3 w z) := by
    funext z
    -- Rewrite `lightConeAntideriv (ins 3 w z)` so the outer integral is `∫_0^w` via Fubini:
    -- Wait: in `lightConeAntideriv`, `w` is ALREADY the innermost integral!
    -- Even better: for fixed `z`, `h(w) := ∫_0^{z 1} ∫_0^{z 2} lcKernel (z 0) u v w` satisfies
    -- `∫_0^t h(w) dw = ∫_0^{z 1} ∫_0^{z 2} ∫_0^t lcKernel (z 0) u v w` by Fubini:
    have hfub3 : ∀ t : ℝ,
        ∫ u in (0 : ℝ)..z 1, ∫ v in (0 : ℝ)..z 2, ∫ w in (0 : ℝ)..t, lcKernel (z 0) u v w =
          ∫ w in (0 : ℝ)..t, ∫ u in (0 : ℝ)..z 1, ∫ v in (0 : ℝ)..z 2, lcKernel (z 0) u v w := by
      intro t
      -- Swap `(v, w)` inside `u`, then swap `(u, w)`:
      have hswap_vw : ∀ u : ℝ, u ≠ 0 →
          ∫ v in (0 : ℝ)..z 2, ∫ w in (0 : ℝ)..t, lcKernel (z 0) u v w =
            ∫ w in (0 : ℝ)..t, ∫ v in (0 : ℝ)..z 2, lcKernel (z 0) u v w := by
        intro u hu
        have hint_vw : Integrable (fun p : ℝ × ℝ => lcKernel (z 0) u p.1 p.2)
            ((volume.restrict (Set.uIoc 0 (z 2))).prod (volume.restrict (Set.uIoc 0 t))) := by
          have hdom : Integrable (fun p : ℝ × ℝ =>
              (max (z 0) 0 * |u| ^ (-(1 / 3 : ℝ))) *
                (|p.1| ^ (-(1 / 3 : ℝ)) * |p.2| ^ (-(1 / 3 : ℝ))))
              ((volume.restrict (Set.uIoc 0 (z 2))).prod (volume.restrict (Set.uIoc 0 t))) := by
            have hv : IntegrableOn (fun v : ℝ => |v| ^ (-(1 / 3 : ℝ)))
                (Set.uIoc 0 (z 2)) volume := by
              by_cases h : 0 ≤ z 2
              · rw [Set.uIoc_of_le h]; exact integrable_abs_rpow_neg_third_Ioc 0 (z 2)
              · rw [Set.uIoc_of_ge (le_of_not_ge h)]
                exact integrable_abs_rpow_neg_third_Ioc (z 2) 0
            have hw : IntegrableOn (fun w : ℝ => |w| ^ (-(1 / 3 : ℝ))) (Set.uIoc 0 t) volume := by
              by_cases h : 0 ≤ t
              · rw [Set.uIoc_of_le h]; exact integrable_abs_rpow_neg_third_Ioc 0 t
              · rw [Set.uIoc_of_ge (le_of_not_ge h)]; exact integrable_abs_rpow_neg_third_Ioc t 0
            exact (hv.mul_prod hw).const_mul _
          refine hdom.mono'
            (by refine Measurable.aestronglyMeasurable ?_; unfold lcKernel; fun_prop) ?_
          have hp1 : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.uIoc 0 (z 2))).prod
              (volume.restrict (Set.uIoc 0 t))), p.1 ≠ 0 := by
            rw [ae_iff]
            have hset : {p : ℝ × ℝ | ¬ p.1 ≠ 0} = ({0} : Set ℝ) ×ˢ Set.univ := by ext p; simp
            rw [hset, Measure.prod_prod,
              nonpos_iff_eq_zero.mp (le_trans (Measure.restrict_apply_le _ _)
                (by rw [Real.volume_singleton])), zero_mul]
          have hp2 : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.uIoc 0 (z 2))).prod
              (volume.restrict (Set.uIoc 0 t))), p.2 ≠ 0 := by
            rw [ae_iff]
            have hset : {p : ℝ × ℝ | ¬ p.2 ≠ 0} = Set.univ ×ˢ ({0} : Set ℝ) := by ext p; simp
            have h0 : (volume.restrict (Set.uIoc 0 t)) ({0} : Set ℝ) = 0 :=
              nonpos_iff_eq_zero.mp (le_trans (Measure.restrict_apply_le _ _)
                (by rw [Real.volume_singleton]))
            rw [hset, Measure.prod_prod, h0, mul_zero]
          filter_upwards [hp1, hp2] with p hv hw
          rw [Real.norm_eq_abs, abs_of_nonneg (lcKernel_nonneg _ _ _ _)]
          calc lcKernel (z 0) u p.1 p.2
              ≤ max (z 0) 0 * (Real.sqrt (u ^ 2 + p.1 ^ 2 + p.2 ^ 2))⁻¹ := by
                simpa [div_eq_mul_inv] using lcKernel_le_max_div (z 0) u p.1 p.2
            _ ≤ max (z 0) 0 * (|u| ^ (-(1 / 3 : ℝ)) * |p.1| ^ (-(1 / 3 : ℝ)) *
                  |p.2| ^ (-(1 / 3 : ℝ))) :=
                mul_le_mul_of_nonneg_left (inv_r3_le_amgm hu hv hw) (le_max_right _ _)
            _ = max (z 0) 0 * |u| ^ (-(1 / 3 : ℝ)) *
                  (|p.1| ^ (-(1 / 3 : ℝ)) * |p.2| ^ (-(1 / 3 : ℝ))) := by ring
        by_cases hb : 0 ≤ z 2 <;> by_cases ht : 0 ≤ t
        · simp_rw [intervalIntegral.integral_of_le hb, intervalIntegral.integral_of_le ht]
          rw [Set.uIoc_of_le hb, Set.uIoc_of_le ht] at hint_vw
          exact integral_integral_swap hint_vw
        · push Not at ht
          simp_rw [intervalIntegral.integral_of_le hb,
            intervalIntegral.integral_of_ge (le_of_lt ht),
            integral_neg]
          rw [Set.uIoc_of_le hb, Set.uIoc_of_ge (le_of_lt ht)] at hint_vw
          rw [integral_integral_swap hint_vw]
        · push Not at hb
          simp_rw [intervalIntegral.integral_of_ge (le_of_lt hb),
            intervalIntegral.integral_of_le ht,
            integral_neg]
          rw [Set.uIoc_of_ge (le_of_lt hb), Set.uIoc_of_le ht] at hint_vw
          rw [integral_integral_swap hint_vw]
        · push Not at hb ht
          simp_rw [intervalIntegral.integral_of_ge (le_of_lt hb),
            intervalIntegral.integral_of_ge (le_of_lt ht), integral_neg, neg_neg]
          rw [Set.uIoc_of_ge (le_of_lt hb), Set.uIoc_of_ge (le_of_lt ht)] at hint_vw
          exact integral_integral_swap hint_vw
      have hcongr :
          ∫ u in (0 : ℝ)..z 1, ∫ v in (0 : ℝ)..z 2, ∫ w in (0 : ℝ)..t, lcKernel (z 0) u v w =
          ∫ u in (0 : ℝ)..z 1, ∫ w in (0 : ℝ)..t, ∫ v in (0 : ℝ)..z 2, lcKernel (z 0) u v w :=
        intervalIntegral.integral_congr_ae (by
          filter_upwards [ae_ne_zero_real] with u hu _
          exact hswap_vw u hu)
      rw [hcongr]
      have hint_uw : Integrable (fun p : ℝ × ℝ => ∫ v in (0 : ℝ)..z 2, lcKernel (z 0) p.1 v p.2)
          ((volume.restrict (Set.uIoc 0 (z 1))).prod (volume.restrict (Set.uIoc 0 t))) := by
        have hm_v : Measurable
            (fun p : ℝ × ℝ => ∫ v in (0 : ℝ)..z 2, lcKernel (z 0) p.1 v p.2) := by
          have hm3 : StronglyMeasurable
              (fun q : (ℝ × ℝ) × ℝ => lcKernel (z 0) q.1.1 q.2 q.1.2) := by
            refine Measurable.stronglyMeasurable ?_; unfold lcKernel; fun_prop
          by_cases hb : 0 ≤ z 2
          · simp_rw [intervalIntegral.integral_of_le hb]; exact hm3.integral_prod_right.measurable
          · push Not at hb
            simp_rw [intervalIntegral.integral_of_ge (le_of_lt hb)]
            exact hm3.integral_prod_right.measurable.neg
        have hdom : Integrable (fun p : ℝ × ℝ =>
            (max (z 0) 0 * ((3 / 2 : ℝ) * |z 2| ^ (2 / 3 : ℝ))) *
              (|p.1| ^ (-(1 / 3 : ℝ)) * |p.2| ^ (-(1 / 3 : ℝ))))
            ((volume.restrict (Set.uIoc 0 (z 1))).prod (volume.restrict (Set.uIoc 0 t))) := by
          have hu : IntegrableOn (fun u : ℝ => |u| ^ (-(1 / 3 : ℝ))) (Set.uIoc 0 (z 1)) volume := by
            by_cases h : 0 ≤ z 1
            · rw [Set.uIoc_of_le h]; exact integrable_abs_rpow_neg_third_Ioc 0 (z 1)
            · rw [Set.uIoc_of_ge (le_of_not_ge h)]; exact integrable_abs_rpow_neg_third_Ioc (z 1) 0
          have hw : IntegrableOn (fun w : ℝ => |w| ^ (-(1 / 3 : ℝ))) (Set.uIoc 0 t) volume := by
            by_cases h : 0 ≤ t
            · rw [Set.uIoc_of_le h]; exact integrable_abs_rpow_neg_third_Ioc 0 t
            · rw [Set.uIoc_of_ge (le_of_not_ge h)]; exact integrable_abs_rpow_neg_third_Ioc t 0
          exact (hu.mul_prod hw).const_mul _
        refine hdom.mono' hm_v.aestronglyMeasurable ?_
        have hp1 : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.uIoc 0 (z 1))).prod
            (volume.restrict (Set.uIoc 0 t))), p.1 ≠ 0 := by
          rw [ae_iff]
          have hset : {p : ℝ × ℝ | ¬ p.1 ≠ 0} = ({0} : Set ℝ) ×ˢ Set.univ := by ext p; simp
          rw [hset, Measure.prod_prod,
            nonpos_iff_eq_zero.mp (le_trans (Measure.restrict_apply_le _ _)
              (by rw [Real.volume_singleton])), zero_mul]
        have hp2 : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.uIoc 0 (z 1))).prod
            (volume.restrict (Set.uIoc 0 t))), p.2 ≠ 0 := by
          rw [ae_iff]
          have hset : {p : ℝ × ℝ | ¬ p.2 ≠ 0} = Set.univ ×ˢ ({0} : Set ℝ) := by ext p; simp
          have h0 : (volume.restrict (Set.uIoc 0 t)) ({0} : Set ℝ) = 0 :=
            nonpos_iff_eq_zero.mp (le_trans (Measure.restrict_apply_le _ _)
              (by rw [Real.volume_singleton]))
          rw [hset, Measure.prod_prod, h0, mul_zero]
        filter_upwards [hp1, hp2] with p hu hw
        rw [Real.norm_eq_abs]
        have hv_int :
            IntervalIntegrable (fun v : ℝ => lcKernel (z 0) p.1 v p.2) volume 0 (z 2) := by
          have heq : (fun v : ℝ => lcKernel (z 0) p.1 v p.2) =
              fun v => lcKernel (z 0) p.1 p.2 v := by
            funext v; unfold lcKernel; ring_nf
          rw [heq]; exact lcKernel_intervalIntegrable_w (z 0) p.1 p.2 0 (z 2) hu hw
        have hbd_v := abs_intervalIntegral_le_of_rpow (a := z 2)
          (C := max (z 0) 0 * |p.1| ^ (-(1 / 3 : ℝ)) * |p.2| ^ (-(1 / 3 : ℝ))) (by positivity)
          hv_int (by
            filter_upwards [ae_restrict_of_ae ae_ne_zero_real] with v hv
            rw [abs_of_nonneg (lcKernel_nonneg _ _ _ _)]
            calc lcKernel (z 0) p.1 v p.2
                ≤ max (z 0) 0 * (Real.sqrt (p.1 ^ 2 + v ^ 2 + p.2 ^ 2))⁻¹ := by
                  simpa [div_eq_mul_inv] using lcKernel_le_max_div (z 0) p.1 v p.2
              _ ≤ max (z 0) 0 * (|p.1| ^ (-(1 / 3 : ℝ)) * |v| ^ (-(1 / 3 : ℝ)) *
                    |p.2| ^ (-(1 / 3 : ℝ))) :=
                  mul_le_mul_of_nonneg_left (inv_r3_le_amgm hu hv hw) (le_max_right _ _)
              _ = max (z 0) 0 * |p.1| ^ (-(1 / 3 : ℝ)) * |p.2| ^ (-(1 / 3 : ℝ)) *
                    |v| ^ (-(1 / 3 : ℝ)) := by ring)
        linarith
      by_cases ha : 0 ≤ z 1 <;> by_cases ht : 0 ≤ t
      · simp_rw [intervalIntegral.integral_of_le ha, intervalIntegral.integral_of_le ht]
        rw [Set.uIoc_of_le ha, Set.uIoc_of_le ht] at hint_uw
        exact integral_integral_swap hint_uw
      · push Not at ht
        simp_rw [intervalIntegral.integral_of_le ha, intervalIntegral.integral_of_ge (le_of_lt ht),
          integral_neg]
        rw [Set.uIoc_of_le ha, Set.uIoc_of_ge (le_of_lt ht)] at hint_uw
        rw [integral_integral_swap hint_uw]
      · push Not at ha
        simp_rw [intervalIntegral.integral_of_ge (le_of_lt ha), intervalIntegral.integral_of_le ht,
          integral_neg]
        rw [Set.uIoc_of_ge (le_of_lt ha), Set.uIoc_of_le ht] at hint_uw
        rw [integral_integral_swap hint_uw]
      · push Not at ha ht
        simp_rw [intervalIntegral.integral_of_ge (le_of_lt ha),
          intervalIntegral.integral_of_ge (le_of_lt ht), integral_neg, neg_neg]
        rw [Set.uIoc_of_ge (le_of_lt ha), Set.uIoc_of_ge (le_of_lt ht)] at hint_uw
        exact integral_integral_swap hint_uw
    have hlca : ∀ w : ℝ, lightConeAntideriv (ins 3 w z) =
        ((∫ t in (0 : ℝ)..w, ∫ u in (0 : ℝ)..z 1, ∫ v in (0 : ℝ)..z 2,
          lcKernel (z 0) u v t : ℝ) : ℂ) := by
      intro w
      change ((∫ u in (0 : ℝ)..z 1, ∫ v in (0 : ℝ)..z 2, ∫ t in (0 : ℝ)..w,
        lcKernel (z 0) u v t : ℝ) : ℂ) = _
      rw [hfub3 w]
    simp_rw [hlca]
    have hm_h : Measurable (fun w : ℝ =>
        ∫ u in (0 : ℝ)..z 1, ∫ v in (0 : ℝ)..z 2, lcKernel (z 0) u v w) := by
      have hm1 : StronglyMeasurable (fun q : (ℝ × ℝ) × ℝ => lcKernel (z 0) q.1.2 q.2 q.1.1) := by
        refine Measurable.stronglyMeasurable ?_; unfold lcKernel; fun_prop
      have hm2 : StronglyMeasurable (fun p : ℝ × ℝ =>
          ∫ v in (0 : ℝ)..z 2, lcKernel (z 0) p.2 v p.1) := by
        by_cases hb : 0 ≤ z 2
        · simp_rw [intervalIntegral.integral_of_le hb]; exact hm1.integral_prod_right
        · push Not at hb
          simp_rw [intervalIntegral.integral_of_ge (le_of_lt hb)]; exact hm1.integral_prod_right.neg
      by_cases ha : 0 ≤ z 1
      · simp_rw [intervalIntegral.integral_of_le ha]; exact hm2.integral_prod_right.measurable
      · push Not at ha
        simp_rw [intervalIntegral.integral_of_ge (le_of_lt ha)]
        exact hm2.integral_prod_right.measurable.neg
    refine integral_intervalIntegral_mul_deriv_of_rpow_bound
      (h := fun w => ∫ u in (0 : ℝ)..z 1, ∫ v in (0 : ℝ)..z 2, lcKernel (z 0) u v w)
      (η := fun w => ψ₃ (ins 3 w z)) (η' := fun w => (∂_{e4 3} ψ₃) (ins 3 w z))
      (A := max (z 0) 0 * ((9 / 4 : ℝ) * |z 1| ^ (2 / 3 : ℝ) * |z 2| ^ (2 / 3 : ℝ)))
      (by positivity) hm_h.aestronglyMeasurable ?_
      (fun t => hasDerivAt_insertNth_schwartz ψ₃ 3 z t)
      (schwartz_insertNth_tendsto_zero ψ₃ 3 z).1
      (schwartz_insertNth_tendsto_zero ψ₃ 3 z).2
      (by simpa using schwartz_insertNth_integrable_poly (∂_{e4 3} ψ₃) 3 z 1)
    filter_upwards [ae_ne_zero_real] with w hw
    have heq_sym : (fun u : ℝ => ∫ v in (0 : ℝ)..z 2, lcKernel (z 0) u v w) =
        fun u => ∫ v in (0 : ℝ)..z 2, lcKernel (z 0) w u v := by
      funext u; refine intervalIntegral.integral_congr (fun v _ => ?_)
      unfold lcKernel; ring_nf
    rw [heq_sym]
    have hbd := lcKernel_int_vw_bound (z 0) w (z 1) (z 2) hw
    have hsym2 : (∫ u in (0 : ℝ)..z 1, ∫ v in (0 : ℝ)..z 2, lcKernel (z 0) w u v) =
        ∫ u in (0 : ℝ)..z 1, ∫ v in (0 : ℝ)..z 2, lcKernel (z 0) w u v := rfl
    linarith
  rw [hstep3_eq]
  -- Recombine back to `∫ x : Fin 4 → ℝ` for Step 2 (peel `x 2`):
  have hint2 : Integrable (fun x : Fin 4 → ℝ =>
      ((∫ u in (0 : ℝ)..x 1, ∫ v in (0 : ℝ)..x 2, lcKernel (x 0) u v (x 3) : ℝ) : ℂ) * ψ₃ x)
      volume := by
    have hmeas : AEStronglyMeasurable (fun x : Fin 4 → ℝ =>
        ((∫ u in (0 : ℝ)..x 1, ∫ v in (0 : ℝ)..x 2, lcKernel (x 0) u v (x 3) : ℝ) : ℂ) * ψ₃ x)
        volume := by
      have hm : Measurable (fun x : Fin 4 → ℝ =>
          ∫ u in (0 : ℝ)..x 1, ∫ v in (0 : ℝ)..x 2, lcKernel (x 0) u v (x 3)) := by
        -- Indicator representation over `ℝ`:
        have h1 : ∀ x0 a b w : ℝ,
            (∫ u in (0 : ℝ)..a, ∫ v in (0 : ℝ)..b, lcKernel x0 u v w) =
              ∫ u : ℝ, (if 0 < u ∧ u ≤ a then 1 else if a < u ∧ u ≤ 0 then -1 else 0) *
                (∫ v : ℝ, (if 0 < v ∧ v ≤ b then 1 else if b < v ∧ v ≤ 0 then -1 else 0) *
                  lcKernel x0 u v w) := by
          intro x0 a b w
          have hsub_int : ∀ (c : ℝ) (f : ℝ → ℝ),
              ∫ t in (0 : ℝ)..c, f t =
                ∫ t : ℝ, (if 0 < t ∧ t ≤ c then (1 : ℝ) else if c < t ∧ t ≤ 0 then -1 else 0) *
                  f t := by
            intro c f
            by_cases hc : 0 ≤ c
            · rw [intervalIntegral.integral_of_le hc, ← integral_indicator measurableSet_Ioc]
              refine integral_congr_ae (Eventually.of_forall (fun t => ?_))
              dsimp only
              by_cases ht : 0 < t ∧ t ≤ c
              · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ht), if_pos ht, one_mul]
              · rw [Set.indicator_of_notMem (by simpa [Set.mem_Ioc] using ht), if_neg ht,
                  if_neg (by intro ⟨h1, h2⟩; linarith), zero_mul]
            · push Not at hc
              rw [intervalIntegral.integral_of_ge (le_of_lt hc), ← integral_neg,
                ← integral_indicator measurableSet_Ioc]
              refine integral_congr_ae (Eventually.of_forall (fun t => ?_))
              dsimp only
              by_cases ht : c < t ∧ t ≤ 0
              · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ht),
                  if_neg (by intro ⟨h1, h2⟩; linarith), if_pos ht, neg_one_mul]
              · rw [Set.indicator_of_notMem (by simpa [Set.mem_Ioc] using ht),
                  if_neg (by intro ⟨h1, h2⟩; linarith), if_neg ht, zero_mul]
          rw [hsub_int a]
          refine integral_congr_ae (Eventually.of_forall (fun u => ?_))
          dsimp only; rw [hsub_int b]
        simp_rw [h1]
        have hs1 : StronglyMeasurable (fun q : ((Fin 4 → ℝ) × ℝ) × ℝ =>
            (if 0 < q.2 ∧ q.2 ≤ q.1.1 2 then (1 : ℝ)
              else if q.1.1 2 < q.2 ∧ q.2 ≤ 0 then -1 else 0) *
              lcKernel (q.1.1 0) q.1.2 q.2 (q.1.1 3)) := by
          refine Measurable.stronglyMeasurable ?_
          refine (Measurable.ite
            ((measurableSet_lt measurable_const measurable_snd).inter
              (measurableSet_le measurable_snd ((measurable_pi_apply 2).comp
                (measurable_fst.comp measurable_fst))))
            measurable_const
            (Measurable.ite
              ((measurableSet_lt ((measurable_pi_apply 2).comp
                (measurable_fst.comp measurable_fst)) measurable_snd).inter
                (measurableSet_le measurable_snd measurable_const))
              measurable_const measurable_const)).mul ?_
          unfold lcKernel; fun_prop
        have hs2 : StronglyMeasurable (fun p : (Fin 4 → ℝ) × ℝ =>
            (if 0 < p.2 ∧ p.2 ≤ p.1 1 then (1 : ℝ) else if p.1 1 < p.2 ∧ p.2 ≤ 0 then -1 else 0) *
              ∫ v : ℝ, (if 0 < v ∧ v ≤ p.1 2 then (1 : ℝ)
                  else if p.1 2 < v ∧ v ≤ 0 then -1 else 0) *
                lcKernel (p.1 0) p.2 v (p.1 3)) := by
          refine (Measurable.ite
            ((measurableSet_lt measurable_const measurable_snd).inter
              (measurableSet_le measurable_snd ((measurable_pi_apply 1).comp measurable_fst)))
            measurable_const
            (Measurable.ite
              ((measurableSet_lt ((measurable_pi_apply 1).comp measurable_fst) measurable_snd).inter
                (measurableSet_le measurable_snd measurable_const))
              measurable_const measurable_const)).stronglyMeasurable.mul hs1.integral_prod_right
        exact hs2.integral_prod_right.measurable
      exact (hm.complex_ofReal.mul ψ₃.continuous.measurable).aestronglyMeasurable
    obtain ⟨C, _, hbd⟩ := schwartz_bound_one_add ψ₃ 11
    have hdom : Integrable (fun x : Fin 4 → ℝ =>
        (4 * C) * ((1 + |x 0|) ^ (-2 : ℝ) * (1 + |x 1|) ^ (-2 : ℝ) *
          (1 + |x 2|) ^ (-2 : ℝ) * (|x 3| ^ (-(1 / 3 : ℝ)) * (1 + |x 3|) ^ (-2 : ℝ)))) volume := by
      have hp : Integrable (fun x : Fin 4 → ℝ =>
          ∏ j : Fin 4, (if j = (3 : Fin 4) then |x j| ^ (-(1 / 3 : ℝ)) * (1 + |x j|) ^ (-2 : ℝ)
            else (1 + |x j|) ^ (-2 : ℝ))) volume :=
        integrable_prod_pi
          (fun (j : Fin 4) (t : ℝ) =>
            if j = (3 : Fin 4) then |t| ^ (-(1 / 3 : ℝ)) * (1 + |t|) ^ (-2 : ℝ)
            else (1 + |t|) ^ (-2 : ℝ))
          (fun j => by
            fin_cases j
            · simpa using integrable_rpow_neg_real_two
            · simpa using integrable_rpow_neg_real_two
            · simpa using integrable_rpow_neg_real_two
            · simpa using integrable_abs_rpow_neg_third_decay)
      refine (hp.const_mul (4 * C)).congr (Eventually.of_forall (fun x => ?_))
      dsimp only; rw [Fin.prod_univ_four]; simp
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_coord_ne_zero (3 : Fin 4)] with x hx3
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hsym : (∫ u in (0 : ℝ)..x 1, ∫ v in (0 : ℝ)..x 2, lcKernel (x 0) u v (x 3)) =
        ∫ u in (0 : ℝ)..x 1, ∫ v in (0 : ℝ)..x 2, lcKernel (x 0) (x 3) u v := by
      refine intervalIntegral.integral_congr (fun u _ =>
        intervalIntegral.integral_congr (fun v _ => by unfold lcKernel; ring_nf))
    rw [hsym]
    have h1 := lcKernel_int_vw_bound (x 0) (x 3) (x 1) (x 2) hx3
    have hcoord : ∀ j : Fin 4, |x j| ≤ ‖x‖ := fun j => by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm x j
    have hpow_le : ∀ t : ℝ, |t| ≤ ‖x‖ → |t| ^ (2 / 3 : ℝ) ≤ 1 + ‖x‖ := by
      intro t ht
      by_cases h : |t| ≤ 1
      · exact le_trans (Real.rpow_le_one (abs_nonneg t) h (by norm_num))
          (by linarith [norm_nonneg x])
      · push Not at h
        exact le_trans
          (Real.rpow_le_rpow_of_exponent_le (le_of_lt h) (by norm_num : (2 / 3 : ℝ) ≤ 1))
          (by rw [Real.rpow_one]; linarith)
    have hmax : max (x 0) 0 ≤ 1 + ‖x‖ :=
      max_le (by linarith [le_abs_self (x 0), hcoord 0]) (by linarith [norm_nonneg x])
    have h2 : max (x 0) 0 * ((9 / 4 : ℝ) * |x 1| ^ (2 / 3 : ℝ) * |x 2| ^ (2 / 3 : ℝ)) ≤
        4 * (1 + ‖x‖) ^ 3 := by
      have hp : max (x 0) 0 * |x 1| ^ (2 / 3 : ℝ) * |x 2| ^ (2 / 3 : ℝ) ≤ (1 + ‖x‖) ^ 3 := by
        calc max (x 0) 0 * |x 1| ^ (2 / 3 : ℝ) * |x 2| ^ (2 / 3 : ℝ)
            ≤ (1 + ‖x‖) * (1 + ‖x‖) * (1 + ‖x‖) := by
              gcongr
              · exact hpow_le _ (hcoord 1)
              · exact hpow_le _ (hcoord 2)
          _ = (1 + ‖x‖) ^ 3 := by ring
      nlinarith [pow_nonneg (by linarith [norm_nonneg x] : 0 ≤ 1 + ‖x‖) 3]
    have hdec : (1 + ‖x‖) ^ 3 * ‖ψ₃ x‖ ≤
        C * ((1 + |x 0|) ^ (-2 : ℝ) * (1 + |x 1|) ^ (-2 : ℝ) *
          (1 + |x 2|) ^ (-2 : ℝ) * (1 + |x 3|) ^ (-2 : ℝ)) := by
      have hp : 0 < 1 + ‖x‖ := by linarith [norm_nonneg x]
      have h8 : (1 + ‖x‖) ^ 3 * ‖ψ₃ x‖ ≤ C * (1 + ‖x‖) ^ (-8 : ℝ) := by
        have hrp : (1 + ‖x‖) ^ (-8 : ℝ) = ((1 + ‖x‖) ^ 8)⁻¹ := by
          rw [show (-8 : ℝ) = -((8 : ℕ) : ℝ) by norm_num, Real.rpow_neg (le_of_lt hp),
            Real.rpow_natCast]
        rw [hrp, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hp 8)]
        have hmul : (1 + ‖x‖) ^ 3 * ‖ψ₃ x‖ * (1 + ‖x‖) ^ 8 = (1 + ‖x‖) ^ 11 * ‖ψ₃ x‖ := by ring
        rw [hmul]; exact hbd x
      have hprod8 : (1 + ‖x‖) ^ (-8 : ℝ) ≤
          (1 + |x 0|) ^ (-2 : ℝ) * (1 + |x 1|) ^ (-2 : ℝ) *
            (1 + |x 2|) ^ (-2 : ℝ) * (1 + |x 3|) ^ (-2 : ℝ) := by
        have hle : ∀ j : Fin 4, (1 + ‖x‖) ^ (-2 : ℝ) ≤ (1 + |x j|) ^ (-2 : ℝ) := fun j =>
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hcoord j]) (by norm_num)
        have hsp : (1 + ‖x‖) ^ (-8 : ℝ) =
            (1 + ‖x‖) ^ (-2 : ℝ) * (1 + ‖x‖) ^ (-2 : ℝ) *
              (1 + ‖x‖) ^ (-2 : ℝ) * (1 + ‖x‖) ^ (-2 : ℝ) := by
          rw [← Real.rpow_add hp, ← Real.rpow_add hp, ← Real.rpow_add hp]; norm_num
        rw [hsp]
        exact mul_le_mul
          (mul_le_mul (mul_le_mul (hle 0) (hle 1) (by positivity) (by positivity))
            (hle 2) (by positivity) (by positivity))
          (hle 3) (by positivity) (by positivity)
      exact le_trans h8 (mul_le_mul_of_nonneg_left hprod8 (by positivity))
    calc |∫ u in (0 : ℝ)..x 1, ∫ v in (0 : ℝ)..x 2, lcKernel (x 0) (x 3) u v| * ‖ψ₃ x‖
        ≤ (4 * (1 + ‖x‖) ^ 3 * |x 3| ^ (-(1 / 3 : ℝ))) * ‖ψ₃ x‖ :=
          mul_le_mul_of_nonneg_right (le_trans h1 (mul_le_mul_of_nonneg_right h2 (by positivity)))
            (norm_nonneg _)
      _ = 4 * |x 3| ^ (-(1 / 3 : ℝ)) * ((1 + ‖x‖) ^ 3 * ‖ψ₃ x‖) := by ring
      _ ≤ 4 * |x 3| ^ (-(1 / 3 : ℝ)) *
            (C * ((1 + |x 0|) ^ (-2 : ℝ) * (1 + |x 1|) ^ (-2 : ℝ) *
              (1 + |x 2|) ^ (-2 : ℝ) * (1 + |x 3|) ^ (-2 : ℝ))) := by gcongr
      _ = 4 * C * ((1 + |x 0|) ^ (-2 : ℝ) * (1 + |x 1|) ^ (-2 : ℝ) *
            (1 + |x 2|) ^ (-2 : ℝ) * (|x 3| ^ (-(1 / 3 : ℝ)) * (1 + |x 3|) ^ (-2 : ℝ))) := by ring
  have hrecomb :
      (∫ z : Fin 3 → ℝ, ∫ w : ℝ,
        ((∫ u in (0 : ℝ)..z 1, ∫ v in (0 : ℝ)..z 2, lcKernel (z 0) u v w : ℝ) : ℂ) *
          ψ₃ (ins 3 w z)) =
      ∫ x : Fin 4 → ℝ,
        ((∫ u in (0 : ℝ)..x 1, ∫ v in (0 : ℝ)..x 2, lcKernel (x 0) u v (x 3) : ℝ) : ℂ) *
          ψ₃ x := by
    rw [integral_fin_succ_split (3 : Fin 4) _ hint2]
    rfl
  rw [hrecomb]
  -- Step 2: Peel `x 2` (coord 2), using `ψ₃ = ∂_{e_2} ψ₂`:
  rw [integral_fin_succ_split (2 : Fin 4) _ hint2]
  have hstep2_eq : ∀ᵐ z : Fin 3 → ℝ ∂volume,
      (∫ v : ℝ,
        ((∫ u in (0 : ℝ)..z 1, ∫ s in (0 : ℝ)..v, lcKernel (z 0) u s (z 2) : ℝ) : ℂ) *
          (∂_{e4 2} ψ₂) (ins 2 v z)) =
      -(∫ v : ℝ, ((∫ u in (0 : ℝ)..z 1, lcKernel (z 0) u v (z 2) : ℝ) : ℂ) *
        ψ₂ (ins 2 v z)) := by
    filter_upwards [ae_coord_ne_zero (2 : Fin 3)] with z hz2
    have hfub2 : ∀ v : ℝ,
        ∫ u in (0 : ℝ)..z 1, ∫ s in (0 : ℝ)..v, lcKernel (z 0) u s (z 2) =
          ∫ s in (0 : ℝ)..v, ∫ u in (0 : ℝ)..z 1, lcKernel (z 0) u s (z 2) := by
      intro v
      have hint_us : Integrable (fun p : ℝ × ℝ => lcKernel (z 0) p.1 p.2 (z 2))
          ((volume.restrict (Set.uIoc 0 (z 1))).prod (volume.restrict (Set.uIoc 0 v))) := by
        have hdom : Integrable (fun p : ℝ × ℝ =>
            (max (z 0) 0 * |z 2| ^ (-(1 / 3 : ℝ))) *
              (|p.1| ^ (-(1 / 3 : ℝ)) * |p.2| ^ (-(1 / 3 : ℝ))))
            ((volume.restrict (Set.uIoc 0 (z 1))).prod (volume.restrict (Set.uIoc 0 v))) := by
          have hu : IntegrableOn (fun u : ℝ => |u| ^ (-(1 / 3 : ℝ))) (Set.uIoc 0 (z 1)) volume := by
            by_cases h : 0 ≤ z 1
            · rw [Set.uIoc_of_le h]; exact integrable_abs_rpow_neg_third_Ioc 0 (z 1)
            · rw [Set.uIoc_of_ge (le_of_not_ge h)]; exact integrable_abs_rpow_neg_third_Ioc (z 1) 0
          have hs : IntegrableOn (fun s : ℝ => |s| ^ (-(1 / 3 : ℝ))) (Set.uIoc 0 v) volume := by
            by_cases h : 0 ≤ v
            · rw [Set.uIoc_of_le h]; exact integrable_abs_rpow_neg_third_Ioc 0 v
            · rw [Set.uIoc_of_ge (le_of_not_ge h)]; exact integrable_abs_rpow_neg_third_Ioc v 0
          exact (hu.mul_prod hs).const_mul _
        refine hdom.mono'
          (by refine Measurable.aestronglyMeasurable ?_; unfold lcKernel; fun_prop) ?_
        have hp1 : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.uIoc 0 (z 1))).prod
            (volume.restrict (Set.uIoc 0 v))), p.1 ≠ 0 := by
          rw [ae_iff]
          have hset : {p : ℝ × ℝ | ¬ p.1 ≠ 0} = ({0} : Set ℝ) ×ˢ Set.univ := by ext p; simp
          have h0 : (volume.restrict (Set.uIoc 0 (z 1))) ({0} : Set ℝ) = 0 :=
            nonpos_iff_eq_zero.mp (le_trans (Measure.restrict_apply_le _ _)
              (by rw [Real.volume_singleton]))
          rw [hset, Measure.prod_prod, h0, zero_mul]
        have hp2 : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.uIoc 0 (z 1))).prod
            (volume.restrict (Set.uIoc 0 v))), p.2 ≠ 0 := by
          rw [ae_iff]
          have hset : {p : ℝ × ℝ | ¬ p.2 ≠ 0} = Set.univ ×ˢ ({0} : Set ℝ) := by ext p; simp
          have h0 : (volume.restrict (Set.uIoc 0 v)) ({0} : Set ℝ) = 0 :=
            nonpos_iff_eq_zero.mp (le_trans (Measure.restrict_apply_le _ _)
              (by rw [Real.volume_singleton]))
          rw [hset, Measure.prod_prod, h0, mul_zero]
        filter_upwards [hp1, hp2] with p hu hs
        rw [Real.norm_eq_abs, abs_of_nonneg (lcKernel_nonneg _ _ _ _)]
        calc lcKernel (z 0) p.1 p.2 (z 2)
            ≤ max (z 0) 0 * (Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + (z 2) ^ 2))⁻¹ := by
              simpa [div_eq_mul_inv] using lcKernel_le_max_div (z 0) p.1 p.2 (z 2)
          _ ≤ max (z 0) 0 * (|p.1| ^ (-(1 / 3 : ℝ)) * |p.2| ^ (-(1 / 3 : ℝ)) *
                |z 2| ^ (-(1 / 3 : ℝ))) :=
              mul_le_mul_of_nonneg_left (inv_r3_le_amgm hu hs hz2) (le_max_right _ _)
          _ = max (z 0) 0 * |z 2| ^ (-(1 / 3 : ℝ)) *
                (|p.1| ^ (-(1 / 3 : ℝ)) * |p.2| ^ (-(1 / 3 : ℝ))) := by ring
      by_cases ha : 0 ≤ z 1 <;> by_cases hv : 0 ≤ v
      · simp_rw [intervalIntegral.integral_of_le ha, intervalIntegral.integral_of_le hv]
        rw [Set.uIoc_of_le ha, Set.uIoc_of_le hv] at hint_us
        exact integral_integral_swap hint_us
      · push Not at hv
        simp_rw [intervalIntegral.integral_of_le ha, intervalIntegral.integral_of_ge (le_of_lt hv),
          integral_neg]
        rw [Set.uIoc_of_le ha, Set.uIoc_of_ge (le_of_lt hv)] at hint_us
        rw [integral_integral_swap hint_us]
      · push Not at ha
        simp_rw [intervalIntegral.integral_of_ge (le_of_lt ha), intervalIntegral.integral_of_le hv,
          integral_neg]
        rw [Set.uIoc_of_ge (le_of_lt ha), Set.uIoc_of_le hv] at hint_us
        rw [integral_integral_swap hint_us]
      · push Not at ha hv
        simp_rw [intervalIntegral.integral_of_ge (le_of_lt ha),
          intervalIntegral.integral_of_ge (le_of_lt hv), integral_neg, neg_neg]
        rw [Set.uIoc_of_ge (le_of_lt ha), Set.uIoc_of_ge (le_of_lt hv)] at hint_us
        exact integral_integral_swap hint_us
    simp_rw [hfub2]
    have hm_h : Measurable (fun s : ℝ => ∫ u in (0 : ℝ)..z 1, lcKernel (z 0) u s (z 2)) := by
      have heq : (fun s : ℝ => ∫ u in (0 : ℝ)..z 1, lcKernel (z 0) u s (z 2)) =
          fun s => ∫ u in (0 : ℝ)..z 1, lcKernel (z 0) (z 2) s u := by
        funext s; refine intervalIntegral.integral_congr (fun u _ => by unfold lcKernel; ring_nf)
      rw [heq]; exact measurable_lcKernel_int_w (z 0) (z 2) (z 1)
    have hibp := integral_intervalIntegral_mul_deriv_of_rpow_bound
      (h := fun s => ∫ u in (0 : ℝ)..z 1, lcKernel (z 0) u s (z 2))
      (η := fun v => ψ₂ (ins 2 v z)) (η' := fun v => (∂_{e4 2} ψ₂) (ins 2 v z))
      (A := max (z 0) 0 * ((3 / 2 : ℝ) * |z 1| ^ (2 / 3 : ℝ)) * |z 2| ^ (-(1 / 3 : ℝ)))
      (by positivity) hm_h.aestronglyMeasurable (by
        filter_upwards [ae_ne_zero_real] with s hs
        have heq : (∫ u in (0 : ℝ)..z 1, lcKernel (z 0) u s (z 2)) =
            ∫ u in (0 : ℝ)..z 1, lcKernel (z 0) (z 2) s u :=
          intervalIntegral.integral_congr (fun u _ => by unfold lcKernel; ring_nf)
        rw [heq]
        exact lcKernel_int_w_bound (z 0) (z 2) s (z 1) hz2 hs)
      (fun t => hasDerivAt_insertNth_schwartz ψ₂ 2 z t)
      (schwartz_insertNth_tendsto_zero ψ₂ 2 z).1
      (schwartz_insertNth_tendsto_zero ψ₂ 2 z).2
      (by simpa using schwartz_insertNth_integrable_poly (∂_{e4 2} ψ₂) 2 z 1)
    exact neg_eq_iff_eq_neg.mp hibp
  have hstep2_rewrite :
      (∫ z : Fin 3 → ℝ, ∫ v : ℝ,
        ((∫ u in (0 : ℝ)..(ins 2 v z) 1, ∫ s in (0 : ℝ)..(ins 2 v z) 2,
          lcKernel ((ins 2 v z) 0) u s ((ins 2 v z) 3) : ℝ) : ℂ) * ψ₃ (ins 2 v z)) =
      -(∫ z : Fin 3 → ℝ, ∫ v : ℝ,
        ((∫ u in (0 : ℝ)..z 1, lcKernel (z 0) u v (z 2) : ℝ) : ℂ) * ψ₂ (ins 2 v z)) := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hstep2_eq] with z hz
    exact hz
  rw [hstep2_rewrite]
  -- Recombine to `∫ x : Fin 4 → ℝ` for Step 3 (peel `x 1`):
  have hint1 : Integrable (fun x : Fin 4 → ℝ =>
      ((∫ u in (0 : ℝ)..x 1, lcKernel (x 0) u (x 2) (x 3) : ℝ) : ℂ) * ψ₂ x) volume := by
    have hmeas : AEStronglyMeasurable (fun x : Fin 4 → ℝ =>
        ((∫ u in (0 : ℝ)..x 1, lcKernel (x 0) u (x 2) (x 3) : ℝ) : ℂ) * ψ₂ x) volume := by
      have hm : Measurable (fun x : Fin 4 → ℝ =>
          ∫ u in (0 : ℝ)..x 1, lcKernel (x 0) u (x 2) (x 3)) := by
        have h1 : ∀ x0 a v w : ℝ,
            (∫ u in (0 : ℝ)..a, lcKernel x0 u v w) =
              ∫ u : ℝ, (if 0 < u ∧ u ≤ a then (1 : ℝ) else if a < u ∧ u ≤ 0 then -1 else 0) *
                lcKernel x0 u v w := by
          intro x0 a v w
          by_cases ha : 0 ≤ a
          · rw [intervalIntegral.integral_of_le ha, ← integral_indicator measurableSet_Ioc]
            refine integral_congr_ae (Eventually.of_forall (fun t => ?_))
            dsimp only
            by_cases ht : 0 < t ∧ t ≤ a
            · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ht), if_pos ht, one_mul]
            · rw [Set.indicator_of_notMem (by simpa [Set.mem_Ioc] using ht), if_neg ht,
                if_neg (by intro ⟨h1, h2⟩; linarith), zero_mul]
          · push Not at ha
            rw [intervalIntegral.integral_of_ge (le_of_lt ha), ← integral_neg,
              ← integral_indicator measurableSet_Ioc]
            refine integral_congr_ae (Eventually.of_forall (fun t => ?_))
            dsimp only
            by_cases ht : a < t ∧ t ≤ 0
            · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ht),
                if_neg (by intro ⟨h1, h2⟩; linarith), if_pos ht, neg_one_mul]
            · rw [Set.indicator_of_notMem (by simpa [Set.mem_Ioc] using ht),
                if_neg (by intro ⟨h1, h2⟩; linarith), if_neg ht, zero_mul]
        simp_rw [h1]
        have hs : StronglyMeasurable (fun p : (Fin 4 → ℝ) × ℝ =>
            (if 0 < p.2 ∧ p.2 ≤ p.1 1 then (1 : ℝ) else if p.1 1 < p.2 ∧ p.2 ≤ 0 then -1 else 0) *
              lcKernel (p.1 0) p.2 (p.1 2) (p.1 3)) := by
          refine (Measurable.ite
            ((measurableSet_lt measurable_const measurable_snd).inter
              (measurableSet_le measurable_snd ((measurable_pi_apply 1).comp measurable_fst)))
            measurable_const
            (Measurable.ite
              ((measurableSet_lt ((measurable_pi_apply 1).comp measurable_fst) measurable_snd).inter
                (measurableSet_le measurable_snd measurable_const))
              measurable_const measurable_const)).stronglyMeasurable.mul ?_
          refine Measurable.stronglyMeasurable ?_; unfold lcKernel; fun_prop
        exact hs.integral_prod_right.measurable
      exact (hm.complex_ofReal.mul ψ₂.continuous.measurable).aestronglyMeasurable
    obtain ⟨C, _, hbd⟩ := schwartz_bound_one_add ψ₂ 10
    have hdom : Integrable (fun x : Fin 4 → ℝ =>
        (2 * C) * ((1 + |x 0|) ^ (-2 : ℝ) * (1 + |x 1|) ^ (-2 : ℝ) *
          (|x 2| ^ (-(1 / 3 : ℝ)) * (1 + |x 2|) ^ (-2 : ℝ)) *
          (|x 3| ^ (-(1 / 3 : ℝ)) * (1 + |x 3|) ^ (-2 : ℝ)))) volume := by
      have hp : Integrable (fun x : Fin 4 → ℝ =>
          ∏ j : Fin 4, (if j = (2 : Fin 4) ∨ j = (3 : Fin 4)
            then |x j| ^ (-(1 / 3 : ℝ)) * (1 + |x j|) ^ (-2 : ℝ)
            else (1 + |x j|) ^ (-2 : ℝ))) volume :=
        integrable_prod_pi
          (fun (j : Fin 4) (t : ℝ) =>
            if j = (2 : Fin 4) ∨ j = (3 : Fin 4)
            then |t| ^ (-(1 / 3 : ℝ)) * (1 + |t|) ^ (-2 : ℝ) else (1 + |t|) ^ (-2 : ℝ))
          (fun j => by
            fin_cases j
            · simpa using integrable_rpow_neg_real_two
            · simpa using integrable_rpow_neg_real_two
            · simpa using integrable_abs_rpow_neg_third_decay
            · simpa using integrable_abs_rpow_neg_third_decay)
      refine (hp.const_mul (2 * C)).congr (Eventually.of_forall (fun x => ?_))
      dsimp only; rw [Fin.prod_univ_four]; simp
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_coord_ne_zero (2 : Fin 4), ae_coord_ne_zero (3 : Fin 4)] with x hx2 hx3
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hsym : (∫ u in (0 : ℝ)..x 1, lcKernel (x 0) u (x 2) (x 3)) =
        ∫ u in (0 : ℝ)..x 1, lcKernel (x 0) (x 2) (x 3) u :=
      intervalIntegral.integral_congr (fun u _ => by unfold lcKernel; ring_nf)
    rw [hsym]
    have h1 := lcKernel_int_w_bound (x 0) (x 2) (x 3) (x 1) hx2 hx3
    have hcoord : ∀ j : Fin 4, |x j| ≤ ‖x‖ := fun j => by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm x j
    have hpow_le : |x 1| ^ (2 / 3 : ℝ) ≤ 1 + ‖x‖ := by
      by_cases h : |x 1| ≤ 1
      · exact le_trans (Real.rpow_le_one (abs_nonneg _) h (by norm_num))
          (by linarith [norm_nonneg x])
      · push Not at h
        exact le_trans
          (Real.rpow_le_rpow_of_exponent_le (le_of_lt h) (by norm_num : (2 / 3 : ℝ) ≤ 1))
          (by rw [Real.rpow_one]; linarith [hcoord 1])
    have hmax : max (x 0) 0 ≤ 1 + ‖x‖ :=
      max_le (by linarith [le_abs_self (x 0), hcoord 0]) (by linarith [norm_nonneg x])
    have h2 : max (x 0) 0 * ((3 / 2 : ℝ) * |x 1| ^ (2 / 3 : ℝ)) ≤ 2 * (1 + ‖x‖) ^ 2 := by
      have hp : max (x 0) 0 * |x 1| ^ (2 / 3 : ℝ) ≤ (1 + ‖x‖) ^ 2 := by
        calc max (x 0) 0 * |x 1| ^ (2 / 3 : ℝ) ≤ (1 + ‖x‖) * (1 + ‖x‖) := by gcongr
          _ = (1 + ‖x‖) ^ 2 := by ring
      nlinarith [pow_nonneg (by linarith [norm_nonneg x] : 0 ≤ 1 + ‖x‖) 2]
    have hdec : (1 + ‖x‖) ^ 2 * ‖ψ₂ x‖ ≤
        C * ((1 + |x 0|) ^ (-2 : ℝ) * (1 + |x 1|) ^ (-2 : ℝ) *
          (1 + |x 2|) ^ (-2 : ℝ) * (1 + |x 3|) ^ (-2 : ℝ)) := by
      have hp : 0 < 1 + ‖x‖ := by linarith [norm_nonneg x]
      have h8 : (1 + ‖x‖) ^ 2 * ‖ψ₂ x‖ ≤ C * (1 + ‖x‖) ^ (-8 : ℝ) := by
        have hrp : (1 + ‖x‖) ^ (-8 : ℝ) = ((1 + ‖x‖) ^ 8)⁻¹ := by
          rw [show (-8 : ℝ) = -((8 : ℕ) : ℝ) by norm_num, Real.rpow_neg (le_of_lt hp),
            Real.rpow_natCast]
        rw [hrp, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hp 8)]
        have hmul : (1 + ‖x‖) ^ 2 * ‖ψ₂ x‖ * (1 + ‖x‖) ^ 8 = (1 + ‖x‖) ^ 10 * ‖ψ₂ x‖ := by ring
        rw [hmul]; exact hbd x
      have hprod8 : (1 + ‖x‖) ^ (-8 : ℝ) ≤
          (1 + |x 0|) ^ (-2 : ℝ) * (1 + |x 1|) ^ (-2 : ℝ) *
            (1 + |x 2|) ^ (-2 : ℝ) * (1 + |x 3|) ^ (-2 : ℝ) := by
        have hle : ∀ j : Fin 4, (1 + ‖x‖) ^ (-2 : ℝ) ≤ (1 + |x j|) ^ (-2 : ℝ) := fun j =>
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hcoord j]) (by norm_num)
        have hsp : (1 + ‖x‖) ^ (-8 : ℝ) =
            (1 + ‖x‖) ^ (-2 : ℝ) * (1 + ‖x‖) ^ (-2 : ℝ) *
              (1 + ‖x‖) ^ (-2 : ℝ) * (1 + ‖x‖) ^ (-2 : ℝ) := by
          rw [← Real.rpow_add hp, ← Real.rpow_add hp, ← Real.rpow_add hp]; norm_num
        rw [hsp]
        exact mul_le_mul
          (mul_le_mul (mul_le_mul (hle 0) (hle 1) (by positivity) (by positivity))
            (hle 2) (by positivity) (by positivity))
          (hle 3) (by positivity) (by positivity)
      exact le_trans h8 (mul_le_mul_of_nonneg_left hprod8 (by positivity))
    calc |∫ u in (0 : ℝ)..x 1, lcKernel (x 0) (x 2) (x 3) u| * ‖ψ₂ x‖
        ≤ (2 * (1 + ‖x‖) ^ 2 * |x 2| ^ (-(1 / 3 : ℝ)) * |x 3| ^ (-(1 / 3 : ℝ))) * ‖ψ₂ x‖ := by
          have : (max (x 0) 0 * ((3 / 2 : ℝ) * |x 1| ^ (2 / 3 : ℝ)) * |x 2| ^ (-(1 / 3 : ℝ))) *
              |x 3| ^ (-(1 / 3 : ℝ)) ≤
              2 * (1 + ‖x‖) ^ 2 * |x 2| ^ (-(1 / 3 : ℝ)) * |x 3| ^ (-(1 / 3 : ℝ)) := by
            have := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ |x 2| ^ (-(1 / 3 : ℝ))))
              (by positivity : 0 ≤ |x 3| ^ (-(1 / 3 : ℝ)))
            linarith
          exact mul_le_mul_of_nonneg_right (le_trans h1 this) (norm_nonneg _)
      _ = 2 * |x 2| ^ (-(1 / 3 : ℝ)) * |x 3| ^ (-(1 / 3 : ℝ)) * ((1 + ‖x‖) ^ 2 * ‖ψ₂ x‖) := by ring
      _ ≤ 2 * |x 2| ^ (-(1 / 3 : ℝ)) * |x 3| ^ (-(1 / 3 : ℝ)) *
            (C * ((1 + |x 0|) ^ (-2 : ℝ) * (1 + |x 1|) ^ (-2 : ℝ) *
              (1 + |x 2|) ^ (-2 : ℝ) * (1 + |x 3|) ^ (-2 : ℝ))) := by gcongr
      _ = 2 * C * ((1 + |x 0|) ^ (-2 : ℝ) * (1 + |x 1|) ^ (-2 : ℝ) *
            (|x 2| ^ (-(1 / 3 : ℝ)) * (1 + |x 2|) ^ (-2 : ℝ)) *
            (|x 3| ^ (-(1 / 3 : ℝ)) * (1 + |x 3|) ^ (-2 : ℝ))) := by ring
  have hrecomb2 : (∫ z : Fin 3 → ℝ, ∫ v : ℝ,
      ((∫ u in (0 : ℝ)..z 1, lcKernel (z 0) u v (z 2) : ℝ) : ℂ) * ψ₂ (ins 2 v z)) =
      ∫ x : Fin 4 → ℝ, ((∫ u in (0 : ℝ)..x 1, lcKernel (x 0) u (x 2) (x 3) : ℝ) : ℂ) * ψ₂ x := by
    rw [integral_fin_succ_split (2 : Fin 4) _ hint1]
    rfl
  rw [hrecomb2]
  -- Step 3: Peel `x 1` (coord 1), using `ψ₂ = ∂_{e_1} ψ₁`:
  rw [integral_fin_succ_split (1 : Fin 4) _ hint1, ← integral_neg]
  have hstep1_eq : ∀ᵐ z : Fin 3 → ℝ ∂volume,
      -(∫ u : ℝ, ((∫ s in (0 : ℝ)..u, lcKernel (z 0) s (z 1) (z 2) : ℝ) : ℂ) *
        (∂_{e4 1} ψ₁) (ins 1 u z)) =
      ∫ u : ℝ, (lcKernel (z 0) u (z 1) (z 2) : ℂ) * ψ₁ (ins 1 u z) := by
    filter_upwards [ae_coord_ne_zero (1 : Fin 3), ae_coord_ne_zero (2 : Fin 3)] with z hz1 hz2
    refine integral_intervalIntegral_mul_deriv_of_rpow_bound
      (h := fun s => lcKernel (z 0) s (z 1) (z 2))
      (η := fun u => ψ₁ (ins 1 u z)) (η' := fun u => (∂_{e4 1} ψ₁) (ins 1 u z))
      (A := max (z 0) 0 * |z 1| ^ (-(1 / 3 : ℝ)) * |z 2| ^ (-(1 / 3 : ℝ))) (by positivity)
      (by refine Measurable.aestronglyMeasurable ?_; unfold lcKernel; fun_prop) (by
        filter_upwards [ae_ne_zero_real] with s hs
        rw [abs_of_nonneg (lcKernel_nonneg _ _ _ _)]
        calc lcKernel (z 0) s (z 1) (z 2)
            ≤ max (z 0) 0 * (Real.sqrt (s ^ 2 + (z 1) ^ 2 + (z 2) ^ 2))⁻¹ := by
              simpa [div_eq_mul_inv] using lcKernel_le_max_div (z 0) s (z 1) (z 2)
          _ ≤ max (z 0) 0 * (|s| ^ (-(1 / 3 : ℝ)) * |z 1| ^ (-(1 / 3 : ℝ)) *
                |z 2| ^ (-(1 / 3 : ℝ))) :=
              mul_le_mul_of_nonneg_left (inv_r3_le_amgm hs hz1 hz2) (le_max_right _ _)
          _ = max (z 0) 0 * |z 1| ^ (-(1 / 3 : ℝ)) * |z 2| ^ (-(1 / 3 : ℝ)) *
                |s| ^ (-(1 / 3 : ℝ)) := by ring)
      (fun t => hasDerivAt_insertNth_schwartz ψ₁ 1 z t)
      (schwartz_insertNth_tendsto_zero ψ₁ 1 z).1
      (schwartz_insertNth_tendsto_zero ψ₁ 1 z).2
      (by simpa using schwartz_insertNth_integrable_poly (∂_{e4 1} ψ₁) 1 z 1)
  have hstep1_rewrite :
      (∫ z : Fin 3 → ℝ, -(∫ u : ℝ,
        ((∫ s in (0 : ℝ)..(ins 1 u z) 1,
          lcKernel ((ins 1 u z) 0) s ((ins 1 u z) 2) ((ins 1 u z) 3) : ℝ) : ℂ) *
          ψ₂ (ins 1 u z))) =
      ∫ z : Fin 3 → ℝ, ∫ u : ℝ,
        (lcKernel (z 0) u (z 1) (z 2) : ℂ) * ψ₁ (ins 1 u z) := by
    refine integral_congr_ae ?_
    filter_upwards [hstep1_eq] with z hz
    exact hz
  rw [hstep1_rewrite]
  -- Recombine to `∫ x : Fin 4 → ℝ` for Step 4 (peel `x 0`):
  have hint0 : Integrable (fun x : Fin 4 → ℝ =>
      (lcKernel (x 0) (x 1) (x 2) (x 3) : ℂ) * ψ₁ x) volume := by
    have hmeas : AEStronglyMeasurable (fun x : Fin 4 → ℝ =>
        (lcKernel (x 0) (x 1) (x 2) (x 3) : ℂ) * ψ₁ x) volume := by
      have hm : Measurable (fun x : Fin 4 → ℝ => lcKernel (x 0) (x 1) (x 2) (x 3)) := by
        unfold lcKernel; fun_prop
      exact (hm.complex_ofReal.mul ψ₁.continuous.measurable).aestronglyMeasurable
    obtain ⟨C, _, hbd⟩ := schwartz_bound_one_add ψ₁ 9
    have hdom : Integrable (fun x : Fin 4 → ℝ =>
        C * ((1 + |x 0|) ^ (-2 : ℝ) *
          (|x 1| ^ (-(1 / 3 : ℝ)) * (1 + |x 1|) ^ (-2 : ℝ)) *
          (|x 2| ^ (-(1 / 3 : ℝ)) * (1 + |x 2|) ^ (-2 : ℝ)) *
          (|x 3| ^ (-(1 / 3 : ℝ)) * (1 + |x 3|) ^ (-2 : ℝ)))) volume := by
      have hp : Integrable (fun x : Fin 4 → ℝ =>
          ∏ j : Fin 4, (if j = (0 : Fin 4) then (1 + |x j|) ^ (-2 : ℝ)
            else |x j| ^ (-(1 / 3 : ℝ)) * (1 + |x j|) ^ (-2 : ℝ))) volume :=
        integrable_prod_pi
          (fun (j : Fin 4) (t : ℝ) =>
            if j = (0 : Fin 4) then (1 + |t|) ^ (-2 : ℝ)
            else |t| ^ (-(1 / 3 : ℝ)) * (1 + |t|) ^ (-2 : ℝ))
          (fun j => by
            fin_cases j
            · simpa using integrable_rpow_neg_real_two
            · simpa using integrable_abs_rpow_neg_third_decay
            · simpa using integrable_abs_rpow_neg_third_decay
            · simpa using integrable_abs_rpow_neg_third_decay)
      refine (hp.const_mul C).congr (Eventually.of_forall (fun x => ?_))
      dsimp only; rw [Fin.prod_univ_four]; simp
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_coord_ne_zero (1 : Fin 4), ae_coord_ne_zero (2 : Fin 4),
      ae_coord_ne_zero (3 : Fin 4)] with x hx1 hx2 hx3
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (lcKernel_nonneg _ _ _ _)]
    have hcoord : ∀ j : Fin 4, |x j| ≤ ‖x‖ := fun j => by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm x j
    have hmax : max (x 0) 0 ≤ 1 + ‖x‖ :=
      max_le (by linarith [le_abs_self (x 0), hcoord 0]) (by linarith [norm_nonneg x])
    have hdec : (1 + ‖x‖) * ‖ψ₁ x‖ ≤
        C * ((1 + |x 0|) ^ (-2 : ℝ) * (1 + |x 1|) ^ (-2 : ℝ) *
          (1 + |x 2|) ^ (-2 : ℝ) * (1 + |x 3|) ^ (-2 : ℝ)) := by
      have hp : 0 < 1 + ‖x‖ := by linarith [norm_nonneg x]
      have h8 : (1 + ‖x‖) * ‖ψ₁ x‖ ≤ C * (1 + ‖x‖) ^ (-8 : ℝ) := by
        have hrp : (1 + ‖x‖) ^ (-8 : ℝ) = ((1 + ‖x‖) ^ 8)⁻¹ := by
          rw [show (-8 : ℝ) = -((8 : ℕ) : ℝ) by norm_num, Real.rpow_neg (le_of_lt hp),
            Real.rpow_natCast]
        rw [hrp, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hp 8)]
        have hmul : (1 + ‖x‖) * ‖ψ₁ x‖ * (1 + ‖x‖) ^ 8 = (1 + ‖x‖) ^ 9 * ‖ψ₁ x‖ := by ring
        rw [hmul]; exact hbd x
      have hprod8 : (1 + ‖x‖) ^ (-8 : ℝ) ≤
          (1 + |x 0|) ^ (-2 : ℝ) * (1 + |x 1|) ^ (-2 : ℝ) *
            (1 + |x 2|) ^ (-2 : ℝ) * (1 + |x 3|) ^ (-2 : ℝ) := by
        have hle : ∀ j : Fin 4, (1 + ‖x‖) ^ (-2 : ℝ) ≤ (1 + |x j|) ^ (-2 : ℝ) := fun j =>
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hcoord j]) (by norm_num)
        have hsp : (1 + ‖x‖) ^ (-8 : ℝ) =
            (1 + ‖x‖) ^ (-2 : ℝ) * (1 + ‖x‖) ^ (-2 : ℝ) *
              (1 + ‖x‖) ^ (-2 : ℝ) * (1 + ‖x‖) ^ (-2 : ℝ) := by
          rw [← Real.rpow_add hp, ← Real.rpow_add hp, ← Real.rpow_add hp]; norm_num
        rw [hsp]
        exact mul_le_mul
          (mul_le_mul (mul_le_mul (hle 0) (hle 1) (by positivity) (by positivity))
            (hle 2) (by positivity) (by positivity))
          (hle 3) (by positivity) (by positivity)
      exact le_trans h8 (mul_le_mul_of_nonneg_left hprod8 (by positivity))
    calc lcKernel (x 0) (x 1) (x 2) (x 3) * ‖ψ₁ x‖
        ≤ (max (x 0) 0 * (Real.sqrt ((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2))⁻¹) * ‖ψ₁ x‖ := by
          have := lcKernel_le_max_div (x 0) (x 1) (x 2) (x 3)
          rw [div_eq_mul_inv] at this
          exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
      _ ≤ ((1 + ‖x‖) * (|x 1| ^ (-(1 / 3 : ℝ)) * |x 2| ^ (-(1 / 3 : ℝ)) *
            |x 3| ^ (-(1 / 3 : ℝ)))) * ‖ψ₁ x‖ := by
          gcongr
          exact inv_r3_le_amgm hx1 hx2 hx3
      _ = |x 1| ^ (-(1 / 3 : ℝ)) * |x 2| ^ (-(1 / 3 : ℝ)) * |x 3| ^ (-(1 / 3 : ℝ)) *
            ((1 + ‖x‖) * ‖ψ₁ x‖) := by ring
      _ ≤ |x 1| ^ (-(1 / 3 : ℝ)) * |x 2| ^ (-(1 / 3 : ℝ)) * |x 3| ^ (-(1 / 3 : ℝ)) *
            (C * ((1 + |x 0|) ^ (-2 : ℝ) * (1 + |x 1|) ^ (-2 : ℝ) *
              (1 + |x 2|) ^ (-2 : ℝ) * (1 + |x 3|) ^ (-2 : ℝ))) := by gcongr
      _ = C * ((1 + |x 0|) ^ (-2 : ℝ) *
            (|x 1| ^ (-(1 / 3 : ℝ)) * (1 + |x 1|) ^ (-2 : ℝ)) *
            (|x 2| ^ (-(1 / 3 : ℝ)) * (1 + |x 2|) ^ (-2 : ℝ)) *
            (|x 3| ^ (-(1 / 3 : ℝ)) * (1 + |x 3|) ^ (-2 : ℝ))) := by ring
  have hrecomb1 : (∫ z : Fin 3 → ℝ, ∫ u : ℝ,
      (lcKernel (z 0) u (z 1) (z 2) : ℂ) * ψ₁ (ins 1 u z)) =
      ∫ x : Fin 4 → ℝ, (lcKernel (x 0) (x 1) (x 2) (x 3) : ℂ) * ψ₁ x := by
    rw [integral_fin_succ_split (1 : Fin 4) _ hint0]
    rfl
  rw [hrecomb1, integral_fin_succ_split (0 : Fin 4) _ hint0]
  -- Step 4: Evaluate the `x 0` integral using `integral_Ioi_ramp_mul_deriv 1`:
  refine integral_congr_ae (Eventually.of_forall (fun y => ?_))
  dsimp only
  have h1 := integral_Ioi_ramp_mul_deriv 1 (spatialRadius y) (sliceCoord φ 0 y)
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one,
    show (-1 : ℂ) ^ 2 = 1 by norm_num, one_mul] at h1
  have hslice_val : (sliceCoord φ 0 y) (spatialRadius y) =
      φ ![spatialRadius y, y 0, y 1, y 2] := by
    change φ (ins 0 (spatialRadius y) y) = _
    rw [coneVec_eq_ins]
  rw [hslice_val] at h1
  rw [← h1, div_eq_mul_inv, mul_comm, ← integral_const_mul,
    ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Eventually.of_forall (fun t => ?_))
  dsimp only
  have hderiv2 : ((derivCLM ℂ ℂ)^[2] (sliceCoord φ 0 y)) t = ψ₁ (ins 0 t y) := by
    simpa [ψ₁] using sliceCoord_deriv_iter φ 0 y 2 t
  have h0 : (ins 0 t y) 0 = t := rfl
  have h1' : (ins 0 t y) 1 = y 0 := rfl
  have h2' : (ins 0 t y) 2 = y 1 := rfl
  have h3' : (ins 0 t y) 3 = y 2 := rfl
  by_cases ht : spatialRadius y < t
  · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr ht), hderiv2]
    unfold lcKernel
    rw [h0, h1', h2', h3']
    unfold spatialRadius at ht ⊢
    rw [max_eq_left (by linarith [ht] : 0 ≤ t - Real.sqrt ((y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2)),
      Complex.ofReal_div]
    ring
  · rw [Set.indicator_of_notMem (by simpa [Set.mem_Ioi] using ht)]
    unfold lcKernel
    rw [h0, h1', h2', h3']
    unfold spatialRadius at ht
    rw [max_eq_right (by linarith [ht] : t - Real.sqrt ((y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2) ≤ 0),
      zero_div, Complex.ofReal_zero, zero_mul]

private lemma lineDerivOp_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : E) (φ : 𝓢(E, ℂ)) :
    ∂_{v} (∂_{u} φ) = ∂_{u} (∂_{v} φ) := by
  ext x
  have hev : ∀ (w : E) (z : E),
      (∂_{w} φ) z = (ContinuousLinearMap.apply ℝ ℂ w) (fderiv ℝ (⇑φ) z) := by
    intro w z
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    rfl
  have hfd : ∀ (w₁ w₂ : E),
      (∂_{w₂} (∂_{w₁} φ)) x = fderiv ℝ (fderiv ℝ (⇑φ)) x w₂ w₁ := by
    intro w₁ w₂
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    have hfun : (⇑(∂_{w₁} φ : 𝓢(E, ℂ)) : E → ℂ) =
        (ContinuousLinearMap.apply ℝ ℂ w₁) ∘ fderiv ℝ (⇑φ) :=
      funext (hev w₁)
    rw [hfun]
    have hdiff : DifferentiableAt ℝ (fderiv ℝ (⇑φ)) x :=
      ((φ.smooth 2).contDiffAt.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt
        (by norm_num)
    have hcomp := ((ContinuousLinearMap.apply ℝ ℂ w₁).hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv
    rw [hcomp]
    rfl
  rw [hfd u v, hfd v u]
  exact ((φ.smooth 2).contDiffAt.isSymmSndFDerivAt (by simp)).eq v u

private lemma lightConeWavePot_continuous : Continuous lightConeWavePot := by
  unfold lightConeWavePot
  fun_prop

private lemma lightConeWavePot_polyBounded : IsPolyBounded lightConeWavePot := by
  refine ⟨1, 1, zero_le_one, fun x => ?_⟩
  rw [lightConeWavePot, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), one_mul, pow_one]
  have h0 : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x 0
  have hmax : max (x 0 - Real.sqrt ((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2)) 0 ≤ ‖x‖ :=
    max_le (by linarith [le_abs_self (x 0), Real.sqrt_nonneg ((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2)])
      (norm_nonneg x)
  linarith [norm_nonneg x]

private lemma integral_Ioi_sub_mul_deriv (r : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    -(∫ t in Set.Ioi r, ((t - r : ℝ) : ℂ) * (derivCLM ℂ ℂ ψ) t) =
      ∫ t in Set.Ioi r, ψ t := by
  let F : ℝ → ℂ := fun t => ((t - r : ℝ) : ℂ) * ψ t
  let F' : ℝ → ℂ := fun t => ψ t + ((t - r : ℝ) : ℂ) * (derivCLM ℂ ℂ ψ) t
  have hderiv : ∀ t : ℝ, HasDerivAt F (F' t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => ((s - r : ℝ) : ℂ)) (1 : ℂ) t := by
      have hr : HasDerivAt (fun s : ℝ => s - r) (1 : ℝ) t := (hasDerivAt_id t).sub_const r
      exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hr).congr_deriv (by simp)
    have h2 : HasDerivAt (fun s : ℝ => ψ s) ((derivCLM ℂ ℂ ψ) t) t := by
      rw [derivCLM_apply]; exact ψ.hasDerivAt t
    simpa [F, F'] using h1.fun_mul h2
  have htop : Tendsto F atTop (nhds 0) := by
    obtain ⟨C, _, hbd⟩ := schwartz_bound_one_add ψ 2
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' ?_
      ((tendsto_const_nhds (x := C * (1 + |r|))).div_atTop tendsto_id)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_mul, Complex.norm_real,
      Real.norm_eq_abs]
    have htri : |t - r| ≤ (1 + |r|) * (1 + |t|) := by
      have := abs_sub t r; nlinarith [abs_nonneg t, abs_nonneg r]
    have h1 := hbd t; simp only [Real.norm_eq_abs] at h1
    have hmul : |t - r| * ‖ψ t‖ * t ≤ C * (1 + |r|) := by
      calc |t - r| * ‖ψ t‖ * t
          ≤ ((1 + |r|) * (1 + |t|)) * ‖ψ t‖ * (1 + |t|) := by
            have hle : t ≤ 1 + |t| := by linarith [le_abs_self t]
            gcongr
        _ = (1 + |r|) * ((1 + |t|) ^ 2 * ‖ψ t‖) := by ring
        _ ≤ (1 + |r|) * C := by gcongr
        _ = C * (1 + |r|) := mul_comm _ _
    exact (le_div_iff₀ ht).mpr hmul
  have hint_mul : IntegrableOn (fun t : ℝ => ((t - r : ℝ) : ℂ) * (derivCLM ℂ ℂ ψ) t)
      (Set.Ioi r) volume := by
    obtain ⟨C, _, hbd⟩ := schwartz_bound_one_add (derivCLM ℂ ℂ ψ) 3
    refine (integrable_rpow_neg_real_two.const_mul (C * (1 + |r|))).integrableOn.mono'
      (by fun_prop) (Eventually.of_forall (fun t => ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hp : 0 < 1 + |t| := by positivity
    have hrp : (1 + |t|) ^ (-2 : ℝ) = ((1 + |t|) ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (le_of_lt hp),
        Real.rpow_natCast]
    rw [hrp, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hp 2)]
    have htri : |t - r| ≤ (1 + |r|) * (1 + |t|) := by
      have := abs_sub t r; nlinarith [abs_nonneg t, abs_nonneg r]
    have h1 := hbd t; simp only [Real.norm_eq_abs] at h1
    calc |t - r| * ‖(derivCLM ℂ ℂ ψ) t‖ * (1 + |t|) ^ 2
        ≤ ((1 + |r|) * (1 + |t|)) * ‖(derivCLM ℂ ℂ ψ) t‖ * (1 + |t|) ^ 2 := by gcongr
      _ = (1 + |r|) * ((1 + |t|) ^ 3 * ‖(derivCLM ℂ ℂ ψ) t‖) := by ring
      _ ≤ (1 + |r|) * C := by gcongr
      _ = C * (1 + |r|) := mul_comm _ _
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto
    (f := F) (f' := F') (a := r) (m := 0)
    (hderiv r).continuousAt.continuousWithinAt
    (fun s _ => hderiv s) (ψ.integrable.integrableOn.add hint_mul) htop
  have hFr : F r = 0 := by simp [F]
  rw [hFr, sub_zero, integral_add ψ.integrable.integrableOn hint_mul] at hftc
  exact eq_of_sub_eq_zero (by linear_combination -hftc)

private lemma spatialRadius_ins_sq (j : Fin 3) (z : Fin 2 → ℝ) (t : ℝ) :
    ((ins j t z) 0) ^ 2 + ((ins j t z) 1) ^ 2 + ((ins j t z) 2) ^ 2 =
      t ^ 2 + (z 0) ^ 2 + (z 1) ^ 2 := by
  fin_cases j
  · change ((ins (0 : Fin 3) t z) 0) ^ 2 + ((ins (0 : Fin 3) t z) 1) ^ 2 +
        ((ins (0 : Fin 3) t z) 2) ^ 2 = _
    have h0 : ins (0 : Fin 3) t z 0 = t := rfl
    have h1 : ins (0 : Fin 3) t z 1 = z 0 := rfl
    have h2 : ins (0 : Fin 3) t z 2 = z 1 := rfl
    rw [h0, h1, h2]
  · change ((ins (1 : Fin 3) t z) 0) ^ 2 + ((ins (1 : Fin 3) t z) 1) ^ 2 +
        ((ins (1 : Fin 3) t z) 2) ^ 2 = _
    have h0 : ins (1 : Fin 3) t z 0 = z 0 := rfl
    have h1 : ins (1 : Fin 3) t z 1 = t := rfl
    have h2 : ins (1 : Fin 3) t z 2 = z 1 := rfl
    rw [h0, h1, h2]; ring
  · change ((ins (2 : Fin 3) t z) 0) ^ 2 + ((ins (2 : Fin 3) t z) 1) ^ 2 +
        ((ins (2 : Fin 3) t z) 2) ^ 2 = _
    have h0 : ins (2 : Fin 3) t z 0 = z 0 := rfl
    have h1 : ins (2 : Fin 3) t z 1 = z 1 := rfl
    have h2 : ins (2 : Fin 3) t z 2 = t := rfl
    rw [h0, h1, h2]; ring

private lemma spatialRadius_ins_eq (j : Fin 3) (z : Fin 2 → ℝ) (t : ℝ) :
    spatialRadius (ins j t z) = Real.sqrt (t ^ 2 + (z 0) ^ 2 + (z 1) ^ 2) := by
  unfold spatialRadius
  rw [spatialRadius_ins_sq]

private lemma spatialRadius_ins_continuous (j : Fin 3) (z : Fin 2 → ℝ) :
    Continuous (fun t : ℝ => spatialRadius (ins j t z)) := by
  have heq : (fun t : ℝ => spatialRadius (ins j t z)) =
      fun t => Real.sqrt (t ^ 2 + (z 0) ^ 2 + (z 1) ^ 2) := funext (spatialRadius_ins_eq j z)
  rw [heq]; fun_prop

private lemma spatialRadius_ins_hasDerivAt (j : Fin 3) (z : Fin 2 → ℝ) (hz : z 0 ≠ 0) (s : ℝ) :
    0 < spatialRadius (ins j s z) ∧
    HasDerivAt (fun t : ℝ => spatialRadius (ins j t z)) (s / spatialRadius (ins j s z)) s := by
  have hsum := spatialRadius_ins_sq j z
  have hpos_sq : 0 < ((ins j s z) 0) ^ 2 + ((ins j s z) 1) ^ 2 + ((ins j s z) 2) ^ 2 := by
    rw [hsum s]; nlinarith [sq_pos_of_ne_zero hz, sq_nonneg s, sq_nonneg (z 1)]
  refine ⟨Real.sqrt_pos.mpr hpos_sq, ?_⟩
  have heq : (fun t : ℝ => spatialRadius (ins j t z)) =
      fun t => Real.sqrt (t ^ 2 + (z 0) ^ 2 + (z 1) ^ 2) := funext (spatialRadius_ins_eq j z)
  rw [heq]
  have hsq : HasDerivAt (fun t : ℝ => t ^ 2 + (z 0) ^ 2 + (z 1) ^ 2) (2 * s) s := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s) s := by
      simpa using (hasDerivAt_id s).fun_pow 2
    exact (h1.add_const _).add_const _
  have hrt := hsq.sqrt (by rw [← hsum s]; exact ne_of_gt hpos_sq)
  refine hrt.congr_deriv ?_
  rw [← spatialRadius_ins_eq j z s]; ring

private lemma abs_coord_le_spatialRadius (y : Fin 3 → ℝ) (j : Fin 3) :
    |y j| ≤ spatialRadius y := by
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  fin_cases j
  · change (y 0) ^ 2 ≤ (y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2
    nlinarith [sq_nonneg (y 1), sq_nonneg (y 2)]
  · change (y 1) ^ 2 ≤ (y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2
    nlinarith [sq_nonneg (y 0), sq_nonneg (y 2)]
  · change (y 2) ^ 2 ≤ (y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2
    nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]

private lemma lightCone_div_integrable (φ : 𝓢(Fin 4 → ℝ, ℂ)) (j : Fin 3) :
    Integrable (fun y : Fin 3 → ℝ =>
      (((spatialRadius y)⁻¹ - (y j) ^ 2 / (spatialRadius y) ^ 3 : ℝ) : ℂ) *
          φ (ins 0 (spatialRadius y) y) +
        (((y j) ^ 2 / (spatialRadius y) ^ 2 : ℝ) : ℂ) *
          (∂_{e4 0} φ) (ins 0 (spatialRadius y) y) +
        ∫ t in Set.Ioi (spatialRadius y),
          (∂_{stdBasis j.succ} (∂_{stdBasis j.succ} φ)) (ins 0 t y)) volume := by
  set φ₀ : 𝓢(Fin 4 → ℝ, ℂ) := ∂_{e4 0} φ
  set φⱼⱼ : 𝓢(Fin 4 → ℝ, ℂ) := ∂_{stdBasis j.succ} (∂_{stdBasis j.succ} φ)
  have hcont_vec : Continuous (fun y : Fin 3 → ℝ => ins 0 (spatialRadius y) y) := by
    have heq : (fun y : Fin 3 → ℝ => ins 0 (spatialRadius y) y) =
        fun y => ![spatialRadius y, y 0, y 1, y 2] :=
      funext (fun y => (coneVec_eq_ins y).symm)
    rw [heq]
    refine continuous_pi (fun k => ?_)
    fin_cases k
    · unfold spatialRadius; fun_prop
    · exact continuous_apply 0
    · exact continuous_apply 1
    · exact continuous_apply 2
  have h1 : Integrable (fun y : Fin 3 → ℝ =>
      (((spatialRadius y)⁻¹ - (y j) ^ 2 / (spatialRadius y) ^ 3 : ℝ) : ℂ) *
        φ (ins 0 (spatialRadius y) y)) volume := by
    obtain ⟨C, _, hbd⟩ := schwartz_bound_one_add φ 6
    have hm : Measurable (fun y : Fin 3 → ℝ =>
        (((spatialRadius y)⁻¹ - (y j) ^ 2 / (spatialRadius y) ^ 3 : ℝ) : ℂ) *
          φ (ins 0 (spatialRadius y) y)) := by
      have hr : Measurable (fun y : Fin 3 → ℝ => spatialRadius y) :=
        Continuous.measurable (by unfold spatialRadius; fun_prop)
      exact ((hr.inv.sub (((measurable_pi_apply j).pow_const 2).div
        (hr.pow_const 3))).complex_ofReal).mul (φ.continuous.comp hcont_vec).measurable
    refine (integrable_inv_spatialRadius_decay.const_mul (2 * C)).mono'
      hm.aestronglyMeasurable (Eventually.of_forall (fun y => ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hcoef : |(spatialRadius y)⁻¹ - (y j) ^ 2 / (spatialRadius y) ^ 3| ≤
        2 * (spatialRadius y)⁻¹ := by
      by_cases hr : spatialRadius y = 0
      · simp [hr]
      · have hrp : 0 < spatialRadius y := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)
        have hsq : (y j) ^ 2 ≤ (spatialRadius y) ^ 2 := by
          have := abs_coord_le_spatialRadius y j; rw [← sq_abs]; nlinarith [abs_nonneg (y j)]
        have hle1 : (y j) ^ 2 / (spatialRadius y) ^ 3 ≤ (spatialRadius y)⁻¹ := by
          rw [div_le_iff₀ (pow_pos hrp 3)]
          calc (y j) ^ 2 ≤ (spatialRadius y) ^ 2 := hsq
            _ = (spatialRadius y)⁻¹ * (spatialRadius y) ^ 3 := by field_simp
        have hnn : 0 ≤ (y j) ^ 2 / (spatialRadius y) ^ 3 := by positivity
        rw [abs_le]; constructor <;> linarith [inv_nonneg.mpr (le_of_lt hrp)]
    have hdec : ‖φ (ins 0 (spatialRadius y) y)‖ ≤ C * (1 + ‖y‖) ^ (-6 : ℝ) := by
      have hp : 0 < 1 + ‖y‖ := by linarith [norm_nonneg y]
      have hrp : (1 + ‖y‖) ^ (-6 : ℝ) = ((1 + ‖y‖) ^ 6)⁻¹ := by
        rw [show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg (le_of_lt hp),
          Real.rpow_natCast]
      rw [hrp, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hp 6), mul_comm, ← coneVec_eq_ins]
      exact le_trans
        (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (by linarith [norm_le_coneVec y]) 6) (norm_nonneg _))
        (hbd _)
    calc |(spatialRadius y)⁻¹ - (y j) ^ 2 / (spatialRadius y) ^ 3| *
            ‖φ (ins 0 (spatialRadius y) y)‖
        ≤ (2 * (spatialRadius y)⁻¹) * (C * (1 + ‖y‖) ^ (-6 : ℝ)) :=
          mul_le_mul hcoef hdec (norm_nonneg _) (by unfold spatialRadius; positivity)
      _ = 2 * C * ((spatialRadius y)⁻¹ * (1 + ‖y‖) ^ (-6 : ℝ)) := by ring
  have h2 : Integrable (fun y : Fin 3 → ℝ =>
      (((y j) ^ 2 / (spatialRadius y) ^ 2 : ℝ) : ℂ) * φ₀ (ins 0 (spatialRadius y) y)) volume := by
    obtain ⟨C, _, hbd⟩ := schwartz_bound_one_add φ₀ 6
    have hm : Measurable (fun y : Fin 3 → ℝ =>
        (((y j) ^ 2 / (spatialRadius y) ^ 2 : ℝ) : ℂ) * φ₀ (ins 0 (spatialRadius y) y)) := by
      have hr : Measurable (fun y : Fin 3 → ℝ => spatialRadius y) :=
        Continuous.measurable (by unfold spatialRadius; fun_prop)
      exact ((((measurable_pi_apply j).pow_const 2).div (hr.pow_const 2)).complex_ofReal).mul
        (φ₀.continuous.comp hcont_vec).measurable
    refine (integrable_one_add_norm_neg_six_fin3.const_mul C).mono'
      hm.aestronglyMeasurable (Eventually.of_forall (fun y => ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hcoef : (y j) ^ 2 / (spatialRadius y) ^ 2 ≤ 1 := by
      by_cases hr : spatialRadius y = 0
      · simp [hr]
      · rw [div_le_one (sq_pos_of_ne_zero hr)]
        have := abs_coord_le_spatialRadius y j; rw [← sq_abs]; nlinarith [abs_nonneg (y j)]
    have hdec : ‖φ₀ (ins 0 (spatialRadius y) y)‖ ≤ C * (1 + ‖y‖) ^ (-6 : ℝ) := by
      have hp : 0 < 1 + ‖y‖ := by linarith [norm_nonneg y]
      have hrp : (1 + ‖y‖) ^ (-6 : ℝ) = ((1 + ‖y‖) ^ 6)⁻¹ := by
        rw [show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg (le_of_lt hp),
          Real.rpow_natCast]
      rw [hrp, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hp 6), mul_comm, ← coneVec_eq_ins]
      exact le_trans
        (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (by linarith [norm_le_coneVec y]) 6) (norm_nonneg _))
        (hbd _)
    calc (y j) ^ 2 / (spatialRadius y) ^ 2 * ‖φ₀ (ins 0 (spatialRadius y) y)‖
        ≤ 1 * (C * (1 + ‖y‖) ^ (-6 : ℝ)) :=
          mul_le_mul hcoef hdec (norm_nonneg _) zero_le_one
      _ = C * (1 + ‖y‖) ^ (-6 : ℝ) := one_mul _
  have h3 : Integrable (fun y : Fin 3 → ℝ =>
      ∫ t in Set.Ioi (spatialRadius y), φⱼⱼ (ins 0 t y)) volume := by
    have hshift : ∀ y : Fin 3 → ℝ,
        ∫ t in Set.Ioi (spatialRadius y), φⱼⱼ (ins 0 t y) =
          ∫ u in Set.Ioi (0 : ℝ), φⱼⱼ (ins 0 (spatialRadius y + u) y) := by
      intro y
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
        ← integral_add_left_eq_self (f := fun t => Set.indicator (Set.Ioi (spatialRadius y))
          (fun t => φⱼⱼ (ins 0 t y)) t) (spatialRadius y)]
      refine integral_congr_ae (Eventually.of_forall (fun u => ?_))
      dsimp only
      by_cases hu : 0 < u
      · rw [Set.indicator_of_mem
            (Set.mem_Ioi.mpr (by linarith : spatialRadius y < spatialRadius y + u)),
          Set.indicator_of_mem (Set.mem_Ioi.mpr hu)]
      · rw [Set.indicator_of_notMem (by simp [Set.mem_Ioi]; linarith),
          Set.indicator_of_notMem (by simpa [Set.mem_Ioi] using hu)]
    simp_rw [hshift]
    obtain ⟨C, _, hbd⟩ := schwartz_bound_one_add φⱼⱼ 8
    have hcont_2 : Continuous (fun p : (Fin 3 → ℝ) × ℝ =>
        φⱼⱼ (ins 0 (spatialRadius p.1 + p.2) p.1)) := by
      refine φⱼⱼ.continuous.comp (continuous_pi (fun k => ?_))
      fin_cases k
      · change Continuous (fun p : (Fin 3 → ℝ) × ℝ => spatialRadius p.1 + p.2)
        unfold spatialRadius; fun_prop
      · exact (continuous_apply 0).comp continuous_fst
      · exact (continuous_apply 1).comp continuous_fst
      · exact (continuous_apply 2).comp continuous_fst
    have hm : AEStronglyMeasurable (fun y : Fin 3 → ℝ =>
        ∫ u in Set.Ioi (0 : ℝ), φⱼⱼ (ins 0 (spatialRadius y + u) y)) volume :=
      hcont_2.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
    set M2 : ℝ := ∫ u in Set.Ioi (0 : ℝ), (1 + |u|) ^ (-2 : ℝ)
    refine (integrable_one_add_norm_neg_six_fin3.const_mul (C * M2)).mono' hm
      (Eventually.of_forall (fun y => ?_))
    have hr0 : 0 ≤ spatialRadius y := Real.sqrt_nonneg _
    calc ‖∫ u in Set.Ioi (0 : ℝ), φⱼⱼ (ins 0 (spatialRadius y + u) y)‖
        ≤ ∫ u in Set.Ioi (0 : ℝ), ‖φⱼⱼ (ins 0 (spatialRadius y + u) y)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ u in Set.Ioi (0 : ℝ), (C * (1 + ‖y‖) ^ (-6 : ℝ)) * (1 + |u|) ^ (-2 : ℝ) := by
          have hint_u : IntegrableOn (fun u : ℝ => ‖φⱼⱼ (ins 0 (spatialRadius y + u) y)‖)
              (Set.Ioi 0) volume :=
            ((schwartz_insertNth_integrable φⱼⱼ 0 y).comp_add_left
              (spatialRadius y)).norm.integrableOn
          refine integral_mono_ae hint_u
            (integrable_rpow_neg_real_two.integrableOn.const_mul _) ?_
          change ∀ᵐ u ∂volume.restrict (Set.Ioi 0),
            ‖φⱼⱼ (ins 0 (spatialRadius y + u) y)‖ ≤
              (C * (1 + ‖y‖) ^ (-6 : ℝ)) * (1 + |u|) ^ (-2 : ℝ)
          rw [ae_restrict_iff' measurableSet_Ioi]
          refine Eventually.of_forall (fun u hu => ?_)
          have hu0 : 0 < u := hu
          have hpy : 0 < 1 + ‖y‖ := by linarith [norm_nonneg y]
          have hpu : 0 < 1 + |u| := by positivity
          have hley : 1 + ‖y‖ ≤ 1 + ‖ins 0 (spatialRadius y + u) y‖ := by
            have hny : ‖y‖ ≤ ‖ins 0 (spatialRadius y + u) y‖ := by
              rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
              intro k
              have := norm_le_pi_norm (ins 0 (spatialRadius y + u) y) k.succ
              simpa [ins] using this
            linarith
          have hleu : 1 + |u| ≤ 1 + ‖ins 0 (spatialRadius y + u) y‖ := by
            have h0 := norm_le_pi_norm (ins 0 (spatialRadius y + u) y) 0
            simp only [ins, Fin.insertNth_apply_same, Real.norm_eq_abs] at h0
            rw [abs_of_pos hu0, abs_of_pos (by linarith : 0 < spatialRadius y + u)] at *
            linarith
          have hrpy : (1 + ‖y‖) ^ (-6 : ℝ) = ((1 + ‖y‖) ^ 6)⁻¹ := by
            rw [show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg (le_of_lt hpy),
              Real.rpow_natCast]
          have hrpu : (1 + |u|) ^ (-2 : ℝ) = ((1 + |u|) ^ 2)⁻¹ := by
            rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (le_of_lt hpu),
              Real.rpow_natCast]
          rw [hrpy, hrpu, mul_assoc, ← mul_inv, ← div_eq_mul_inv,
            le_div_iff₀ (mul_pos (pow_pos hpy 6) (pow_pos hpu 2))]
          calc ‖φⱼⱼ (ins 0 (spatialRadius y + u) y)‖ * ((1 + ‖y‖) ^ 6 * (1 + |u|) ^ 2)
              = ((1 + ‖y‖) ^ 6 * (1 + |u|) ^ 2) * ‖φⱼⱼ (ins 0 (spatialRadius y + u) y)‖ := by ring
            _ ≤ ((1 + ‖ins 0 (spatialRadius y + u) y‖) ^ 6 *
                  (1 + ‖ins 0 (spatialRadius y + u) y‖) ^ 2) *
                  ‖φⱼⱼ (ins 0 (spatialRadius y + u) y)‖ := by gcongr
            _ = (1 + ‖ins 0 (spatialRadius y + u) y‖) ^ 8 *
                  ‖φⱼⱼ (ins 0 (spatialRadius y + u) y)‖ := by ring
            _ ≤ C := hbd _
      _ = C * M2 * (1 + ‖y‖) ^ (-6 : ℝ) := by rw [integral_const_mul]; ring
  exact (h1.add h2).add h3

private lemma lightCone_div_zero_coord (φ : 𝓢(Fin 4 → ℝ, ℂ)) (j : Fin 3) :
    ∫ y : Fin 3 → ℝ,
      ((((spatialRadius y)⁻¹ - (y j) ^ 2 / (spatialRadius y) ^ 3 : ℝ) : ℂ) *
          φ (ins 0 (spatialRadius y) y) +
        (((y j) ^ 2 / (spatialRadius y) ^ 2 : ℝ) : ℂ) *
          (∂_{e4 0} φ) (ins 0 (spatialRadius y) y) +
        ∫ t in Set.Ioi (spatialRadius y),
          (∂_{stdBasis j.succ} (∂_{stdBasis j.succ} φ)) (ins 0 t y)) = 0 := by
  set φ₀ : 𝓢(Fin 4 → ℝ, ℂ) := ∂_{e4 0} φ
  set φⱼ : 𝓢(Fin 4 → ℝ, ℂ) := ∂_{stdBasis j.succ} φ
  set φ₀ⱼ : 𝓢(Fin 4 → ℝ, ℂ) := ∂_{e4 0} φⱼ
  set φⱼⱼ : 𝓢(Fin 4 → ℝ, ℂ) := ∂_{stdBasis j.succ} φⱼ
  let D : (Fin 3 → ℝ) → ℂ := fun y =>
    (((spatialRadius y)⁻¹ - (y j) ^ 2 / (spatialRadius y) ^ 3 : ℝ) : ℂ) *
        φ (ins 0 (spatialRadius y) y) +
      (((y j) ^ 2 / (spatialRadius y) ^ 2 : ℝ) : ℂ) *
        φ₀ (ins 0 (spatialRadius y) y) +
      ∫ t in Set.Ioi (spatialRadius y), φⱼⱼ (ins 0 t y)
  have hy_le_r : ∀ y : Fin 3 → ℝ, |y j| ≤ spatialRadius y := fun y =>
    abs_coord_le_spatialRadius y j
  have hD_int : Integrable D volume := lightCone_div_integrable φ j
  change ∫ y : Fin 3 → ℝ, D y = 0
  rw [integral_fin_succ_split j D hD_int]
  have hzero_ae : ∀ᵐ z : Fin 2 → ℝ ∂volume, ∫ s : ℝ, D (ins j s z) = 0 := by
    filter_upwards [ae_coord_ne_zero (0 : Fin 2)] with z hz0
    let r : ℝ → ℝ := fun s => spatialRadius (ins j s z)
    let W1 : ℝ → ℂ := fun s => ((s / r s : ℝ) : ℂ) * φ (ins 0 (r s) (ins j s z))
    let W2 : ℝ → ℂ := fun s => ∫ u in Set.Ioi (0 : ℝ), φⱼ (ins 0 (r s + u) (ins j s z))
    let W : ℝ → ℂ := fun s => W1 s + W2 s
    have hpath_eq : ∀ (u t : ℝ),
        ins 0 (r t + u) (ins j t z) =
          (ins 0 u (ins j 0 z) + (r t) • e4 0) + t • stdBasis j.succ := by
      intro u t; ext k
      refine Fin.cases ?_ ?_ k
      · simp [ins, e4, stdBasis]; ring
      · intro i
        by_cases hi : i = j
        · subst hi; simp [ins, e4, stdBasis]
        · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hi
          simp [ins, e4, stdBasis, Fin.succAbove_ne]
    have hpath : ∀ (u s : ℝ),
        HasDerivAt (fun t : ℝ => ins 0 (r t + u) (ins j t z))
          ((s / r s) • e4 0 + stdBasis j.succ) s := by
      intro u s
      have heq : (fun t : ℝ => ins 0 (r t + u) (ins j t z)) =
          fun t => (ins 0 u (ins j 0 z) + (r t) • e4 0) + t • stdBasis j.succ :=
        funext (hpath_eq u)
      rw [heq]
      have hr := (spatialRadius_ins_hasDerivAt j z hz0 s).2
      have h1 := (hr.smul_const (e4 0)).const_add (ins 0 u (ins j 0 z))
      have h2 : HasDerivAt (fun t : ℝ => t • stdBasis j.succ) (stdBasis j.succ) s := by
        simpa only [one_smul, id_eq] using (hasDerivAt_id s).smul_const (stdBasis j.succ)
      exact h1.add h2
    have hr_cont : Continuous r := spatialRadius_ins_continuous j z
    have hpath_cont : Continuous (fun p : ℝ × ℝ => ins 0 (r p.1 + p.2) (ins j p.1 z)) := by
      have heq : (fun p : ℝ × ℝ => ins 0 (r p.1 + p.2) (ins j p.1 z)) =
          fun p => (ins 0 p.2 (ins j 0 z) + (r p.1) • e4 0) + p.1 • stdBasis j.succ :=
        funext (fun p => hpath_eq p.2 p.1)
      rw [heq]
      refine (((continuous_insertNth_left 0 (ins j 0 z)).comp continuous_snd).add
        ((hr_cont.comp continuous_fst).smul continuous_const)).add
        (continuous_fst.smul continuous_const)
    have hpath0_cont : Continuous (fun s : ℝ => ins 0 (r s) (ins j s z)) := by
      have heq : (fun s : ℝ => ins 0 (r s) (ins j s z)) =
          fun s => ins 0 (r s + 0) (ins j s z) := funext (fun s => by simp)
      rw [heq]
      exact hpath_cont.comp (continuous_id.prodMk continuous_const)
    have hcomp_schwartz : ∀ (ψ : 𝓢(Fin 4 → ℝ, ℂ)) (u s : ℝ),
        HasDerivAt (fun t : ℝ => ψ (ins 0 (r t + u) (ins j t z)))
          (((s / r s : ℝ) : ℂ) * (∂_{e4 0} ψ) (ins 0 (r s + u) (ins j s z)) +
            (∂_{stdBasis j.succ} ψ) (ins 0 (r s + u) (ins j s z))) s := by
      intro ψ u s
      have hf := (ψ.hasFDerivAt (ins 0 (r s + u) (ins j s z))).comp_hasDerivAt s (hpath u s)
      refine hf.congr_deriv ?_
      rw [map_add, map_smul, SchwartzMap.lineDerivOp_apply_eq_fderiv,
        SchwartzMap.lineDerivOp_apply_eq_fderiv, Complex.real_smul]
    have hW1_deriv : ∀ s : ℝ,
        HasDerivAt W1
          ((((r s)⁻¹ - s ^ 2 / (r s) ^ 3 : ℝ) : ℂ) * φ (ins 0 (r s) (ins j s z)) +
            ((s ^ 2 / (r s) ^ 2 : ℝ) : ℂ) * φ₀ (ins 0 (r s) (ins j s z)) +
            ((s / r s : ℝ) : ℂ) * φⱼ (ins 0 (r s) (ins j s z))) s := by
      intro s
      have hrp := (spatialRadius_ins_hasDerivAt j z hz0 s).1
      have hrd := (spatialRadius_ins_hasDerivAt j z hz0 s).2
      have hdiv : HasDerivAt (fun t : ℝ => t / r t) ((r s)⁻¹ - s ^ 2 / (r s) ^ 3) s := by
        have hd := (hasDerivAt_id s).div hrd (ne_of_gt hrp)
        refine hd.congr_deriv ?_
        have hne : r s ≠ 0 := ne_of_gt hrp
        dsimp only [id_eq, r] at *
        field_simp
      have hdivC : HasDerivAt (fun t : ℝ => ((t / r t : ℝ) : ℂ))
          ((((r s)⁻¹ - s ^ 2 / (r s) ^ 3 : ℝ) : ℂ)) s :=
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hdiv).congr_deriv (by simp)
      have hφd : HasDerivAt (fun t : ℝ => φ (ins 0 (r t) (ins j t z)))
          (((s / r s : ℝ) : ℂ) * φ₀ (ins 0 (r s) (ins j s z)) +
            φⱼ (ins 0 (r s) (ins j s z))) s := by
        simpa only [add_zero] using hcomp_schwartz φ 0 s
      have hmul := hdivC.fun_mul hφd
      refine hmul.congr_deriv ?_
      push_cast; ring
    have hW2_deriv : ∀ s : ℝ,
        HasDerivAt W2
          (-(((s / r s : ℝ) : ℂ) * φⱼ (ins 0 (r s) (ins j s z))) +
            ∫ t in Set.Ioi (r s), φⱼⱼ (ins 0 t (ins j s z))) s := by
      intro s
      obtain ⟨C₀, _, hbd₀⟩ := schwartz_bound_one_add φ₀ⱼ 2
      obtain ⟨C₁, _, hbd₁⟩ := schwartz_bound_one_add φⱼⱼ 2
      let F : ℝ → ℝ → ℂ := fun t u => φⱼ (ins 0 (r t + u) (ins j t z))
      let F' : ℝ → ℝ → ℂ := fun t u =>
        ((t / r t : ℝ) : ℂ) * φ₀ⱼ (ins 0 (r t + u) (ins j t z)) +
          φⱼⱼ (ins 0 (r t + u) (ins j t z))
      have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (μ := volume.restrict (Set.Ioi (0 : ℝ))) (x₀ := s) (s := Metric.ball s 1)
        (F := F) (F' := F') (bound := fun u => (C₀ + C₁) * (1 + |u|) ^ (-2 : ℝ))
        (Metric.ball_mem_nhds s zero_lt_one)
        (Eventually.of_forall (fun t => by
          have hc : Continuous (F t) :=
            φⱼ.continuous.comp ((continuous_insertNth_left 0 (ins j t z)).comp
              (continuous_const.add continuous_id))
          exact hc.aestronglyMeasurable))
        (by
          exact ((schwartz_insertNth_integrable φⱼ 0 (ins j s z)).comp_add_left (r s)).integrableOn)
        (by
          have hc : Continuous (F' s) :=
            (continuous_const.mul (φ₀ⱼ.continuous.comp
              ((continuous_insertNth_left 0 (ins j s z)).comp
              (continuous_const.add continuous_id)))).add
            (φⱼⱼ.continuous.comp ((continuous_insertNth_left 0 (ins j s z)).comp
              (continuous_const.add continuous_id)))
          exact hc.aestronglyMeasurable)
        (by
          rw [ae_restrict_iff' measurableSet_Ioi]
          refine Eventually.of_forall (fun u hu t _ => ?_)
          have hu0 : 0 < u := hu
          have hrt : 0 < r t := (spatialRadius_ins_hasDerivAt j z hz0 t).1
          have hp : 0 < 1 + |u| := by positivity
          have hrp : (1 + |u|) ^ (-2 : ℝ) = ((1 + |u|) ^ 2)⁻¹ := by
            rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (le_of_lt hp),
              Real.rpow_natCast]
          have hle : 1 + |u| ≤ 1 + ‖ins 0 (r t + u) (ins j t z)‖ := by
            have h0 := norm_le_pi_norm (ins 0 (r t + u) (ins j t z)) 0
            simp only [ins, Fin.insertNth_apply_same, Real.norm_eq_abs] at h0
            rw [abs_of_pos hu0, abs_of_pos (by linarith : 0 < r t + u)] at *
            linarith
          have htr : |t / r t| ≤ 1 := by
            rw [abs_div, abs_of_pos hrt, div_le_one hrt]
            simpa [ins] using hy_le_r (ins j t z)
          have hb0 : ‖φ₀ⱼ (ins 0 (r t + u) (ins j t z))‖ ≤ C₀ * (1 + |u|) ^ (-2 : ℝ) := by
            rw [hrp, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hp 2)]
            calc ‖φ₀ⱼ (ins 0 (r t + u) (ins j t z))‖ * (1 + |u|) ^ 2
                = (1 + |u|) ^ 2 * ‖φ₀ⱼ (ins 0 (r t + u) (ins j t z))‖ := mul_comm _ _
              _ ≤ (1 + ‖ins 0 (r t + u) (ins j t z)‖) ^ 2 *
                    ‖φ₀ⱼ (ins 0 (r t + u) (ins j t z))‖ := by gcongr
              _ ≤ C₀ := hbd₀ _
          have hb1 : ‖φⱼⱼ (ins 0 (r t + u) (ins j t z))‖ ≤ C₁ * (1 + |u|) ^ (-2 : ℝ) := by
            rw [hrp, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hp 2)]
            calc ‖φⱼⱼ (ins 0 (r t + u) (ins j t z))‖ * (1 + |u|) ^ 2
                = (1 + |u|) ^ 2 * ‖φⱼⱼ (ins 0 (r t + u) (ins j t z))‖ := mul_comm _ _
              _ ≤ (1 + ‖ins 0 (r t + u) (ins j t z)‖) ^ 2 *
                    ‖φⱼⱼ (ins 0 (r t + u) (ins j t z))‖ := by gcongr
              _ ≤ C₁ := hbd₁ _
          calc ‖F' t u‖
              ≤ ‖((t / r t : ℝ) : ℂ) * φ₀ⱼ (ins 0 (r t + u) (ins j t z))‖ +
                  ‖φⱼⱼ (ins 0 (r t + u) (ins j t z))‖ := norm_add_le _ _
            _ = |t / r t| * ‖φ₀ⱼ (ins 0 (r t + u) (ins j t z))‖ +
                  ‖φⱼⱼ (ins 0 (r t + u) (ins j t z))‖ := by
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            _ ≤ 1 * (C₀ * (1 + |u|) ^ (-2 : ℝ)) + C₁ * (1 + |u|) ^ (-2 : ℝ) := by
                gcongr
            _ = (C₀ + C₁) * (1 + |u|) ^ (-2 : ℝ) := by ring)
        (integrable_rpow_neg_real_two.integrableOn.const_mul (C₀ + C₁))
        (Eventually.of_forall (fun u t _ => hcomp_schwartz φⱼ u t))
      refine hdom.2.congr_deriv ?_
      have hshift_fn : ∀ (ψ : 𝓢(Fin 4 → ℝ, ℂ)),
          ∫ u in Set.Ioi (0 : ℝ), ψ (ins 0 (r s + u) (ins j s z)) =
            ∫ t in Set.Ioi (r s), ψ (ins 0 t (ins j s z)) := by
        intro ψ
        rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
          ← integral_add_left_eq_self (f := fun t => Set.indicator (Set.Ioi (r s))
            (fun t => ψ (ins 0 t (ins j s z))) t) (r s)]
        refine integral_congr_ae (Eventually.of_forall (fun u => ?_))
        dsimp only
        by_cases hu : 0 < u
        · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hu),
            Set.indicator_of_mem (Set.mem_Ioi.mpr (by linarith : r s < r s + u))]
        · rw [Set.indicator_of_notMem (by simpa [Set.mem_Ioi] using hu),
            Set.indicator_of_notMem (by simp [Set.mem_Ioi]; linarith)]
      have hint_a : IntegrableOn (fun u : ℝ =>
          ((s / r s : ℝ) : ℂ) * φ₀ⱼ (ins 0 (r s + u) (ins j s z))) (Set.Ioi 0) volume :=
        (((schwartz_insertNth_integrable φ₀ⱼ 0 (ins j s z)).comp_add_left (r s)).const_mul
          _).integrableOn
      have hint_b : IntegrableOn (fun u : ℝ => φⱼⱼ (ins 0 (r s + u) (ins j s z)))
          (Set.Ioi 0) volume :=
        ((schwartz_insertNth_integrable φⱼⱼ 0 (ins j s z)).comp_add_left (r s)).integrableOn
      dsimp only [F']
      rw [integral_add hint_a hint_b, integral_const_mul, hshift_fn φ₀ⱼ, hshift_fn φⱼⱼ]
      have hftc := integral_Ioi_of_hasDerivAt_of_tendsto
        (f := fun t => φⱼ (ins 0 t (ins j s z)))
        (f' := fun t => φ₀ⱼ (ins 0 t (ins j s z))) (a := r s) (m := 0)
        (φⱼ.continuous.comp (continuous_insertNth_left 0 (ins j s z))).continuousWithinAt
        (fun t _ => hasDerivAt_insertNth_schwartz φⱼ 0 (ins j s z) t)
        (schwartz_insertNth_integrable φ₀ⱼ 0 (ins j s z)).integrableOn
        (schwartz_insertNth_tendsto_zero φⱼ 0 (ins j s z)).1
      rw [hftc, zero_sub]; ring
    have hW_deriv : ∀ s : ℝ, HasDerivAt W (D (ins j s z)) s := by
      intro s
      refine ((hW1_deriv s).add (hW2_deriv s)).congr_deriv ?_
      dsimp only [D, r]
      simp only [ins, Fin.insertNth_apply_same]
      ring
    have hcoord_s : ∀ (t0 s : ℝ), |s| ≤ ‖ins 0 t0 (ins j s z)‖ := fun t0 s => by
      have h := norm_le_pi_norm (ins 0 t0 (ins j s z)) j.succ
      have heq : (ins 0 t0 (ins j s z)) j.succ = s := by
        change Fin.insertNth (α := fun _ => ℝ) 0 t0 (ins j s z) (Fin.succAbove 0 j) = s
        rw [Fin.insertNth_apply_succAbove, ins, Fin.insertNth_apply_same]
      rw [heq, Real.norm_eq_abs] at h
      exact h
    have hW_top : Tendsto W atTop (nhds 0) := by
      have hW1_top : Tendsto W1 atTop (nhds 0) := by
        obtain ⟨C, _, hbd⟩ := φ.decay 1 0
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := C)).div_atTop tendsto_id)
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_mul, Complex.norm_real,
          Real.norm_eq_abs]
        have hrpos := (spatialRadius_ins_hasDerivAt j z hz0 s).1
        have htr : |s / r s| ≤ 1 := by
          rw [abs_div, abs_of_pos hrpos, div_le_one hrpos]
          simpa [ins] using hy_le_r (ins j s z)
        have hle : s ≤ ‖ins 0 (r s) (ins j s z)‖ := by
          simpa [abs_of_pos hs] using hcoord_s (r s) s
        have h1 := hbd (ins 0 (r s) (ins j s z))
        rw [pow_one, norm_iteratedFDeriv_zero] at h1
        dsimp only [id_eq]
        rw [le_div_iff₀ hs]
        calc |s / r s| * ‖φ (ins 0 (r s) (ins j s z))‖ * s
            = |s / r s| * (s * ‖φ (ins 0 (r s) (ins j s z))‖) := by ring
          _ ≤ 1 * (‖ins 0 (r s) (ins j s z)‖ * ‖φ (ins 0 (r s) (ins j s z))‖) :=
              mul_le_mul htr (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
                (by positivity) zero_le_one
          _ ≤ C := by linarith
      have hW2_top : Tendsto W2 atTop (nhds 0) := by
        obtain ⟨C, _, hbd⟩ := schwartz_bound_one_add φⱼ 3
        set M2 : ℝ := ∫ u in Set.Ioi (0 : ℝ), (1 + |u|) ^ (-2 : ℝ)
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := C * M2)).div_atTop tendsto_id)
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        have hrs : 0 < r s := (spatialRadius_ins_hasDerivAt j z hz0 s).1
        calc ‖W2 s‖
            ≤ ∫ u in Set.Ioi (0 : ℝ), ‖φⱼ (ins 0 (r s + u) (ins j s z))‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ u in Set.Ioi (0 : ℝ), (C / s) * (1 + |u|) ^ (-2 : ℝ) := by
              have hint_u : IntegrableOn (fun u : ℝ => ‖φⱼ (ins 0 (r s + u) (ins j s z))‖)
                  (Set.Ioi 0) volume :=
                ((schwartz_insertNth_integrable φⱼ 0 (ins j s z)).comp_add_left
                  (r s)).norm.integrableOn
              refine integral_mono_ae hint_u
                (integrable_rpow_neg_real_two.integrableOn.const_mul _) ?_
              change ∀ᵐ u ∂volume.restrict (Set.Ioi 0),
                ‖φⱼ (ins 0 (r s + u) (ins j s z))‖ ≤ (C / s) * (1 + |u|) ^ (-2 : ℝ)
              rw [ae_restrict_iff' measurableSet_Ioi]
              refine Eventually.of_forall (fun u hu => ?_)
              have hu0 : 0 < u := hu
              have hpu : 0 < 1 + |u| := by positivity
              have hrpu : (1 + |u|) ^ (-2 : ℝ) = ((1 + |u|) ^ 2)⁻¹ := by
                rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (le_of_lt hpu),
                  Real.rpow_natCast]
              have hles : s ≤ 1 + ‖ins 0 (r s + u) (ins j s z)‖ := by
                have h := hcoord_s (r s + u) s; rw [abs_of_pos hs] at h; linarith
              have hleu : 1 + |u| ≤ 1 + ‖ins 0 (r s + u) (ins j s z)‖ := by
                have h0 := norm_le_pi_norm (ins 0 (r s + u) (ins j s z)) 0
                simp only [ins, Fin.insertNth_apply_same, Real.norm_eq_abs] at h0
                rw [abs_of_pos hu0, abs_of_pos (by linarith : 0 < r s + u)] at *
                linarith
              rw [hrpu, div_eq_mul_inv, mul_assoc, ← mul_inv, ← div_eq_mul_inv,
                le_div_iff₀ (mul_pos hs (pow_pos hpu 2))]
              calc ‖φⱼ (ins 0 (r s + u) (ins j s z))‖ * (s * (1 + |u|) ^ 2)
                  = (s * (1 + |u|) ^ 2) * ‖φⱼ (ins 0 (r s + u) (ins j s z))‖ := by ring
                _ ≤ ((1 + ‖ins 0 (r s + u) (ins j s z)‖) *
                      (1 + ‖ins 0 (r s + u) (ins j s z)‖) ^ 2) *
                      ‖φⱼ (ins 0 (r s + u) (ins j s z))‖ := by gcongr
                _ = (1 + ‖ins 0 (r s + u) (ins j s z)‖) ^ 3 *
                      ‖φⱼ (ins 0 (r s + u) (ins j s z))‖ := by ring
                _ ≤ C := hbd _
          _ = C * M2 / s := by rw [integral_const_mul]; ring
      simpa using hW1_top.add hW2_top
    have hW_bot : Tendsto W atBot (nhds 0) := by
      have hW1_bot : Tendsto W1 atBot (nhds 0) := by
        obtain ⟨C, _, hbd⟩ := φ.decay 1 0
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero_norm' ?_
          ((tendsto_const_nhds (x := C)).div_atTop tendsto_neg_atBot_atTop)
        filter_upwards [eventually_lt_atBot (0 : ℝ)] with s hs
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_mul, Complex.norm_real,
          Real.norm_eq_abs]
        have hrpos := (spatialRadius_ins_hasDerivAt j z hz0 s).1
        have htr : |s / r s| ≤ 1 := by
          rw [abs_div, abs_of_pos hrpos, div_le_one hrpos]
          simpa [ins] using hy_le_r (ins j s z)
        have hle : -s ≤ ‖ins 0 (r s) (ins j s z)‖ := by
          simpa [abs_of_neg hs] using hcoord_s (r s) s
        have h1 := hbd (ins 0 (r s) (ins j s z))
        rw [pow_one, norm_iteratedFDeriv_zero] at h1
        rw [le_div_iff₀ (neg_pos.mpr hs)]
        calc |s / r s| * ‖φ (ins 0 (r s) (ins j s z))‖ * (-s)
            = |s / r s| * ((-s) * ‖φ (ins 0 (r s) (ins j s z))‖) := by ring
          _ ≤ 1 * (‖ins 0 (r s) (ins j s z)‖ * ‖φ (ins 0 (r s) (ins j s z))‖) :=
              mul_le_mul htr (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
                (mul_nonneg (neg_nonneg.mpr (le_of_lt hs)) (norm_nonneg _)) zero_le_one
          _ ≤ C := by linarith
      have hW2_bot : Tendsto W2 atBot (nhds 0) := by
        obtain ⟨C, _, hbd⟩ := schwartz_bound_one_add φⱼ 3
        set M2 : ℝ := ∫ u in Set.Ioi (0 : ℝ), (1 + |u|) ^ (-2 : ℝ)
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero_norm' ?_
          ((tendsto_const_nhds (x := C * M2)).div_atTop tendsto_neg_atBot_atTop)
        filter_upwards [eventually_lt_atBot (0 : ℝ)] with s hs
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        have hrs : 0 < r s := (spatialRadius_ins_hasDerivAt j z hz0 s).1
        calc ‖W2 s‖
            ≤ ∫ u in Set.Ioi (0 : ℝ), ‖φⱼ (ins 0 (r s + u) (ins j s z))‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ u in Set.Ioi (0 : ℝ), (C / (-s)) * (1 + |u|) ^ (-2 : ℝ) := by
              have hint_u : IntegrableOn (fun u : ℝ => ‖φⱼ (ins 0 (r s + u) (ins j s z))‖)
                  (Set.Ioi 0) volume :=
                ((schwartz_insertNth_integrable φⱼ 0 (ins j s z)).comp_add_left
                  (r s)).norm.integrableOn
              refine integral_mono_ae hint_u
                (integrable_rpow_neg_real_two.integrableOn.const_mul _) ?_
              change ∀ᵐ u ∂volume.restrict (Set.Ioi 0),
                ‖φⱼ (ins 0 (r s + u) (ins j s z))‖ ≤ (C / (-s)) * (1 + |u|) ^ (-2 : ℝ)
              rw [ae_restrict_iff' measurableSet_Ioi]
              refine Eventually.of_forall (fun u hu => ?_)
              have hu0 : 0 < u := hu
              have hpu : 0 < 1 + |u| := by positivity
              have hrpu : (1 + |u|) ^ (-2 : ℝ) = ((1 + |u|) ^ 2)⁻¹ := by
                rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (le_of_lt hpu),
                  Real.rpow_natCast]
              have hles : -s ≤ 1 + ‖ins 0 (r s + u) (ins j s z)‖ := by
                have h := hcoord_s (r s + u) s; rw [abs_of_neg hs] at h; linarith
              have hleu : 1 + |u| ≤ 1 + ‖ins 0 (r s + u) (ins j s z)‖ := by
                have h0 := norm_le_pi_norm (ins 0 (r s + u) (ins j s z)) 0
                simp only [ins, Fin.insertNth_apply_same, Real.norm_eq_abs] at h0
                rw [abs_of_pos hu0, abs_of_pos (by linarith : 0 < r s + u)] at *
                linarith
              rw [hrpu, div_eq_mul_inv, mul_assoc, ← mul_inv, ← div_eq_mul_inv,
                le_div_iff₀ (mul_pos (neg_pos.mpr hs) (pow_pos hpu 2))]
              calc ‖φⱼ (ins 0 (r s + u) (ins j s z))‖ * ((-s) * (1 + |u|) ^ 2)
                  = ((-s) * (1 + |u|) ^ 2) * ‖φⱼ (ins 0 (r s + u) (ins j s z))‖ := by ring
                _ ≤ ((1 + ‖ins 0 (r s + u) (ins j s z)‖) *
                      (1 + ‖ins 0 (r s + u) (ins j s z)‖) ^ 2) *
                      ‖φⱼ (ins 0 (r s + u) (ins j s z))‖ := by gcongr
                _ = (1 + ‖ins 0 (r s + u) (ins j s z)‖) ^ 3 *
                      ‖φⱼ (ins 0 (r s + u) (ins j s z))‖ := by ring
                _ ≤ C := hbd _
          _ = C * M2 / (-s) := by rw [integral_const_mul]; ring
      simpa using hW1_bot.add hW2_bot
    have hDs_int : Integrable (fun s : ℝ => D (ins j s z)) volume := by
      have hr_lb : ∀ s : ℝ, |z 0| ≤ r s := by
        intro s
        rw [← Real.sqrt_sq_eq_abs, show r s = Real.sqrt (s ^ 2 + (z 0) ^ 2 + (z 1) ^ 2) from
          spatialRadius_ins_eq j z s]
        refine Real.sqrt_le_sqrt ?_
        nlinarith [sq_nonneg s, sq_nonneg (z 1)]
      have h1 : Integrable (fun s : ℝ =>
          (((r s)⁻¹ - s ^ 2 / (r s) ^ 3 : ℝ) : ℂ) * φ (ins 0 (r s) (ins j s z))) volume := by
        obtain ⟨C, _, hbd⟩ := schwartz_bound_one_add φ 2
        refine (integrable_rpow_neg_real_two.const_mul (2 * |z 0|⁻¹ * C)).mono'
          (by
            have hc1 : Continuous (fun s : ℝ => (r s)⁻¹ - s ^ 2 / (r s) ^ 3) :=
              (hr_cont.inv₀ (fun s => ne_of_gt (spatialRadius_ins_hasDerivAt j z hz0 s).1)).sub
                ((continuous_id.pow 2).div (hr_cont.pow 3)
                  (fun s => pow_ne_zero 3 (ne_of_gt (spatialRadius_ins_hasDerivAt j z hz0 s).1)))
            exact ((Complex.continuous_ofReal.comp hc1).mul
              (φ.continuous.comp hpath0_cont)).aestronglyMeasurable)
          (Eventually.of_forall (fun s => ?_))
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hrpos := (spatialRadius_ins_hasDerivAt j z hz0 s).1
        have hcoef : |(r s)⁻¹ - s ^ 2 / (r s) ^ 3| ≤ 2 * |z 0|⁻¹ := by
          have hsq : s ^ 2 ≤ (r s) ^ 2 := by
            have := hy_le_r (ins j s z); simp only [ins, Fin.insertNth_apply_same] at this
            rw [← sq_abs]; nlinarith [abs_nonneg s]
          have hle1 : s ^ 2 / (r s) ^ 3 ≤ (r s)⁻¹ := by
            rw [div_le_iff₀ (pow_pos hrpos 3)]
            calc s ^ 2 ≤ (r s) ^ 2 := hsq
              _ = (r s)⁻¹ * (r s) ^ 3 := by field_simp
          have hle2 : (r s)⁻¹ ≤ |z 0|⁻¹ := inv_anti₀ (abs_pos.mpr hz0) (hr_lb s)
          have hnn : 0 ≤ s ^ 2 / (r s) ^ 3 := by positivity
          rw [abs_le]; constructor <;> linarith [inv_nonneg.mpr (le_of_lt hrpos)]
        have hdec : ‖φ (ins 0 (r s) (ins j s z))‖ ≤ C * (1 + |s|) ^ (-2 : ℝ) := by
          have hp : 0 < 1 + |s| := by positivity
          have hrp : (1 + |s|) ^ (-2 : ℝ) = ((1 + |s|) ^ 2)⁻¹ := by
            rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (le_of_lt hp),
              Real.rpow_natCast]
          rw [hrp, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hp 2)]
          have hle : 1 + |s| ≤ 1 + ‖ins 0 (r s) (ins j s z)‖ := by
            linarith [hcoord_s (r s) s]
          calc ‖φ (ins 0 (r s) (ins j s z))‖ * (1 + |s|) ^ 2
              = (1 + |s|) ^ 2 * ‖φ (ins 0 (r s) (ins j s z))‖ := mul_comm _ _
            _ ≤ (1 + ‖ins 0 (r s) (ins j s z)‖) ^ 2 * ‖φ (ins 0 (r s) (ins j s z))‖ := by gcongr
            _ ≤ C := hbd _
        calc |(r s)⁻¹ - s ^ 2 / (r s) ^ 3| * ‖φ (ins 0 (r s) (ins j s z))‖
            ≤ (2 * |z 0|⁻¹) * (C * (1 + |s|) ^ (-2 : ℝ)) :=
              mul_le_mul hcoef hdec (norm_nonneg _) (by positivity)
          _ = 2 * |z 0|⁻¹ * C * (1 + |s|) ^ (-2 : ℝ) := by ring
      have h2 : Integrable (fun s : ℝ =>
          ((s ^ 2 / (r s) ^ 2 : ℝ) : ℂ) * φ₀ (ins 0 (r s) (ins j s z))) volume := by
        obtain ⟨C, _, hbd⟩ := schwartz_bound_one_add φ₀ 2
        refine (integrable_rpow_neg_real_two.const_mul C).mono'
          (by
            have hc1 : Continuous (fun s : ℝ => s ^ 2 / (r s) ^ 2) :=
              (continuous_id.pow 2).div (hr_cont.pow 2)
                (fun s => pow_ne_zero 2 (ne_of_gt (spatialRadius_ins_hasDerivAt j z hz0 s).1))
            exact ((Complex.continuous_ofReal.comp hc1).mul
              (φ₀.continuous.comp hpath0_cont)).aestronglyMeasurable)
          (Eventually.of_forall (fun s => ?_))
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hrpos := (spatialRadius_ins_hasDerivAt j z hz0 s).1
        have hcoef : s ^ 2 / (r s) ^ 2 ≤ 1 := by
          rw [div_le_one (pow_pos hrpos 2)]
          have := hy_le_r (ins j s z); simp only [ins, Fin.insertNth_apply_same] at this
          rw [← sq_abs]; nlinarith [abs_nonneg s]
        have hdec : ‖φ₀ (ins 0 (r s) (ins j s z))‖ ≤ C * (1 + |s|) ^ (-2 : ℝ) := by
          have hp : 0 < 1 + |s| := by positivity
          have hrp : (1 + |s|) ^ (-2 : ℝ) = ((1 + |s|) ^ 2)⁻¹ := by
            rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (le_of_lt hp),
              Real.rpow_natCast]
          rw [hrp, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hp 2)]
          have hle : 1 + |s| ≤ 1 + ‖ins 0 (r s) (ins j s z)‖ := by
            linarith [hcoord_s (r s) s]
          calc ‖φ₀ (ins 0 (r s) (ins j s z))‖ * (1 + |s|) ^ 2
              = (1 + |s|) ^ 2 * ‖φ₀ (ins 0 (r s) (ins j s z))‖ := mul_comm _ _
            _ ≤ (1 + ‖ins 0 (r s) (ins j s z)‖) ^ 2 * ‖φ₀ (ins 0 (r s) (ins j s z))‖ := by gcongr
            _ ≤ C := hbd _
        calc s ^ 2 / (r s) ^ 2 * ‖φ₀ (ins 0 (r s) (ins j s z))‖
            ≤ 1 * (C * (1 + |s|) ^ (-2 : ℝ)) := mul_le_mul hcoef hdec (norm_nonneg _) zero_le_one
          _ = C * (1 + |s|) ^ (-2 : ℝ) := one_mul _
      have h3 : Integrable
          (fun s : ℝ => ∫ t in Set.Ioi (r s), φⱼⱼ (ins 0 t (ins j s z))) volume := by
        have hsh : ∀ s : ℝ, ∫ t in Set.Ioi (r s), φⱼⱼ (ins 0 t (ins j s z)) =
            ∫ u in Set.Ioi (0 : ℝ), φⱼⱼ (ins 0 (r s + u) (ins j s z)) := by
          intro s
          rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
            ← integral_add_left_eq_self (f := fun t => Set.indicator (Set.Ioi (r s))
              (fun t => φⱼⱼ (ins 0 t (ins j s z))) t) (r s)]
          refine integral_congr_ae (Eventually.of_forall (fun u => ?_))
          dsimp only
          by_cases hu : 0 < u
          · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr (by linarith : r s < r s + u)),
              Set.indicator_of_mem (Set.mem_Ioi.mpr hu)]
          · rw [Set.indicator_of_notMem (by simp [Set.mem_Ioi]; linarith),
              Set.indicator_of_notMem (by simpa [Set.mem_Ioi] using hu)]
        simp_rw [hsh]
        obtain ⟨C, _, hbd⟩ := schwartz_bound_one_add φⱼⱼ 4
        set M2 : ℝ := ∫ u in Set.Ioi (0 : ℝ), (1 + |u|) ^ (-2 : ℝ)
        have hsm_p : StronglyMeasurable (fun p : ℝ × ℝ =>
            φⱼⱼ (ins 0 (r p.1 + p.2) (ins j p.1 z))) :=
          (φⱼⱼ.continuous.comp hpath_cont).stronglyMeasurable
        refine (integrable_rpow_neg_real_two.const_mul (C * M2)).mono'
          hsm_p.integral_prod_right.aestronglyMeasurable
          (Eventually.of_forall (fun s => ?_))
        have hrs : 0 < r s := (spatialRadius_ins_hasDerivAt j z hz0 s).1
        calc ‖∫ u in Set.Ioi (0 : ℝ), φⱼⱼ (ins 0 (r s + u) (ins j s z))‖
            ≤ ∫ u in Set.Ioi (0 : ℝ), ‖φⱼⱼ (ins 0 (r s + u) (ins j s z))‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ u in Set.Ioi (0 : ℝ), (C * (1 + |s|) ^ (-2 : ℝ)) * (1 + |u|) ^ (-2 : ℝ) := by
              have hint_u : IntegrableOn (fun u : ℝ => ‖φⱼⱼ (ins 0 (r s + u) (ins j s z))‖)
                  (Set.Ioi 0) volume :=
                ((schwartz_insertNth_integrable φⱼⱼ 0 (ins j s z)).comp_add_left
                  (r s)).norm.integrableOn
              refine integral_mono_ae hint_u
                (integrable_rpow_neg_real_two.integrableOn.const_mul _) ?_
              change ∀ᵐ u ∂volume.restrict (Set.Ioi 0),
                ‖φⱼⱼ (ins 0 (r s + u) (ins j s z))‖ ≤
                  (C * (1 + |s|) ^ (-2 : ℝ)) * (1 + |u|) ^ (-2 : ℝ)
              rw [ae_restrict_iff' measurableSet_Ioi]
              refine Eventually.of_forall (fun u hu => ?_)
              have hu0 : 0 < u := hu
              have hps : 0 < 1 + |s| := by positivity
              have hpu : 0 < 1 + |u| := by positivity
              have hrps : (1 + |s|) ^ (-2 : ℝ) = ((1 + |s|) ^ 2)⁻¹ := by
                rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (le_of_lt hps),
                  Real.rpow_natCast]
              have hrpu : (1 + |u|) ^ (-2 : ℝ) = ((1 + |u|) ^ 2)⁻¹ := by
                rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (le_of_lt hpu),
                  Real.rpow_natCast]
              have hles : 1 + |s| ≤ 1 + ‖ins 0 (r s + u) (ins j s z)‖ := by
                linarith [hcoord_s (r s + u) s]
              have hleu : 1 + |u| ≤ 1 + ‖ins 0 (r s + u) (ins j s z)‖ := by
                have h0 := norm_le_pi_norm (ins 0 (r s + u) (ins j s z)) 0
                simp only [ins, Fin.insertNth_apply_same, Real.norm_eq_abs] at h0
                rw [abs_of_pos hu0, abs_of_pos (by linarith : 0 < r s + u)] at *
                linarith
              rw [hrps, hrpu, mul_assoc, ← mul_inv, ← div_eq_mul_inv,
                le_div_iff₀ (mul_pos (pow_pos hps 2) (pow_pos hpu 2))]
              calc ‖φⱼⱼ (ins 0 (r s + u) (ins j s z))‖ * ((1 + |s|) ^ 2 * (1 + |u|) ^ 2)
                  = ((1 + |s|) ^ 2 * (1 + |u|) ^ 2) * ‖φⱼⱼ (ins 0 (r s + u) (ins j s z))‖ := by
                    ring
                _ ≤ ((1 + ‖ins 0 (r s + u) (ins j s z)‖) ^ 2 *
                      (1 + ‖ins 0 (r s + u) (ins j s z)‖) ^ 2) *
                      ‖φⱼⱼ (ins 0 (r s + u) (ins j s z))‖ := by gcongr
                _ = (1 + ‖ins 0 (r s + u) (ins j s z)‖) ^ 4 *
                      ‖φⱼⱼ (ins 0 (r s + u) (ins j s z))‖ := by ring
                _ ≤ C := hbd _
          _ = C * M2 * (1 + |s|) ^ (-2 : ℝ) := by rw [integral_const_mul]; ring
      have heqD : (fun s : ℝ => D (ins j s z)) =
          fun s => (((r s)⁻¹ - s ^ 2 / (r s) ^ 3 : ℝ) : ℂ) * φ (ins 0 (r s) (ins j s z)) +
            ((s ^ 2 / (r s) ^ 2 : ℝ) : ℂ) * φ₀ (ins 0 (r s) (ins j s z)) +
            ∫ t in Set.Ioi (r s), φⱼⱼ (ins 0 t (ins j s z)) := by
        funext s; simp only [D, r, ins, Fin.insertNth_apply_same]
      rw [heqD]; exact (h1.add h2).add h3
    have hsplit := integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hDs_int
    rw [Set.compl_Ioi] at hsplit
    have hpos_ftc := integral_Ioi_of_hasDerivAt_of_tendsto
      (f := W) (f' := fun s => D (ins j s z)) (a := 0) (m := 0)
      (hW_deriv 0).continuousAt.continuousWithinAt
      (fun s _ => hW_deriv s) hDs_int.integrableOn hW_top
    have hneg_ftc := integral_Iic_of_hasDerivAt_of_tendsto
      (f := W) (f' := fun s => D (ins j s z)) (a := 0) (m := 0)
      (hW_deriv 0).continuousAt.continuousWithinAt
      (fun s _ => hW_deriv s) hDs_int.integrableOn hW_bot
    rw [← hsplit, hpos_ftc, hneg_ftc]; ring
  rw [integral_congr_ae hzero_ae, integral_zero]

private lemma lightConeWavePot_pde (T : 𝓢'(Fin 4 → ℝ, ℂ)) (hT : IsLightConeDist T)
    (φ : 𝓢(Fin 4 → ℝ, ℂ)) :
    T φ = -(∫ x : Fin 4 → ℝ,
      lightConeWavePot x *
        (partialDerivOp ![3, 0, 0, 0] φ x -
         partialDerivOp ![1, 2, 0, 0] φ x -
         partialDerivOp ![1, 0, 2, 0] φ x -
         partialDerivOp ![1, 0, 0, 2] φ x)) := by
  set Q : 𝓢(Fin 4 → ℝ, ℂ) :=
    ∂_{e4 0} (∂_{e4 0} φ) -
    ∂_{e4 1} (∂_{e4 1} φ) -
    ∂_{e4 2} (∂_{e4 2} φ) -
    ∂_{e4 3} (∂_{e4 3} φ)
  have hP_eq : ∀ x : Fin 4 → ℝ,
      partialDerivOp ![3, 0, 0, 0] φ x -
      partialDerivOp ![1, 2, 0, 0] φ x -
      partialDerivOp ![1, 0, 2, 0] φ x -
      partialDerivOp ![1, 0, 0, 2] φ x = (∂_{e4 0} Q) x := by
    have h1 : partialDerivOp ![3, 0, 0, 0] φ =
        ∂_{e4 0} (∂_{e4 0} (∂_{e4 0} φ)) := rfl
    have h2 : partialDerivOp ![1, 2, 0, 0] φ =
        ∂_{e4 0} (∂_{e4 1} (∂_{e4 1} φ)) := by
      change ∂_{e4 1} (∂_{e4 1} (∂_{e4 0} φ)) = _
      rw [lineDerivOp_comm (e4 0) (e4 1),
        lineDerivOp_comm (e4 0) (e4 1)]
    have h3 : partialDerivOp ![1, 0, 2, 0] φ =
        ∂_{e4 0} (∂_{e4 2} (∂_{e4 2} φ)) := by
      change ∂_{e4 2} (∂_{e4 2} (∂_{e4 0} φ)) = _
      rw [lineDerivOp_comm (e4 0) (e4 2),
        lineDerivOp_comm (e4 0) (e4 2)]
    have h4 : partialDerivOp ![1, 0, 0, 2] φ =
        ∂_{e4 0} (∂_{e4 3} (∂_{e4 3} φ)) := by
      change ∂_{e4 3} (∂_{e4 3} (∂_{e4 0} φ)) = _
      rw [lineDerivOp_comm (e4 0) (e4 3),
        lineDerivOp_comm (e4 0) (e4 3)]
    have hsub : ∀ (a b : 𝓢(Fin 4 → ℝ, ℂ)), ∂_{e4 0} (a - b) = ∂_{e4 0} a - ∂_{e4 0} b := by
      intro a b
      ext x
      simp only [sub_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
      rw [show (⇑(a - b) : (Fin 4 → ℝ) → ℂ) = ⇑a - ⇑b from rfl,
        fderiv_sub a.differentiableAt b.differentiableAt]
      simp
    have hQ : ∂_{e4 0} Q =
        partialDerivOp ![3, 0, 0, 0] φ -
        partialDerivOp ![1, 2, 0, 0] φ -
        partialDerivOp ![1, 0, 2, 0] φ -
        partialDerivOp ![1, 0, 0, 2] φ := by
      simp only [Q, hsub, h1, h2, h3, h4]
    intro x
    have := DFunLike.congr_fun hQ x
    simpa using this.symm
  simp_rw [hP_eq]
  have hint : Integrable (fun x : Fin 4 → ℝ => lightConeWavePot x * (∂_{e4 0} Q) x) volume :=
    integrable_poly_mul_schwartz lightConeWavePot_continuous.aestronglyMeasurable
      lightConeWavePot_polyBounded (∂_{e4 0} Q)
  rw [integral_fin_succ_split (0 : Fin 4) _ hint, ← integral_neg]
  have hinner : ∀ y : Fin 3 → ℝ,
      -(∫ t : ℝ, lightConeWavePot (ins 0 t y) * (∂_{e4 0} Q) (ins 0 t y)) =
        ((1 / 2 : ℝ) : ℂ) *
          (-((∂_{e4 0} φ) (ins 0 (spatialRadius y) y)) -
            (∫ t in Set.Ioi (spatialRadius y),
              (∂_{e4 1} (∂_{e4 1} φ)) (ins 0 t y)) -
            (∫ t in Set.Ioi (spatialRadius y),
              (∂_{e4 2} (∂_{e4 2} φ)) (ins 0 t y)) -
            (∫ t in Set.Ioi (spatialRadius y),
              (∂_{e4 3} (∂_{e4 3} φ)) (ins 0 t y))) := by
    intro y
    have h1 : -(∫ t : ℝ, lightConeWavePot (ins 0 t y) * (∂_{e4 0} Q) (ins 0 t y)) =
        ((1 / 2 : ℝ) : ℂ) * ∫ t in Set.Ioi (spatialRadius y), (sliceCoord Q 0 y) t := by
      rw [← integral_Ioi_sub_mul_deriv (spatialRadius y) (sliceCoord Q 0 y), mul_neg,
        ← integral_const_mul, ← integral_indicator measurableSet_Ioi]
      congr 1
      refine integral_congr_ae (Eventually.of_forall (fun t => ?_))
      dsimp only
      have hd : (derivCLM ℂ ℂ (sliceCoord Q 0 y)) t = (∂_{e4 0} Q) (ins 0 t y) := by
        simpa using sliceCoord_deriv_iter Q 0 y 1 t
      have h0 : (ins 0 t y) 0 = t := rfl
      have h1' : (ins 0 t y) 1 = y 0 := rfl
      have h2' : (ins 0 t y) 2 = y 1 := rfl
      have h3' : (ins 0 t y) 3 = y 2 := rfl
      by_cases ht : spatialRadius y < t
      · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr ht), hd]
        unfold lightConeWavePot
        rw [h0, h1', h2', h3']
        unfold spatialRadius at ht ⊢
        rw [max_eq_left (by linarith [ht] : 0 ≤ t - Real.sqrt ((y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2)),
          Complex.ofReal_mul]
        ring
      · rw [Set.indicator_of_notMem (by simpa [Set.mem_Ioi] using ht)]
        unfold lightConeWavePot
        rw [h0, h1', h2', h3']
        unfold spatialRadius at ht
        rw [max_eq_right (by linarith [ht] : t - Real.sqrt ((y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2) ≤ 0),
          mul_zero, Complex.ofReal_zero, zero_mul]
    rw [h1]
    congr 1
    have hsplit_Q : ∫ t in Set.Ioi (spatialRadius y), (sliceCoord Q 0 y) t =
        (∫ t in Set.Ioi (spatialRadius y), (∂_{e4 0} (∂_{e4 0} φ)) (ins 0 t y)) -
        (∫ t in Set.Ioi (spatialRadius y), (∂_{e4 1} (∂_{e4 1} φ)) (ins 0 t y)) -
        (∫ t in Set.Ioi (spatialRadius y), (∂_{e4 2} (∂_{e4 2} φ)) (ins 0 t y)) -
        (∫ t in Set.Ioi (spatialRadius y), (∂_{e4 3} (∂_{e4 3} φ)) (ins 0 t y)) := by
      have hi0 := (schwartz_insertNth_integrable (∂_{e4 0} (∂_{e4 0} φ)) 0 y).integrableOn
        (s := Set.Ioi (spatialRadius y))
      have hi1 := (schwartz_insertNth_integrable (∂_{e4 1} (∂_{e4 1} φ)) 0 y).integrableOn
        (s := Set.Ioi (spatialRadius y))
      have hi2 := (schwartz_insertNth_integrable (∂_{e4 2} (∂_{e4 2} φ)) 0 y).integrableOn
        (s := Set.Ioi (spatialRadius y))
      have hi3 := (schwartz_insertNth_integrable (∂_{e4 3} (∂_{e4 3} φ)) 0 y).integrableOn
        (s := Set.Ioi (spatialRadius y))
      have hi01 : IntegrableOn (fun t => (∂_{e4 0} (∂_{e4 0} φ)) (ins 0 t y) -
          (∂_{e4 1} (∂_{e4 1} φ)) (ins 0 t y)) (Set.Ioi (spatialRadius y)) volume := hi0.sub hi1
      have hi012 : IntegrableOn (fun t => (∂_{e4 0} (∂_{e4 0} φ)) (ins 0 t y) -
          (∂_{e4 1} (∂_{e4 1} φ)) (ins 0 t y) - (∂_{e4 2} (∂_{e4 2} φ)) (ins 0 t y))
          (Set.Ioi (spatialRadius y)) volume := hi01.sub hi2
      have hQfun : (fun t : ℝ => (sliceCoord Q 0 y) t) =
          fun t => ((∂_{e4 0} (∂_{e4 0} φ)) (ins 0 t y) -
            (∂_{e4 1} (∂_{e4 1} φ)) (ins 0 t y) -
            (∂_{e4 2} (∂_{e4 2} φ)) (ins 0 t y)) -
            (∂_{e4 3} (∂_{e4 3} φ)) (ins 0 t y) := by
        funext t; change Q (ins 0 t y) = _; simp only [Q, sub_apply]
      rw [hQfun, integral_sub hi012 hi3, integral_sub hi01 hi2, integral_sub hi0 hi1]
    rw [hsplit_Q]
    have hftc0 := integral_Ioi_of_hasDerivAt_of_tendsto
      (f := fun t => (∂_{e4 0} φ) (ins 0 t y))
      (f' := fun t => (∂_{e4 0} (∂_{e4 0} φ)) (ins 0 t y))
      (a := spatialRadius y) (m := 0)
      ((∂_{e4 0} φ).continuous.comp (continuous_insertNth_left 0 y)).continuousWithinAt
      (fun t _ => hasDerivAt_insertNth_schwartz (∂_{e4 0} φ) 0 y t)
      (schwartz_insertNth_integrable (∂_{e4 0} (∂_{e4 0} φ)) 0 y).integrableOn
      (schwartz_insertNth_tendsto_zero (∂_{e4 0} φ) 0 y).1
    rw [hftc0, zero_sub]
  simp_rw [hinner]
  -- Now sum `lightCone_div_zero_coord` over `j = 0, 1, 2`!
  let f0 : (Fin 3 → ℝ) → ℂ := fun y =>
    (((spatialRadius y)⁻¹ - (y 0) ^ 2 / (spatialRadius y) ^ 3 : ℝ) : ℂ) *
        φ (ins 0 (spatialRadius y) y) +
      (((y 0) ^ 2 / (spatialRadius y) ^ 2 : ℝ) : ℂ) * (∂_{e4 0} φ) (ins 0 (spatialRadius y) y) +
      ∫ t in Set.Ioi (spatialRadius y), (∂_{e4 1} (∂_{e4 1} φ)) (ins 0 t y)
  let f1 : (Fin 3 → ℝ) → ℂ := fun y =>
    (((spatialRadius y)⁻¹ - (y 1) ^ 2 / (spatialRadius y) ^ 3 : ℝ) : ℂ) *
        φ (ins 0 (spatialRadius y) y) +
      (((y 1) ^ 2 / (spatialRadius y) ^ 2 : ℝ) : ℂ) * (∂_{e4 0} φ) (ins 0 (spatialRadius y) y) +
      ∫ t in Set.Ioi (spatialRadius y), (∂_{e4 2} (∂_{e4 2} φ)) (ins 0 t y)
  let f2 : (Fin 3 → ℝ) → ℂ := fun y =>
    (((spatialRadius y)⁻¹ - (y 2) ^ 2 / (spatialRadius y) ^ 3 : ℝ) : ℂ) *
        φ (ins 0 (spatialRadius y) y) +
      (((y 2) ^ 2 / (spatialRadius y) ^ 2 : ℝ) : ℂ) * (∂_{e4 0} φ) (ins 0 (spatialRadius y) y) +
      ∫ t in Set.Ioi (spatialRadius y), (∂_{e4 3} (∂_{e4 3} φ)) (ins 0 t y)
  have hd0 : ∫ y : Fin 3 → ℝ, f0 y = 0 := lightCone_div_zero_coord φ 0
  have hd1 : ∫ y : Fin 3 → ℝ, f1 y = 0 := lightCone_div_zero_coord φ 1
  have hd2 : ∫ y : Fin 3 → ℝ, f2 y = 0 := lightCone_div_zero_coord φ 2
  have hf0 : Integrable f0 volume := lightCone_div_integrable φ 0
  have hf1 : Integrable f1 volume := lightCone_div_integrable φ 1
  have hf2 : Integrable f2 volume := lightCone_div_integrable φ 2
  have hf01 : Integrable (fun y => f0 y + f1 y) volume := hf0.add hf1
  have hsum_ae : ∀ᵐ y : Fin 3 → ℝ ∂volume,
      (f0 y + f1 y + f2 y) =
        (2 : ℂ) * (φ (ins 0 (spatialRadius y) y) / (spatialRadius y : ℂ)) +
          ((∂_{e4 0} φ) (ins 0 (spatialRadius y) y) +
            (∫ t in Set.Ioi (spatialRadius y), (∂_{e4 1} (∂_{e4 1} φ)) (ins 0 t y)) +
            (∫ t in Set.Ioi (spatialRadius y), (∂_{e4 2} (∂_{e4 2} φ)) (ins 0 t y)) +
            (∫ t in Set.Ioi (spatialRadius y), (∂_{e4 3} (∂_{e4 3} φ)) (ins 0 t y))) := by
    filter_upwards [ae_coord_ne_zero (0 : Fin 3)] with y hy0
    have hrp : 0 < spatialRadius y :=
      Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_ne_zero hy0, sq_nonneg (y 1), sq_nonneg (y 2)])
    have hne : spatialRadius y ≠ 0 := ne_of_gt hrp
    have hsq : (spatialRadius y) ^ 2 = (y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hc1 : ((spatialRadius y)⁻¹ - (y 0) ^ 2 / (spatialRadius y) ^ 3) +
        ((spatialRadius y)⁻¹ - (y 1) ^ 2 / (spatialRadius y) ^ 3) +
        ((spatialRadius y)⁻¹ - (y 2) ^ 2 / (spatialRadius y) ^ 3) =
        2 * (spatialRadius y)⁻¹ := by field_simp [hne]; linarith [hsq]
    have hc2 : (y 0) ^ 2 / (spatialRadius y) ^ 2 + (y 1) ^ 2 / (spatialRadius y) ^ 2 +
        (y 2) ^ 2 / (spatialRadius y) ^ 2 = 1 := by field_simp [hne]; exact hsq.symm
    have h1C : (((spatialRadius y)⁻¹ - (y 0) ^ 2 / (spatialRadius y) ^ 3 : ℝ) : ℂ) +
        (((spatialRadius y)⁻¹ - (y 1) ^ 2 / (spatialRadius y) ^ 3 : ℝ) : ℂ) +
        (((spatialRadius y)⁻¹ - (y 2) ^ 2 / (spatialRadius y) ^ 3 : ℝ) : ℂ) =
        2 / (spatialRadius y : ℂ) := by
      rw [← Complex.ofReal_add, ← Complex.ofReal_add, hc1, Complex.ofReal_mul, Complex.ofReal_inv,
        div_eq_mul_inv]; norm_num
    have h2C : (((y 0) ^ 2 / (spatialRadius y) ^ 2 : ℝ) : ℂ) +
        (((y 1) ^ 2 / (spatialRadius y) ^ 2 : ℝ) : ℂ) +
        (((y 2) ^ 2 / (spatialRadius y) ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_add, ← Complex.ofReal_add, hc2, Complex.ofReal_one]
    dsimp only [f0, f1, f2]
    symm
    calc (2 : ℂ) * (φ (ins 0 (spatialRadius y) y) / (spatialRadius y : ℂ)) +
          ((∂_{e4 0} φ) (ins 0 (spatialRadius y) y) +
            (∫ t in Set.Ioi (spatialRadius y), (∂_{e4 1} (∂_{e4 1} φ)) (ins 0 t y)) +
            (∫ t in Set.Ioi (spatialRadius y), (∂_{e4 2} (∂_{e4 2} φ)) (ins 0 t y)) +
            (∫ t in Set.Ioi (spatialRadius y), (∂_{e4 3} (∂_{e4 3} φ)) (ins 0 t y)))
        = (2 / (spatialRadius y : ℂ)) * φ (ins 0 (spatialRadius y) y) +
          (1 : ℂ) * (∂_{e4 0} φ) (ins 0 (spatialRadius y) y) +
          (∫ t in Set.Ioi (spatialRadius y), (∂_{e4 1} (∂_{e4 1} φ)) (ins 0 t y)) +
          (∫ t in Set.Ioi (spatialRadius y), (∂_{e4 2} (∂_{e4 2} φ)) (ins 0 t y)) +
          (∫ t in Set.Ioi (spatialRadius y), (∂_{e4 3} (∂_{e4 3} φ)) (ins 0 t y)) := by ring
      _ = _ := by rw [← h1C, ← h2C]; ring
  have hsum_zero :
      ∫ y : Fin 3 → ℝ,
        ((2 : ℂ) * (φ (ins 0 (spatialRadius y) y) / (spatialRadius y : ℂ)) +
          ((∂_{e4 0} φ) (ins 0 (spatialRadius y) y) +
            (∫ t in Set.Ioi (spatialRadius y), (∂_{e4 1} (∂_{e4 1} φ)) (ins 0 t y)) +
            (∫ t in Set.Ioi (spatialRadius y), (∂_{e4 2} (∂_{e4 2} φ)) (ins 0 t y)) +
            (∫ t in Set.Ioi (spatialRadius y), (∂_{e4 3} (∂_{e4 3} φ)) (ins 0 t y)))) = 0 := by
    rw [← integral_congr_ae hsum_ae, integral_add hf01 hf2, integral_add hf0 hf1, hd0, hd1, hd2]
    ring
  have hRHS_int : Integrable (fun y : Fin 3 → ℝ =>
      (∂_{e4 0} φ) (ins 0 (spatialRadius y) y) +
        (∫ t in Set.Ioi (spatialRadius y), (∂_{e4 1} (∂_{e4 1} φ)) (ins 0 t y)) +
        (∫ t in Set.Ioi (spatialRadius y), (∂_{e4 2} (∂_{e4 2} φ)) (ins 0 t y)) +
        (∫ t in Set.Ioi (spatialRadius y), (∂_{e4 3} (∂_{e4 3} φ)) (ins 0 t y))) volume := by
    have hsum_int : Integrable (fun y : Fin 3 → ℝ =>
        (2 : ℂ) * (φ (ins 0 (spatialRadius y) y) / (spatialRadius y : ℂ)) +
          ((∂_{e4 0} φ) (ins 0 (spatialRadius y) y) +
            (∫ t in Set.Ioi (spatialRadius y), (∂_{e4 1} (∂_{e4 1} φ)) (ins 0 t y)) +
            (∫ t in Set.Ioi (spatialRadius y), (∂_{e4 2} (∂_{e4 2} φ)) (ins 0 t y)) +
            (∫ t in Set.Ioi (spatialRadius y), (∂_{e4 3} (∂_{e4 3} φ)) (ins 0 t y)))) volume :=
      (hf01.add hf2).congr hsum_ae
    have hlc_int : Integrable (fun y : Fin 3 → ℝ =>
        (2 : ℂ) * (φ (ins 0 (spatialRadius y) y) / (spatialRadius y : ℂ))) volume := by
      have h := (lightCone_integrable φ).const_mul (2 : ℂ)
      refine h.congr (Eventually.of_forall (fun y => by dsimp only; rw [coneVec_eq_ins]))
    exact (hsum_int.sub hlc_int).congr (Eventually.of_forall (fun y => by
      dsimp only [Pi.sub_apply]; ring))
  have hlc_int : Integrable (fun y : Fin 3 → ℝ =>
      φ (ins 0 (spatialRadius y) y) / (spatialRadius y : ℂ)) volume :=
    (lightCone_integrable φ).congr
      (Eventually.of_forall (fun y => by dsimp only; rw [coneVec_eq_ins]))
  rw [integral_add (hlc_int.const_mul (2 : ℂ)) hRHS_int, integral_const_mul] at hsum_zero
  rw [hT φ, integral_const_mul]
  have hneg_eq : ∫ y : Fin 3 → ℝ,
      (-((∂_{e4 0} φ) (ins 0 (spatialRadius y) y)) -
        (∫ t in Set.Ioi (spatialRadius y), (∂_{e4 1} (∂_{e4 1} φ)) (ins 0 t y)) -
        (∫ t in Set.Ioi (spatialRadius y), (∂_{e4 2} (∂_{e4 2} φ)) (ins 0 t y)) -
        (∫ t in Set.Ioi (spatialRadius y), (∂_{e4 3} (∂_{e4 3} φ)) (ins 0 t y))) =
      -(∫ y : Fin 3 → ℝ,
        ((∂_{e4 0} φ) (ins 0 (spatialRadius y) y) +
          (∫ t in Set.Ioi (spatialRadius y), (∂_{e4 1} (∂_{e4 1} φ)) (ins 0 t y)) +
          (∫ t in Set.Ioi (spatialRadius y), (∂_{e4 2} (∂_{e4 2} φ)) (ins 0 t y)) +
          (∫ t in Set.Ioi (spatialRadius y), (∂_{e4 3} (∂_{e4 3} φ)) (ins 0 t y)))) := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall (fun y => by dsimp only; ring))
  rw [hneg_eq]
  have hT_ins : (∫ y : Fin 3 → ℝ, φ ![spatialRadius y, y 0, y 1, y 2] / (spatialRadius y : ℂ)) =
      ∫ y : Fin 3 → ℝ, φ (ins 0 (spatialRadius y) y) / (spatialRadius y : ℂ) :=
    integral_congr_ae (Eventually.of_forall (fun y => by dsimp only; rw [coneVec_eq_ins]))
  rw [hT_ins]
  have hhalf : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by push_cast; rfl
  rw [hhalf]
  linear_combination (1 / 2 : ℂ) * hsum_zero

/-! ### Section 4: Part (1) — Constructive regularity theorem for tempered distributions -/

private lemma integral_prod_pi_eq {d : ℕ} (f : Fin d → ℝ → ℝ) :
    ∫ y : Fin d → ℝ, ∏ j : Fin d, f j (y j) = ∏ j : Fin d, ∫ t : ℝ, f j t := by
  induction d with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, integral_const]
    have h1 : (volume : Measure (Fin 0 → ℝ)).real Set.univ = 1 := by
      show (Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ).toReal = 1
      rw [Measure.pi_univ, Finset.univ_eq_empty, Finset.prod_empty, ENNReal.toReal_one]
    rw [h1, one_smul]
  | succ d ih =>
    have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
    have h1 : (∫ y : Fin (d + 1) → ℝ, ∏ j : Fin (d + 1), f j (y j)) =
        ∫ p : ℝ × (Fin d → ℝ), f 0 p.1 * ∏ j : Fin d, f j.succ (p.2 j) := by
      rw [← hmp.integral_comp' (g := fun p : ℝ × (Fin d → ℝ) =>
        f 0 p.1 * ∏ j : Fin d, f j.succ (p.2 j))]
      refine integral_congr_ae (Eventually.of_forall (fun y => ?_))
      dsimp only
      rw [Fin.prod_univ_succ]
      rfl
    rw [h1, Measure.volume_eq_prod,
      integral_prod_mul (f 0) (fun y : Fin d → ℝ => ∏ j : Fin d, f j.succ (y j)),
      ih (fun j => f j.succ), Fin.prod_univ_succ]

/-! ### Step 4.1: Continuity bound for tempered distributions -/

private lemma dist_exists_one_add_bound {d : ℕ} (T : 𝓢'(Fin d → ℝ, ℂ)) :
    ∃ (C : ℝ) (P K : ℕ), 0 ≤ C ∧
      ∀ (φ : 𝓢(Fin d → ℝ, ℂ)) (B : ℝ), 0 ≤ B →
        (∀ q ≤ K, ∀ y : Fin d → ℝ, (1 + ‖y‖) ^ P * ‖iteratedFDeriv ℝ q (⇑φ) y‖ ≤ B) →
        ‖T φ‖ ≤ C * B := by
  have hsem := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ (Fin d → ℝ) ℂ)
    ((normSeminorm ℂ ℂ).comp T.toLinearMap) (continuous_norm.comp T.continuous)
  obtain ⟨s, Cnn, _, hle⟩ := hsem
  refine ⟨(Cnn : ℝ), s.sup Prod.fst, s.sup Prod.snd, NNReal.coe_nonneg Cnn, fun φ B hB hbd => ?_⟩
  have h1 : ‖T φ‖ ≤ (Cnn : ℝ) * (s.sup (schwartzSeminormFamily ℂ (Fin d → ℝ) ℂ)) φ :=
    Seminorm.le_def.mp hle φ
  have hsup : (s.sup (schwartzSeminormFamily ℂ (Fin d → ℝ) ℂ)) φ ≤ B := by
    rw [Seminorm.finset_sup_apply]
    have hle_nn : (s.sup fun i => (⟨(schwartzSeminormFamily ℂ (Fin d → ℝ) ℂ i) φ,
        apply_nonneg _ _⟩ : NNReal)) ≤ ⟨B, hB⟩ := Finset.sup_le (fun k hk => by
      change (SchwartzMap.seminorm ℂ k.1 k.2 φ : ℝ) ≤ B
      refine SchwartzMap.seminorm_le_bound ℂ k.1 k.2 φ hB (fun y => ?_)
      have hk1 : k.1 ≤ s.sup Prod.fst := Finset.le_sup (f := Prod.fst) hk
      have hk2 : k.2 ≤ s.sup Prod.snd := Finset.le_sup (f := Prod.snd) hk
      have hpow : ‖y‖ ^ k.1 ≤ (1 + ‖y‖) ^ (s.sup Prod.fst) :=
        le_trans (pow_le_pow_left₀ (norm_nonneg y) (by linarith [norm_nonneg y]) k.1)
          (pow_le_pow_right₀ (by linarith [norm_nonneg y]) hk1)
      exact le_trans (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)) (hbd k.2 hk2 y))
    exact_mod_cast hle_nn
  exact le_trans h1 (mul_le_mul_of_nonneg_left hsup (NNReal.coe_nonneg Cnn))

/-! ### Step 4.2: Smooth 1D mollifier and smooth 1D cutoff -/

private def bump1D : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

private def moll1D (t : ℝ) : ℝ := bump1D t / ∫ s : ℝ, bump1D s

private lemma bump1D_integral_pos : 0 < ∫ s : ℝ, bump1D s := bump1D.integral_pos

private lemma moll1D_contDiff : ContDiff ℝ (⊤ : ℕ∞) moll1D :=
  bump1D.contDiff.div_const _

private lemma moll1D_nonneg (t : ℝ) : 0 ≤ moll1D t :=
  div_nonneg bump1D.nonneg (le_of_lt bump1D_integral_pos)

private lemma moll1D_eq_zero_of_abs_ge (t : ℝ) (ht : 1 ≤ |t|) : moll1D t = 0 := by
  have hb : bump1D t = 0 := by
    by_contra hne
    have hmem : t ∈ Function.support (bump1D : ℝ → ℝ) := hne
    rw [bump1D.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hmem
    change |t| < (1 : ℝ) at hmem
    linarith
  simp [moll1D, hb]

private lemma moll1D_hasCompactSupport : HasCompactSupport moll1D := by
  unfold moll1D
  simp_rw [div_eq_mul_inv]
  exact bump1D.hasCompactSupport.mul_right

private lemma moll1D_integrable : Integrable moll1D volume :=
  moll1D_contDiff.continuous.integrable_of_hasCompactSupport moll1D_hasCompactSupport

private lemma moll1D_integral : ∫ t : ℝ, moll1D t = 1 := by
  unfold moll1D
  rw [integral_div, div_self (ne_of_gt bump1D_integral_pos)]

private def mollEps (ε t : ℝ) : ℝ := ε⁻¹ * moll1D (t / ε)

private lemma mollEps_contDiff {ε : ℝ} (_hε : 0 < ε) : ContDiff ℝ (⊤ : ℕ∞) (mollEps ε) :=
  contDiff_const.mul (moll1D_contDiff.comp (contDiff_id.div_const ε))

private lemma mollEps_nonneg {ε : ℝ} (hε : 0 < ε) (t : ℝ) : 0 ≤ mollEps ε t :=
  mul_nonneg (inv_nonneg.mpr (le_of_lt hε)) (moll1D_nonneg _)

private lemma mollEps_eq_zero_of_abs_ge {ε : ℝ} (hε : 0 < ε) (t : ℝ) (ht : ε ≤ |t|) :
    mollEps ε t = 0 := by
  have h1 : 1 ≤ |t / ε| := by
    rw [abs_div, abs_of_pos hε, one_le_div hε]; exact ht
  simp [mollEps, moll1D_eq_zero_of_abs_ge _ h1]

private lemma mollEps_hasCompactSupport {ε : ℝ} (hε : 0 < ε) : HasCompactSupport (mollEps ε) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -ε) (b := ε)) ?_
  intro t ht
  by_contra hnot
  have hge : ε ≤ |t| := by
    rw [Set.mem_Icc] at hnot
    by_cases h1 : -ε ≤ t
    · have : ε < t := not_le.mp (fun h2 => hnot ⟨h1, h2⟩)
      rw [abs_of_pos (lt_trans hε this)]; exact le_of_lt this
    · have : t < -ε := not_le.mp h1
      rw [abs_of_neg (by linarith)]; linarith
  exact ht (mollEps_eq_zero_of_abs_ge hε t hge)

private lemma mollEps_integrable {ε : ℝ} (hε : 0 < ε) : Integrable (mollEps ε) volume :=
  (mollEps_contDiff hε).continuous.integrable_of_hasCompactSupport (mollEps_hasCompactSupport hε)

private lemma mollEps_integral {ε : ℝ} (hε : 0 < ε) : ∫ t : ℝ, mollEps ε t = 1 := by
  unfold mollEps
  rw [integral_const_mul, Measure.integral_comp_div, smul_eq_mul, abs_of_pos hε, moll1D_integral,
    mul_one, inv_mul_cancel₀ (ne_of_gt hε)]

private def cutoff1D (y : ℝ) : ℝ := ∫ t in (-1 : ℝ)..y, moll1D t

private lemma hasDerivAt_cutoff1D (y : ℝ) : HasDerivAt cutoff1D (moll1D y) y :=
  intervalIntegral.integral_hasDerivAt_right
    (moll1D_contDiff.continuous.intervalIntegrable _ _)
    (moll1D_contDiff.continuous.stronglyMeasurableAtFilter _ _)
    moll1D_contDiff.continuous.continuousAt

private lemma deriv_cutoff1D : deriv cutoff1D = moll1D :=
  funext (fun y => (hasDerivAt_cutoff1D y).deriv)

private lemma cutoff1D_contDiff : ContDiff ℝ (⊤ : ℕ∞) cutoff1D := by
  rw [contDiff_infty]
  intro n
  induction n with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr
      (fun y => (hasDerivAt_cutoff1D y).continuousAt))
  | succ n _ =>
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by norm_cast,
      contDiff_succ_iff_deriv]
    refine ⟨fun y => (hasDerivAt_cutoff1D y).differentiableAt, (fun h => absurd h (by simp)), ?_⟩
    rw [deriv_cutoff1D]
    exact moll1D_contDiff.of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))

private lemma cutoff1D_eq_zero_of_le (y : ℝ) (hy : y ≤ -1) : cutoff1D y = 0 := by
  unfold cutoff1D
  rw [intervalIntegral.integral_symm, neg_eq_zero,
    intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun t ht => by
      rw [Set.uIcc_of_le hy] at ht
      exact moll1D_eq_zero_of_abs_ge t (by rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.2])),
    intervalIntegral.integral_zero]

private lemma cutoff1D_eq_one_of_ge (y : ℝ) (hy : 1 ≤ y) : cutoff1D y = 1 := by
  unfold cutoff1D
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (moll1D_contDiff.continuous.intervalIntegrable (-1) 1)
    (moll1D_contDiff.continuous.intervalIntegrable 1 y)]
  have htail : ∫ t in (1 : ℝ)..y, moll1D t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun t ht => by
      rw [Set.uIcc_of_le hy] at ht
      exact moll1D_eq_zero_of_abs_ge t (by rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.1])),
      intervalIntegral.integral_zero]
  have hmid : ∫ t in (-1 : ℝ)..(1 : ℝ), moll1D t = 1 := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← integral_indicator measurableSet_Ioc]
    have heq : ∫ t : ℝ, (Set.Ioc (-1 : ℝ) 1).indicator moll1D t = ∫ t : ℝ, moll1D t := by
      refine integral_congr_ae (Eventually.of_forall (fun t => ?_))
      by_cases ht : t ∈ Set.Ioc (-1 : ℝ) 1
      · rw [Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem ht]
        symm
        refine moll1D_eq_zero_of_abs_ge t ?_
        rw [Set.mem_Ioc] at ht
        by_cases h1 : -1 < t
        · have h2 : 1 < t := not_le.mp (fun h => ht ⟨h1, h⟩)
          rw [abs_of_pos (by linarith)]; linarith
        · have h2 : t ≤ -1 := not_lt.mp h1
          rw [abs_of_neg (by linarith)]; linarith
    rw [heq, moll1D_integral]
  rw [hmid, htail, add_zero]

private lemma cutoff1D_nonneg (y : ℝ) : 0 ≤ cutoff1D y := by
  by_cases hy : y ≤ -1
  · rw [cutoff1D_eq_zero_of_le y hy]
  · push Not at hy
    exact intervalIntegral.integral_nonneg (le_of_lt hy) (fun t _ => moll1D_nonneg t)

private lemma cutoff1D_le_one (y : ℝ) : cutoff1D y ≤ 1 := by
  by_cases hy : 1 ≤ y
  · rw [cutoff1D_eq_one_of_ge y hy]
  · push Not at hy
    rw [← cutoff1D_eq_one_of_ge 1 le_rfl]
    unfold cutoff1D
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (moll1D_contDiff.continuous.intervalIntegrable (-1) y)
      (moll1D_contDiff.continuous.intervalIntegrable y 1)]
    linarith [intervalIntegral.integral_nonneg (μ := volume) (le_of_lt hy)
      (fun t _ => moll1D_nonneg t)]

private lemma iteratedDeriv_eq_zero_of_eventuallyEq_zero {f : ℝ → ℝ} {y : ℝ}
    (hf : f =ᶠ[nhds y] 0) : ∀ r : ℕ, iteratedDeriv r f y = 0 := by
  intro r
  induction r generalizing f with
  | zero =>
    rw [iteratedDeriv_zero]
    exact hf.eq_of_nhds
  | succ r ih =>
    rw [iteratedDeriv_succ']
    refine ih ?_
    filter_upwards [hf.eventuallyEq_nhds] with z hz
    rw [hz.deriv_eq]; exact deriv_const z (0 : ℝ)

private lemma iteratedDeriv_cutoff1D_eq_zero_of_abs_ge (r : ℕ) (hr : 1 ≤ r) (y : ℝ)
    (hy : 1 ≤ |y|) : iteratedDeriv r cutoff1D y = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rw [iteratedDeriv_succ', deriv_cutoff1D]
  have hgt : ∀ z : ℝ, 1 < |z| → iteratedDeriv k moll1D z = 0 := by
    intro z hz
    refine iteratedDeriv_eq_zero_of_eventuallyEq_zero ?_ k
    have hopen : IsOpen {t : ℝ | 1 < |t|} := isOpen_lt continuous_const continuous_abs
    filter_upwards [hopen.mem_nhds hz] with t ht
    exact moll1D_eq_zero_of_abs_ge t (le_of_lt ht)
  by_cases h1 : 1 < |y|
  · exact hgt y h1
  · have heq : |y| = 1 := le_antisymm (not_lt.mp h1) hy
    have hcont : Continuous (iteratedDeriv k moll1D) :=
      moll1D_contDiff.continuous_iteratedDeriv k (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))
    have hcases : y = 1 ∨ y = -1 := eq_or_eq_neg_of_abs_eq heq
    rcases hcases with rfl | rfl
    · have htend : Tendsto (fun n : ℕ => (1 : ℝ) + ((n : ℝ) + 1)⁻¹) atTop (nhds (1 : ℝ)) := by
        simpa [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have h0 : Tendsto (fun n : ℕ => iteratedDeriv k moll1D (1 + ((n : ℝ) + 1)⁻¹))
          atTop (nhds 0) := by
        have hev : (fun n : ℕ => iteratedDeriv k moll1D (1 + ((n : ℝ) + 1)⁻¹)) = fun _ => 0 := by
          funext n
          exact hgt _ (by
            have hp : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
            rw [abs_of_pos (by linarith)]; linarith)
        rw [hev]; exact tendsto_const_nhds
      exact tendsto_nhds_unique (hcont.continuousAt.tendsto.comp htend) h0
    · have htend : Tendsto (fun n : ℕ => (-1 : ℝ) - ((n : ℝ) + 1)⁻¹) atTop (nhds (-1 : ℝ)) := by
        simpa [one_div] using (tendsto_const_nhds (x := (-1 : ℝ))).sub
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have h0 : Tendsto (fun n : ℕ => iteratedDeriv k moll1D (-1 - ((n : ℝ) + 1)⁻¹))
          atTop (nhds 0) := by
        have hev : (fun n : ℕ => iteratedDeriv k moll1D (-1 - ((n : ℝ) + 1)⁻¹)) = fun _ => 0 := by
          funext n
          exact hgt _ (by
            have hp : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
            rw [abs_of_neg (by linarith)]; linarith)
        rw [hev]; exact tendsto_const_nhds
      exact tendsto_nhds_unique (hcont.continuousAt.tendsto.comp htend) h0

private lemma iteratedDeriv_cutoff1D_bounded (r : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, |iteratedDeriv r cutoff1D y| ≤ M := by
  cases r with
  | zero =>
    refine ⟨1, zero_le_one, fun y => ?_⟩
    rw [iteratedDeriv_zero, abs_of_nonneg (cutoff1D_nonneg y)]
    exact cutoff1D_le_one y
  | succ k =>
    have hcont : Continuous (iteratedDeriv (k + 1) cutoff1D) :=
      cutoff1D_contDiff.continuous_iteratedDeriv (k + 1)
        (by exact_mod_cast (le_top : ((k + 1 : ℕ) : ℕ∞) ≤ ⊤))
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hcont.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun y => ?_⟩
    by_cases hy : |y| ≤ 1
    · have hmem : y ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hy
      exact le_trans (by simpa [Real.norm_eq_abs] using hM y hmem) (le_max_left _ _)
    · rw [iteratedDeriv_cutoff1D_eq_zero_of_abs_ge (k + 1) (Nat.succ_pos k) y
        (le_of_lt (not_le.mp hy)), abs_zero]
      exact le_max_right _ _

private lemma iteratedDeriv_one_sub_cutoff1D (r : ℕ) (hr : 1 ≤ r) (y : ℝ) :
    iteratedDeriv r (fun t => 1 - cutoff1D t) y = -(iteratedDeriv r cutoff1D y) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rw [iteratedDeriv_succ', iteratedDeriv_succ', deriv_cutoff1D]
  have hd : deriv (fun t : ℝ => 1 - cutoff1D t) = fun t => -(moll1D t) := by
    funext t
    exact ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_cutoff1D t)).congr_deriv (by ring) |>.deriv
  rw [hd]
  simp

/-! ### Step 4.3: 1D power ramps and compactly supported 1D kernel `κ1D` -/

private def rampR (k : ℕ) (x y : ℝ) : ℝ := (max (x - y) 0) ^ k / (k.factorial : ℝ)

private def rampL (k : ℕ) (x y : ℝ) : ℝ := (max (y - x) 0) ^ k / (k.factorial : ℝ)

private lemma rampL_eq_rampR_neg (k : ℕ) (x y : ℝ) : rampL k x y = rampR k (-x) (-y) := by
  unfold rampL rampR; ring_nf

private lemma hasDerivAt_rampR (k : ℕ) (hk : 1 ≤ k) (x y : ℝ) :
    HasDerivAt (rampR (k + 1) x) (-(rampR k x y)) y := by
  by_cases hlt : y < x
  · have hopen : IsOpen (Set.Iio x) := isOpen_Iio
    have hev : rampR (k + 1) x =ᶠ[nhds y]
        fun t => (x - t) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
      filter_upwards [hopen.mem_nhds hlt] with t ht
      unfold rampR
      rw [max_eq_left (by linarith [Set.mem_Iio.mp ht])]
    have hd : HasDerivAt (fun t : ℝ => (x - t) ^ (k + 1) / ((k + 1).factorial : ℝ))
        (-((x - y) ^ k / (k.factorial : ℝ))) y := by
      have h1 : HasDerivAt (fun t : ℝ => x - t) (-1) y :=
        ((hasDerivAt_const y x).sub (hasDerivAt_id y)).congr_deriv (by ring)
      have h2 := (h1.fun_pow (k + 1)).div_const (((k + 1).factorial : ℝ))
      refine h2.congr_deriv ?_
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
      have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    unfold rampR
    rw [max_eq_left (by linarith)]
  · by_cases hgt : x < y
    · have hopen : IsOpen (Set.Ioi x) := isOpen_Ioi
      have hev : rampR (k + 1) x =ᶠ[nhds y] fun _ => 0 := by
        filter_upwards [hopen.mem_nhds hgt] with t ht
        unfold rampR
        rw [max_eq_right (by linarith [Set.mem_Ioi.mp ht]), zero_pow (Nat.succ_ne_zero k), zero_div]
      refine ((hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hev).congr_deriv ?_
      unfold rampR
      rw [max_eq_right (by linarith), zero_pow (by omega), zero_div, neg_zero]
    · have heq : y = x := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      subst heq
      have hr0 : rampR k y y = 0 := by
        unfold rampR; rw [sub_self, max_self, zero_pow (by omega), zero_div]
      rw [hr0, neg_zero, hasDerivAt_iff_tendsto_slope_zero]
      refine squeeze_zero_norm ?_ (by
        have h1 : Tendsto (fun t : ℝ => |t| ^ k) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
          have hc : ContinuousAt (fun t : ℝ => |t| ^ k) 0 := (continuous_abs.pow k).continuousAt
          rw [ContinuousAt, abs_zero, zero_pow (by omega)] at hc
          exact hc.mono_left nhdsWithin_le_nhds
        exact h1)
      intro t
      rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
      unfold rampR
      rw [sub_self, max_self, zero_pow (Nat.succ_ne_zero k), zero_div, sub_zero, abs_div,
        abs_of_nonneg (a := max (y - (y + t)) 0 ^ (k + 1)) (by positivity),
        abs_of_nonneg (a := ((k + 1).factorial : ℝ)) (by positivity)]
      by_cases ht : t = 0
      · subst ht; simp [zero_pow (by omega : k ≠ 0)]
      · have hle : max (y - (y + t)) 0 ≤ |t| := by
          rw [show y - (y + t) = -t by ring]
          exact max_le (neg_le_abs t) (abs_nonneg t)
        have hfac : (1 : ℝ) ≤ ((k + 1).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_pos (k + 1)
        calc |t|⁻¹ * (max (y - (y + t)) 0 ^ (k + 1) / ((k + 1).factorial : ℝ))
            ≤ |t|⁻¹ * (|t| ^ (k + 1) / 1) := by gcongr
          _ = |t| ^ k := by
              rw [div_one, pow_succ', inv_mul_cancel_left₀ (abs_ne_zero.mpr ht)]

private lemma hasDerivAt_rampL (k : ℕ) (hk : 1 ≤ k) (x y : ℝ) :
    HasDerivAt (rampL (k + 1) x) (rampL k x y) y := by
  have heq : rampL (k + 1) x = fun t => rampR (k + 1) (-x) (-t) :=
    funext (rampL_eq_rampR_neg (k + 1) x)
  rw [heq]
  have hd := (hasDerivAt_rampR k hk (-x) (-y)).comp y (hasDerivAt_neg y)
  refine hd.congr_deriv ?_
  rw [rampL_eq_rampR_neg]; ring

private lemma contDiff_and_iteratedDeriv_rampR (r : ℕ) :
    ∀ k : ℕ, r + 1 ≤ k → ∀ x : ℝ,
      ContDiff ℝ (r : ℕ) (rampR k x) ∧
      ∀ y : ℝ, iteratedDeriv r (rampR k x) y = (-1 : ℝ) ^ r * rampR (k - r) x y := by
  induction r with
  | zero =>
    intro k _ x
    refine ⟨contDiff_zero.mpr (by unfold rampR; fun_prop), fun y => ?_⟩
    simp [iteratedDeriv_zero]
  | succ r ih =>
    intro k hk x
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hm : 1 ≤ m := by omega
    have hderiv : deriv (rampR (m + 1) x) = fun y => -(rampR m x y) :=
      funext (fun y => (hasDerivAt_rampR m hm x y).deriv)
    obtain ⟨hcd, hid⟩ := ih m (by omega) x
    refine ⟨?_, fun y => ?_⟩
    · rw [show ((r + 1 : ℕ) : WithTop ℕ∞) = (r : WithTop ℕ∞) + 1 by norm_cast,
        contDiff_succ_iff_deriv]
      refine ⟨fun y => (hasDerivAt_rampR m hm x y).differentiableAt,
        (fun h => absurd h (by simp)), ?_⟩
      rw [hderiv]; exact hcd.neg
    · rw [iteratedDeriv_succ', hderiv, show (fun y => -(rampR m x y)) = -rampR m x from rfl,
        iteratedDeriv_neg, hid y, show m + 1 - (r + 1) = m - r by omega, pow_succ]
      ring

private lemma contDiff_and_iteratedDeriv_rampL (r : ℕ) :
    ∀ k : ℕ, r + 1 ≤ k → ∀ x : ℝ,
      ContDiff ℝ (r : ℕ) (rampL k x) ∧
      ∀ y : ℝ, iteratedDeriv r (rampL k x) y = rampL (k - r) x y := by
  induction r with
  | zero =>
    intro k _ x
    refine ⟨contDiff_zero.mpr (by unfold rampL; fun_prop), fun y => ?_⟩
    simp [iteratedDeriv_zero]
  | succ r ih =>
    intro k hk x
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hm : 1 ≤ m := by omega
    have hderiv : deriv (rampL (m + 1) x) = rampL m x :=
      funext (fun y => (hasDerivAt_rampL m hm x y).deriv)
    obtain ⟨hcd, hid⟩ := ih m (by omega) x
    refine ⟨?_, fun y => ?_⟩
    · rw [show ((r + 1 : ℕ) : WithTop ℕ∞) = (r : WithTop ℕ∞) + 1 by norm_cast,
        contDiff_succ_iff_deriv]
      refine ⟨fun y => (hasDerivAt_rampL m hm x y).differentiableAt,
        (fun h => absurd h (by simp)), ?_⟩
      rw [hderiv]; exact hcd
    · rw [iteratedDeriv_succ', hderiv, hid y, show m + 1 - (r + 1) = m - r by omega]

private lemma abs_pow_sub_pow_le_aux (k : ℕ) (hk : 1 ≤ k) {a b M : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (haM : a ≤ M) (hbM : b ≤ M) :
    |a ^ k - b ^ k| ≤ (k : ℝ) * M ^ (k - 1) * |a - b| := by
  have hM : 0 ≤ M := le_trans ha haM
  induction k with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have hsplit : a ^ (m + 2) - b ^ (m + 2) =
          (a - b) * a ^ (m + 1) + b * (a ^ (m + 1) - b ^ (m + 1)) := by ring
      rw [hsplit]
      have hih := ih (by omega)
      calc |(a - b) * a ^ (m + 1) + b * (a ^ (m + 1) - b ^ (m + 1))|
          ≤ |(a - b) * a ^ (m + 1)| + |b * (a ^ (m + 1) - b ^ (m + 1))| := abs_add_le _ _
        _ = |a - b| * a ^ (m + 1) + b * |a ^ (m + 1) - b ^ (m + 1)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg ha _), abs_of_nonneg hb]
        _ ≤ |a - b| * M ^ (m + 1) + M * (((m + 1 : ℕ) : ℝ) * M ^ m * |a - b|) :=
            add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha haM _) (abs_nonneg _))
              (mul_le_mul hbM hih (abs_nonneg _) hM)
        _ = ((m + 2 : ℕ) : ℝ) * M ^ (m + 1) * |a - b| := by push_cast; ring

private def κ1D (m : ℕ) (x y : ℝ) : ℝ :=
  cutoff1D y * rampR m x y + (-1 : ℝ) ^ (m + 1) * (1 - cutoff1D y) * rampL m x y

private lemma κ1D_contDiff (m : ℕ) (hm : 1 ≤ m) (x : ℝ) :
    ContDiff ℝ ((m - 1 : ℕ) : ℕ) (κ1D m x) := by
  have hR := (contDiff_and_iteratedDeriv_rampR (m - 1) m (by omega) x).1
  have hL := (contDiff_and_iteratedDeriv_rampL (m - 1) m (by omega) x).1
  have hc : ContDiff ℝ ((m - 1 : ℕ) : ℕ) cutoff1D :=
    cutoff1D_contDiff.of_le (WithTop.coe_le_coe.mpr (le_top : ((m - 1 : ℕ) : ℕ∞) ≤ ⊤))
  exact (hc.mul hR).add ((contDiff_const.mul (contDiff_const.sub hc)).mul hL)

private lemma κ1D_eq_zero_of_abs_ge (m : ℕ) (hm : 1 ≤ m) (x y : ℝ) (hy : 1 + |x| ≤ |y|) :
    κ1D m x y = 0 := by
  unfold κ1D rampR rampL
  by_cases hpos : 0 ≤ y
  · rw [abs_of_nonneg hpos] at hy
    have h1 : 1 ≤ y := by linarith [abs_nonneg x]
    have h2 : x - y ≤ 0 := by linarith [le_abs_self x]
    rw [cutoff1D_eq_one_of_ge y h1, sub_self, mul_zero, zero_mul, add_zero,
      max_eq_right h2, zero_pow (by omega), zero_div, mul_zero]
  · push Not at hpos
    rw [abs_of_neg hpos] at hy
    have h1 : y ≤ -1 := by linarith [abs_nonneg x]
    have h2 : y - x ≤ 0 := by linarith [neg_le_abs x]
    rw [cutoff1D_eq_zero_of_le y h1, zero_mul, zero_add,
      max_eq_right h2, zero_pow (by omega), zero_div, mul_zero]

private lemma κ1D_hasCompactSupport (m : ℕ) (hm : 1 ≤ m) (x : ℝ) :
    HasCompactSupport (κ1D m x) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -(1 + |x|)) (b := 1 + |x|)) ?_
  intro y hy
  by_contra hnot
  have hge : 1 + |x| ≤ |y| := by
    rw [Set.mem_Icc] at hnot
    by_cases h1 : -(1 + |x|) ≤ y
    · have h2 : 1 + |x| < y := not_le.mp (fun h => hnot ⟨h1, h⟩)
      rw [abs_of_pos (a := y) (by linarith [abs_nonneg x])]; exact le_of_lt h2
    · have h2 : y < -(1 + |x|) := not_le.mp h1
      rw [abs_of_neg (a := y) (by linarith [abs_nonneg x])]; linarith
  exact hy (κ1D_eq_zero_of_abs_ge m hm x y hge)

private lemma iteratedDeriv_κ1D_formula (m r : ℕ) (hr : r + 1 ≤ m) (x y : ℝ) :
    iteratedDeriv r (κ1D m x) y =
      ∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) *
        (iteratedDeriv i cutoff1D y * ((-1 : ℝ) ^ (r - i) * rampR (m - (r - i)) x y) +
          (-1 : ℝ) ^ (m + 1) * iteratedDeriv i (fun t => 1 - cutoff1D t) y *
            rampL (m - (r - i)) x y) := by
  have hR := contDiff_and_iteratedDeriv_rampR r m hr x
  have hL := contDiff_and_iteratedDeriv_rampL r m hr x
  have hc : ContDiff ℝ (r : ℕ) cutoff1D :=
    cutoff1D_contDiff.of_le (by exact_mod_cast (le_top : (r : ℕ∞) ≤ ⊤))
  have hc1 : ContDiff ℝ (r : ℕ) (fun t => 1 - cutoff1D t) := contDiff_const.sub hc
  let c2 : ℝ → ℝ := fun t => (-1 : ℝ) ^ (m + 1) * (1 - cutoff1D t)
  have hc2 : ContDiff ℝ (r : ℕ) c2 := contDiff_const.mul hc1
  have hsplit : κ1D m x = cutoff1D * rampR m x + c2 * rampL m x := rfl
  rw [hsplit]
  have hadd : iteratedDeriv r (cutoff1D * rampR m x + c2 * rampL m x) y =
      iteratedDeriv r (cutoff1D * rampR m x) y + iteratedDeriv r (c2 * rampL m x) y :=
    iteratedDeriv_add (hc.mul hR.1).contDiffAt (hc2.mul hL.1).contDiffAt
  rw [hadd, iteratedDeriv_mul hc.contDiffAt hR.1.contDiffAt,
    iteratedDeriv_mul hc2.contDiffAt hL.1.contDiffAt, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hi_le : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hRi := (contDiff_and_iteratedDeriv_rampR (r - i) m (by omega) x).2 y
  have hLi := (contDiff_and_iteratedDeriv_rampL (r - i) m (by omega) x).2 y
  have hcmul : iteratedDeriv i c2 y =
      (-1 : ℝ) ^ (m + 1) * iteratedDeriv i (fun t => 1 - cutoff1D t) y := by
    show iteratedDeriv i (fun t => (-1 : ℝ) ^ (m + 1) * (1 - cutoff1D t)) y = _
    rw [iteratedDeriv_const_mul_field]
  rw [hRi, hLi, hcmul]
  ring

private lemma iteratedDeriv_κ1D_eq_zero_of_abs_ge (m r : ℕ) (hr : r + 1 ≤ m) (x y : ℝ)
    (hy : 1 + |x| ≤ |y|) : iteratedDeriv r (κ1D m x) y = 0 := by
  rw [iteratedDeriv_κ1D_formula m r hr x y]
  refine Finset.sum_eq_zero (fun i hi => ?_)
  have hi_le : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hk : 1 ≤ m - (r - i) := by omega
  have h1 : 1 ≤ |y| := by linarith [abs_nonneg x]
  by_cases hpos : 0 ≤ y
  · rw [abs_of_nonneg hpos] at hy
    have hr0 : rampR (m - (r - i)) x y = 0 := by
      unfold rampR; rw [max_eq_right (by linarith [le_abs_self x]), zero_pow (by omega), zero_div]
    have hc0 : iteratedDeriv i (fun t => 1 - cutoff1D t) y = 0 := by
      cases i with
      | zero =>
        rw [iteratedDeriv_zero, cutoff1D_eq_one_of_ge y (by linarith [abs_nonneg x]), sub_self]
      | succ k =>
        rw [iteratedDeriv_one_sub_cutoff1D (k + 1) (Nat.succ_pos k) y,
          iteratedDeriv_cutoff1D_eq_zero_of_abs_ge (k + 1) (Nat.succ_pos k) y h1, neg_zero]
    rw [hr0, hc0]; ring
  · push Not at hpos
    rw [abs_of_neg hpos] at hy
    have hl0 : rampL (m - (r - i)) x y = 0 := by
      unfold rampL; rw [max_eq_right (by linarith [neg_le_abs x]), zero_pow (by omega), zero_div]
    have hc0 : iteratedDeriv i cutoff1D y = 0 := by
      cases i with
      | zero => rw [iteratedDeriv_zero, cutoff1D_eq_zero_of_le y (by linarith [abs_nonneg x])]
      | succ k => exact iteratedDeriv_cutoff1D_eq_zero_of_abs_ge (k + 1) (Nat.succ_pos k) y h1
    rw [hl0, hc0]; ring

private lemma iteratedDeriv_κ1D_bound (m : ℕ) (hm : 2 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ≤ m - 1, ∀ x y : ℝ,
      |iteratedDeriv r (κ1D m x) y| ≤ C * (1 + |x|) ^ m := by
  choose M hM_nn hM using iteratedDeriv_cutoff1D_bounded
  let Mmax : ℝ := 1 + ∑ i ∈ Finset.range m, M i
  have hMmax_pos : 0 < Mmax := by
    have : 0 ≤ ∑ i ∈ Finset.range m, M i := Finset.sum_nonneg (fun i _ => hM_nn i)
    linarith
  have hMle : ∀ i < m, ∀ y : ℝ, |iteratedDeriv i cutoff1D y| ≤ Mmax ∧
      |iteratedDeriv i (fun t => 1 - cutoff1D t) y| ≤ Mmax := by
    intro i hi y
    have h1 : |iteratedDeriv i cutoff1D y| ≤ Mmax := by
      have hmem : i ∈ Finset.range m := Finset.mem_range.mpr hi
      have hle : M i ≤ ∑ j ∈ Finset.range m, M j :=
        Finset.single_le_sum (fun j _ => hM_nn j) hmem
      linarith [hM i y]
    refine ⟨h1, ?_⟩
    cases i with
    | zero =>
      rw [iteratedDeriv_zero, abs_of_nonneg (by linarith [cutoff1D_le_one y])]
      have : 0 ≤ ∑ j ∈ Finset.range m, M j := Finset.sum_nonneg (fun j _ => hM_nn j)
      linarith [cutoff1D_nonneg y]
    | succ k =>
      rw [iteratedDeriv_one_sub_cutoff1D (k + 1) (Nat.succ_pos k) y, abs_neg]
      exact h1
  refine ⟨(2 : ℝ) ^ (2 * m + 1) * Mmax, by positivity, fun r hr x y => ?_⟩
  by_cases hy : 1 + |x| ≤ |y|
  · rw [iteratedDeriv_κ1D_eq_zero_of_abs_ge m r (by omega) x y hy, abs_zero]
    positivity
  · push Not at hy
    rw [iteratedDeriv_κ1D_formula m r (by omega) x y]
    have hterm : ∀ i ∈ Finset.range (r + 1),
        |(r.choose i : ℝ) *
          (iteratedDeriv i cutoff1D y * ((-1 : ℝ) ^ (r - i) * rampR (m - (r - i)) x y) +
            (-1 : ℝ) ^ (m + 1) * iteratedDeriv i (fun t => 1 - cutoff1D t) y *
              rampL (m - (r - i)) x y)| ≤
        (r.choose i : ℝ) * (2 * Mmax * (2 * (1 + |x|)) ^ m) := by
      intro i hi
      have hi_le : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hcm := hMle i (by omega) y
      have hrR : |rampR (m - (r - i)) x y| ≤ (2 * (1 + |x|)) ^ m := by
        unfold rampR
        rw [abs_of_nonneg (by positivity)]
        have hfac : (1 : ℝ) ≤ ((m - (r - i)).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_pos _
        have hm1 : max (x - y) 0 ≤ 2 * (1 + |x|) :=
          max_le (by linarith [le_abs_self x, neg_le_abs y]) (by positivity)
        calc max (x - y) 0 ^ (m - (r - i)) / ((m - (r - i)).factorial : ℝ)
            ≤ (2 * (1 + |x|)) ^ (m - (r - i)) / 1 := by gcongr
          _ = (2 * (1 + |x|)) ^ (m - (r - i)) := div_one _
          _ ≤ (2 * (1 + |x|)) ^ m := pow_le_pow_right₀ (by linarith [abs_nonneg x]) (by omega)
      have hrL : |rampL (m - (r - i)) x y| ≤ (2 * (1 + |x|)) ^ m := by
        unfold rampL
        rw [abs_of_nonneg (by positivity)]
        have hfac : (1 : ℝ) ≤ ((m - (r - i)).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_pos _
        have hm1 : max (y - x) 0 ≤ 2 * (1 + |x|) :=
          max_le (by linarith [le_abs_self y, neg_le_abs x]) (by positivity)
        calc max (y - x) 0 ^ (m - (r - i)) / ((m - (r - i)).factorial : ℝ)
            ≤ (2 * (1 + |x|)) ^ (m - (r - i)) / 1 := by gcongr
          _ = (2 * (1 + |x|)) ^ (m - (r - i)) := div_one _
          _ ≤ (2 * (1 + |x|)) ^ m := pow_le_pow_right₀ (by linarith [abs_nonneg x]) (by omega)
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      calc |iteratedDeriv i cutoff1D y * ((-1 : ℝ) ^ (r - i) * rampR (m - (r - i)) x y) +
              (-1 : ℝ) ^ (m + 1) * iteratedDeriv i (fun t => 1 - cutoff1D t) y *
                rampL (m - (r - i)) x y|
          ≤ |iteratedDeriv i cutoff1D y * ((-1 : ℝ) ^ (r - i) * rampR (m - (r - i)) x y)| +
              |(-1 : ℝ) ^ (m + 1) * iteratedDeriv i (fun t => 1 - cutoff1D t) y *
                rampL (m - (r - i)) x y| := abs_add_le _ _
        _ = |iteratedDeriv i cutoff1D y| * |rampR (m - (r - i)) x y| +
              |iteratedDeriv i (fun t => 1 - cutoff1D t) y| * |rampL (m - (r - i)) x y| := by
            simp [abs_mul]
        _ ≤ Mmax * (2 * (1 + |x|)) ^ m + Mmax * (2 * (1 + |x|)) ^ m := by
            gcongr; exact hcm.1; exact hcm.2
        _ = 2 * Mmax * (2 * (1 + |x|)) ^ m := by ring
    calc |∑ i ∈ Finset.range (r + 1), _|
        ≤ ∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) * (2 * Mmax * (2 * (1 + |x|)) ^ m) :=
          le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hterm)
      _ = (∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ)) *
            (2 * Mmax * (2 * (1 + |x|)) ^ m) := (Finset.sum_mul _ _ _).symm
      _ = (2 : ℝ) ^ r * (2 * Mmax * (2 * (1 + |x|)) ^ m) := by
          have hsum : (∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ)) = (2 : ℝ) ^ r := by
            exact_mod_cast Nat.sum_range_choose r
          rw [hsum]
      _ ≤ (2 : ℝ) ^ m * (2 * Mmax * ((2 : ℝ) ^ m * (1 + |x|) ^ m)) := by
          rw [mul_pow]
          have : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
          gcongr
      _ = (2 : ℝ) ^ (2 * m + 1) * Mmax * (1 + |x|) ^ m := by
          rw [pow_succ, show 2 * m = m + m from two_mul m, pow_add]; ring

private lemma differentiableAt_iteratedDeriv_of_contDiff {f : ℝ → ℝ} {r : ℕ}
    (hf : ContDiff ℝ ((r + 1 : ℕ) : ℕ) f) (z : ℝ) :
    DifferentiableAt ℝ (iteratedDeriv r f) z := by
  have h1 : DifferentiableAt ℝ (iteratedFDeriv ℝ r f) z :=
    ((contDiff_iff_continuous_differentiable.mp hf).2 r (by exact_mod_cast Nat.lt_succ_self r)) z
  have heq : iteratedDeriv r f =
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => ℝ) ℝ (fun _ => 1)) ∘
        iteratedFDeriv ℝ r f := by
    funext w; exact iteratedDeriv_eq_iteratedFDeriv
  rw [heq]
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => ℝ) ℝ (fun _ => 1))
    |>.differentiableAt.comp z h1

private lemma iteratedDeriv_κ1D_lip_y (m : ℕ) (hm : 2 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ≤ m - 2, ∀ x y₁ y₂ : ℝ,
      |iteratedDeriv r (κ1D m x) y₁ - iteratedDeriv r (κ1D m x) y₂| ≤
        C * (1 + |x|) ^ m * |y₁ - y₂| := by
  obtain ⟨C, hC, hbd⟩ := iteratedDeriv_κ1D_bound m hm
  refine ⟨C, hC, fun r hr x y₁ y₂ => ?_⟩
  have hcd : ContDiff ℝ ((r + 1 : ℕ) : ℕ) (κ1D m x) :=
    (κ1D_contDiff m (by omega) x).of_le (by exact_mod_cast (by omega : r + 1 ≤ m - 1))
  have hdiff : ∀ z : ℝ, DifferentiableAt ℝ (iteratedDeriv r (κ1D m x)) z :=
    differentiableAt_iteratedDeriv_of_contDiff hcd
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := iteratedDeriv r (κ1D m x))
    (s := Set.univ) (x := y₂) (y := y₁) (C := C * (1 + |x|) ^ m)
    (fun z _ => hdiff z)
    (fun z _ => by
      rw [← iteratedDeriv_succ, Real.norm_eq_abs]
      exact hbd (r + 1) (by omega) x z)
    convex_univ (Set.mem_univ y₂) (Set.mem_univ y₁)
  simpa [Real.norm_eq_abs] using hmv

private lemma iteratedDeriv_κ1D_lip_x (m : ℕ) (hm : 2 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ≤ m - 1, ∀ x₁ x₂ y : ℝ,
      |iteratedDeriv r (κ1D m x₁) y - iteratedDeriv r (κ1D m x₂) y| ≤
        C * (1 + |x₁| + |x₂|) ^ m * |x₁ - x₂| := by
  choose M hM_nn hM using iteratedDeriv_cutoff1D_bounded
  let Mmax : ℝ := 1 + ∑ i ∈ Finset.range m, M i
  have hMmax_pos : 0 < Mmax := by
    have : 0 ≤ ∑ i ∈ Finset.range m, M i := Finset.sum_nonneg (fun i _ => hM_nn i)
    linarith
  have hMle : ∀ i < m, ∀ y : ℝ, |iteratedDeriv i cutoff1D y| ≤ Mmax ∧
      |iteratedDeriv i (fun t => 1 - cutoff1D t) y| ≤ Mmax := by
    intro i hi y
    have h1 : |iteratedDeriv i cutoff1D y| ≤ Mmax := by
      have hle : M i ≤ ∑ j ∈ Finset.range m, M j :=
        Finset.single_le_sum (fun j _ => hM_nn j) (Finset.mem_range.mpr hi)
      linarith [hM i y]
    refine ⟨h1, ?_⟩
    cases i with
    | zero =>
      rw [iteratedDeriv_zero, abs_of_nonneg (by linarith [cutoff1D_le_one y])]
      have : 0 ≤ ∑ j ∈ Finset.range m, M j := Finset.sum_nonneg (fun j _ => hM_nn j)
      linarith [cutoff1D_nonneg y]
    | succ k =>
      rw [iteratedDeriv_one_sub_cutoff1D (k + 1) (Nat.succ_pos k) y, abs_neg]
      exact h1
  refine ⟨(2 : ℝ) ^ (2 * m + 1) * Mmax, by positivity, fun r hr x₁ x₂ y => ?_⟩
  by_cases hy : 1 + |x₁| + |x₂| ≤ |y|
  · rw [iteratedDeriv_κ1D_eq_zero_of_abs_ge m r (by omega) x₁ y (by linarith [abs_nonneg x₂]),
      iteratedDeriv_κ1D_eq_zero_of_abs_ge m r (by omega) x₂ y (by linarith [abs_nonneg x₁]),
      sub_self, abs_zero]
    positivity
  · push Not at hy
    rw [iteratedDeriv_κ1D_formula m r (by omega) x₁ y,
      iteratedDeriv_κ1D_formula m r (by omega) x₂ y, ← Finset.sum_sub_distrib]
    have hterm : ∀ i ∈ Finset.range (r + 1),
        |(r.choose i : ℝ) *
          (iteratedDeriv i cutoff1D y * ((-1 : ℝ) ^ (r - i) * rampR (m - (r - i)) x₁ y) +
            (-1 : ℝ) ^ (m + 1) * iteratedDeriv i (fun t => 1 - cutoff1D t) y *
              rampL (m - (r - i)) x₁ y) -
         (r.choose i : ℝ) *
          (iteratedDeriv i cutoff1D y * ((-1 : ℝ) ^ (r - i) * rampR (m - (r - i)) x₂ y) +
            (-1 : ℝ) ^ (m + 1) * iteratedDeriv i (fun t => 1 - cutoff1D t) y *
              rampL (m - (r - i)) x₂ y)| ≤
        (r.choose i : ℝ) * (2 * Mmax * (2 * (1 + |x₁| + |x₂|)) ^ m * |x₁ - x₂|) := by
      intro i hi
      have hi_le : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      set k := m - (r - i)
      have hk : 1 ≤ k := by omega
      have hkm : k ≤ m := by omega
      have hcm := hMle i (by omega) y
      have hfac_ge : (k : ℝ) ≤ (k.factorial : ℝ) := by
        obtain ⟨n, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        rw [hk_eq, Nat.factorial_succ, Nat.cast_mul]
        have h1 : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
        nlinarith [Nat.cast_nonneg (α := ℝ) (n + 1)]
      have hRlip : |rampR k x₁ y - rampR k x₂ y| ≤ (2 * (1 + |x₁| + |x₂|)) ^ m * |x₁ - x₂| := by
        unfold rampR
        rw [← sub_div, abs_div, abs_of_nonneg (a := (k.factorial : ℝ)) (by positivity)]
        have haM : max (x₁ - y) 0 ≤ 2 * (1 + |x₁| + |x₂|) :=
          max_le (by linarith [le_abs_self x₁, neg_le_abs y, abs_nonneg x₂]) (by positivity)
        have hbM : max (x₂ - y) 0 ≤ 2 * (1 + |x₁| + |x₂|) :=
          max_le (by linarith [le_abs_self x₂, neg_le_abs y, abs_nonneg x₁]) (by positivity)
        have hp := abs_pow_sub_pow_le_aux k hk (le_max_right _ _) (le_max_right _ _) haM hbM
        have hsub : |max (x₁ - y) 0 - max (x₂ - y) 0| ≤ |x₁ - x₂| :=
          le_trans (abs_max_sub_max_le_abs (x₁ - y) (x₂ - y) 0) (by rw [sub_sub_sub_cancel_right])
        have hdiv : ((k : ℝ) * (2 * (1 + |x₁| + |x₂|)) ^ (k - 1) * |x₁ - x₂|) / (k.factorial : ℝ) ≤
            (2 * (1 + |x₁| + |x₂|)) ^ (k - 1) * |x₁ - x₂| := by
          rw [div_le_iff₀ (by positivity)]
          have : 0 ≤ (2 * (1 + |x₁| + |x₂|)) ^ (k - 1) * |x₁ - x₂| := by positivity
          nlinarith
        calc |max (x₁ - y) 0 ^ k - max (x₂ - y) 0 ^ k| / (k.factorial : ℝ)
            ≤ ((k : ℝ) * (2 * (1 + |x₁| + |x₂|)) ^ (k - 1) * |x₁ - x₂|) / (k.factorial : ℝ) := by
              refine div_le_div_of_nonneg_right (le_trans hp (by gcongr)) (by positivity)
          _ ≤ (2 * (1 + |x₁| + |x₂|)) ^ (k - 1) * |x₁ - x₂| := hdiv
          _ ≤ (2 * (1 + |x₁| + |x₂|)) ^ m * |x₁ - x₂| :=
              mul_le_mul_of_nonneg_right
                (pow_le_pow_right₀ (by linarith [abs_nonneg x₁, abs_nonneg x₂]) (by omega))
                (abs_nonneg _)
      have hLlip : |rampL k x₁ y - rampL k x₂ y| ≤ (2 * (1 + |x₁| + |x₂|)) ^ m * |x₁ - x₂| := by
        unfold rampL
        rw [← sub_div, abs_div, abs_of_nonneg (a := (k.factorial : ℝ)) (by positivity)]
        have haM : max (y - x₁) 0 ≤ 2 * (1 + |x₁| + |x₂|) :=
          max_le (by linarith [le_abs_self y, neg_le_abs x₁, abs_nonneg x₂]) (by positivity)
        have hbM : max (y - x₂) 0 ≤ 2 * (1 + |x₁| + |x₂|) :=
          max_le (by linarith [le_abs_self y, neg_le_abs x₂, abs_nonneg x₁]) (by positivity)
        have hp := abs_pow_sub_pow_le_aux k hk (le_max_right _ _) (le_max_right _ _) haM hbM
        have hsub : |max (y - x₁) 0 - max (y - x₂) 0| ≤ |x₁ - x₂| :=
          le_trans (abs_max_sub_max_le_abs (y - x₁) (y - x₂) 0)
            (by rw [show (y - x₁) - (y - x₂) = -(x₁ - x₂) by ring, abs_neg])
        have hdiv : ((k : ℝ) * (2 * (1 + |x₁| + |x₂|)) ^ (k - 1) * |x₁ - x₂|) / (k.factorial : ℝ) ≤
            (2 * (1 + |x₁| + |x₂|)) ^ (k - 1) * |x₁ - x₂| := by
          rw [div_le_iff₀ (by positivity)]
          have : 0 ≤ (2 * (1 + |x₁| + |x₂|)) ^ (k - 1) * |x₁ - x₂| := by positivity
          nlinarith
        calc |max (y - x₁) 0 ^ k - max (y - x₂) 0 ^ k| / (k.factorial : ℝ)
            ≤ ((k : ℝ) * (2 * (1 + |x₁| + |x₂|)) ^ (k - 1) * |x₁ - x₂|) / (k.factorial : ℝ) := by
              refine div_le_div_of_nonneg_right (le_trans hp (by gcongr)) (by positivity)
          _ ≤ (2 * (1 + |x₁| + |x₂|)) ^ (k - 1) * |x₁ - x₂| := hdiv
          _ ≤ (2 * (1 + |x₁| + |x₂|)) ^ m * |x₁ - x₂| :=
              mul_le_mul_of_nonneg_right
                (pow_le_pow_right₀ (by linarith [abs_nonneg x₁, abs_nonneg x₂]) (by omega))
                (abs_nonneg _)
      have hfactor : (r.choose i : ℝ) *
          (iteratedDeriv i cutoff1D y * ((-1 : ℝ) ^ (r - i) * rampR k x₁ y) +
            (-1 : ℝ) ^ (m + 1) * iteratedDeriv i (fun t => 1 - cutoff1D t) y * rampL k x₁ y) -
         (r.choose i : ℝ) *
          (iteratedDeriv i cutoff1D y * ((-1 : ℝ) ^ (r - i) * rampR k x₂ y) +
            (-1 : ℝ) ^ (m + 1) * iteratedDeriv i (fun t => 1 - cutoff1D t) y * rampL k x₂ y) =
        (r.choose i : ℝ) *
          (iteratedDeriv i cutoff1D y * (-1 : ℝ) ^ (r - i) * (rampR k x₁ y - rampR k x₂ y) +
            (-1 : ℝ) ^ (m + 1) * iteratedDeriv i (fun t => 1 - cutoff1D t) y *
              (rampL k x₁ y - rampL k x₂ y)) := by ring
      rw [hfactor, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      calc |iteratedDeriv i cutoff1D y * (-1 : ℝ) ^ (r - i) * (rampR k x₁ y - rampR k x₂ y) +
              (-1 : ℝ) ^ (m + 1) * iteratedDeriv i (fun t => 1 - cutoff1D t) y *
                (rampL k x₁ y - rampL k x₂ y)|
          ≤ |iteratedDeriv i cutoff1D y * (-1 : ℝ) ^ (r - i) * (rampR k x₁ y - rampR k x₂ y)| +
              |(-1 : ℝ) ^ (m + 1) * iteratedDeriv i (fun t => 1 - cutoff1D t) y *
                (rampL k x₁ y - rampL k x₂ y)| := abs_add_le _ _
        _ = |iteratedDeriv i cutoff1D y| * |rampR k x₁ y - rampR k x₂ y| +
              |iteratedDeriv i (fun t => 1 - cutoff1D t) y| * |rampL k x₁ y - rampL k x₂ y| := by
            simp [abs_mul]
        _ ≤ Mmax * ((2 * (1 + |x₁| + |x₂|)) ^ m * |x₁ - x₂|) +
              Mmax * ((2 * (1 + |x₁| + |x₂|)) ^ m * |x₁ - x₂|) := by
            gcongr; exact hcm.1; exact hcm.2
        _ = 2 * Mmax * (2 * (1 + |x₁| + |x₂|)) ^ m * |x₁ - x₂| := by ring
    calc |∑ i ∈ Finset.range (r + 1), _|
        ≤ ∑ i ∈ Finset.range (r + 1),
            (r.choose i : ℝ) * (2 * Mmax * (2 * (1 + |x₁| + |x₂|)) ^ m * |x₁ - x₂|) :=
          le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hterm)
      _ = (2 : ℝ) ^ r * (2 * Mmax * (2 * (1 + |x₁| + |x₂|)) ^ m * |x₁ - x₂|) := by
          rw [← Finset.sum_mul]
          have hsum : (∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ)) = (2 : ℝ) ^ r := by
            exact_mod_cast Nat.sum_range_choose r
          rw [hsum]
      _ ≤ (2 : ℝ) ^ m * (2 * Mmax * ((2 : ℝ) ^ m * (1 + |x₁| + |x₂|) ^ m) * |x₁ - x₂|) := by
          rw [mul_pow]
          have : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
          gcongr
      _ = (2 : ℝ) ^ (2 * m + 1) * Mmax * (1 + |x₁| + |x₂|) ^ m * |x₁ - x₂| := by
          rw [pow_succ, show 2 * m = m + m from two_mul m, pow_add]; ring

/-! ### Step 4.4: 1D mollified kernel `κEps` -/

private lemma contDiff_conv_left {f g : ℝ → ℝ} (hf : Continuous f) (hfs : HasCompactSupport f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgs : HasCompactSupport g) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ => ∫ s : ℝ, f s * g (y - s)) := by
  have hf_int : Integrable f volume := hf.integrable_of_hasCompactSupport hfs
  have hstep : ∀ (n : ℕ) (h : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) h → HasCompactSupport h →
      ContDiff ℝ (n : ℕ) (fun y : ℝ => ∫ s : ℝ, f s * h (y - s)) := by
    intro n
    induction n with
    | zero =>
      intro h hh hhs
      obtain ⟨B, hB⟩ := hh.continuous.bounded_above_of_compact_support hhs
      refine contDiff_zero.mpr
        (continuous_of_dominated (bound := fun s => |f s| * max B 0) ?_ ?_ ?_ ?_)
      · intro y
        exact (hf.mul
          (hh.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
      · intro y
        refine Eventually.of_forall (fun s => ?_)
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (le_trans (by simpa [Real.norm_eq_abs] using hB (y - s))
          (le_max_left _ _)) (abs_nonneg _)
      · exact hf_int.norm.mul_const _
      · exact Eventually.of_forall (fun s => continuous_const.mul
          (hh.continuous.comp (continuous_id.sub continuous_const)))
    | succ n ih =>
      intro h hh hhs
      have hdh : ContDiff ℝ (⊤ : ℕ∞) (deriv h) := by
        rw [contDiff_infty]
        intro k
        have h1 : ContDiff ℝ (((k + 1 : ℕ) : WithTop ℕ∞)) h :=
          hh.of_le (WithTop.coe_le_coe.mpr (le_top : ((k + 1 : ℕ) : ℕ∞) ≤ ⊤))
        rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by norm_cast,
          contDiff_succ_iff_deriv] at h1
        exact h1.2.2
      have hdhs : HasCompactSupport (deriv h) := hhs.deriv
      obtain ⟨B, hB⟩ := hdh.continuous.bounded_above_of_compact_support hdhs
      have hderiv : ∀ y : ℝ, HasDerivAt (fun z : ℝ => ∫ s : ℝ, f s * h (z - s))
          (∫ s : ℝ, f s * deriv h (y - s)) y := by
        intro y
        have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le
          (μ := volume) (x₀ := y) (s := Set.univ)
          (F := fun z s => f s * h (z - s))
          (F' := fun z s => f s * deriv h (z - s))
          (bound := fun s => |f s| * max B 0)
          Filter.univ_mem
          (Eventually.of_forall (fun z =>
            (hf.mul
              (hh.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable))
          (by
            obtain ⟨B0, hB0⟩ := hh.continuous.bounded_above_of_compact_support hhs
            refine (hf_int.norm.mul_const (max B0 0)).mono'
              (hf.mul
                (hh.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
              (Eventually.of_forall (fun s => by
                rw [Real.norm_eq_abs, abs_mul]
                exact mul_le_mul_of_nonneg_left
                  (le_trans (by simpa [Real.norm_eq_abs] using hB0 (y - s)) (le_max_left _ _))
                  (abs_nonneg _))))
          (hf.mul (hdh.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
          (Eventually.of_forall (fun s z _ => by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_left
              (le_trans (by simpa [Real.norm_eq_abs] using hB (z - s)) (le_max_left _ _))
              (abs_nonneg _)))
          (hf_int.norm.mul_const _)
          (Eventually.of_forall (fun s z _ => by
            have hd1 : HasDerivAt (fun w : ℝ => h (w - s)) (deriv h (z - s)) z := by
              have hsub : HasDerivAt (fun w : ℝ => w - s) 1 z := (hasDerivAt_id z).sub_const s
              have h1 := ((hh.differentiable (by simp) (z - s)).hasDerivAt).comp z hsub
              rw [mul_one] at h1
              exact h1
            exact hd1.const_mul (f s)))
        exact hdom.2
      rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by norm_cast,
        contDiff_succ_iff_deriv]
      refine ⟨fun y => (hderiv y).differentiableAt, (fun h0 => absurd h0 (by simp)), ?_⟩
      have heq : deriv (fun z : ℝ => ∫ s : ℝ, f s * h (z - s)) =
          fun y => ∫ s : ℝ, f s * deriv h (y - s) := funext (fun y => (hderiv y).deriv)
      rw [heq]
      exact ih (deriv h) hdh hdhs
  rw [contDiff_infty]
  intro n
  exact hstep n g hg hgs

private lemma iteratedDeriv_conv_right {f g : ℝ → ℝ} {k : ℕ}
    (hf : ContDiff ℝ (k : ℕ) f) (hfs : HasCompactSupport f) (hg : Integrable g volume) :
    ∀ r ≤ k, ∀ y : ℝ,
      iteratedDeriv r (fun z : ℝ => ∫ u : ℝ, f (z - u) * g u) y =
        ∫ u : ℝ, iteratedDeriv r f (y - u) * g u := by
  intro r hr
  induction r with
  | zero =>
    intro y; simp [iteratedDeriv_zero]
  | succ r ih =>
    intro y
    have heq : iteratedDeriv r (fun z : ℝ => ∫ u : ℝ, f (z - u) * g u) =
        fun z => ∫ u : ℝ, iteratedDeriv r f (z - u) * g u := funext (ih (by omega))
    rw [iteratedDeriv_succ, heq]
    have hcd_r1 : ContDiff ℝ ((r + 1 : ℕ) : ℕ) f :=
      hf.of_le (by exact_mod_cast (by omega : r + 1 ≤ k))
    have hcont_r : Continuous (iteratedDeriv r f) :=
      hcd_r1.continuous_iteratedDeriv r (by exact_mod_cast (Nat.le_succ r))
    have hcont_r1 : Continuous (iteratedDeriv (r + 1) f) :=
      hcd_r1.continuous_iteratedDeriv (r + 1) (by exact_mod_cast le_rfl)
    have hcs_r : HasCompactSupport (iteratedDeriv r f) := by
      have : ∀ n, HasCompactSupport (iteratedDeriv n f) := by
        intro n; induction n with
        | zero => simpa [iteratedDeriv_zero] using hfs
        | succ n ihn => rw [iteratedDeriv_succ]; exact ihn.deriv
      exact this r
    have hcs_r1 : HasCompactSupport (iteratedDeriv (r + 1) f) := by
      rw [iteratedDeriv_succ]; exact hcs_r.deriv
    obtain ⟨B0, hB0⟩ := hcont_r.bounded_above_of_compact_support hcs_r
    obtain ⟨B1, hB1⟩ := hcont_r1.bounded_above_of_compact_support hcs_r1
    have hdiff_r : ∀ z : ℝ, DifferentiableAt ℝ (iteratedDeriv r f) z :=
      differentiableAt_iteratedDeriv_of_contDiff hcd_r1
    have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (x₀ := y) (s := Set.univ)
      (F := fun z u => iteratedDeriv r f (z - u) * g u)
      (F' := fun z u => iteratedDeriv (r + 1) f (z - u) * g u)
      (bound := fun u => max B1 0 * |g u|)
      Filter.univ_mem
      (Eventually.of_forall (fun z =>
        ((hcont_r.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
          hg.aestronglyMeasurable)))
      ((hg.norm.const_mul (max B0 0)).mono'
        ((hcont_r.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
          hg.aestronglyMeasurable)
        (Eventually.of_forall (fun u => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right
            (le_trans (by simpa [Real.norm_eq_abs] using hB0 (y - u)) (le_max_left _ _))
            (abs_nonneg _))))
      ((hcont_r1.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
        hg.aestronglyMeasurable)
      (Eventually.of_forall (fun u z _ => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (le_trans (by simpa [Real.norm_eq_abs] using hB1 (z - u)) (le_max_left _ _))
          (abs_nonneg _)))
      (hg.norm.const_mul _)
      (Eventually.of_forall (fun u z _ => by
        have hd1 : HasDerivAt (fun w : ℝ => iteratedDeriv r f (w - u))
            (iteratedDeriv (r + 1) f (z - u)) z := by
          have hsub : HasDerivAt (fun w : ℝ => w - u) 1 z := (hasDerivAt_id z).sub_const u
          rw [iteratedDeriv_succ]
          have h1 := ((hdiff_r (z - u)).hasDerivAt).comp z hsub
          rw [mul_one] at h1
          exact h1
        exact hd1.mul_const (g u)))
    exact hdom.2.deriv

private def κEps (m : ℕ) (ε x y : ℝ) : ℝ := ∫ u : ℝ, κ1D m x (y - u) * mollEps ε u

private lemma κEps_eq_conv_left (m : ℕ) (ε x y : ℝ) :
    κEps m ε x y = ∫ s : ℝ, κ1D m x s * mollEps ε (y - s) := by
  unfold κEps
  have h := integral_sub_left_eq_self (fun u : ℝ => κ1D m x (y - u) * mollEps ε u) volume y
  simpa only [sub_sub_cancel] using h.symm

private lemma κEps_contDiff (m : ℕ) (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (κEps m ε x) := by
  have heq : κEps m ε x = fun y => ∫ s : ℝ, κ1D m x s * mollEps ε (y - s) :=
    funext (κEps_eq_conv_left m ε x)
  rw [heq]
  exact contDiff_conv_left (κ1D_contDiff m hm x).continuous (κ1D_hasCompactSupport m hm x)
    (mollEps_contDiff hε) (mollEps_hasCompactSupport hε)

private lemma κEps_eq_zero_of_abs_ge (m : ℕ) (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (x y : ℝ) (hy : 2 + |x| ≤ |y|) : κEps m ε x y = 0 := by
  unfold κEps
  refine integral_eq_zero_of_ae (Eventually.of_forall (fun u => ?_))
  dsimp only
  by_cases hu : ε ≤ |u|
  · rw [mollEps_eq_zero_of_abs_ge hε u hu, mul_zero]; rfl
  · push Not at hu
    have hyu : 1 + |x| ≤ |y - u| := by
      have htri : |y| ≤ |y - u| + |u| := by
        simpa using abs_add_le (y - u) u
      linarith
    rw [κ1D_eq_zero_of_abs_ge m hm x (y - u) hyu, zero_mul]; rfl

private lemma κEps_hasCompactSupport (m : ℕ) (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (x : ℝ) : HasCompactSupport (κEps m ε x) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -(2 + |x|)) (b := 2 + |x|)) ?_
  intro y hy
  by_contra hnot
  have hge : 2 + |x| ≤ |y| := by
    rw [Set.mem_Icc] at hnot
    by_cases h1 : -(2 + |x|) ≤ y
    · have h2 : 2 + |x| < y := not_le.mp (fun h => hnot ⟨h1, h⟩)
      rw [abs_of_pos (a := y) (by linarith [abs_nonneg x])]; exact le_of_lt h2
    · have h2 : y < -(2 + |x|) := not_le.mp h1
      rw [abs_of_neg (a := y) (by linarith [abs_nonneg x])]; linarith
  exact hy (κEps_eq_zero_of_abs_ge m hm hε hε1 x y hge)

private lemma iteratedDeriv_κEps_eq (m : ℕ) (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) (x : ℝ)
    (r : ℕ) (hr : r ≤ m - 1) (y : ℝ) :
    iteratedDeriv r (κEps m ε x) y = ∫ u : ℝ, iteratedDeriv r (κ1D m x) (y - u) * mollEps ε u :=
  iteratedDeriv_conv_right (κ1D_contDiff m hm x) (κ1D_hasCompactSupport m hm x)
    (mollEps_integrable hε) r hr y

/-! ### Step 4.5: Multi-D product derivative bounds, `iteratedFDeriv_integral_smul`, and boxes -/

private lemma norm_iteratedFDeriv_coord {d : ℕ} (j : Fin d) {g : ℝ → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (r : ℕ) (y : Fin d → ℝ) :
    ‖iteratedFDeriv ℝ r (fun z : Fin d → ℝ => g (z j)) y‖ ≤ ‖iteratedDeriv r g (y j)‖ := by
  let L : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j
  have hL : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z => ?_)
    rw [one_mul]; exact norm_le_pi_norm z j
  have hfun : (fun z : Fin d → ℝ => g (z j)) = g ∘ L := rfl
  rw [hfun, L.iteratedFDeriv_comp_right hg y (by exact_mod_cast (le_top : (r : ℕ∞) ≤ ⊤))]
  calc ‖(iteratedFDeriv ℝ r g (L y)).compContinuousLinearMap (fun _ => L)‖
      ≤ ‖iteratedFDeriv ℝ r g (L y)‖ * ∏ _ : Fin r, ‖L‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ r g (L y)‖ * 1 := by
        gcongr
        exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => hL)
    _ = ‖iteratedDeriv r g (y j)‖ := by
        rw [mul_one, norm_iteratedFDeriv_eq_norm_iteratedDeriv]; rfl

private lemma contDiff_finset_prod {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : WithTop ℕ∞} (s : Finset ι) (f : ι → E → ℝ)
    (hf : ∀ i ∈ s, ContDiff ℝ N (f i)) :
    ContDiff ℝ N (fun z : E => ∏ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | insert a s ha ih =>
    have heq : (fun z : E => ∏ i ∈ insert a s, f i z) = fun z => f a z * ∏ i ∈ s, f i z := by
      funext z; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma norm_iteratedFDeriv_finset_prod_coord {d : ℕ} (s : Finset (Fin d))
    (f : Fin d → ℝ → ℝ) (M : Fin d → ℝ) (hM : ∀ j ∈ s, 0 ≤ M j)
    (hf : ∀ j ∈ s, ContDiff ℝ (⊤ : ℕ∞) (f j)) (q : ℕ)
    (hbd : ∀ j ∈ s, ∀ r ≤ q, ∀ t : ℝ, ‖iteratedDeriv r (f j) t‖ ≤ M j) :
    ∀ r ≤ q, ∀ y : Fin d → ℝ,
      ‖iteratedFDeriv ℝ r (fun z : Fin d → ℝ => ∏ j ∈ s, f j (z j)) y‖ ≤
        (s.card : ℝ) ^ r * ∏ j ∈ s, M j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro r _ y
    simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, mul_one]
    cases r with
    | zero => simp [norm_iteratedFDeriv_zero]
    | succ k => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]; simp
  | insert a s ha ih =>
    intro r hr y
    have hfa : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin d → ℝ => f a (z a)) :=
      (hf a (Finset.mem_insert_self a s)).comp (contDiff_apply ℝ ℝ a)
    have hfs : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin d → ℝ => ∏ j ∈ s, f j (z j)) :=
      contDiff_finset_prod s (fun j (z : Fin d → ℝ) => f j (z j)) (fun j hj =>
        (hf j (Finset.mem_insert_of_mem hj)).comp (contDiff_apply ℝ ℝ j))
    have hprod_eq : (fun z : Fin d → ℝ => ∏ j ∈ insert a s, f j (z j)) =
        fun z => f a (z a) * ∏ j ∈ s, f j (z j) := by
      funext z; exact Finset.prod_insert ha
    rw [hprod_eq]
    have hih := ih (fun j hj => hM j (Finset.mem_insert_of_mem hj))
      (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      (fun j hj => hbd j (Finset.mem_insert_of_mem hj))
    have hmul := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) hfa hfs y
      (by exact_mod_cast (le_top : (r : ℕ∞) ≤ ⊤))
    calc ‖iteratedFDeriv ℝ r (fun z => f a (z a) * ∏ j ∈ s, f j (z j)) y‖
        ≤ ∑ i ∈ Finset.range (r + 1),
            (r.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun z => f a (z a)) y‖ *
              ‖iteratedFDeriv ℝ (r - i) (fun z => ∏ j ∈ s, f j (z j)) y‖ := hmul
      _ ≤ ∑ i ∈ Finset.range (r + 1),
            (r.choose i : ℝ) * M a * ((s.card : ℝ) ^ (r - i) * ∏ j ∈ s, M j) := by
          refine Finset.sum_le_sum (fun i hi => ?_)
          have hi_le : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have h1 : ‖iteratedFDeriv ℝ i (fun z => f a (z a)) y‖ ≤ M a :=
            le_trans (norm_iteratedFDeriv_coord a (hf a (Finset.mem_insert_self a s)) i y)
              (hbd a (Finset.mem_insert_self a s) i (le_trans hi_le hr) (y a))
          have h2 : ‖iteratedFDeriv ℝ (r - i) (fun z => ∏ j ∈ s, f j (z j)) y‖ ≤
              (s.card : ℝ) ^ (r - i) * ∏ j ∈ s, M j :=
            hih (r - i) (by omega) y
          have hMa : 0 ≤ M a := hM a (Finset.mem_insert_self a s)
          have hMs : 0 ≤ ∏ j ∈ s, M j :=
            Finset.prod_nonneg (fun j hj => hM j (Finset.mem_insert_of_mem hj))
          have hc : 0 ≤ (r.choose i : ℝ) := Nat.cast_nonneg _
          exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hc) h2 (norm_nonneg _)
            (mul_nonneg hc hMa)
      _ = (∏ j ∈ insert a s, M j) *
            ∑ i ∈ Finset.range (r + 1),
              (1 : ℝ) ^ i * (s.card : ℝ) ^ (r - i) * (r.choose i : ℝ) := by
          rw [Finset.prod_insert ha, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => by simp only [one_pow, one_mul]; ring)
      _ = (∏ j ∈ insert a s, M j) * (1 + (s.card : ℝ)) ^ r := by rw [add_pow]
      _ = ((insert a s).card : ℝ) ^ r * ∏ j ∈ insert a s, M j := by
          rw [Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]; ring

private lemma iteratedFDeriv_finset_sum_of_contDiff {E F ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Finset ι) (f : ι → E → F) (r : ℕ) (hf : ∀ i ∈ s, ContDiff ℝ (r : ℕ) (f i)) (y : E) :
    iteratedFDeriv ℝ r (fun z => ∑ i ∈ s, f i z) y = ∑ i ∈ s, iteratedFDeriv ℝ r (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    cases r with
    | zero => ext; simp
    | succ k => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]; rfl
  | insert a s ha ih =>
    have hsum : (fun z => ∑ i ∈ insert a s, f i z) = f a + fun z => ∑ i ∈ s, f i z := by
      funext z; exact Finset.sum_insert ha
    have hcs : ContDiff ℝ (r : ℕ) (fun z => ∑ i ∈ s, f i z) :=
      ContDiff.sum (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [hsum, iteratedFDeriv_add (hf a (Finset.mem_insert_self a s)) hcs, Pi.add_apply,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

private lemma prod_sub_prod_telescope {d : ℕ} (a b : Fin d → ℝ) :
    (∏ j : Fin d, a j) - (∏ j : Fin d, b j) =
      ∑ k : Fin d, ∏ j : Fin d, (if j < k then a j else if j = k then a k - b k else b j) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
    have h0 : (∏ j : Fin (d + 1),
        (if j < (0 : Fin (d + 1)) then a j else if j = 0 then a 0 - b 0 else b j)) =
        (a 0 - b 0) * ∏ j : Fin d, b j.succ := by
      rw [Fin.prod_univ_succ]
      simp only [lt_irrefl, ↓reduceIte, Fin.succ_ne_zero, not_lt_zero]
    have hrest : ∀ k : Fin d,
        (∏ j : Fin (d + 1),
          (if j < k.succ then a j else if j = k.succ then a k.succ - b k.succ else b j)) =
        a 0 * ∏ j : Fin d,
          (if j < k then a j.succ else if j = k then a k.succ - b k.succ else b j.succ) := by
      intro k
      rw [Fin.prod_univ_succ, if_pos (Fin.succ_pos k)]
      congr 1
      refine Finset.prod_congr rfl (fun j _ => ?_)
      simp only [Fin.succ_lt_succ_iff, Fin.succ_inj]
    rw [h0]
    simp_rw [hrest]
    rw [← Finset.mul_sum, ← ih (fun j => a j.succ) (fun j => b j.succ)]
    ring

private lemma norm_iteratedFDeriv_prod_coord_sub {d : ℕ}
    (a b : Fin d → ℝ → ℝ) (M δ : ℝ) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (ha : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (a j)) (hb : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (b j)) (q : ℕ)
    (ha_bd : ∀ j, ∀ r ≤ q, ∀ t, ‖iteratedDeriv r (a j) t‖ ≤ M)
    (hb_bd : ∀ j, ∀ r ≤ q, ∀ t, ‖iteratedDeriv r (b j) t‖ ≤ M)
    (hsub_bd : ∀ j, ∀ r ≤ q, ∀ t, ‖iteratedDeriv r (a j - b j) t‖ ≤ δ)
    (r : ℕ) (hr : r ≤ q) (y : Fin d → ℝ) :
    ‖iteratedFDeriv ℝ r (fun z : Fin d → ℝ =>
        (∏ j : Fin d, a j (z j)) - (∏ j : Fin d, b j (z j))) y‖ ≤
      (d : ℝ) * (d : ℝ) ^ r * M ^ (d - 1) * δ := by
  let H : Fin d → Fin d → ℝ → ℝ := fun k j =>
    if j < k then a j else if j = k then a k - b k else b j
  have htel : (fun z : Fin d → ℝ => (∏ j : Fin d, a j (z j)) - (∏ j : Fin d, b j (z j))) =
      fun z => ∑ k : Fin d, ∏ j : Fin d, H k j (z j) := by
    funext z
    rw [prod_sub_prod_telescope]
    refine Finset.sum_congr rfl (fun k _ => Finset.prod_congr rfl (fun j _ => ?_))
    dsimp only [H]
    split_ifs with h1 h2
    · rfl
    · subst h2; rfl
    · rfl
  rw [htel, iteratedFDeriv_finset_sum_of_contDiff Finset.univ _ r (fun k _ =>
    (contDiff_finset_prod Finset.univ (fun j (z : Fin d → ℝ) => H k j (z j)) (fun j _ => by
      dsimp only [H]
      split_ifs
      · exact (ha j).comp (contDiff_apply ℝ ℝ j)
      · exact ((ha k).sub (hb k)).comp (contDiff_apply ℝ ℝ j)
      · exact (hb j).comp (contDiff_apply ℝ ℝ j))).of_le
      (WithTop.coe_le_coe.mpr (le_top : (r : ℕ∞) ≤ ⊤)))]
  have hterm : ∀ k : Fin d,
      ‖iteratedFDeriv ℝ r (fun z : Fin d → ℝ => ∏ j : Fin d, H k j (z j)) y‖ ≤
        (d : ℝ) ^ r * M ^ (d - 1) * δ := by
    intro k
    let Mk : Fin d → ℝ := fun j => if j = k then δ else M
    have hprod_M : ∏ j : Fin d, Mk j = M ^ (d - 1) * δ := by
      rw [← Finset.mul_prod_erase Finset.univ Mk (Finset.mem_univ k)]
      simp only [Mk, ↓reduceIte]
      have hrest : ∏ j ∈ Finset.univ.erase k, (if j = k then δ else M) = M ^ (d - 1) := by
        rw [Finset.prod_congr rfl (fun j hj => by rw [if_neg (Finset.ne_of_mem_erase hj)]),
          Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]
      rw [hrest, mul_comm]
    have h1 := norm_iteratedFDeriv_finset_prod_coord Finset.univ (H k) Mk
      (fun j _ => by dsimp only [Mk]; split_ifs <;> assumption)
      (fun j _ => by dsimp only [H]; split_ifs; exact ha j; exact (ha k).sub (hb k); exact hb j)
      q
      (fun j _ s hs t => by
        dsimp only [H, Mk]
        by_cases hlt : j < k
        · rw [if_pos hlt, if_neg (ne_of_lt hlt)]; exact ha_bd j s hs t
        · by_cases heq : j = k
          · subst heq; rw [if_neg hlt, if_pos rfl, if_pos rfl]; exact hsub_bd j s hs t
          · rw [if_neg hlt, if_neg heq, if_neg heq]; exact hb_bd j s hs t)
      r hr y
    rw [Finset.card_fin, hprod_M] at h1
    linarith
  calc ‖∑ k : Fin d, iteratedFDeriv ℝ r (fun z => ∏ j, H k j (z j)) y‖
      ≤ ∑ k : Fin d, ‖iteratedFDeriv ℝ r (fun z => ∏ j, H k j (z j)) y‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin d, (d : ℝ) ^ r * M ^ (d - 1) * δ := Finset.sum_le_sum (fun k _ => hterm k)
    _ = (d : ℝ) * (d : ℝ) ^ r * M ^ (d - 1) * δ := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

private lemma norm_iteratedFDeriv_ofReal_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (r : ℕ) (y : E) :
    ‖iteratedFDeriv ℝ r (fun z : E => (f z : ℂ)) y‖ ≤ ‖iteratedFDeriv ℝ r f y‖ := by
  have hfun : (fun z : E => (f z : ℂ)) = Complex.ofRealCLM ∘ f := rfl
  rw [hfun, Complex.ofRealCLM.iteratedFDeriv_comp_left hf.contDiffAt
    (by exact_mod_cast (le_top : (r : ℕ∞) ≤ ⊤))]
  calc ‖Complex.ofRealCLM.compContinuousMultilinearMap (iteratedFDeriv ℝ r f y)‖
      ≤ ‖Complex.ofRealCLM‖ * ‖iteratedFDeriv ℝ r f y‖ :=
        Complex.ofRealCLM.norm_compContinuousMultilinearMap_le _
    _ ≤ 1 * ‖iteratedFDeriv ℝ r f y‖ := by
        gcongr
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun t => ?_)
        simp
    _ = ‖iteratedFDeriv ℝ r f y‖ := one_mul _

private lemma iteratedFDeriv_eq_zero_of_eventuallyEq_zero {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {y : E} (hf : f =ᶠ[nhds y] 0) :
    ∀ r : ℕ, iteratedFDeriv ℝ r f y = 0 := by
  intro r
  induction r generalizing y with
  | zero =>
    ext m
    simp [hf.eq_of_nhds]
  | succ r ih =>
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    have hev : iteratedFDeriv ℝ r f =ᶠ[nhds y] 0 := by
      filter_upwards [hf.eventuallyEq_nhds] with z hz
      exact ih hz
    rw [hev.fderiv_eq, show (0 : E → ContinuousMultilinearMap ℝ (fun _ : Fin r => E) F) =
      fun _ => 0 from rfl, fderiv_const_apply]
    exact LinearIsometryEquiv.map_zero _

private lemma hasFDerivAt_integral_iteratedFDeriv_step {d : ℕ} {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (h : X → ℂ) (F : X → (Fin d → ℝ) → ℂ) (q : ℕ)
    (hF_smooth : ∀ x, ContDiff ℝ (⊤ : ℕ∞) (F x))
    (hm_q : ∀ y, AEStronglyMeasurable (fun x => h x • iteratedFDeriv ℝ q (F x) y) μ)
    (hm_q1 : ∀ y, AEStronglyMeasurable (fun x => h x • iteratedFDeriv ℝ (q + 1) (F x) y) μ)
    (hB_q : ∃ B : X → ℝ, Integrable B μ ∧ ∀ x y, ‖h x • iteratedFDeriv ℝ q (F x) y‖ ≤ B x)
    (hB_q1 : ∃ B : X → ℝ, Integrable B μ ∧
      ∀ x y, ‖h x • iteratedFDeriv ℝ (q + 1) (F x) y‖ ≤ B x) (y₀ : Fin d → ℝ) :
    HasFDerivAt (fun z => ∫ x, h x • iteratedFDeriv ℝ q (F x) z ∂μ)
      (∫ x, h x • fderiv ℝ (iteratedFDeriv ℝ q (F x)) y₀ ∂μ) y₀ := by
  obtain ⟨Bq, hBq_int, hBq⟩ := hB_q
  obtain ⟨Bq1, hBq1_int, hBq1⟩ := hB_q1
  let cL := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (q + 1) => Fin d → ℝ) ℂ
  have hcL_eq : ∀ x z, h x • fderiv ℝ (iteratedFDeriv ℝ q (F x)) z =
      cL (h x • iteratedFDeriv ℝ (q + 1) (F x) z) := by
    intro x z
    rw [iteratedFDeriv_succ_eq_comp_left (n := q), Function.comp_apply]
    ext v m; simp [cL]
  have hF'm : AEStronglyMeasurable
      (fun x => h x • fderiv ℝ (iteratedFDeriv ℝ q (F x)) y₀) μ :=
    (cL.continuous.comp_aestronglyMeasurable (hm_q1 y₀)).congr
      (Eventually.of_forall (fun x => (hcL_eq x y₀).symm))
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := μ) (x₀ := y₀) (s := Set.univ)
    (F := fun z x => h x • iteratedFDeriv ℝ q (F x) z)
    (F' := fun z x => h x • fderiv ℝ (iteratedFDeriv ℝ q (F x)) z)
    (bound := Bq1)
    Filter.univ_mem
    (Eventually.of_forall hm_q)
    (hBq_int.mono' (hm_q y₀) (Eventually.of_forall (fun x => hBq x y₀)))
    hF'm
    (Eventually.of_forall (fun x z _ => by rw [hcL_eq x z, cL.norm_map]; exact hBq1 x z))
    hBq1_int
    (Eventually.of_forall (fun x z _ => by
      have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ q (F x)) z :=
        ((contDiff_iff_continuous_differentiable.mp
          ((hF_smooth x).of_le
            (WithTop.coe_le_coe.mpr (le_top : ((q + 1 : ℕ) : ℕ∞) ≤ ⊤)))).2 q
          (by exact_mod_cast Nat.lt_succ_self q)) z
      exact hdiff.hasFDerivAt.const_smul (h x)))

private lemma iteratedFDeriv_integral_smul {d : ℕ} {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (h : X → ℂ) (F : X → (Fin d → ℝ) → ℂ) (N : ℕ)
    (hF_smooth : ∀ x, ContDiff ℝ (⊤ : ℕ∞) (F x))
    (hF_meas : ∀ q ≤ N, ∀ y,
      AEStronglyMeasurable (fun x => h x • iteratedFDeriv ℝ q (F x) y) μ)
    (hF_bound : ∀ q ≤ N, ∃ B : X → ℝ, Integrable B μ ∧
      ∀ x y, ‖h x • iteratedFDeriv ℝ q (F x) y‖ ≤ B x) :
    (∀ q ≤ N, ∀ y : Fin d → ℝ,
      iteratedFDeriv ℝ q (fun z => ∫ x, h x • F x z ∂μ) y =
        ∫ x, h x • iteratedFDeriv ℝ q (F x) y ∂μ) ∧
    (∀ q < N, Differentiable ℝ (iteratedFDeriv ℝ q (fun z => ∫ x, h x • F x z ∂μ))) ∧
    (∀ q ≤ N, Continuous (iteratedFDeriv ℝ q (fun z => ∫ x, h x • F x z ∂μ))) := by
  have heq : ∀ q ≤ N, ∀ y : Fin d → ℝ,
      iteratedFDeriv ℝ q (fun z => ∫ x, h x • F x z ∂μ) y =
        ∫ x, h x • iteratedFDeriv ℝ q (F x) y ∂μ := by
    intro q
    induction q with
    | zero =>
      intro _ y
      let e0 : ℂ →L[ℝ] ((Fin d → ℝ) [×0]→L[ℝ] ℂ) :=
        (continuousMultilinearCurryFin0 ℝ (Fin d → ℝ) ℂ).symm.toContinuousLinearMap
      obtain ⟨B0, hB0_int, hB0⟩ := hF_bound 0 (Nat.zero_le N)
      have hint0 : Integrable (fun x => h x • F x y) μ := by
        have hm0 : AEStronglyMeasurable (fun x => h x • F x y) μ :=
          ((continuousMultilinearCurryFin0 ℝ (Fin d → ℝ) ℂ).continuous.comp_aestronglyMeasurable
            (hF_meas 0 (Nat.zero_le N) y)).congr (Eventually.of_forall (fun x => by
              change (continuousMultilinearCurryFin0 ℝ (Fin d → ℝ) ℂ)
                (h x • iteratedFDeriv ℝ 0 (F x) y) = h x • F x y
              simp [continuousMultilinearCurryFin0_apply]))
        refine hB0_int.mono' hm0 (Eventually.of_forall (fun x => by
          have := hB0 x y
          rw [norm_smul, norm_iteratedFDeriv_zero] at this
          simpa [norm_smul] using this))
      have hcomp := e0.integral_comp_comm hint0
      have heq_f : ∀ x, e0 (h x • F x y) = h x • iteratedFDeriv ℝ 0 (F x) y := by
        intro x; ext m; simp [e0]
      simp_rw [heq_f] at hcomp
      rw [hcomp]
      ext m; simp [e0]
    | succ q ih =>
      intro hqN y₀
      have hstep := hasFDerivAt_integral_iteratedFDeriv_step h F q hF_smooth
        (hF_meas q (by omega)) (hF_meas (q + 1) hqN)
        (hF_bound q (by omega)) (hF_bound (q + 1) hqN) y₀
      have heq_fun : iteratedFDeriv ℝ q (fun z => ∫ x, h x • F x z ∂μ) =
          fun z => ∫ x, h x • iteratedFDeriv ℝ q (F x) z ∂μ := funext (ih (by omega))
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, heq_fun, hstep.fderiv]
      let cL := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (q + 1) => Fin d → ℝ) ℂ
      rw [cL.symm_apply_eq]
      have hcomm := @ContinuousLinearEquiv.integral_comp_comm X
        ((Fin d → ℝ) [×(q + 1)]→L[ℝ] ℂ)
        ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ) [×q]→L[ℝ] ℂ)
        _ μ ℝ _ _ _ _ _ _ _ cL.toContinuousLinearEquiv
        (fun x => h x • iteratedFDeriv ℝ (q + 1) (F x) y₀)
      change _ = cL.toContinuousLinearEquiv _
      rw [← hcomm]
      refine integral_congr_ae (Eventually.of_forall (fun x => ?_))
      dsimp only
      rw [iteratedFDeriv_succ_eq_comp_left (n := q), Function.comp_apply]
      ext v m; simp [cL]
  refine ⟨heq, fun q hq => ?_, fun q hq => ?_⟩
  · intro y₀
    rw [show iteratedFDeriv ℝ q (fun z => ∫ x, h x • F x z ∂μ) =
      fun z => ∫ x, h x • iteratedFDeriv ℝ q (F x) z ∂μ from funext (heq q (le_of_lt hq))]
    exact (hasFDerivAt_integral_iteratedFDeriv_step h F q hF_smooth
      (hF_meas q (le_of_lt hq)) (hF_meas (q + 1) hq)
      (hF_bound q (le_of_lt hq)) (hF_bound (q + 1) hq) y₀).differentiableAt
  · rw [show iteratedFDeriv ℝ q (fun z => ∫ x, h x • F x z ∂μ) =
      fun z => ∫ x, h x • iteratedFDeriv ℝ q (F x) z ∂μ from funext (heq q hq)]
    obtain ⟨Bq, hBq_int, hBq⟩ := hF_bound q hq
    refine continuous_of_dominated (bound := Bq) (fun y => hF_meas q hq y)
      (fun y => Eventually.of_forall (fun x => hBq x y)) hBq_int
      (Eventually.of_forall (fun x => ?_))
    exact (continuous_const (y := h x)).smul ((hF_smooth x).continuous_iteratedFDeriv
      (WithTop.coe_le_coe.mpr (le_top : (q : ℕ∞) ≤ ⊤)))

/-! ### Step 4.6: Exact `box`/`subbox` partition and mollified test function `φEps` -/

private def gridPt (R : ℝ) (M i : ℕ) : ℝ := -R + (i : ℝ) * (2 * R / (M : ℝ))

private def gridIoc (R : ℝ) (M : ℕ) (i : Fin M) : Set ℝ :=
  Set.Ioc (gridPt R M i.1) (gridPt R M (i.1 + 1))

private def box (d : ℕ) (R : ℝ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ (fun _ => Set.Ioc (-R) R)

private def subbox (d : ℕ) (R : ℝ) (M : ℕ) (k : Fin d → Fin M) : Set (Fin d → ℝ) :=
  Set.pi Set.univ (fun j => gridIoc R M (k j))

private def subboxPt (d : ℕ) (R : ℝ) (M : ℕ) (k : Fin d → Fin M) : Fin d → ℝ :=
  fun j => gridPt R M (k j).1

private lemma gridPt_mono {R : ℝ} (hR : 0 < R) {M : ℕ} (hM : 0 < M) {i j : ℕ} (hij : i ≤ j) :
    gridPt R M i ≤ gridPt R M j := by
  unfold gridPt
  have hstep : 0 ≤ 2 * R / (M : ℝ) := by positivity
  have hijR : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
  linarith [mul_le_mul_of_nonneg_right hijR hstep]

private lemma gridIoc_disjoint {R : ℝ} (hR : 0 < R) {M : ℕ} (hM : 0 < M) :
    Pairwise (Function.onFun Disjoint (gridIoc R M)) := by
  intro i₁ i₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro t ht1 ht2
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hle : gridPt R M (i₁.1 + 1) ≤ gridPt R M i₂.1 := gridPt_mono hR hM (by omega)
    linarith [ht1.2, ht2.1]
  · have hle : gridPt R M (i₂.1 + 1) ≤ gridPt R M i₁.1 := gridPt_mono hR hM (by omega)
    linarith [ht2.2, ht1.1]

private lemma iUnion_gridIoc {R : ℝ} (hR : 0 < R) {M : ℕ} (hM : 0 < M) :
    (⋃ i : Fin M, gridIoc R M i) = Set.Ioc (-R) R := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  ext t
  simp only [Set.mem_iUnion, gridIoc, Set.mem_Ioc]
  constructor
  · rintro ⟨i, h1, h2⟩
    have h0 : gridPt R M 0 = -R := by unfold gridPt; simp
    have htop : gridPt R M M = R := by
      unfold gridPt; field_simp [ne_of_gt hMpos]; ring
    exact ⟨lt_of_le_of_lt (h0 ▸ gridPt_mono hR hM (Nat.zero_le i.1)) h1,
      calc t ≤ gridPt R M (i.1 + 1) := h2
        _ ≤ gridPt R M M := gridPt_mono hR hM (by omega)
        _ = R := htop⟩
  · rintro ⟨h1, h2⟩
    let u : ℝ := (t + R) * (M : ℝ) / (2 * R)
    have hu_pos : 0 < u := div_pos (mul_pos (by linarith) hMpos) (by linarith)
    have hu_le : u ≤ (M : ℝ) := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 * R)]
      nlinarith
    let c : ℕ := Nat.ceil u
    have hc_pos : 1 ≤ c := by
      by_contra h0
      have hc0 : c = 0 := by omega
      have : u ≤ 0 := by
        have := Nat.le_ceil u
        change u ≤ (c : ℝ) at this
        rw [hc0, Nat.cast_zero] at this
        exact this
      linarith
    have hc_le : c ≤ M := Nat.ceil_le.mpr hu_le
    refine ⟨⟨c - 1, by omega⟩, ?_, ?_⟩
    · have hlt : ((c - 1 : ℕ) : ℝ) < u := by
        by_contra hge
        have : c ≤ c - 1 := Nat.ceil_le.mpr (not_lt.mp hge)
        omega
      unfold gridPt
      dsimp only [u] at hlt
      have hmul := (lt_div_iff₀ (by linarith : (0 : ℝ) < 2 * R)).mp hlt
      have hstep : ((c - 1 : ℕ) : ℝ) * (2 * R / (M : ℝ)) < t + R := by
        rw [mul_div_assoc', div_lt_iff₀ hMpos]
        linarith
      linarith
    · have hle : u ≤ (c : ℝ) := Nat.le_ceil u
      have hsucc : c - 1 + 1 = c := by omega
      unfold gridPt
      rw [hsucc]
      dsimp only [u] at hle
      have hmul := (div_le_iff₀ (by linarith : (0 : ℝ) < 2 * R)).mp hle
      have hstep : t + R ≤ (c : ℝ) * (2 * R / (M : ℝ)) := by
        rw [mul_div_assoc', le_div_iff₀ hMpos]
        linarith
      linarith

private lemma subbox_measurableSet (d : ℕ) (R : ℝ) (M : ℕ) (k : Fin d → Fin M) :
    MeasurableSet (subbox d R M k) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ioc)

private lemma box_measurableSet (d : ℕ) (R : ℝ) : MeasurableSet (box d R) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ioc)

private lemma subbox_disjoint (d : ℕ) {R : ℝ} (hR : 0 < R) {M : ℕ} (hM : 0 < M) :
    Pairwise (Function.onFun Disjoint (subbox d R M)) := by
  intro k₁ k₂ hne
  have hex : ∃ j : Fin d, k₁ j ≠ k₂ j := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨j, hj⟩ := hex
  rw [Function.onFun, Set.disjoint_left]
  intro x hx1 hx2
  exact Set.disjoint_left.mp (gridIoc_disjoint hR hM hj) (hx1 j trivial) (hx2 j trivial)

private lemma iUnion_subbox (d : ℕ) {R : ℝ} (hR : 0 < R) {M : ℕ} (hM : 0 < M) :
    (⋃ k ∈ (Finset.univ : Finset (Fin d → Fin M)), subbox d R M k) = box d R := by
  ext x
  simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and, subbox, box, Set.mem_pi,
    Set.mem_univ, forall_true_left]
  constructor
  · rintro ⟨k, hk⟩ j
    have : x j ∈ ⋃ i : Fin M, gridIoc R M i := Set.mem_iUnion.mpr ⟨k j, hk j⟩
    rwa [iUnion_gridIoc hR hM] at this
  · intro hx
    have hmem : ∀ j : Fin d, ∃ i : Fin M, x j ∈ gridIoc R M i := by
      intro j
      have := hx j
      rw [← iUnion_gridIoc hR hM, Set.mem_iUnion] at this
      exact this
    choose k hk using hmem
    exact ⟨k, hk⟩

private lemma volume_subbox_eq (d : ℕ) {R : ℝ} (hR : 0 < R) {M : ℕ} (hM : 0 < M)
    (k : Fin d → Fin M) :
    (volume : Measure (Fin d → ℝ)) (subbox d R M k) = ENNReal.ofReal ((2 * R / (M : ℝ)) ^ d) := by
  show Measure.pi (fun _ : Fin d => (volume : Measure ℝ))
    (Set.univ.pi (fun j => gridIoc R M (k j))) = _
  rw [Measure.pi_pi]
  have hdiff : ∀ i : Fin M, gridPt R M (i.1 + 1) - gridPt R M i.1 = 2 * R / (M : ℝ) := by
    intro i; unfold gridPt; push_cast; ring
  have h1 : ∀ j : Fin d, (volume : Measure ℝ) (gridIoc R M (k j)) =
      ENNReal.ofReal (2 * R / (M : ℝ)) := by
    intro j; unfold gridIoc; rw [Real.volume_Ioc, hdiff (k j)]
  simp_rw [h1]
  rw [Finset.prod_const, Finset.card_fin, ← ENNReal.ofReal_pow (by positivity)]

private lemma volume_subbox_lt_top (d : ℕ) {R : ℝ} (hR : 0 < R) {M : ℕ} (hM : 0 < M)
    (k : Fin d → Fin M) :
    (volume : Measure (Fin d → ℝ)) (subbox d R M k) < ⊤ := by
  rw [volume_subbox_eq d hR hM k]; exact ENNReal.ofReal_lt_top

private lemma volume_real_subbox (d : ℕ) {R : ℝ} (hR : 0 < R) {M : ℕ} (hM : 0 < M)
    (k : Fin d → Fin M) :
    (volume : Measure (Fin d → ℝ)).real (subbox d R M k) = (2 * R / (M : ℝ)) ^ d := by
  rw [Measure.real, volume_subbox_eq d hR hM k, ENNReal.toReal_ofReal (by positivity)]

private lemma norm_sub_subboxPt_le (d : ℕ) {R : ℝ} (hR : 0 < R) {M : ℕ} (hM : 0 < M)
    (k : Fin d → Fin M) {x : Fin d → ℝ} (hx : x ∈ subbox d R M k) :
    ‖x - subboxPt d R M k‖ ≤ 2 * R / (M : ℝ) := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  have hj := hx j trivial
  dsimp only [gridIoc, Set.mem_Ioc] at hj
  have hdiff : gridPt R M ((k j).1 + 1) - gridPt R M (k j).1 = 2 * R / (M : ℝ) := by
    unfold gridPt; push_cast; ring
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_of_pos (by dsimp [subboxPt]; linarith [hj.1])]
  dsimp only [subboxPt]
  linarith [hj.2]

private lemma norm_subboxPt_le (d : ℕ) {R : ℝ} (hR : 0 < R) {M : ℕ} (hM : 0 < M)
    (k : Fin d → Fin M) : ‖subboxPt d R M k‖ ≤ R := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [pi_norm_le_iff_of_nonneg (le_of_lt hR)]
  intro j
  rw [Real.norm_eq_abs, abs_le]
  have h0 : gridPt R M 0 = -R := by unfold gridPt; simp
  have htop : gridPt R M M = R := by
    unfold gridPt; field_simp [ne_of_gt hMpos]; ring
  exact ⟨calc -R = gridPt R M 0 := h0.symm
      _ ≤ gridPt R M (k j).1 := gridPt_mono hR hM (Nat.zero_le _),
    calc gridPt R M (k j).1 ≤ gridPt R M M := gridPt_mono hR hM (le_of_lt (k j).2)
      _ = R := htop⟩

private lemma norm_le_of_mem_box {d : ℕ} {R : ℝ} (hR : 0 ≤ R) {x : Fin d → ℝ}
    (hx : x ∈ box d R) : ‖x‖ ≤ R := by
  rw [pi_norm_le_iff_of_nonneg hR]
  intro j
  have hj := hx j trivial
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨le_of_lt hj.1, hj.2⟩

private lemma le_norm_of_notMem_box {d : ℕ} {R : ℝ} {x : Fin d → ℝ}
    (hx : x ∉ box d R) : R ≤ ‖x‖ := by
  by_contra hlt
  push Not at hlt
  refine hx (fun j _ => ?_)
  have hj : |x j| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x j
  rw [Set.mem_Ioc]
  exact ⟨by linarith [neg_abs_le (x j)], by linarith [le_abs_self (x j)]⟩

private lemma integral_box_eq_sum_subbox {d : ℕ} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {R : ℝ} (hR : 0 < R) {M : ℕ} (hM : 0 < M) {H : (Fin d → ℝ) → G}
    (hH : Integrable H volume) :
    ∫ x in box d R, H x = ∑ k : Fin d → Fin M, ∫ x in subbox d R M k, H x := by
  rw [← iUnion_subbox d hR hM]
  exact integral_biUnion_finset Finset.univ (fun k _ => subbox_measurableSet d R M k)
    (fun k₁ _ k₂ _ hne => subbox_disjoint d hR hM hne)
    (fun k _ => hH.integrableOn)

private def ρEpsProd (d : ℕ) (ε : ℝ) (u : Fin d → ℝ) : ℝ := ∏ j : Fin d, mollEps ε (u j)

private lemma ρEpsProd_nonneg (d : ℕ) {ε : ℝ} (hε : 0 < ε) (u : Fin d → ℝ) :
    0 ≤ ρEpsProd d ε u :=
  Finset.prod_nonneg (fun j _ => mollEps_nonneg hε (u j))

private lemma ρEpsProd_integrable (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Integrable (ρEpsProd d ε) volume :=
  integrable_prod_pi (fun _ => mollEps ε) (fun _ => mollEps_integrable hε)

private lemma ρEpsProd_integral (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∫ u : Fin d → ℝ, ρEpsProd d ε u = 1 := by
  unfold ρEpsProd
  rw [integral_prod_pi_eq]
  simp [mollEps_integral hε]

private lemma ρEpsProd_eq_zero_of_norm_gt (d : ℕ) {ε : ℝ} (hε : 0 < ε) {u : Fin d → ℝ}
    (hu : ε < ‖u‖) : ρEpsProd d ε u = 0 := by
  have hex : ∃ j : Fin d, ε < |u j| := by
    by_contra hall
    push Not at hall
    have hle : ‖u‖ ≤ ε := (pi_norm_le_iff_of_nonneg (le_of_lt hε)).mpr
      (fun j => by simpa [Real.norm_eq_abs] using hall j)
    linarith
  obtain ⟨j, hj⟩ := hex
  exact Finset.prod_eq_zero (Finset.mem_univ j) (mollEps_eq_zero_of_abs_ge hε (u j) (le_of_lt hj))

private def φEpsFun {d : ℕ} (ε : ℝ) (φ : 𝓢(Fin d → ℝ, ℂ)) (y : Fin d → ℝ) : ℂ :=
  ∫ u : Fin d → ℝ, ((ρEpsProd d ε u : ℝ) : ℂ) * φ (y - u)

private lemma φEpsFun_iteratedFDeriv {d : ℕ} {ε : ℝ} (hε : 0 < ε) (φ : 𝓢(Fin d → ℝ, ℂ)) :
    (∀ q : ℕ, ∀ y : Fin d → ℝ,
      iteratedFDeriv ℝ q (φEpsFun ε φ) y =
        ∫ u : Fin d → ℝ, ((ρEpsProd d ε u : ℝ) : ℂ) • iteratedFDeriv ℝ q (⇑φ) (y - u)) ∧
    ContDiff ℝ (⊤ : ℕ∞) (φEpsFun ε φ) := by
  have hN : ∀ N : ℕ,
      (∀ q ≤ N, ∀ y : Fin d → ℝ,
        iteratedFDeriv ℝ q (φEpsFun ε φ) y =
          ∫ u : Fin d → ℝ, ((ρEpsProd d ε u : ℝ) : ℂ) • iteratedFDeriv ℝ q (⇑φ) (y - u)) ∧
      (∀ q < N, Differentiable ℝ (iteratedFDeriv ℝ q (φEpsFun ε φ))) ∧
      (∀ q ≤ N, Continuous (iteratedFDeriv ℝ q (φEpsFun ε φ))) := by
    intro N
    have h := iteratedFDeriv_integral_smul (μ := (volume : Measure (Fin d → ℝ)))
      (h := fun u => ((ρEpsProd d ε u : ℝ) : ℂ)) (F := fun u z => φ (z - u)) N
      (fun u => φ.smooth'.comp (contDiff_id.sub contDiff_const))
      (fun q _ y => by
        have hc1 : Continuous (fun u : Fin d → ℝ => ((ρEpsProd d ε u : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp
            (continuous_finsetProd _ (fun j _ =>
              (mollEps_contDiff hε).continuous.comp (continuous_apply j)))
        have hc2 : Continuous (fun u : Fin d → ℝ =>
            iteratedFDeriv ℝ q (fun z => φ (z - u)) y) := by
          have heq : (fun u : Fin d → ℝ => iteratedFDeriv ℝ q (fun z => φ (z - u)) y) =
              fun u => iteratedFDeriv ℝ q (⇑φ) (y - u) :=
            funext (fun u => iteratedFDeriv_comp_sub q u y)
          rw [heq]
          exact (φ.smooth'.continuous_iteratedFDeriv
            (WithTop.coe_le_coe.mpr (le_top : (q : ℕ∞) ≤ ⊤))).comp
            (continuous_const.sub continuous_id)
        exact (hc1.smul hc2).aestronglyMeasurable)
      (fun q _ => by
        obtain ⟨Cq, _, hbd⟩ := φ.decay 0 q
        refine ⟨fun u => Cq * ρEpsProd d ε u, (ρEpsProd_integrable d hε).const_mul Cq,
          fun u y => ?_⟩
        rw [iteratedFDeriv_comp_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (ρEpsProd_nonneg d hε u)]
        have hq := hbd (y - u); rw [pow_zero, one_mul] at hq
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hq (ρEpsProd_nonneg d hε u))
    refine ⟨fun q hq y => ?_, h.2.1, h.2.2⟩
    have h1 := h.1 q hq y
    simp_rw [iteratedFDeriv_comp_sub] at h1
    exact h1
  refine ⟨fun q y => (hN q).1 q le_rfl y, ?_⟩
  rw [contDiff_iff_continuous_differentiable]
  exact ⟨fun m _ => (hN m).2.2 m le_rfl, fun m _ => (hN (m + 1)).2.1 m (Nat.lt_succ_self m)⟩

private def φEps {d : ℕ} (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (φ : 𝓢(Fin d → ℝ, ℂ)) : 𝓢(Fin d → ℝ, ℂ) where
  toFun := φEpsFun ε φ
  smooth' := (φEpsFun_iteratedFDeriv hε φ).2
  decay' k q := by
    obtain ⟨C0, _, h0⟩ := φ.decay 0 q
    obtain ⟨Ck, _, hk⟩ := φ.decay k q
    refine ⟨(2 : ℝ) ^ k * (C0 + Ck), fun y => ?_⟩
    rw [(φEpsFun_iteratedFDeriv hε φ).1 q y]
    have hle_int : ‖∫ u : Fin d → ℝ, ((ρEpsProd d ε u : ℝ) : ℂ) •
        iteratedFDeriv ℝ q (⇑φ) (y - u)‖ ≤
        ∫ u : Fin d → ℝ, ρEpsProd d ε u * ‖iteratedFDeriv ℝ q (⇑φ) (y - u)‖ := by
      refine le_trans (norm_integral_le_integral_norm _) (le_of_eq ?_)
      refine integral_congr_ae (Eventually.of_forall (fun u => ?_))
      dsimp only
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ρEpsProd_nonneg d hε u)]
    have hint1 : Integrable (fun u : Fin d → ℝ =>
        ρEpsProd d ε u * ‖iteratedFDeriv ℝ q (⇑φ) (y - u)‖) volume := by
      refine ((ρEpsProd_integrable d hε).mul_const C0).mono' ?_ (Eventually.of_forall (fun u => ?_))
      · exact ((continuous_finsetProd _ (fun j _ =>
          (mollEps_contDiff hε).continuous.comp (continuous_apply j))).mul
          ((φ.smooth'.continuous_iteratedFDeriv
            (WithTop.coe_le_coe.mpr (le_top : (q : ℕ∞) ≤ ⊤))).comp
            (continuous_const.sub continuous_id)).norm).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ρEpsProd_nonneg d hε u) (norm_nonneg _))]
        have hq := h0 (y - u); rw [pow_zero, one_mul] at hq
        exact mul_le_mul_of_nonneg_left hq (ρEpsProd_nonneg d hε u)
    calc ‖y‖ ^ k * ‖∫ u : Fin d → ℝ, ((ρEpsProd d ε u : ℝ) : ℂ) •
            iteratedFDeriv ℝ q (⇑φ) (y - u)‖
        ≤ ‖y‖ ^ k * ∫ u : Fin d → ℝ, ρEpsProd d ε u * ‖iteratedFDeriv ℝ q (⇑φ) (y - u)‖ :=
          mul_le_mul_of_nonneg_left hle_int (pow_nonneg (norm_nonneg y) k)
      _ = ∫ u : Fin d → ℝ, ‖y‖ ^ k * (ρEpsProd d ε u * ‖iteratedFDeriv ℝ q (⇑φ) (y - u)‖) :=
          (integral_const_mul _ _).symm
      _ ≤ ∫ u : Fin d → ℝ, ((2 : ℝ) ^ k * (C0 + Ck)) * ρEpsProd d ε u := by
          refine integral_mono (hint1.const_mul _) ((ρEpsProd_integrable d hε).const_mul _)
            (fun u => ?_)
          by_cases hu : ε < ‖u‖
          · rw [ρEpsProd_eq_zero_of_norm_gt d hε hu, zero_mul, mul_zero, mul_zero]
          · push Not at hu
            have hy_le : ‖y‖ ≤ 1 + ‖y - u‖ := by
              have := norm_add_le (y - u) u
              rw [sub_add_cancel] at this; linarith
            have hpow : ‖y‖ ^ k ≤ (2 : ℝ) ^ k * (1 + ‖y - u‖ ^ k) := by
              calc ‖y‖ ^ k ≤ (1 + ‖y - u‖) ^ k := pow_le_pow_left₀ (norm_nonneg y) hy_le k
                _ ≤ (2 : ℝ) ^ k * (1 + ‖y - u‖ ^ k) := by
                    by_cases h1 : ‖y - u‖ ≤ 1
                    · calc (1 + ‖y - u‖) ^ k ≤ (1 + 1 : ℝ) ^ k :=
                            pow_le_pow_left₀ (by positivity) (by linarith) k
                        _ = 2 ^ k * 1 := by norm_num
                        _ ≤ 2 ^ k * (1 + ‖y - u‖ ^ k) :=
                            mul_le_mul_of_nonneg_left
                              (by linarith [pow_nonneg (norm_nonneg (y - u)) k]) (by positivity)
                    · push Not at h1
                      calc (1 + ‖y - u‖) ^ k ≤ (‖y - u‖ + ‖y - u‖) ^ k :=
                            pow_le_pow_left₀ (by positivity) (by linarith) k
                        _ = 2 ^ k * ‖y - u‖ ^ k := by rw [← two_mul, mul_pow]
                        _ ≤ 2 ^ k * (1 + ‖y - u‖ ^ k) :=
                            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            have h0u := h0 (y - u); rw [pow_zero, one_mul] at h0u
            have hku := hk (y - u)
            have hmain : ‖y‖ ^ k * ‖iteratedFDeriv ℝ q (⇑φ) (y - u)‖ ≤ (2 : ℝ) ^ k * (C0 + Ck) :=
              calc ‖y‖ ^ k * ‖iteratedFDeriv ℝ q (⇑φ) (y - u)‖
                  ≤ ((2 : ℝ) ^ k * (1 + ‖y - u‖ ^ k)) * ‖iteratedFDeriv ℝ q (⇑φ) (y - u)‖ :=
                    mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
                _ = (2 : ℝ) ^ k * (‖iteratedFDeriv ℝ q (⇑φ) (y - u)‖ +
                      ‖y - u‖ ^ k * ‖iteratedFDeriv ℝ q (⇑φ) (y - u)‖) := by ring
                _ ≤ (2 : ℝ) ^ k * (C0 + Ck) :=
                    mul_le_mul_of_nonneg_left (add_le_add h0u hku) (by positivity)
            calc ‖y‖ ^ k * (ρEpsProd d ε u * ‖iteratedFDeriv ℝ q (⇑φ) (y - u)‖)
                = (‖y‖ ^ k * ‖iteratedFDeriv ℝ q (⇑φ) (y - u)‖) * ρEpsProd d ε u := by ring
              _ ≤ ((2 : ℝ) ^ k * (C0 + Ck)) * ρEpsProd d ε u :=
                  mul_le_mul_of_nonneg_right hmain (ρEpsProd_nonneg d hε u)
      _ = (2 : ℝ) ^ k * (C0 + Ck) := by rw [integral_const_mul, ρEpsProd_integral d hε, mul_one]

private lemma schwartz_iteratedFDeriv_sub {d : ℕ} (a b : 𝓢(Fin d → ℝ, ℂ)) (q : ℕ)
    (y : Fin d → ℝ) :
    iteratedFDeriv ℝ q (⇑(a - b)) y =
      iteratedFDeriv ℝ q (⇑a) y - iteratedFDeriv ℝ q (⇑b) y := by
  have hfun : (⇑(a - b) : (Fin d → ℝ) → ℂ) = ⇑a - ⇑b := rfl
  rw [hfun, iteratedFDeriv_sub (a.smooth (q : ℕ)) (b.smooth (q : ℕ)), Pi.sub_apply]

private lemma φEps_sub_one_add_bound {d : ℕ} (φ : 𝓢(Fin d → ℝ, ℂ)) (P K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1),
      ∀ q ≤ K, ∀ y : Fin d → ℝ,
        (1 + ‖y‖) ^ P * ‖iteratedFDeriv ℝ q (⇑(φEps ε hε hε1 φ - φ)) y‖ ≤ C * ε := by
  have hdecay : ∀ q : ℕ, ∃ Cq : ℝ, 0 ≤ Cq ∧
      ∀ w : Fin d → ℝ, (1 + ‖w‖) ^ P * ‖iteratedFDeriv ℝ (q + 1) (⇑φ) w‖ ≤ Cq := by
    intro q
    obtain ⟨C0, _, h0⟩ := φ.decay 0 (q + 1)
    obtain ⟨CP, _, hP⟩ := φ.decay P (q + 1)
    refine ⟨(2 : ℝ) ^ P * (C0 + CP), by positivity, fun w => ?_⟩
    have hpow : (1 + ‖w‖) ^ P ≤ (2 : ℝ) ^ P * (1 + ‖w‖ ^ P) := by
      by_cases h1 : ‖w‖ ≤ 1
      · calc (1 + ‖w‖) ^ P ≤ (1 + 1 : ℝ) ^ P := pow_le_pow_left₀ (by positivity) (by linarith) P
          _ = 2 ^ P * 1 := by norm_num
          _ ≤ 2 ^ P * (1 + ‖w‖ ^ P) :=
              mul_le_mul_of_nonneg_left (by linarith [pow_nonneg (norm_nonneg w) P]) (by positivity)
      · push Not at h1
        calc (1 + ‖w‖) ^ P ≤ (‖w‖ + ‖w‖) ^ P := pow_le_pow_left₀ (by positivity) (by linarith) P
          _ = 2 ^ P * ‖w‖ ^ P := by rw [← two_mul, mul_pow]
          _ ≤ 2 ^ P * (1 + ‖w‖ ^ P) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h0w := h0 w; rw [pow_zero, one_mul] at h0w
    calc (1 + ‖w‖) ^ P * ‖iteratedFDeriv ℝ (q + 1) (⇑φ) w‖
        ≤ ((2 : ℝ) ^ P * (1 + ‖w‖ ^ P)) * ‖iteratedFDeriv ℝ (q + 1) (⇑φ) w‖ :=
          mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ = (2 : ℝ) ^ P * (‖iteratedFDeriv ℝ (q + 1) (⇑φ) w‖ +
            ‖w‖ ^ P * ‖iteratedFDeriv ℝ (q + 1) (⇑φ) w‖) := by ring
      _ ≤ (2 : ℝ) ^ P * (C0 + CP) :=
          mul_le_mul_of_nonneg_left (add_le_add h0w (hP w)) (by positivity)
  choose Cq hCq_nn hCq using hdecay
  let Cmax : ℝ := ∑ i ∈ Finset.range (K + 1), Cq i
  refine ⟨(2 : ℝ) ^ P * Cmax,
    mul_nonneg (by positivity) (Finset.sum_nonneg (fun i _ => hCq_nn i)),
    fun ε hε hε1 q hq y => ?_⟩
  have hCq_le : Cq q ≤ Cmax :=
    Finset.single_le_sum (fun i _ => hCq_nn i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hq))
  have hsub_eq : iteratedFDeriv ℝ q (⇑(φEps ε hε hε1 φ - φ)) y =
      ∫ u : Fin d → ℝ, ((ρEpsProd d ε u : ℝ) : ℂ) •
        (iteratedFDeriv ℝ q (⇑φ) (y - u) - iteratedFDeriv ℝ q (⇑φ) y) := by
    rw [schwartz_iteratedFDeriv_sub]
    change iteratedFDeriv ℝ q (φEpsFun ε φ) y - iteratedFDeriv ℝ q (⇑φ) y = _
    rw [(φEpsFun_iteratedFDeriv hε φ).1 q y]
    have h1 : iteratedFDeriv ℝ q (⇑φ) y =
        ∫ u : Fin d → ℝ, ((ρEpsProd d ε u : ℝ) : ℂ) • iteratedFDeriv ℝ q (⇑φ) y := by
      have hsc : (∫ u : Fin d → ℝ, ((ρEpsProd d ε u : ℝ) : ℂ) • iteratedFDeriv ℝ q (⇑φ) y) =
          (∫ u : Fin d → ℝ, ((ρEpsProd d ε u : ℝ) : ℂ)) • iteratedFDeriv ℝ q (⇑φ) y :=
        integral_smul_const _ _
      rw [hsc, ← ofReal_integral_eq, ρEpsProd_integral d hε, Complex.ofReal_one, one_smul]
    nth_rw 1 [h1]
    have hintA : Integrable (fun u : Fin d → ℝ =>
        ((ρEpsProd d ε u : ℝ) : ℂ) • iteratedFDeriv ℝ q (⇑φ) (y - u)) volume := by
      obtain ⟨B0, _, hB0⟩ := φ.decay 0 q
      refine ((ρEpsProd_integrable d hε).mul_const B0).mono' ?_ (Eventually.of_forall (fun u => ?_))
      · exact ((Complex.continuous_ofReal.comp (continuous_finsetProd _ (fun j _ =>
          (mollEps_contDiff hε).continuous.comp (continuous_apply j)))).smul
          ((φ.smooth'.continuous_iteratedFDeriv
            (WithTop.coe_le_coe.mpr (le_top : (q : ℕ∞) ≤ ⊤))).comp
            (continuous_const.sub continuous_id))).aestronglyMeasurable
      · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ρEpsProd_nonneg d hε u)]
        have := hB0 (y - u); rw [pow_zero, one_mul] at this
        exact mul_le_mul_of_nonneg_left this (ρEpsProd_nonneg d hε u)
    have hintB : Integrable (fun u : Fin d → ℝ =>
        ((ρEpsProd d ε u : ℝ) : ℂ) • iteratedFDeriv ℝ q (⇑φ) y) volume :=
      ((ρEpsProd_integrable d hε).ofReal).smul_const _
    rw [← integral_sub hintA hintB]
    refine integral_congr_ae (Eventually.of_forall (fun u => by dsimp only; rw [smul_sub]))
  rw [hsub_eq]
  have hmv_u : ∀ u : Fin d → ℝ, ‖u‖ ≤ ε →
      (1 + ‖y‖) ^ P * ‖iteratedFDeriv ℝ q (⇑φ) (y - u) - iteratedFDeriv ℝ q (⇑φ) y‖ ≤
        (2 : ℝ) ^ P * Cmax * ε := by
    intro u hu
    let cL := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (q + 1) => Fin d → ℝ) ℂ
    have hpy : 0 < 1 + ‖y‖ := by linarith [norm_nonneg y]
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
      (f := iteratedFDeriv ℝ q (⇑φ)) (s := Metric.closedBall y 1)
      (x := y) (y := y - u) (C := (2 : ℝ) ^ P * Cmax / (1 + ‖y‖) ^ P)
      (fun w _ =>
        ((contDiff_iff_continuous_differentiable.mp
          (φ.smooth'.of_le (WithTop.coe_le_coe.mpr (le_top : ((q + 1 : ℕ) : ℕ∞) ≤ ⊤)))).2 q
          (by exact_mod_cast Nat.lt_succ_self q)) w)
      (fun w hw => by
        have hdist : ‖w - y‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
        have hyle : 1 + ‖y‖ ≤ 2 * (1 + ‖w‖) := by
          have := norm_add_le w (y - w)
          rw [add_sub_cancel, norm_sub_rev] at this
          linarith [norm_nonneg w]
        have hnorm_fd : ‖fderiv ℝ (iteratedFDeriv ℝ q (⇑φ)) w‖ =
            ‖iteratedFDeriv ℝ (q + 1) (⇑φ) w‖ := by
          rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, cL.symm.norm_map]
        rw [hnorm_fd, le_div_iff₀ (pow_pos hpy P)]
        calc ‖iteratedFDeriv ℝ (q + 1) (⇑φ) w‖ * (1 + ‖y‖) ^ P
            ≤ ‖iteratedFDeriv ℝ (q + 1) (⇑φ) w‖ * (2 * (1 + ‖w‖)) ^ P := by gcongr
          _ = (2 : ℝ) ^ P * ((1 + ‖w‖) ^ P * ‖iteratedFDeriv ℝ (q + 1) (⇑φ) w‖) := by
              rw [mul_pow]; ring
          _ ≤ (2 : ℝ) ^ P * Cq q := by gcongr; exact hCq q w
          _ ≤ (2 : ℝ) ^ P * Cmax := by gcongr)
      (convex_closedBall y 1) (Metric.mem_closedBall_self zero_le_one)
      (by
        rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
        exact le_trans hu hε1)
    rw [sub_sub_cancel_left, norm_neg] at hmv
    have hmul := mul_le_mul_of_nonneg_left hmv (pow_nonneg (le_of_lt hpy) P)
    have hsimp : (1 + ‖y‖) ^ P * ((2 : ℝ) ^ P * Cmax / (1 + ‖y‖) ^ P * ‖u‖) =
        (2 : ℝ) ^ P * Cmax * ‖u‖ := by
      have hne : (1 + ‖y‖) ^ P ≠ 0 := ne_of_gt (pow_pos hpy P)
      field_simp
    rw [hsimp] at hmul
    exact le_trans hmul (mul_le_mul_of_nonneg_left hu
      (mul_nonneg (by positivity) (Finset.sum_nonneg (fun i _ => hCq_nn i))))
  have hint_norm : Integrable (fun u : Fin d → ℝ =>
      ρEpsProd d ε u * ‖iteratedFDeriv ℝ q (⇑φ) (y - u) - iteratedFDeriv ℝ q (⇑φ) y‖) volume := by
    obtain ⟨B0, _, hB0⟩ := φ.decay 0 q
    refine ((ρEpsProd_integrable d hε).mul_const (2 * B0)).mono' ?_
      (Eventually.of_forall (fun u => ?_))
    · exact ((continuous_finsetProd _ (fun j _ =>
        (mollEps_contDiff hε).continuous.comp (continuous_apply j))).mul
        (((φ.smooth'.continuous_iteratedFDeriv
          (WithTop.coe_le_coe.mpr (le_top : (q : ℕ∞) ≤ ⊤))).comp
          (continuous_const.sub continuous_id)).sub continuous_const).norm).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ρEpsProd_nonneg d hε u) (norm_nonneg _))]
      have h1 := hB0 (y - u); rw [pow_zero, one_mul] at h1
      have h2 := hB0 y; rw [pow_zero, one_mul] at h2
      have htri : ‖iteratedFDeriv ℝ q (⇑φ) (y - u) - iteratedFDeriv ℝ q (⇑φ) y‖ ≤ 2 * B0 :=
        le_trans (norm_sub_le _ _) (by linarith)
      exact mul_le_mul_of_nonneg_left htri (ρEpsProd_nonneg d hε u)
  calc (1 + ‖y‖) ^ P * ‖∫ u : Fin d → ℝ, ((ρEpsProd d ε u : ℝ) : ℂ) •
          (iteratedFDeriv ℝ q (⇑φ) (y - u) - iteratedFDeriv ℝ q (⇑φ) y)‖
      ≤ (1 + ‖y‖) ^ P * ∫ u : Fin d → ℝ,
          ρEpsProd d ε u * ‖iteratedFDeriv ℝ q (⇑φ) (y - u) - iteratedFDeriv ℝ q (⇑φ) y‖ := by
        refine mul_le_mul_of_nonneg_left (le_trans (norm_integral_le_integral_norm _)
          (le_of_eq (integral_congr_ae (Eventually.of_forall (fun u => by
            dsimp only
            rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (ρEpsProd_nonneg d hε u)]))))) (by positivity)
    _ = ∫ u : Fin d → ℝ, ρEpsProd d ε u *
          ((1 + ‖y‖) ^ P * ‖iteratedFDeriv ℝ q (⇑φ) (y - u) - iteratedFDeriv ℝ q (⇑φ) y‖) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall (fun u => by ring))
    _ ≤ ∫ u : Fin d → ℝ, ((2 : ℝ) ^ P * Cmax * ε) * ρEpsProd d ε u := by
        refine integral_mono ?_ ((ρEpsProd_integrable d hε).const_mul _) (fun u => ?_)
        · exact (hint_norm.const_mul ((1 + ‖y‖) ^ P)).congr
            (Eventually.of_forall (fun u => by dsimp only; ring))
        · by_cases hu : ε < ‖u‖
          · rw [ρEpsProd_eq_zero_of_norm_gt d hε hu, zero_mul, mul_zero]
          · rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (hmv_u u (not_lt.mp hu)) (ρEpsProd_nonneg d hε u)
    _ = (2 : ℝ) ^ P * Cmax * ε := by
        rw [integral_const_mul, ρEpsProd_integral d hε, mul_one]

/-! ### Step 4.7: Kernel Schwartz maps `Ψ`, constructive antiderivative `g`, and Riemann sum -/

private def kernelProdFun {d : ℕ} (m : ℕ) (ε : ℝ) (x y : Fin d → ℝ) : ℂ :=
  ((∏ j : Fin d, κEps m ε (x j) (y j) : ℝ) : ℂ)

private lemma kernelProdFun_contDiff {d : ℕ} (m : ℕ) (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε)
    (x : Fin d → ℝ) : ContDiff ℝ (⊤ : ℕ∞) (kernelProdFun m ε x) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_finset_prod Finset.univ
    (fun j (z : Fin d → ℝ) => κEps m ε (x j) (z j))
    (fun j _ => (κEps_contDiff m hm hε (x j)).comp (contDiff_apply ℝ ℝ j)))

private lemma kernelProdFun_eq_zero_of_norm_gt {d : ℕ} (m : ℕ) (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (x y : Fin d → ℝ) (hy : 2 + ‖x‖ < ‖y‖) : kernelProdFun m ε x y = 0 := by
  have hex : ∃ j : Fin d, 2 + ‖x‖ < |y j| := by
    by_contra hall
    push Not at hall
    have hle : ‖y‖ ≤ 2 + ‖x‖ := (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      (fun j => by simpa [Real.norm_eq_abs] using hall j)
    linarith
  obtain ⟨j, hj⟩ := hex
  have hxj : |x j| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x j
  unfold kernelProdFun
  rw [Finset.prod_eq_zero (Finset.mem_univ j)
    (κEps_eq_zero_of_abs_ge m hm hε hε1 (x j) (y j) (by linarith)), Complex.ofReal_zero]

private lemma kernelProdFun_hasCompactSupport {d : ℕ} (m : ℕ) (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (x : Fin d → ℝ) : HasCompactSupport (kernelProdFun m ε x) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Fin d → ℝ) (2 + ‖x‖)) ?_
  intro y hy
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hnot
  exact hy (kernelProdFun_eq_zero_of_norm_gt m hm hε hε1 x y (not_le.mp hnot))

private def ΨMap {d : ℕ} (m : ℕ) (hm : 1 ≤ m) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (x : Fin d → ℝ) : 𝓢(Fin d → ℝ, ℂ) :=
  (kernelProdFun_hasCompactSupport m hm hε hε1 x).toSchwartzMap (kernelProdFun_contDiff m hm hε x)

private lemma iteratedFDeriv_ΨMap_eq_zero_of_norm_gt {d : ℕ} (m : ℕ) (hm : 1 ≤ m)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (x y : Fin d → ℝ) (hy : 2 + ‖x‖ < ‖y‖) (q : ℕ) :
    iteratedFDeriv ℝ q (⇑(ΨMap m hm ε hε hε1 x)) y = 0 := by
  refine iteratedFDeriv_eq_zero_of_eventuallyEq_zero ?_ q
  have hopen : IsOpen {z : Fin d → ℝ | 2 + ‖x‖ < ‖z‖} :=
    isOpen_lt continuous_const continuous_norm
  filter_upwards [hopen.mem_nhds hy] with z hz
  exact kernelProdFun_eq_zero_of_norm_gt m hm hε hε1 x z hz

private lemma ΨMap_uniform_bounds {d : ℕ} (P K : ℕ) :
    let m := K + 2
    ∃ C_bd C_cau C_lip : ℝ, 0 < C_bd ∧ 0 < C_cau ∧ 0 < C_lip ∧
      (∀ (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (x y : Fin d → ℝ) (q : ℕ), q ≤ K →
        (1 + ‖y‖) ^ P * ‖iteratedFDeriv ℝ q (⇑(ΨMap m (by omega) ε hε hε1 x)) y‖ ≤
          C_bd * (1 + ‖x‖) ^ (P + d * m)) ∧
      (∀ (ε₁ ε₂ : ℝ) (hε₁ : 0 < ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂ : 0 < ε₂) (hε₂1 : ε₂ ≤ 1)
          (x y : Fin d → ℝ) (q : ℕ), q ≤ K →
        (1 + ‖y‖) ^ P *
          ‖iteratedFDeriv ℝ q (⇑(ΨMap m (by omega) ε₁ hε₁ hε₁1 x -
            ΨMap m (by omega) ε₂ hε₂ hε₂1 x)) y‖ ≤
          C_cau * (1 + ‖x‖) ^ (P + d * m) * (ε₁ + ε₂)) ∧
      (∀ (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (x₁ x₂ y : Fin d → ℝ) (q : ℕ), q ≤ K →
        (1 + ‖y‖) ^ P *
          ‖iteratedFDeriv ℝ q (⇑(ΨMap m (by omega) ε hε hε1 x₁ -
            ΨMap m (by omega) ε hε hε1 x₂)) y‖ ≤
          C_lip * (1 + ‖x₁‖ + ‖x₂‖) ^ (P + d * m) * ‖x₁ - x₂‖) := by
  intro m
  have hm2 : 2 ≤ m := by omega
  have hm1 : 1 ≤ m := by omega
  obtain ⟨Cκ, hCκ, hκ_bd⟩ := iteratedDeriv_κ1D_bound m hm2
  obtain ⟨Cy, hCy, hκ_ly⟩ := iteratedDeriv_κ1D_lip_y m hm2
  obtain ⟨Cx, hCx, hκ_lx⟩ := iteratedDeriv_κ1D_lip_x m hm2
  have hκEps_bd : ∀ (ε : ℝ) (hε : 0 < ε) (r : ℕ), r ≤ K → ∀ t s : ℝ,
      ‖iteratedDeriv r (κEps m ε t) s‖ ≤ Cκ * (1 + |t|) ^ m := by
    intro ε hε r hr t s
    rw [iteratedDeriv_κEps_eq m hm1 hε t r (by omega) s, Real.norm_eq_abs]
    have hcont : Continuous (iteratedDeriv r (κ1D m t)) :=
      (κ1D_contDiff m hm1 t).continuous_iteratedDeriv r (by exact_mod_cast (by omega : r ≤ m - 1))
    have hint : Integrable
        (fun u : ℝ => |iteratedDeriv r (κ1D m t) (s - u)| * mollEps ε u) volume :=
      ((mollEps_integrable hε).const_mul (Cκ * (1 + |t|) ^ m)).mono'
        (((hcont.comp (continuous_const.sub continuous_id)).norm.aestronglyMeasurable).mul
          (mollEps_contDiff hε).continuous.aestronglyMeasurable)
        (Eventually.of_forall (fun u => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (mollEps_nonneg hε u))]
          exact mul_le_mul_of_nonneg_right (hκ_bd r (by omega) t (s - u)) (mollEps_nonneg hε u)))
    calc |∫ u : ℝ, iteratedDeriv r (κ1D m t) (s - u) * mollEps ε u|
        ≤ ∫ u : ℝ, |iteratedDeriv r (κ1D m t) (s - u) * mollEps ε u| :=
          abs_integral_le_integral_abs
      _ = ∫ u : ℝ, |iteratedDeriv r (κ1D m t) (s - u)| * mollEps ε u :=
          integral_congr_ae (Eventually.of_forall (fun u => by
            dsimp only
            rw [abs_mul, abs_of_nonneg (mollEps_nonneg hε u)]))
      _ ≤ ∫ u : ℝ, (Cκ * (1 + |t|) ^ m) * mollEps ε u :=
          integral_mono hint ((mollEps_integrable hε).const_mul _) (fun u =>
            mul_le_mul_of_nonneg_right (hκ_bd r (by omega) t (s - u)) (mollEps_nonneg hε u))
      _ = Cκ * (1 + |t|) ^ m := by rw [integral_const_mul, mollEps_integral hε, mul_one]
  have hκEps_sub : ∀ (ε₁ ε₂ : ℝ) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (r : ℕ), r ≤ K → ∀ t s : ℝ,
      ‖iteratedDeriv r (κEps m ε₁ t - κEps m ε₂ t) s‖ ≤ Cy * (1 + |t|) ^ m * (ε₁ + ε₂) := by
    intro ε₁ ε₂ hε₁ hε₂ r hr t s
    have h1 : ∀ (ε : ℝ) (hε : 0 < ε),
        |iteratedDeriv r (κEps m ε t) s - iteratedDeriv r (κ1D m t) s| ≤
          Cy * (1 + |t|) ^ m * ε := by
      intro ε hε
      rw [iteratedDeriv_κEps_eq m hm1 hε t r (by omega) s]
      have hconst : iteratedDeriv r (κ1D m t) s =
          ∫ u : ℝ, iteratedDeriv r (κ1D m t) s * mollEps ε u := by
        rw [integral_const_mul, mollEps_integral hε, mul_one]
      have hcont : Continuous (iteratedDeriv r (κ1D m t)) :=
        (κ1D_contDiff m hm1 t).continuous_iteratedDeriv r (by exact_mod_cast (by omega : r ≤ m - 1))
      have hint1 : Integrable (fun u : ℝ => iteratedDeriv r (κ1D m t) (s - u) * mollEps ε u)
          volume :=
        ((mollEps_integrable hε).const_mul (Cκ * (1 + |t|) ^ m)).mono'
          (((hcont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
            (mollEps_contDiff hε).continuous.aestronglyMeasurable)
          (Eventually.of_forall (fun u => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mollEps_nonneg hε u)]
            exact mul_le_mul_of_nonneg_right (hκ_bd r (by omega) t (s - u)) (mollEps_nonneg hε u)))
      have hint2 : Integrable (fun u : ℝ => iteratedDeriv r (κ1D m t) s * mollEps ε u) volume :=
        (mollEps_integrable hε).const_mul _
      rw [hconst, ← integral_sub hint1 hint2]
      have hsub_int : Integrable (fun u : ℝ =>
          |iteratedDeriv r (κ1D m t) (s - u) - iteratedDeriv r (κ1D m t) s| * mollEps ε u)
          volume :=
        (hint1.sub hint2).norm.congr (Eventually.of_forall (fun u => by
          dsimp only [Pi.sub_apply]
          rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (mollEps_nonneg hε u)]))
      calc |∫ u : ℝ, (iteratedDeriv r (κ1D m t) (s - u) * mollEps ε u -
              iteratedDeriv r (κ1D m t) s * mollEps ε u)|
          ≤ ∫ u : ℝ, |iteratedDeriv r (κ1D m t) (s - u) - iteratedDeriv r (κ1D m t) s| *
              mollEps ε u :=
            le_trans abs_integral_le_integral_abs (le_of_eq (integral_congr_ae
              (Eventually.of_forall (fun u => by
                dsimp only
                rw [← sub_mul, abs_mul, abs_of_nonneg (mollEps_nonneg hε u)]))))
        _ ≤ ∫ u : ℝ, (Cy * (1 + |t|) ^ m * ε) * mollEps ε u := by
            refine integral_mono hsub_int ((mollEps_integrable hε).const_mul _) (fun u => ?_)
            by_cases hu : ε ≤ |u|
            · rw [mollEps_eq_zero_of_abs_ge hε u hu, mul_zero, mul_zero]
            · refine mul_le_mul_of_nonneg_right ?_ (mollEps_nonneg hε u)
              have hly := hκ_ly r (by omega) t (s - u) s
              rw [sub_sub_cancel_left, abs_neg] at hly
              exact le_trans hly
                (mul_le_mul_of_nonneg_left (le_of_lt (not_le.mp hu)) (by positivity))
        _ = Cy * (1 + |t|) ^ m * ε := by rw [integral_const_mul, mollEps_integral hε, mul_one]
    rw [iteratedDeriv_sub ((κEps_contDiff m hm1 hε₁ t).of_le
      (WithTop.coe_le_coe.mpr (le_top : (r : ℕ∞) ≤ ⊤))).contDiffAt
      ((κEps_contDiff m hm1 hε₂ t).of_le
      (WithTop.coe_le_coe.mpr (le_top : (r : ℕ∞) ≤ ⊤))).contDiffAt, Real.norm_eq_abs]
    have htri : |iteratedDeriv r (κEps m ε₁ t) s - iteratedDeriv r (κEps m ε₂ t) s| ≤
        |iteratedDeriv r (κEps m ε₁ t) s - iteratedDeriv r (κ1D m t) s| +
        |iteratedDeriv r (κEps m ε₂ t) s - iteratedDeriv r (κ1D m t) s| := by
      have := abs_sub_le (iteratedDeriv r (κEps m ε₁ t) s) (iteratedDeriv r (κ1D m t) s)
        (iteratedDeriv r (κEps m ε₂ t) s)
      rw [abs_sub_comm (iteratedDeriv r (κ1D m t) s)] at this
      exact this
    linarith [h1 ε₁ hε₁, h1 ε₂ hε₂]
  have hκEps_lx : ∀ (ε : ℝ) (hε : 0 < ε) (r : ℕ), r ≤ K → ∀ t₁ t₂ s : ℝ,
      ‖iteratedDeriv r (κEps m ε t₁ - κEps m ε t₂) s‖ ≤
        Cx * (1 + |t₁| + |t₂|) ^ m * |t₁ - t₂| := by
    intro ε hε r hr t₁ t₂ s
    rw [iteratedDeriv_sub ((κEps_contDiff m hm1 hε t₁).of_le
      (WithTop.coe_le_coe.mpr (le_top : (r : ℕ∞) ≤ ⊤))).contDiffAt
      ((κEps_contDiff m hm1 hε t₂).of_le
      (WithTop.coe_le_coe.mpr (le_top : (r : ℕ∞) ≤ ⊤))).contDiffAt,
      iteratedDeriv_κEps_eq m hm1 hε t₁ r (by omega) s,
      iteratedDeriv_κEps_eq m hm1 hε t₂ r (by omega) s, Real.norm_eq_abs]
    have hint : ∀ t : ℝ, Integrable (fun u : ℝ => iteratedDeriv r (κ1D m t) (s - u) * mollEps ε u)
        volume := fun t => by
      have hcont : Continuous (iteratedDeriv r (κ1D m t)) :=
        (κ1D_contDiff m hm1 t).continuous_iteratedDeriv r (by exact_mod_cast (by omega : r ≤ m - 1))
      exact ((mollEps_integrable hε).const_mul (Cκ * (1 + |t|) ^ m)).mono'
        (((hcont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
          (mollEps_contDiff hε).continuous.aestronglyMeasurable)
        (Eventually.of_forall (fun u => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mollEps_nonneg hε u)]
          exact mul_le_mul_of_nonneg_right (hκ_bd r (by omega) t (s - u)) (mollEps_nonneg hε u)))
    rw [← integral_sub (hint t₁) (hint t₂)]
    have hsub_int : Integrable (fun u : ℝ =>
        |iteratedDeriv r (κ1D m t₁) (s - u) - iteratedDeriv r (κ1D m t₂) (s - u)| * mollEps ε u)
        volume :=
      ((hint t₁).sub (hint t₂)).norm.congr (Eventually.of_forall (fun u => by
        dsimp only [Pi.sub_apply]
        rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (mollEps_nonneg hε u)]))
    calc |∫ u : ℝ, (iteratedDeriv r (κ1D m t₁) (s - u) * mollEps ε u -
            iteratedDeriv r (κ1D m t₂) (s - u) * mollEps ε u)|
        ≤ ∫ u : ℝ, |iteratedDeriv r (κ1D m t₁) (s - u) - iteratedDeriv r (κ1D m t₂) (s - u)| *
            mollEps ε u :=
          le_trans abs_integral_le_integral_abs (le_of_eq (integral_congr_ae
            (Eventually.of_forall (fun u => by
              dsimp only
              rw [← sub_mul, abs_mul, abs_of_nonneg (mollEps_nonneg hε u)]))))
      _ ≤ ∫ u : ℝ, (Cx * (1 + |t₁| + |t₂|) ^ m * |t₁ - t₂|) * mollEps ε u :=
          integral_mono hsub_int ((mollEps_integrable hε).const_mul _) (fun u =>
            mul_le_mul_of_nonneg_right (hκ_lx r (by omega) t₁ t₂ (s - u)) (mollEps_nonneg hε u))
      _ = Cx * (1 + |t₁| + |t₂|) ^ m * |t₁ - t₂| := by
          rw [integral_const_mul, mollEps_integral hε, mul_one]
  let Dk : ℝ := (1 + (d : ℝ)) ^ K
  refine ⟨(3 : ℝ) ^ P * Dk * Cκ ^ d,
    (3 : ℝ) ^ P * (1 + (d : ℝ)) * Dk * (1 + Cκ) ^ d * Cy,
    (3 : ℝ) ^ P * (1 + (d : ℝ)) * Dk * (1 + Cκ) ^ d * Cx,
    by positivity, by positivity, by positivity, ?_, ?_, ?_⟩
  · intro ε hε hε1 x y q hq
    by_cases hy : 2 + ‖x‖ < ‖y‖
    · rw [iteratedFDeriv_ΨMap_eq_zero_of_norm_gt m hm1 hε hε1 x y hy q, norm_zero, mul_zero]
      positivity
    · push Not at hy
      have h1y : (1 + ‖y‖) ^ P ≤ (3 : ℝ) ^ P * (1 + ‖x‖) ^ P := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (by linarith [norm_nonneg x]) P
      have hM : 0 ≤ Cκ * (1 + ‖x‖) ^ m := by positivity
      have hprod := norm_iteratedFDeriv_finset_prod_coord (d := d) Finset.univ
        (fun j => κEps m ε (x j)) (fun _ => Cκ * (1 + ‖x‖) ^ m) (fun _ _ => hM)
        (fun j _ => κEps_contDiff m hm1 hε (x j)) K
        (fun j _ r hr s => le_trans (hκEps_bd ε hε r hr (x j) s)
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity)
              (by have := norm_le_pi_norm x j; simp only [Real.norm_eq_abs] at this; linarith) m)
            (le_of_lt hCκ)))
        q hq y
      have hofR : ‖iteratedFDeriv ℝ q (⇑(ΨMap m hm1 ε hε hε1 x)) y‖ ≤
          (d : ℝ) ^ q * (Cκ * (1 + ‖x‖) ^ m) ^ d := by
        have h1 := norm_iteratedFDeriv_ofReal_le
          (contDiff_finset_prod Finset.univ (fun j (z : Fin d → ℝ) => κEps m ε (x j) (z j))
            (fun j _ => (κEps_contDiff m hm1 hε (x j)).comp (contDiff_apply ℝ ℝ j))) q y
        refine le_trans h1 ?_
        simpa [Finset.card_fin, Finset.prod_const] using hprod
      have hdq : (d : ℝ) ^ q ≤ Dk :=
        le_trans (pow_le_pow_left₀ (Nat.cast_nonneg d) (by linarith) q)
          (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) d]) hq)
      calc (1 + ‖y‖) ^ P * ‖iteratedFDeriv ℝ q (⇑(ΨMap m hm1 ε hε hε1 x)) y‖
          ≤ ((3 : ℝ) ^ P * (1 + ‖x‖) ^ P) * ((d : ℝ) ^ q * (Cκ * (1 + ‖x‖) ^ m) ^ d) :=
            mul_le_mul h1y hofR (norm_nonneg _) (by positivity)
        _ ≤ ((3 : ℝ) ^ P * (1 + ‖x‖) ^ P) * (Dk * (Cκ ^ d * (1 + ‖x‖) ^ (d * m))) := by
            rw [mul_pow, ← pow_mul, mul_comm m d]
            gcongr
        _ = (3 : ℝ) ^ P * Dk * Cκ ^ d * (1 + ‖x‖) ^ (P + d * m) := by rw [pow_add]; ring
  · intro ε₁ ε₂ hε₁ hε₁1 hε₂ hε₂1 x y q hq
    by_cases hy : 2 + ‖x‖ < ‖y‖
    · rw [schwartz_iteratedFDeriv_sub,
        iteratedFDeriv_ΨMap_eq_zero_of_norm_gt m hm1 hε₁ hε₁1 x y hy q,
        iteratedFDeriv_ΨMap_eq_zero_of_norm_gt m hm1 hε₂ hε₂1 x y hy q,
        sub_self, norm_zero, mul_zero]
      positivity
    · push Not at hy
      have h1y : (1 + ‖y‖) ^ P ≤ (3 : ℝ) ^ P * (1 + ‖x‖) ^ P := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (by linarith [norm_nonneg x]) P
      let M0 : ℝ := (1 + Cκ) * (1 + ‖x‖) ^ m
      let δ0 : ℝ := Cy * (1 + ‖x‖) ^ m * (ε₁ + ε₂)
      have htel := norm_iteratedFDeriv_prod_coord_sub
        (fun j => κEps m ε₁ (x j)) (fun j => κEps m ε₂ (x j)) M0 δ0 (by positivity) (by positivity)
        (fun j => κEps_contDiff m hm1 hε₁ (x j)) (fun j => κEps_contDiff m hm1 hε₂ (x j)) K
        (fun j r hr s => le_trans (hκEps_bd ε₁ hε₁ r hr (x j) s)
          (mul_le_mul (by linarith)
            (pow_le_pow_left₀ (by positivity)
              (by have := norm_le_pi_norm x j; simp only [Real.norm_eq_abs] at this; linarith) m)
            (by positivity) (by positivity)))
        (fun j r hr s => le_trans (hκEps_bd ε₂ hε₂ r hr (x j) s)
          (mul_le_mul (by linarith)
            (pow_le_pow_left₀ (by positivity)
              (by have := norm_le_pi_norm x j; simp only [Real.norm_eq_abs] at this; linarith) m)
            (by positivity) (by positivity)))
        (fun j r hr s => le_trans (hκEps_sub ε₁ ε₂ hε₁ hε₂ r hr (x j) s)
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity)
                (by have := norm_le_pi_norm x j; simp only [Real.norm_eq_abs] at this; linarith) m)
              (le_of_lt hCy))
            (by positivity)))
        q hq y
      have hofR : ‖iteratedFDeriv ℝ q
          (⇑(ΨMap m hm1 ε₁ hε₁ hε₁1 x - ΨMap m hm1 ε₂ hε₂ hε₂1 x)) y‖ ≤
          (d : ℝ) * (d : ℝ) ^ q * M0 ^ (d - 1) * δ0 := by
        have hfun : (⇑(ΨMap m hm1 ε₁ hε₁ hε₁1 x - ΨMap m hm1 ε₂ hε₂ hε₂1 x) : (Fin d → ℝ) → ℂ) =
            fun z => (((∏ j : Fin d, κEps m ε₁ (x j) (z j)) -
              (∏ j : Fin d, κEps m ε₂ (x j) (z j)) : ℝ) : ℂ) := by
          funext z
          change kernelProdFun m ε₁ x z - kernelProdFun m ε₂ x z = _
          unfold kernelProdFun
          rw [Complex.ofReal_sub]
        rw [hfun]
        have hsm_sub : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin d → ℝ =>
            (∏ j : Fin d, κEps m ε₁ (x j) (z j)) - (∏ j : Fin d, κEps m ε₂ (x j) (z j))) :=
          (contDiff_finset_prod Finset.univ (fun j (z : Fin d → ℝ) => κEps m ε₁ (x j) (z j))
            (fun j _ => (κEps_contDiff m hm1 hε₁ (x j)).comp (contDiff_apply ℝ ℝ j))).sub
          (contDiff_finset_prod Finset.univ (fun j (z : Fin d → ℝ) => κEps m ε₂ (x j) (z j))
            (fun j _ => (κEps_contDiff m hm1 hε₂ (x j)).comp (contDiff_apply ℝ ℝ j)))
        exact le_trans (norm_iteratedFDeriv_ofReal_le hsm_sub q y) htel
      cases d with
      | zero =>
        simp only [Nat.cast_zero, zero_mul] at hofR
        have hz0 : ‖iteratedFDeriv ℝ q
            (⇑(ΨMap m hm1 ε₁ hε₁ hε₁1 x - ΨMap m hm1 ε₂ hε₂ hε₂1 x)) y‖ = 0 :=
          le_antisymm hofR (norm_nonneg _)
        rw [hz0, mul_zero]; positivity
      | succ d' =>
        have hpow_d : M0 ^ d' * (1 + ‖x‖) ^ m ≤
            (1 + Cκ) ^ (d' + 1) * (1 + ‖x‖) ^ ((d' + 1) * m) := by
          dsimp only [M0]
          rw [mul_pow, ← pow_mul]
          have hC1 : (1 + Cκ) ^ d' ≤ (1 + Cκ) ^ (d' + 1) :=
            pow_le_pow_right₀ (by linarith) (Nat.le_succ d')
          have hxm : (1 + ‖x‖) ^ (m * d') * (1 + ‖x‖) ^ m = (1 + ‖x‖) ^ ((d' + 1) * m) := by
            rw [← pow_add]; congr 1; ring
          calc (1 + Cκ) ^ d' * (1 + ‖x‖) ^ (m * d') * (1 + ‖x‖) ^ m
              = (1 + Cκ) ^ d' * ((1 + ‖x‖) ^ (m * d') * (1 + ‖x‖) ^ m) := by ring
            _ = (1 + Cκ) ^ d' * (1 + ‖x‖) ^ ((d' + 1) * m) := by rw [hxm]
            _ ≤ (1 + Cκ) ^ (d' + 1) * (1 + ‖x‖) ^ ((d' + 1) * m) := by gcongr
        have hdq : ((d' + 1 : ℕ) : ℝ) ^ q ≤ Dk :=
          le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) q)
            (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (d' + 1)]) hq)
        calc (1 + ‖y‖) ^ P *
              ‖iteratedFDeriv ℝ q (⇑(ΨMap m hm1 ε₁ hε₁ hε₁1 x -
                ΨMap m hm1 ε₂ hε₂ hε₂1 x)) y‖
            ≤ ((3 : ℝ) ^ P * (1 + ‖x‖) ^ P) *
                (((d' + 1 : ℕ) : ℝ) * ((d' + 1 : ℕ) : ℝ) ^ q * M0 ^ d' * δ0) := by
              simpa only [Nat.add_sub_cancel] using
                mul_le_mul h1y hofR (norm_nonneg _) (by positivity)
          _ = (3 : ℝ) ^ P * ((d' + 1 : ℕ) : ℝ) * ((d' + 1 : ℕ) : ℝ) ^ q *
                (M0 ^ d' * (1 + ‖x‖) ^ m) *
                (Cy * (1 + ‖x‖) ^ P * (ε₁ + ε₂)) := by dsimp only [δ0]; ring
          _ ≤ (3 : ℝ) ^ P * (1 + ((d' + 1 : ℕ) : ℝ)) * Dk *
                ((1 + Cκ) ^ (d' + 1) * (1 + ‖x‖) ^ ((d' + 1) * m)) *
                (Cy * (1 + ‖x‖) ^ P * (ε₁ + ε₂)) := by gcongr; linarith
          _ = (3 : ℝ) ^ P * (1 + ((d' + 1 : ℕ) : ℝ)) * Dk * (1 + Cκ) ^ (d' + 1) * Cy *
                (1 + ‖x‖) ^ (P + (d' + 1) * m) * (ε₁ + ε₂) := by rw [pow_add]; ring
  · intro ε hε hε1 x₁ x₂ y q hq
    by_cases hy : 2 + ‖x₁‖ + ‖x₂‖ < ‖y‖
    · rw [schwartz_iteratedFDeriv_sub,
        iteratedFDeriv_ΨMap_eq_zero_of_norm_gt m hm1 hε hε1 x₁ y
          (by linarith [norm_nonneg x₂]) q,
        iteratedFDeriv_ΨMap_eq_zero_of_norm_gt m hm1 hε hε1 x₂ y
          (by linarith [norm_nonneg x₁]) q,
        sub_self, norm_zero, mul_zero]
      positivity
    · push Not at hy
      have h1y : (1 + ‖y‖) ^ P ≤ (3 : ℝ) ^ P * (1 + ‖x₁‖ + ‖x₂‖) ^ P := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (by linarith [norm_nonneg x₁, norm_nonneg x₂]) P
      let M0 : ℝ := (1 + Cκ) * (1 + ‖x₁‖ + ‖x₂‖) ^ m
      let δ0 : ℝ := Cx * (1 + ‖x₁‖ + ‖x₂‖) ^ m * ‖x₁ - x₂‖
      have htel := norm_iteratedFDeriv_prod_coord_sub
        (fun j => κEps m ε (x₁ j)) (fun j => κEps m ε (x₂ j)) M0 δ0 (by positivity) (by positivity)
        (fun j => κEps_contDiff m hm1 hε (x₁ j)) (fun j => κEps_contDiff m hm1 hε (x₂ j)) K
        (fun j r hr s => le_trans (hκEps_bd ε hε r hr (x₁ j) s)
          (mul_le_mul (by linarith)
            (pow_le_pow_left₀ (by positivity)
              (by have := norm_le_pi_norm x₁ j; simp only [Real.norm_eq_abs] at this
                  linarith [norm_nonneg x₂]) m)
            (by positivity) (by positivity)))
        (fun j r hr s => le_trans (hκEps_bd ε hε r hr (x₂ j) s)
          (mul_le_mul (by linarith)
            (pow_le_pow_left₀ (by positivity)
              (by have := norm_le_pi_norm x₂ j; simp only [Real.norm_eq_abs] at this
                  linarith [norm_nonneg x₁]) m)
            (by positivity) (by positivity)))
        (fun j r hr s => le_trans (hκEps_lx ε hε r hr (x₁ j) (x₂ j) s)
          (mul_le_mul
            (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity)
                (by
                  have h1 := norm_le_pi_norm x₁ j; simp only [Real.norm_eq_abs] at h1
                  have h2 := norm_le_pi_norm x₂ j; simp only [Real.norm_eq_abs] at h2
                  linarith) m)
              (le_of_lt hCx))
            (by simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (x₁ - x₂) j)
            (abs_nonneg _) (by positivity)))
        q hq y
      have hofR : ‖iteratedFDeriv ℝ q
          (⇑(ΨMap m hm1 ε hε hε1 x₁ - ΨMap m hm1 ε hε hε1 x₂)) y‖ ≤
          (d : ℝ) * (d : ℝ) ^ q * M0 ^ (d - 1) * δ0 := by
        have hfun : (⇑(ΨMap m hm1 ε hε hε1 x₁ - ΨMap m hm1 ε hε hε1 x₂) : (Fin d → ℝ) → ℂ) =
            fun z => (((∏ j : Fin d, κEps m ε (x₁ j) (z j)) -
              (∏ j : Fin d, κEps m ε (x₂ j) (z j)) : ℝ) : ℂ) := by
          funext z
          change kernelProdFun m ε x₁ z - kernelProdFun m ε x₂ z = _
          unfold kernelProdFun
          rw [Complex.ofReal_sub]
        rw [hfun]
        have hsm_sub : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin d → ℝ =>
            (∏ j : Fin d, κEps m ε (x₁ j) (z j)) - (∏ j : Fin d, κEps m ε (x₂ j) (z j))) :=
          (contDiff_finset_prod Finset.univ (fun j (z : Fin d → ℝ) => κEps m ε (x₁ j) (z j))
            (fun j _ => (κEps_contDiff m hm1 hε (x₁ j)).comp (contDiff_apply ℝ ℝ j))).sub
          (contDiff_finset_prod Finset.univ (fun j (z : Fin d → ℝ) => κEps m ε (x₂ j) (z j))
            (fun j _ => (κEps_contDiff m hm1 hε (x₂ j)).comp (contDiff_apply ℝ ℝ j)))
        exact le_trans (norm_iteratedFDeriv_ofReal_le hsm_sub q y) htel
      cases d with
      | zero =>
        simp only [Nat.cast_zero, zero_mul] at hofR
        have hz0 : ‖iteratedFDeriv ℝ q
            (⇑(ΨMap m hm1 ε hε hε1 x₁ - ΨMap m hm1 ε hε hε1 x₂)) y‖ = 0 :=
          le_antisymm hofR (norm_nonneg _)
        rw [hz0, mul_zero]; positivity
      | succ d' =>
        have hpow_d : M0 ^ d' * (1 + ‖x₁‖ + ‖x₂‖) ^ m ≤
            (1 + Cκ) ^ (d' + 1) * (1 + ‖x₁‖ + ‖x₂‖) ^ ((d' + 1) * m) := by
          dsimp only [M0]
          rw [mul_pow, ← pow_mul]
          have hC1 : (1 + Cκ) ^ d' ≤ (1 + Cκ) ^ (d' + 1) :=
            pow_le_pow_right₀ (by linarith) (Nat.le_succ d')
          have hxm : (1 + ‖x₁‖ + ‖x₂‖) ^ (m * d') * (1 + ‖x₁‖ + ‖x₂‖) ^ m =
              (1 + ‖x₁‖ + ‖x₂‖) ^ ((d' + 1) * m) := by rw [← pow_add]; congr 1; ring
          calc (1 + Cκ) ^ d' * (1 + ‖x₁‖ + ‖x₂‖) ^ (m * d') * (1 + ‖x₁‖ + ‖x₂‖) ^ m
              = (1 + Cκ) ^ d' * ((1 + ‖x₁‖ + ‖x₂‖) ^ (m * d') * (1 + ‖x₁‖ + ‖x₂‖) ^ m) := by ring
            _ = (1 + Cκ) ^ d' * (1 + ‖x₁‖ + ‖x₂‖) ^ ((d' + 1) * m) := by rw [hxm]
            _ ≤ (1 + Cκ) ^ (d' + 1) * (1 + ‖x₁‖ + ‖x₂‖) ^ ((d' + 1) * m) := by gcongr
        have hdq : ((d' + 1 : ℕ) : ℝ) ^ q ≤ Dk :=
          le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) q)
            (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (d' + 1)]) hq)
        calc (1 + ‖y‖) ^ P *
              ‖iteratedFDeriv ℝ q (⇑(ΨMap m hm1 ε hε hε1 x₁ -
                ΨMap m hm1 ε hε hε1 x₂)) y‖
            ≤ ((3 : ℝ) ^ P * (1 + ‖x₁‖ + ‖x₂‖) ^ P) *
                (((d' + 1 : ℕ) : ℝ) * ((d' + 1 : ℕ) : ℝ) ^ q * M0 ^ d' * δ0) := by
              simpa only [Nat.add_sub_cancel] using
                mul_le_mul h1y hofR (norm_nonneg _) (by positivity)
          _ = (3 : ℝ) ^ P * ((d' + 1 : ℕ) : ℝ) * ((d' + 1 : ℕ) : ℝ) ^ q *
                (M0 ^ d' * (1 + ‖x₁‖ + ‖x₂‖) ^ m) *
                (Cx * (1 + ‖x₁‖ + ‖x₂‖) ^ P * ‖x₁ - x₂‖) := by dsimp only [δ0]; ring
          _ ≤ (3 : ℝ) ^ P * (1 + ((d' + 1 : ℕ) : ℝ)) * Dk *
                ((1 + Cκ) ^ (d' + 1) * (1 + ‖x₁‖ + ‖x₂‖) ^ ((d' + 1) * m)) *
                (Cx * (1 + ‖x₁‖ + ‖x₂‖) ^ P * ‖x₁ - x₂‖) := by gcongr; linarith
          _ = (3 : ℝ) ^ P * (1 + ((d' + 1 : ℕ) : ℝ)) * Dk * (1 + Cκ) ^ (d' + 1) * Cx *
                (1 + ‖x₁‖ + ‖x₂‖) ^ (P + (d' + 1) * m) * ‖x₁ - x₂‖ := by rw [pow_add]; ring

private lemma integrable_one_add_norm_pow_mul_schwartz_local {d : ℕ}
    (φ : 𝓢(Fin d → ℝ, ℂ)) (N : ℕ) :
    Integrable (fun x : Fin d → ℝ => (1 + ‖x‖) ^ N * ‖φ x‖) volume := by
  have hdom : Integrable (fun x : Fin d → ℝ =>
      (2 : ℝ) ^ N * (‖φ x‖ + ‖x‖ ^ N * ‖φ x‖)) volume :=
    (φ.integrable.norm.add (φ.integrable_pow_mul volume N)).const_mul ((2 : ℝ) ^ N)
  refine hdom.mono'
    (((continuous_const.add continuous_norm).pow N).mul φ.continuous.norm).aestronglyMeasurable
    (Eventually.of_forall (fun x => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hpow : (1 + ‖x‖) ^ N ≤ 2 ^ N * (1 + ‖x‖ ^ N) := by
    by_cases hx : ‖x‖ ≤ 1
    · calc (1 + ‖x‖) ^ N ≤ (1 + 1 : ℝ) ^ N :=
            pow_le_pow_left₀ (by positivity) (by linarith) N
        _ = 2 ^ N * 1 := by norm_num
        _ ≤ 2 ^ N * (1 + ‖x‖ ^ N) :=
            mul_le_mul_of_nonneg_left (by linarith [pow_nonneg (norm_nonneg x) N]) (by positivity)
    · push Not at hx
      calc (1 + ‖x‖) ^ N ≤ (‖x‖ + ‖x‖) ^ N :=
            pow_le_pow_left₀ (by positivity) (by linarith) N
        _ = 2 ^ N * ‖x‖ ^ N := by rw [← two_mul, mul_pow]
        _ ≤ 2 ^ N * (1 + ‖x‖ ^ N) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc (1 + ‖x‖) ^ N * ‖φ x‖
      ≤ (2 ^ N * (1 + ‖x‖ ^ N)) * ‖φ x‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ = 2 ^ N * (‖φ x‖ + ‖x‖ ^ N * ‖φ x‖) := by ring

private lemma riemannSum_part2_bound {d : ℕ} (T : 𝓢'(Fin d → ℝ, ℂ))
    {C_T C_bd C_lip Bψ Lψ : ℝ} {P m : ℕ} (hC_T : 0 ≤ C_T) (hC_bd : 0 < C_bd) (hC_lip : 0 < C_lip)
    (hBψ_pos : 0 < Bψ) (hLψ_pos : 0 < Lψ)
    (Ψx : (Fin d → ℝ) → 𝓢(Fin d → ℝ, ℂ)) (ψ : 𝓢(Fin d → ℝ, ℂ))
    (c_sign : ℂ) (hc_sign : ‖c_sign‖ = 1)
    (hT_Ψ_bd : ∀ x : Fin d → ℝ, ‖T (Ψx x)‖ ≤ C_T * (C_bd * (1 + ‖x‖) ^ (P + d * m)))
    (hT_Ψ_lip : ∀ x₁ x₂ : Fin d → ℝ,
      ‖T (Ψx x₁) - T (Ψx x₂)‖ ≤ C_T * (C_lip * (1 + ‖x₁‖ + ‖x₂‖) ^ (P + d * m) * ‖x₁ - x₂‖))
    (hT_int : Integrable (fun x : Fin d → ℝ => T (Ψx x) * ψ x) volume)
    (hψ_bd : ∀ x : Fin d → ℝ, ‖ψ x‖ ≤ Bψ)
    (hψ_lip : ∀ x₁ x₂ : Fin d → ℝ, ‖ψ x₁ - ψ x₂‖ ≤ Lψ * ‖x₁ - x₂‖)
    {R I_tail : ℝ} (hR_pos : 0 < R) {M : ℕ} (hM_pos : 0 < M)
    (hint_tail0 : Integrable (fun x : Fin d → ℝ => (1 + ‖x‖) ^ (P + d * m) * ‖ψ x‖) volume)
    (htail_est : ∫ x in (box d R)ᶜ, (1 + ‖x‖) ^ (P + d * m) * ‖ψ x‖ ≤ I_tail / (1 + R)) :
    let wM : ℝ := (2 * R / (M : ℝ)) ^ d
    let S_M : 𝓢(Fin d → ℝ, ℂ) :=
      ∑ k : Fin d → Fin M, (c_sign * (wM : ℂ) * ψ (subboxPt d R M k)) • Ψx (subboxPt d R M k)
    let A_box : ℝ := (2 * R) ^ d * (2 * R) *
      (Lψ * (C_bd * (1 + R) ^ (P + d * m)) + Bψ * (C_lip * (1 + 2 * R) ^ (P + d * m)))
    ‖T S_M - c_sign * ∫ x : Fin d → ℝ, T (Ψx x) * ψ x‖ ≤
      C_T * (C_bd * (I_tail / (1 + R)) + A_box / (M : ℝ)) := by
  intro wM S_M A_box
  have hM_Rpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hTS : T S_M = ∑ k : Fin d → Fin M,
      ∫ _x in subbox d R M k, c_sign * (T (Ψx (subboxPt d R M k)) * ψ (subboxPt d R M k)) := by
    simp only [S_M, map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [setIntegral_const, volume_real_subbox d hR_pos hM_pos k, Complex.real_smul]
    dsimp only [wM]; ring
  have hsplit2 := integral_add_compl (box_measurableSet d R) (hT_int.const_mul c_sign)
  have hdiff2 : T S_M - c_sign * ∫ x : Fin d → ℝ, T (Ψx x) * ψ x =
      (∑ k : Fin d → Fin M, ∫ x in subbox d R M k,
        (c_sign * (T (Ψx (subboxPt d R M k)) * ψ (subboxPt d R M k)) -
          c_sign * (T (Ψx x) * ψ x))) -
      ∫ x in (box d R)ᶜ, c_sign * (T (Ψx x) * ψ x) := by
    rw [← integral_const_mul, ← hsplit2,
      integral_box_eq_sum_subbox hR_pos hM_pos (hT_int.const_mul c_sign), hTS,
      sub_add_eq_sub_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have hc_int : IntegrableOn
        (fun _ : Fin d → ℝ => c_sign * (T (Ψx (subboxPt d R M k)) * ψ (subboxPt d R M k)))
        (subbox d R M k) volume :=
      integrableOn_const (hs := (volume_subbox_lt_top d hR_pos hM_pos k).ne)
    exact (integral_sub hc_int (hT_int.const_mul c_sign).integrableOn).symm
  rw [hdiff2]
  have htail2 : ‖∫ x in (box d R)ᶜ, c_sign * (T (Ψx x) * ψ x)‖ ≤
      C_T * (C_bd * (I_tail / (1 + R))) := by
    calc ‖∫ x in (box d R)ᶜ, c_sign * (T (Ψx x) * ψ x)‖
        ≤ ∫ x in (box d R)ᶜ, ‖c_sign * (T (Ψx x) * ψ x)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in (box d R)ᶜ, (C_T * C_bd) * ((1 + ‖x‖) ^ (P + d * m) * ‖ψ x‖) := by
          refine integral_mono (hT_int.const_mul c_sign).norm.integrableOn
            (hint_tail0.integrableOn.const_mul _) (fun x => ?_)
          rw [norm_mul, norm_mul, hc_sign, one_mul]
          calc ‖T (Ψx x)‖ * ‖ψ x‖
              ≤ (C_T * (C_bd * (1 + ‖x‖) ^ (P + d * m))) * ‖ψ x‖ :=
                mul_le_mul_of_nonneg_right (hT_Ψ_bd x) (norm_nonneg _)
            _ = C_T * C_bd * ((1 + ‖x‖) ^ (P + d * m) * ‖ψ x‖) := by ring
      _ = (C_T * C_bd) * ∫ x in (box d R)ᶜ, (1 + ‖x‖) ^ (P + d * m) * ‖ψ x‖ :=
          integral_const_mul _ _
      _ ≤ (C_T * C_bd) * (I_tail / (1 + R)) := mul_le_mul_of_nonneg_left htail_est (by positivity)
      _ = C_T * (C_bd * (I_tail / (1 + R))) := by ring
  have hbox2 : ‖∑ k : Fin d → Fin M, ∫ x in subbox d R M k,
        (c_sign * (T (Ψx (subboxPt d R M k)) * ψ (subboxPt d R M k)) -
          c_sign * (T (Ψx x) * ψ x))‖ ≤ C_T * (A_box / (M : ℝ)) := by
    have hterm2 : ∀ k : Fin d → Fin M,
        ‖∫ x in subbox d R M k,
          (c_sign * (T (Ψx (subboxPt d R M k)) * ψ (subboxPt d R M k)) -
            c_sign * (T (Ψx x) * ψ x))‖ ≤
        wM * (C_T * ((2 * R / (M : ℝ)) *
          (Lψ * (C_bd * (1 + R) ^ (P + d * m)) +
            Bψ * (C_lip * (1 + 2 * R) ^ (P + d * m))))) := by
      intro k
      set xk := subboxPt d R M k
      have hxk : ‖xk‖ ≤ R := norm_subboxPt_le d hR_pos hM_pos k
      have hfin_k : (volume : Measure (Fin d → ℝ)) (subbox d R M k) < ⊤ :=
        volume_subbox_lt_top d hR_pos hM_pos k
      have hpt2 : ∀ x ∈ subbox d R M k,
          ‖c_sign * (T (Ψx xk) * ψ xk) - c_sign * (T (Ψx x) * ψ x)‖ ≤
          C_T * ((2 * R / (M : ℝ)) *
            (Lψ * (C_bd * (1 + R) ^ (P + d * m)) +
              Bψ * (C_lip * (1 + 2 * R) ^ (P + d * m)))) := by
        intro x hx
        have hx_box : x ∈ box d R := by
          rw [← iUnion_subbox d hR_pos hM_pos]
          exact Set.mem_biUnion (Finset.mem_univ k) hx
        have hnx : ‖x‖ ≤ R := norm_le_of_mem_box (le_of_lt hR_pos) hx_box
        have hdx : ‖x - xk‖ ≤ 2 * R / (M : ℝ) := norm_sub_subboxPt_le d hR_pos hM_pos k hx
        have halg : c_sign * (T (Ψx xk) * ψ xk) - c_sign * (T (Ψx x) * ψ x) =
            c_sign * (T (Ψx x) * (ψ xk - ψ x) + (T (Ψx xk) - T (Ψx x)) * ψ xk) := by ring
        rw [halg, norm_mul, hc_sign, one_mul]
        calc ‖T (Ψx x) * (ψ xk - ψ x) + (T (Ψx xk) - T (Ψx x)) * ψ xk‖
            ≤ ‖T (Ψx x) * (ψ xk - ψ x)‖ + ‖(T (Ψx xk) - T (Ψx x)) * ψ xk‖ := norm_add_le _ _
          _ = ‖T (Ψx x)‖ * ‖ψ xk - ψ x‖ + ‖T (Ψx xk) - T (Ψx x)‖ * ‖ψ xk‖ := by
              rw [norm_mul, norm_mul]
          _ ≤ (C_T * (C_bd * (1 + ‖x‖) ^ (P + d * m))) * (Lψ * ‖xk - x‖) +
              (C_T * (C_lip * (1 + ‖xk‖ + ‖x‖) ^ (P + d * m) * ‖xk - x‖)) * Bψ :=
              add_le_add (mul_le_mul (hT_Ψ_bd x) (hψ_lip xk x) (norm_nonneg _) (by positivity))
                (mul_le_mul (hT_Ψ_lip xk x) (hψ_bd xk) (norm_nonneg _) (by positivity))
          _ ≤ (C_T * (C_bd * (1 + R) ^ (P + d * m))) * (Lψ * (2 * R / (M : ℝ))) +
              (C_T * (C_lip * (1 + 2 * R) ^ (P + d * m) * (2 * R / (M : ℝ)))) * Bψ := by
              have hdx' : ‖xk - x‖ ≤ 2 * R / (M : ℝ) := by rwa [norm_sub_rev]
              have hsum : 1 + ‖xk‖ + ‖x‖ ≤ 1 + 2 * R := by linarith
              refine add_le_add ?_ ?_
              · refine mul_le_mul ?_ (mul_le_mul_of_nonneg_left hdx' (le_of_lt hLψ_pos))
                  (by positivity) (by positivity)
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _)
                    (le_of_lt hC_bd)) hC_T
              · refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hBψ_pos)
                refine mul_le_mul_of_nonneg_left ?_ hC_T
                exact mul_le_mul
                  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsum _)
                    (le_of_lt hC_lip)) hdx' (norm_nonneg _) (by positivity)
          _ = C_T * ((2 * R / (M : ℝ)) *
              (Lψ * (C_bd * (1 + R) ^ (P + d * m)) +
                Bψ * (C_lip * (1 + 2 * R) ^ (P + d * m)))) := by ring
      have hc_int2 : IntegrableOn (fun _ : Fin d → ℝ => c_sign * (T (Ψx xk) * ψ xk))
          (subbox d R M k) volume := integrableOn_const (hs := hfin_k.ne)
      have hbd_int2 : IntegrableOn (fun _ : Fin d → ℝ =>
          C_T * ((2 * R / (M : ℝ)) *
            (Lψ * (C_bd * (1 + R) ^ (P + d * m)) +
              Bψ * (C_lip * (1 + 2 * R) ^ (P + d * m))))) (subbox d R M k) volume :=
        integrableOn_const (hs := hfin_k.ne)
      calc ‖∫ x in subbox d R M k,
            (c_sign * (T (Ψx xk) * ψ xk) - c_sign * (T (Ψx x) * ψ x))‖
          ≤ ∫ x in subbox d R M k, ‖c_sign * (T (Ψx xk) * ψ xk) - c_sign * (T (Ψx x) * ψ x)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _x in subbox d R M k, C_T * ((2 * R / (M : ℝ)) *
            (Lψ * (C_bd * (1 + R) ^ (P + d * m)) +
              Bψ * (C_lip * (1 + 2 * R) ^ (P + d * m)))) := by
            refine integral_mono_ae
              (hc_int2.sub (hT_int.const_mul c_sign).integrableOn).norm hbd_int2 ?_
            change ∀ᵐ x ∂volume.restrict (subbox d R M k), _
            rw [ae_restrict_iff' (subbox_measurableSet d R M k)]
            exact Eventually.of_forall hpt2
        _ = wM * (C_T * ((2 * R / (M : ℝ)) *
            (Lψ * (C_bd * (1 + R) ^ (P + d * m)) +
              Bψ * (C_lip * (1 + 2 * R) ^ (P + d * m))))) := by
            rw [setIntegral_const, volume_real_subbox d hR_pos hM_pos k, smul_eq_mul]
    calc ‖∑ k : Fin d → Fin M, ∫ x in subbox d R M k,
          (c_sign * (T (Ψx (subboxPt d R M k)) * ψ (subboxPt d R M k)) -
            c_sign * (T (Ψx x) * ψ x))‖
        ≤ ∑ k : Fin d → Fin M, ‖∫ x in subbox d R M k,
            (c_sign * (T (Ψx (subboxPt d R M k)) * ψ (subboxPt d R M k)) -
              c_sign * (T (Ψx x) * ψ x))‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin d → Fin M, wM * (C_T * ((2 * R / (M : ℝ)) *
            (Lψ * (C_bd * (1 + R) ^ (P + d * m)) +
              Bψ * (C_lip * (1 + 2 * R) ^ (P + d * m))))) :=
          Finset.sum_le_sum (fun k _ => hterm2 k)
      _ = C_T * (((M : ℝ) ^ d * wM) * ((2 * R / (M : ℝ)) *
            (Lψ * (C_bd * (1 + R) ^ (P + d * m)) +
              Bψ * (C_lip * (1 + 2 * R) ^ (P + d * m))))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]; ring
      _ = C_T * (A_box / (M : ℝ)) := by
          have hMw : (M : ℝ) ^ d * wM = (2 * R) ^ d := by
            dsimp only [wM]
            rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero d (ne_of_gt hM_Rpos))]
          rw [hMw]; dsimp only [A_box]; ring
  calc ‖(∑ k : Fin d → Fin M, ∫ x in subbox d R M k,
          (c_sign * (T (Ψx (subboxPt d R M k)) * ψ (subboxPt d R M k)) -
            c_sign * (T (Ψx x) * ψ x))) -
        ∫ x in (box d R)ᶜ, c_sign * (T (Ψx x) * ψ x)‖
      ≤ ‖∑ k : Fin d → Fin M, ∫ x in subbox d R M k,
          (c_sign * (T (Ψx (subboxPt d R M k)) * ψ (subboxPt d R M k)) -
            c_sign * (T (Ψx x) * ψ x))‖ +
        ‖∫ x in (box d R)ᶜ, c_sign * (T (Ψx x) * ψ x)‖ := norm_sub_le _ _
    _ ≤ C_T * (A_box / (M : ℝ)) + C_T * (C_bd * (I_tail / (1 + R))) := add_le_add hbox2 htail2
    _ = C_T * (C_bd * (I_tail / (1 + R)) + A_box / (M : ℝ)) := by ring

private lemma dist_φEps_eq_integral_Ψ {d : ℕ} (T : 𝓢'(Fin d → ℝ, ℂ))
    {C_T : ℝ} {P K : ℕ} (hC_T : 0 ≤ C_T)
    (hT_bd : ∀ (φ : 𝓢(Fin d → ℝ, ℂ)) (B : ℝ), 0 ≤ B →
      (∀ q ≤ K, ∀ y : Fin d → ℝ, (1 + ‖y‖) ^ P * ‖iteratedFDeriv ℝ q (⇑φ) y‖ ≤ B) →
      ‖T φ‖ ≤ C_T * B)
    {C_bd C_lip : ℝ} (hC_bd : 0 < C_bd) (hC_lip : 0 < C_lip)
    (hΨ_bd : ∀ (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (x y : Fin d → ℝ) (q : ℕ), q ≤ K →
      (1 + ‖y‖) ^ P * ‖iteratedFDeriv ℝ q (⇑(ΨMap (K + 2) (by omega) ε hε hε1 x)) y‖ ≤
        C_bd * (1 + ‖x‖) ^ (P + d * (K + 2)))
    (hΨ_lip : ∀ (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (x₁ x₂ y : Fin d → ℝ) (q : ℕ), q ≤ K →
      (1 + ‖y‖) ^ P *
        ‖iteratedFDeriv ℝ q (⇑(ΨMap (K + 2) (by omega) ε hε hε1 x₁ -
          ΨMap (K + 2) (by omega) ε hε hε1 x₂)) y‖ ≤
        C_lip * (1 + ‖x₁‖ + ‖x₂‖) ^ (P + d * (K + 2)) * ‖x₁ - x₂‖)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (φ ψ : 𝓢(Fin d → ℝ, ℂ))
    (c_sign : ℂ) (hc_sign : ‖c_sign‖ = 1)
    (hrep : ∀ y : Fin d → ℝ,
      φEps ε hε hε1 φ y = c_sign * ∫ x : Fin d → ℝ, ψ x * ΨMap (K + 2) (by omega) ε hε hε1 x y) :
    T (φEps ε hε hε1 φ) =
      c_sign * ∫ x : Fin d → ℝ, T (ΨMap (K + 2) (by omega) ε hε hε1 x) * ψ x := by
  set m := K + 2
  have hm1 : 1 ≤ m := by omega
  let Ψx : (Fin d → ℝ) → 𝓢(Fin d → ℝ, ℂ) := fun x => ΨMap m hm1 ε hε hε1 x
  have hΨ_norm_bd : ∀ q ≤ K, ∀ x y : Fin d → ℝ,
      ‖iteratedFDeriv ℝ q (⇑(Ψx x)) y‖ ≤ C_bd * (1 + ‖x‖) ^ (P + d * m) := by
    intro q hq x y
    have h1 : (1 : ℝ) ≤ (1 + ‖y‖) ^ P := one_le_pow₀ (by linarith [norm_nonneg y])
    calc ‖iteratedFDeriv ℝ q (⇑(Ψx x)) y‖
        = 1 * ‖iteratedFDeriv ℝ q (⇑(Ψx x)) y‖ := (one_mul _).symm
      _ ≤ (1 + ‖y‖) ^ P * ‖iteratedFDeriv ℝ q (⇑(Ψx x)) y‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ ≤ C_bd * (1 + ‖x‖) ^ (P + d * m) := hΨ_bd ε hε hε1 x y q hq
  have hΨ_norm_lip : ∀ q ≤ K, ∀ x₁ x₂ y : Fin d → ℝ,
      ‖iteratedFDeriv ℝ q (⇑(Ψx x₁)) y - iteratedFDeriv ℝ q (⇑(Ψx x₂)) y‖ ≤
        C_lip * (1 + ‖x₁‖ + ‖x₂‖) ^ (P + d * m) * ‖x₁ - x₂‖ := by
    intro q hq x₁ x₂ y
    rw [← schwartz_iteratedFDeriv_sub]
    have h1 : (1 : ℝ) ≤ (1 + ‖y‖) ^ P := one_le_pow₀ (by linarith [norm_nonneg y])
    calc ‖iteratedFDeriv ℝ q (⇑(Ψx x₁ - Ψx x₂)) y‖
        = 1 * ‖iteratedFDeriv ℝ q (⇑(Ψx x₁ - Ψx x₂)) y‖ := (one_mul _).symm
      _ ≤ (1 + ‖y‖) ^ P * ‖iteratedFDeriv ℝ q (⇑(Ψx x₁ - Ψx x₂)) y‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ ≤ C_lip * (1 + ‖x₁‖ + ‖x₂‖) ^ (P + d * m) * ‖x₁ - x₂‖ := hΨ_lip ε hε hε1 x₁ x₂ y q hq
  have hΨ_cont_x : ∀ q ≤ K, ∀ y : Fin d → ℝ,
      Continuous (fun x : Fin d → ℝ => iteratedFDeriv ℝ q (⇑(Ψx x)) y) := by
    intro q hq y
    rw [Metric.continuous_iff]
    intro x₀ δ hδ
    let L0 : ℝ := C_lip * (2 + 2 * ‖x₀‖) ^ (P + d * m) + 1
    refine ⟨min 1 (δ / L0), lt_min zero_lt_one (div_pos hδ (by positivity)), fun x hx => ?_⟩
    rw [dist_eq_norm] at hx ⊢
    have hx1 : ‖x - x₀‖ < 1 := lt_of_lt_of_le hx (min_le_left _ _)
    have hx2 : ‖x - x₀‖ < δ / L0 := lt_of_lt_of_le hx (min_le_right _ _)
    have hnx : 1 + ‖x‖ + ‖x₀‖ ≤ 2 + 2 * ‖x₀‖ := by
      have := norm_add_le (x - x₀) x₀; rw [sub_add_cancel] at this; linarith
    have h1 := hΨ_norm_lip q hq x x₀ y
    calc ‖iteratedFDeriv ℝ q (⇑(Ψx x)) y - iteratedFDeriv ℝ q (⇑(Ψx x₀)) y‖
        ≤ C_lip * (1 + ‖x‖ + ‖x₀‖) ^ (P + d * m) * ‖x - x₀‖ := h1
      _ ≤ C_lip * (2 + 2 * ‖x₀‖) ^ (P + d * m) * ‖x - x₀‖ := by gcongr
      _ ≤ L0 * ‖x - x₀‖ := by
          have : C_lip * (2 + 2 * ‖x₀‖) ^ (P + d * m) ≤ L0 := by dsimp [L0]; linarith
          gcongr
      _ < L0 * (δ / L0) := mul_lt_mul_of_pos_left hx2 (by positivity)
      _ = δ := mul_div_cancel₀ δ (by positivity)
  have hT_Ψ_bd : ∀ x : Fin d → ℝ, ‖T (Ψx x)‖ ≤ C_T * (C_bd * (1 + ‖x‖) ^ (P + d * m)) := fun x =>
    hT_bd (Ψx x) (C_bd * (1 + ‖x‖) ^ (P + d * m)) (by positivity)
      (fun q hq y => hΨ_bd ε hε hε1 x y q hq)
  have hT_Ψ_lip : ∀ x₁ x₂ : Fin d → ℝ,
      ‖T (Ψx x₁) - T (Ψx x₂)‖ ≤ C_T * (C_lip * (1 + ‖x₁‖ + ‖x₂‖) ^ (P + d * m) * ‖x₁ - x₂‖) := by
    intro x₁ x₂
    rw [← map_sub]
    exact hT_bd (Ψx x₁ - Ψx x₂) (C_lip * (1 + ‖x₁‖ + ‖x₂‖) ^ (P + d * m) * ‖x₁ - x₂‖)
      (by positivity) (fun q hq y => hΨ_lip ε hε hε1 x₁ x₂ y q hq)
  have hT_Ψ_cont : Continuous (fun x : Fin d → ℝ => T (Ψx x)) := by
    rw [Metric.continuous_iff]
    intro x₀ δ hδ
    let L0 : ℝ := C_T * (C_lip * (2 + 2 * ‖x₀‖) ^ (P + d * m)) + 1
    refine ⟨min 1 (δ / L0), lt_min zero_lt_one (div_pos hδ (by positivity)), fun x hx => ?_⟩
    rw [dist_eq_norm] at hx ⊢
    have hx1 : ‖x - x₀‖ < 1 := lt_of_lt_of_le hx (min_le_left _ _)
    have hx2 : ‖x - x₀‖ < δ / L0 := lt_of_lt_of_le hx (min_le_right _ _)
    have hnx : 1 + ‖x‖ + ‖x₀‖ ≤ 2 + 2 * ‖x₀‖ := by
      have := norm_add_le (x - x₀) x₀; rw [sub_add_cancel] at this; linarith
    calc ‖T (Ψx x) - T (Ψx x₀)‖
        ≤ C_T * (C_lip * (1 + ‖x‖ + ‖x₀‖) ^ (P + d * m) * ‖x - x₀‖) := hT_Ψ_lip x x₀
      _ ≤ C_T * (C_lip * (2 + 2 * ‖x₀‖) ^ (P + d * m) * ‖x - x₀‖) := by gcongr
      _ = (C_T * (C_lip * (2 + 2 * ‖x₀‖) ^ (P + d * m))) * ‖x - x₀‖ := by ring
      _ ≤ L0 * ‖x - x₀‖ := by
          have : C_T * (C_lip * (2 + 2 * ‖x₀‖) ^ (P + d * m)) ≤ L0 := by dsimp [L0]; linarith
          gcongr
      _ < L0 * (δ / L0) := mul_lt_mul_of_pos_left hx2 (by positivity)
      _ = δ := mul_div_cancel₀ δ (by positivity)
  have hT_int : Integrable (fun x : Fin d → ℝ => T (Ψx x) * ψ x) volume := by
    refine ((integrable_one_add_norm_pow_mul_schwartz_local ψ (P + d * m)).const_mul
      (C_T * C_bd)).mono' (hT_Ψ_cont.mul ψ.continuous).aestronglyMeasurable
      (Eventually.of_forall (fun x => ?_))
    rw [norm_mul]
    calc ‖T (Ψx x)‖ * ‖ψ x‖
        ≤ (C_T * (C_bd * (1 + ‖x‖) ^ (P + d * m))) * ‖ψ x‖ :=
          mul_le_mul_of_nonneg_right (hT_Ψ_bd x) (norm_nonneg _)
      _ = C_T * C_bd * ((1 + ‖x‖) ^ (P + d * m) * ‖ψ x‖) := by ring
  have hφEps_eq : (⇑(φEps ε hε hε1 φ) : (Fin d → ℝ) → ℂ) =
      fun z => ∫ x : Fin d → ℝ, (c_sign * ψ x) • Ψx x z := by
    funext z
    rw [hrep z, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall (fun x => by
      dsimp only [smul_eq_mul]; ring))
  have hiter_rep : ∀ q ≤ K, ∀ y : Fin d → ℝ,
      iteratedFDeriv ℝ q (⇑(φEps ε hε hε1 φ)) y =
        ∫ x : Fin d → ℝ, (c_sign * ψ x) • iteratedFDeriv ℝ q (⇑(Ψx x)) y := by
    rw [hφEps_eq]
    exact (iteratedFDeriv_integral_smul (μ := (volume : Measure (Fin d → ℝ)))
      (h := fun x => c_sign * ψ x) (F := fun x z => Ψx x z) K
      (fun x => (Ψx x).smooth')
      (fun q hq y =>
        ((continuous_const.mul ψ.continuous).smul (hΨ_cont_x q hq y)).aestronglyMeasurable)
      (fun q hq => ⟨fun x => C_bd * ((1 + ‖x‖) ^ (P + d * m) * ‖ψ x‖),
        (integrable_one_add_norm_pow_mul_schwartz_local ψ (P + d * m)).const_mul C_bd,
        fun x y => by
          rw [norm_smul, norm_mul, hc_sign, one_mul]
          calc ‖ψ x‖ * ‖iteratedFDeriv ℝ q (⇑(Ψx x)) y‖
              ≤ ‖ψ x‖ * (C_bd * (1 + ‖x‖) ^ (P + d * m)) :=
                mul_le_mul_of_nonneg_left (hΨ_norm_bd q hq x y) (norm_nonneg _)
            _ = C_bd * ((1 + ‖x‖) ^ (P + d * m) * ‖ψ x‖) := by ring⟩)).1
  obtain ⟨Bψ, hBψ_pos, hBψ⟩ := ψ.decay 0 0
  obtain ⟨Lψ, hLψ_pos, hLψ⟩ := ψ.decay 0 1
  have hψ_bd : ∀ x : Fin d → ℝ, ‖ψ x‖ ≤ Bψ := fun x => by
    have := hBψ x; rwa [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
  have hψ_lip : ∀ x₁ x₂ : Fin d → ℝ, ‖ψ x₁ - ψ x₂‖ ≤ Lψ * ‖x₁ - x₂‖ := by
    intro x₁ x₂
    let cL := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 1 => Fin d → ℝ) ℂ
    let e0 := continuousMultilinearCurryFin0 ℝ (Fin d → ℝ) ℂ
    have hfd_bd : ∀ w : Fin d → ℝ, ‖fderiv ℝ (⇑ψ) w‖ ≤ Lψ := by
      intro w
      have h1 := hLψ w; rw [pow_zero, one_mul] at h1
      have hnorm : ‖fderiv ℝ (⇑ψ) w‖ = ‖iteratedFDeriv ℝ 1 (⇑ψ) w‖ := by
        have := norm_iteratedFDeriv_one (𝕜 := ℝ) (f := ⇑ψ) (x := w)
        exact this.symm
      rwa [hnorm]
    exact Convex.norm_image_sub_le_of_norm_fderiv_le (f := ⇑ψ) (s := Set.univ) (x := x₂) (y := x₁)
      (fun w _ => ψ.differentiableAt) (fun w _ => hfd_bd w) convex_univ (Set.mem_univ _)
      (Set.mem_univ _)
  -- Prove `‖T (φEps ε φ) - c_sign * ∫ x, T (Ψx x) * ψ x‖ ≤ δ` for every `δ > 0`:
  suffices hzero : ∀ δ : ℝ, 0 < δ →
      ‖T (φEps ε hε hε1 φ) - c_sign * ∫ x : Fin d → ℝ, T (Ψx x) * ψ x‖ ≤ δ by
    have hle0 : ‖T (φEps ε hε hε1 φ) - c_sign * ∫ x : Fin d → ℝ, T (Ψx x) * ψ x‖ ≤ 0 := by
      by_contra hpos
      push Not at hpos
      linarith [hzero (_ / 2) (half_pos hpos)]
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hle0)
  intro δ hδ
  set I_tail : ℝ := ∫ x : Fin d → ℝ, (1 + ‖x‖) ^ (P + d * m + 1) * ‖ψ x‖
  have hI_tail_nn : 0 ≤ I_tail := integral_nonneg (fun x => by positivity)
  have hint_tail : Integrable (fun x : Fin d → ℝ => (1 + ‖x‖) ^ (P + d * m + 1) * ‖ψ x‖) volume :=
    integrable_one_add_norm_pow_mul_schwartz_local ψ (P + d * m + 1)
  have hint_tail0 : Integrable (fun x : Fin d → ℝ => (1 + ‖x‖) ^ (P + d * m) * ‖ψ x‖) volume :=
    integrable_one_add_norm_pow_mul_schwartz_local ψ (P + d * m)
  let R : ℝ := max 1 (4 * (C_T * C_bd + 1) * (I_tail + 1) / δ)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have htail_small : C_T * C_bd * (I_tail / (1 + R)) ≤ δ / 4 := by
    have hR_ge : 4 * (C_T * C_bd + 1) * (I_tail + 1) / δ ≤ R := le_max_right _ _
    have h1 : 4 * (C_T * C_bd + 1) * (I_tail + 1) ≤ δ * (1 + R) := by
      have hmul := (div_le_iff₀ hδ).mp hR_ge
      nlinarith
    have h2 : C_T * C_bd * I_tail ≤ (C_T * C_bd + 1) * (I_tail + 1) := by nlinarith
    have h3 : C_T * C_bd * (I_tail / (1 + R)) = (C_T * C_bd * I_tail) / (1 + R) := by ring
    rw [h3, div_le_iff₀ (by linarith : 0 < 1 + R)]
    linarith
  let A_box : ℝ := (2 * R) ^ d * (2 * R) *
    (Lψ * (C_bd * (1 + R) ^ (P + d * m)) + Bψ * (C_lip * (1 + 2 * R) ^ (P + d * m)))
  have hA_box_nn : 0 ≤ A_box := by positivity
  obtain ⟨M0, hM0⟩ := exists_nat_gt (4 * (C_T + 1) * (A_box + 1) / δ)
  let M : ℕ := M0 + 1
  have hM_pos : 0 < M := Nat.succ_pos M0
  have hM_Rpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hbox_small : C_T * (A_box / (M : ℝ)) ≤ δ / 4 := by
    have hM_ge : 4 * (C_T + 1) * (A_box + 1) / δ ≤ (M : ℝ) := by
      have : (M0 : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.le_succ M0
      linarith
    have h1 : 4 * (C_T + 1) * (A_box + 1) ≤ δ * (M : ℝ) := by
      have hmul := (div_le_iff₀ hδ).mp hM_ge
      linarith
    have h2 : C_T * A_box ≤ (C_T + 1) * (A_box + 1) := by nlinarith
    have h3 : C_T * (A_box / (M : ℝ)) = (C_T * A_box) / (M : ℝ) := by ring
    rw [h3, div_le_iff₀ hM_Rpos]
    linarith
  -- Construct the finite Riemann sum `S_M ∈ 𝓢(Fin d → ℝ, ℂ)`:
  let wM : ℝ := (2 * R / (M : ℝ)) ^ d
  have hwM_nn : 0 ≤ wM := by positivity
  let S_M : 𝓢(Fin d → ℝ, ℂ) :=
    ∑ k : Fin d → Fin M, (c_sign * (wM : ℂ) * ψ (subboxPt d R M k)) • Ψx (subboxPt d R M k)
  -- First, bound the tail integral outside `box d R`:
  have htail_est : ∫ x in (box d R)ᶜ, (1 + ‖x‖) ^ (P + d * m) * ‖ψ x‖ ≤ I_tail / (1 + R) := by
    have hle_pt : ∀ x ∈ (box d R)ᶜ,
        (1 + ‖x‖) ^ (P + d * m) * ‖ψ x‖ ≤ (1 + R)⁻¹ * ((1 + ‖x‖) ^ (P + d * m + 1) * ‖ψ x‖) := by
      intro x hx
      have hRx : R ≤ ‖x‖ := le_norm_of_notMem_box hx
      rw [← div_eq_inv_mul, le_div_iff₀ (by linarith : 0 < 1 + R), pow_succ]
      have h1 : (1 + R) ≤ 1 + ‖x‖ := by linarith
      have h2 : 0 ≤ (1 + ‖x‖) ^ (P + d * m) * ‖ψ x‖ := by positivity
      calc (1 + ‖x‖) ^ (P + d * m) * ‖ψ x‖ * (1 + R)
          ≤ (1 + ‖x‖) ^ (P + d * m) * ‖ψ x‖ * (1 + ‖x‖) := mul_le_mul_of_nonneg_left h1 h2
        _ = (1 + ‖x‖) ^ (P + d * m) * (1 + ‖x‖) * ‖ψ x‖ := by ring
    calc ∫ x in (box d R)ᶜ, (1 + ‖x‖) ^ (P + d * m) * ‖ψ x‖
        ≤ ∫ x in (box d R)ᶜ, (1 + R)⁻¹ * ((1 + ‖x‖) ^ (P + d * m + 1) * ‖ψ x‖) := by
          refine integral_mono_ae hint_tail0.integrableOn
            (hint_tail.integrableOn.const_mul (1 + R)⁻¹) ?_
          change ∀ᵐ x ∂volume.restrict (box d R)ᶜ, _
          rw [ae_restrict_iff' (box_measurableSet d R).compl]
          exact Eventually.of_forall hle_pt
      _ = (1 + R)⁻¹ * ∫ x in (box d R)ᶜ, (1 + ‖x‖) ^ (P + d * m + 1) * ‖ψ x‖ :=
          integral_const_mul _ _
      _ ≤ (1 + R)⁻¹ * I_tail := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact setIntegral_le_integral hint_tail (Eventually.of_forall (fun x => by positivity))
      _ = I_tail / (1 + R) := by rw [div_eq_inv_mul]
  -- Bound Part 1: `‖T (φEps ε φ - S_M)‖ ≤ C_T * (C_bd * (I_tail / (1 + R)) + A_box / M)`:
  have hpart1 : ‖T (φEps ε hε hε1 φ) - T S_M‖ ≤
      C_T * (C_bd * (I_tail / (1 + R)) + A_box / (M : ℝ)) := by
    rw [← map_sub]
    refine hT_bd (φEps ε hε hε1 φ - S_M) (C_bd * (I_tail / (1 + R)) + A_box / (M : ℝ))
      (by positivity) (fun q hq y => ?_)
    have hsub_iter : iteratedFDeriv ℝ q (⇑(φEps ε hε hε1 φ - S_M)) y =
        (∫ x in (box d R)ᶜ, (c_sign * ψ x) • iteratedFDeriv ℝ q (⇑(Ψx x)) y) +
        ∑ k : Fin d → Fin M, ∫ x in subbox d R M k,
          ((c_sign * ψ x) • iteratedFDeriv ℝ q (⇑(Ψx x)) y -
            (c_sign * ψ (subboxPt d R M k)) •
              iteratedFDeriv ℝ q (⇑(Ψx (subboxPt d R M k))) y) := by
      rw [schwartz_iteratedFDeriv_sub, hiter_rep q hq y]
      have hS_fun : (⇑S_M : (Fin d → ℝ) → ℂ) =
          fun z => ∑ k : Fin d → Fin M,
            (c_sign * (wM : ℂ) * ψ (subboxPt d R M k)) • (Ψx (subboxPt d R M k)) z := by
        funext z
        simp only [S_M, sum_apply, smul_apply]
      have hS_iter : iteratedFDeriv ℝ q (⇑S_M) y =
          ∑ k : Fin d → Fin M,
            ∫ _x in subbox d R M k,
              (c_sign * ψ (subboxPt d R M k)) •
                iteratedFDeriv ℝ q (⇑(Ψx (subboxPt d R M k))) y := by
        rw [hS_fun, iteratedFDeriv_finset_sum_of_contDiff Finset.univ
          (fun (k : Fin d → Fin M) (z : Fin d → ℝ) =>
            (c_sign * (wM : ℂ) * ψ (subboxPt d R M k)) • (Ψx (subboxPt d R M k)) z) q (fun k _ =>
          ContDiff.const_smul (c_sign * (wM : ℂ) * ψ (subboxPt d R M k))
            ((Ψx (subboxPt d R M k)).smooth (q : ℕ)))]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [show (fun z => (c_sign * (wM : ℂ) * ψ (subboxPt d R M k)) • (Ψx (subboxPt d R M k)) z) =
            (c_sign * (wM : ℂ) * ψ (subboxPt d R M k)) • ⇑(Ψx (subboxPt d R M k)) from rfl,
          iteratedFDeriv_const_smul_apply (((Ψx (subboxPt d R M k)).smooth (q : ℕ)).contDiffAt),
          setIntegral_const, volume_real_subbox d hR_pos hM_pos k]
        change (c_sign * (wM : ℂ) * ψ (subboxPt d R M k)) • _ = wM • _
        rw [← Complex.coe_smul, smul_smul]
        congr 1; ring
      have hint_H : Integrable (fun x : Fin d → ℝ =>
          (c_sign * ψ x) • iteratedFDeriv ℝ q (⇑(Ψx x)) y) volume := by
        refine (hint_tail0.const_mul C_bd).mono'
          ((continuous_const.mul ψ.continuous).smul (hΨ_cont_x q hq y)).aestronglyMeasurable
          (Eventually.of_forall (fun x => ?_))
        rw [norm_smul, norm_mul, hc_sign, one_mul]
        calc ‖ψ x‖ * ‖iteratedFDeriv ℝ q (⇑(Ψx x)) y‖
            ≤ ‖ψ x‖ * (C_bd * (1 + ‖x‖) ^ (P + d * m)) :=
              mul_le_mul_of_nonneg_left (hΨ_norm_bd q hq x y) (norm_nonneg _)
          _ = C_bd * ((1 + ‖x‖) ^ (P + d * m) * ‖ψ x‖) := by ring
      have hsplit := integral_add_compl (box_measurableSet d R) hint_H
      rw [← hsplit, integral_box_eq_sum_subbox hR_pos hM_pos hint_H, hS_iter, add_sub_right_comm,
        ← Finset.sum_sub_distrib, add_comm]
      congr 1
      refine Finset.sum_congr rfl (fun k _ => ?_)
      exact (integral_sub hint_H.integrableOn
        (integrableOn_const (hs := (volume_subbox_lt_top d hR_pos hM_pos k).ne))).symm
    rw [hsub_iter]
    have hnorm_tail : (1 + ‖y‖) ^ P *
        ‖∫ x in (box d R)ᶜ, (c_sign * ψ x) • iteratedFDeriv ℝ q (⇑(Ψx x)) y‖ ≤
        C_bd * (I_tail / (1 + R)) := by
      have hint_n : IntegrableOn (fun x : Fin d → ℝ =>
          ‖(c_sign * ψ x) • iteratedFDeriv ℝ q (⇑(Ψx x)) y‖) (box d R)ᶜ volume := by
        refine (hint_tail0.integrableOn.const_mul C_bd).mono'
          ((continuous_const.mul ψ.continuous).smul (hΨ_cont_x q hq y)).norm.aestronglyMeasurable
          (Eventually.of_forall (fun x => ?_))
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_smul, norm_mul, hc_sign, one_mul]
        calc ‖ψ x‖ * ‖iteratedFDeriv ℝ q (⇑(Ψx x)) y‖
            ≤ ‖ψ x‖ * (C_bd * (1 + ‖x‖) ^ (P + d * m)) :=
              mul_le_mul_of_nonneg_left (hΨ_norm_bd q hq x y) (norm_nonneg _)
          _ = C_bd * ((1 + ‖x‖) ^ (P + d * m) * ‖ψ x‖) := by ring
      calc (1 + ‖y‖) ^ P * ‖∫ x in (box d R)ᶜ, (c_sign * ψ x) • iteratedFDeriv ℝ q (⇑(Ψx x)) y‖
          ≤ (1 + ‖y‖) ^ P * ∫ x in (box d R)ᶜ, ‖(c_sign * ψ x) • iteratedFDeriv ℝ q (⇑(Ψx x)) y‖ :=
            mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
        _ = ∫ x in (box d R)ᶜ, (1 + ‖y‖) ^ P * ‖(c_sign * ψ x) • iteratedFDeriv ℝ q (⇑(Ψx x)) y‖ :=
            (integral_const_mul _ _).symm
        _ ≤ ∫ x in (box d R)ᶜ, C_bd * ((1 + ‖x‖) ^ (P + d * m) * ‖ψ x‖) := by
            refine integral_mono (hint_n.const_mul _) (hint_tail0.integrableOn.const_mul C_bd)
              (fun x => ?_)
            rw [norm_smul, norm_mul, hc_sign, one_mul]
            calc (1 + ‖y‖) ^ P * (‖ψ x‖ * ‖iteratedFDeriv ℝ q (⇑(Ψx x)) y‖)
                = ((1 + ‖y‖) ^ P * ‖iteratedFDeriv ℝ q (⇑(Ψx x)) y‖) * ‖ψ x‖ := by ring
              _ ≤ (C_bd * (1 + ‖x‖) ^ (P + d * m)) * ‖ψ x‖ :=
                  mul_le_mul_of_nonneg_right (hΨ_bd ε hε hε1 x y q hq) (norm_nonneg _)
              _ = C_bd * ((1 + ‖x‖) ^ (P + d * m) * ‖ψ x‖) := by ring
        _ = C_bd * ∫ x in (box d R)ᶜ, (1 + ‖x‖) ^ (P + d * m) * ‖ψ x‖ := integral_const_mul _ _
        _ ≤ C_bd * (I_tail / (1 + R)) := mul_le_mul_of_nonneg_left htail_est (le_of_lt hC_bd)
    have hnorm_box : (1 + ‖y‖) ^ P *
        ‖∑ k : Fin d → Fin M, ∫ x in subbox d R M k,
          ((c_sign * ψ x) • iteratedFDeriv ℝ q (⇑(Ψx x)) y -
            (c_sign * ψ (subboxPt d R M k)) •
              iteratedFDeriv ℝ q (⇑(Ψx (subboxPt d R M k))) y)‖ ≤ A_box / (M : ℝ) := by
      have hterm : ∀ k : Fin d → Fin M,
          (1 + ‖y‖) ^ P * ‖∫ x in subbox d R M k,
            ((c_sign * ψ x) • iteratedFDeriv ℝ q (⇑(Ψx x)) y -
              (c_sign * ψ (subboxPt d R M k)) •
                iteratedFDeriv ℝ q (⇑(Ψx (subboxPt d R M k))) y)‖ ≤
          wM * ((2 * R / (M : ℝ)) *
            (Lψ * (C_bd * (1 + R) ^ (P + d * m)) +
              Bψ * (C_lip * (1 + 2 * R) ^ (P + d * m)))) := by
        intro k
        set xk := subboxPt d R M k
        have hxk : ‖xk‖ ≤ R := norm_subboxPt_le d hR_pos hM_pos k
        have hfin_k : (volume : Measure (Fin d → ℝ)) (subbox d R M k) < ⊤ :=
          volume_subbox_lt_top d hR_pos hM_pos k
        have hpt : ∀ x ∈ subbox d R M k,
            (1 + ‖y‖) ^ P *
              ‖(c_sign * ψ x) • iteratedFDeriv ℝ q (⇑(Ψx x)) y -
                (c_sign * ψ xk) • iteratedFDeriv ℝ q (⇑(Ψx xk)) y‖ ≤
            (2 * R / (M : ℝ)) *
              (Lψ * (C_bd * (1 + R) ^ (P + d * m)) +
                Bψ * (C_lip * (1 + 2 * R) ^ (P + d * m))) := by
          intro x hx
          have hx_box : x ∈ box d R := by
            rw [← iUnion_subbox d hR_pos hM_pos]
            exact Set.mem_biUnion (Finset.mem_univ k) hx
          have hnx : ‖x‖ ≤ R := norm_le_of_mem_box (le_of_lt hR_pos) hx_box
          have hdx : ‖x - xk‖ ≤ 2 * R / (M : ℝ) := norm_sub_subboxPt_le d hR_pos hM_pos k hx
          have htri : (c_sign * ψ x) • iteratedFDeriv ℝ q (⇑(Ψx x)) y -
              (c_sign * ψ xk) • iteratedFDeriv ℝ q (⇑(Ψx xk)) y =
              (c_sign * (ψ x - ψ xk)) • iteratedFDeriv ℝ q (⇑(Ψx x)) y +
              (c_sign * ψ xk) •
                (iteratedFDeriv ℝ q (⇑(Ψx x)) y - iteratedFDeriv ℝ q (⇑(Ψx xk)) y) := by
            rw [mul_sub, sub_smul, smul_sub]; abel
          rw [htri, ← schwartz_iteratedFDeriv_sub]
          have hA : (1 + ‖y‖) ^ P *
              ‖(c_sign * (ψ x - ψ xk)) • iteratedFDeriv ℝ q (⇑(Ψx x)) y‖ ≤
              (2 * R / (M : ℝ)) * (Lψ * (C_bd * (1 + R) ^ (P + d * m))) := by
            rw [norm_smul, norm_mul, hc_sign, one_mul]
            calc (1 + ‖y‖) ^ P * (‖ψ x - ψ xk‖ * ‖iteratedFDeriv ℝ q (⇑(Ψx x)) y‖)
                = ‖ψ x - ψ xk‖ * ((1 + ‖y‖) ^ P * ‖iteratedFDeriv ℝ q (⇑(Ψx x)) y‖) := by ring
              _ ≤ (Lψ * ‖x - xk‖) * (C_bd * (1 + ‖x‖) ^ (P + d * m)) :=
                  mul_le_mul (hψ_lip x xk) (hΨ_bd ε hε hε1 x y q hq) (by positivity) (by positivity)
              _ ≤ (Lψ * (2 * R / (M : ℝ))) * (C_bd * (1 + R) ^ (P + d * m)) := by gcongr
              _ = (2 * R / (M : ℝ)) * (Lψ * (C_bd * (1 + R) ^ (P + d * m))) := by ring
          have hB : (1 + ‖y‖) ^ P *
              ‖(c_sign * ψ xk) • iteratedFDeriv ℝ q (⇑(Ψx x - Ψx xk)) y‖ ≤
              (2 * R / (M : ℝ)) * (Bψ * (C_lip * (1 + 2 * R) ^ (P + d * m))) := by
            rw [norm_smul, norm_mul, hc_sign, one_mul]
            calc (1 + ‖y‖) ^ P * (‖ψ xk‖ * ‖iteratedFDeriv ℝ q (⇑(Ψx x - Ψx xk)) y‖)
                = ‖ψ xk‖ * ((1 + ‖y‖) ^ P * ‖iteratedFDeriv ℝ q (⇑(Ψx x - Ψx xk)) y‖) := by ring
              _ ≤ Bψ * (C_lip * (1 + ‖x‖ + ‖xk‖) ^ (P + d * m) * ‖x - xk‖) :=
                  mul_le_mul (hψ_bd xk) (hΨ_lip ε hε hε1 x xk y q hq)
                    (by positivity) (by positivity)
              _ ≤ Bψ * (C_lip * (1 + 2 * R) ^ (P + d * m) * (2 * R / (M : ℝ))) := by
                  have hsum : 1 + ‖x‖ + ‖xk‖ ≤ 1 + 2 * R := by linarith
                  gcongr
              _ = (2 * R / (M : ℝ)) * (Bψ * (C_lip * (1 + 2 * R) ^ (P + d * m))) := by ring
          calc (1 + ‖y‖) ^ P *
                ‖(c_sign * (ψ x - ψ xk)) • iteratedFDeriv ℝ q (⇑(Ψx x)) y +
                  (c_sign * ψ xk) • iteratedFDeriv ℝ q (⇑(Ψx x - Ψx xk)) y‖
              ≤ (1 + ‖y‖) ^ P *
                (‖(c_sign * (ψ x - ψ xk)) • iteratedFDeriv ℝ q (⇑(Ψx x)) y‖ +
                  ‖(c_sign * ψ xk) • iteratedFDeriv ℝ q (⇑(Ψx x - Ψx xk)) y‖) :=
                mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
            _ = (1 + ‖y‖) ^ P * ‖(c_sign * (ψ x - ψ xk)) • iteratedFDeriv ℝ q (⇑(Ψx x)) y‖ +
                (1 + ‖y‖) ^ P * ‖(c_sign * ψ xk) • iteratedFDeriv ℝ q (⇑(Ψx x - Ψx xk)) y‖ := by
                ring
            _ ≤ (2 * R / (M : ℝ)) * (Lψ * (C_bd * (1 + R) ^ (P + d * m))) +
                (2 * R / (M : ℝ)) * (Bψ * (C_lip * (1 + 2 * R) ^ (P + d * m))) := add_le_add hA hB
            _ = (2 * R / (M : ℝ)) *
                (Lψ * (C_bd * (1 + R) ^ (P + d * m)) +
                  Bψ * (C_lip * (1 + 2 * R) ^ (P + d * m))) := by ring
        have hint_k : IntegrableOn (fun x : Fin d → ℝ =>
            ‖(c_sign * ψ x) • iteratedFDeriv ℝ q (⇑(Ψx x)) y -
              (c_sign * ψ xk) • iteratedFDeriv ℝ q (⇑(Ψx xk)) y‖) (subbox d R M k) volume := by
          have hc_k : Continuous (fun x : Fin d → ℝ =>
              ‖(c_sign * ψ x) • iteratedFDeriv ℝ q (⇑(Ψx x)) y -
                (c_sign * ψ xk) • iteratedFDeriv ℝ q (⇑(Ψx xk)) y‖) :=
            (((continuous_const.mul ψ.continuous).smul (hΨ_cont_x q hq y))
              |>.sub continuous_const).norm
          refine (integrableOn_const (C := (2 * R / (M : ℝ)) *
              (Lψ * (C_bd * (1 + R) ^ (P + d * m)) +
                Bψ * (C_lip * (1 + 2 * R) ^ (P + d * m)))) (hs := hfin_k.ne)).mono'
            hc_k.aestronglyMeasurable ?_
          change ∀ᵐ x ∂volume.restrict (subbox d R M k), _
          rw [ae_restrict_iff' (subbox_measurableSet d R M k)]
          refine Eventually.of_forall (fun x hx => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          have h1 : (1 : ℝ) ≤ (1 + ‖y‖) ^ P := one_le_pow₀ (by linarith [norm_nonneg y])
          calc ‖(c_sign * ψ x) • iteratedFDeriv ℝ q (⇑(Ψx x)) y -
                (c_sign * ψ xk) • iteratedFDeriv ℝ q (⇑(Ψx xk)) y‖
              ≤ (1 + ‖y‖) ^ P * ‖(c_sign * ψ x) • iteratedFDeriv ℝ q (⇑(Ψx x)) y -
                (c_sign * ψ xk) • iteratedFDeriv ℝ q (⇑(Ψx xk)) y‖ := by
                simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
            _ ≤ _ := hpt x hx
        calc (1 + ‖y‖) ^ P * ‖∫ x in subbox d R M k,
              ((c_sign * ψ x) • iteratedFDeriv ℝ q (⇑(Ψx x)) y -
                (c_sign * ψ xk) • iteratedFDeriv ℝ q (⇑(Ψx xk)) y)‖
            ≤ (1 + ‖y‖) ^ P * ∫ x in subbox d R M k,
              ‖(c_sign * ψ x) • iteratedFDeriv ℝ q (⇑(Ψx x)) y -
                (c_sign * ψ xk) • iteratedFDeriv ℝ q (⇑(Ψx xk)) y‖ :=
              mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
          _ = ∫ x in subbox d R M k, (1 + ‖y‖) ^ P *
              ‖(c_sign * ψ x) • iteratedFDeriv ℝ q (⇑(Ψx x)) y -
                (c_sign * ψ xk) • iteratedFDeriv ℝ q (⇑(Ψx xk)) y‖ :=
              (integral_const_mul _ _).symm
          _ ≤ ∫ _x in subbox d R M k, (2 * R / (M : ℝ)) *
              (Lψ * (C_bd * (1 + R) ^ (P + d * m)) +
                Bψ * (C_lip * (1 + 2 * R) ^ (P + d * m))) := by
              refine integral_mono_ae (hint_k.const_mul _) (integrableOn_const (hs := hfin_k.ne)) ?_
              change ∀ᵐ x ∂volume.restrict (subbox d R M k), _
              rw [ae_restrict_iff' (subbox_measurableSet d R M k)]
              exact Eventually.of_forall hpt
          _ = wM * ((2 * R / (M : ℝ)) *
              (Lψ * (C_bd * (1 + R) ^ (P + d * m)) +
                Bψ * (C_lip * (1 + 2 * R) ^ (P + d * m)))) := by
              rw [setIntegral_const, volume_real_subbox d hR_pos hM_pos k, smul_eq_mul]
      calc (1 + ‖y‖) ^ P *
            ‖∑ k : Fin d → Fin M, ∫ x in subbox d R M k,
              ((c_sign * ψ x) • iteratedFDeriv ℝ q (⇑(Ψx x)) y -
                (c_sign * ψ (subboxPt d R M k)) •
                  iteratedFDeriv ℝ q (⇑(Ψx (subboxPt d R M k))) y)‖
          ≤ (1 + ‖y‖) ^ P * ∑ k : Fin d → Fin M, ‖∫ x in subbox d R M k,
              ((c_sign * ψ x) • iteratedFDeriv ℝ q (⇑(Ψx x)) y -
                (c_sign * ψ (subboxPt d R M k)) •
                  iteratedFDeriv ℝ q (⇑(Ψx (subboxPt d R M k))) y)‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ = ∑ k : Fin d → Fin M, (1 + ‖y‖) ^ P * ‖∫ x in subbox d R M k,
              ((c_sign * ψ x) • iteratedFDeriv ℝ q (⇑(Ψx x)) y -
                (c_sign * ψ (subboxPt d R M k)) •
                  iteratedFDeriv ℝ q (⇑(Ψx (subboxPt d R M k))) y)‖ := Finset.mul_sum _ _ _
        _ ≤ ∑ _k : Fin d → Fin M, wM * ((2 * R / (M : ℝ)) *
              (Lψ * (C_bd * (1 + R) ^ (P + d * m)) +
                Bψ * (C_lip * (1 + 2 * R) ^ (P + d * m)))) :=
            Finset.sum_le_sum (fun k _ => hterm k)
        _ = ((M : ℝ) ^ d * wM) * ((2 * R / (M : ℝ)) *
              (Lψ * (C_bd * (1 + R) ^ (P + d * m)) +
                Bψ * (C_lip * (1 + 2 * R) ^ (P + d * m)))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]; ring
        _ = A_box / (M : ℝ) := by
            have hMw : (M : ℝ) ^ d * wM = (2 * R) ^ d := by
              dsimp only [wM]
              rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero d (ne_of_gt hM_Rpos))]
            rw [hMw]; dsimp only [A_box]; ring
    calc (1 + ‖y‖) ^ P *
          ‖(∫ x in (box d R)ᶜ, (c_sign * ψ x) • iteratedFDeriv ℝ q (⇑(Ψx x)) y) +
            ∑ k : Fin d → Fin M, ∫ x in subbox d R M k,
              ((c_sign * ψ x) • iteratedFDeriv ℝ q (⇑(Ψx x)) y -
                (c_sign * ψ (subboxPt d R M k)) •
                  iteratedFDeriv ℝ q (⇑(Ψx (subboxPt d R M k))) y)‖
        ≤ (1 + ‖y‖) ^ P *
          (‖∫ x in (box d R)ᶜ, (c_sign * ψ x) • iteratedFDeriv ℝ q (⇑(Ψx x)) y‖ +
            ‖∑ k : Fin d → Fin M, ∫ x in subbox d R M k,
              ((c_sign * ψ x) • iteratedFDeriv ℝ q (⇑(Ψx x)) y -
                (c_sign * ψ (subboxPt d R M k)) •
                  iteratedFDeriv ℝ q (⇑(Ψx (subboxPt d R M k))) y)‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
      _ = (1 + ‖y‖) ^ P * ‖∫ x in (box d R)ᶜ, (c_sign * ψ x) • iteratedFDeriv ℝ q (⇑(Ψx x)) y‖ +
          (1 + ‖y‖) ^ P * ‖∑ k : Fin d → Fin M, ∫ x in subbox d R M k,
              ((c_sign * ψ x) • iteratedFDeriv ℝ q (⇑(Ψx x)) y -
                (c_sign * ψ (subboxPt d R M k)) •
                  iteratedFDeriv ℝ q (⇑(Ψx (subboxPt d R M k))) y)‖ := by ring
      _ ≤ C_bd * (I_tail / (1 + R)) + A_box / (M : ℝ) := add_le_add hnorm_tail hnorm_box
  -- Bound Part 2: `‖T S_M - c_sign * ∫ x, T (Ψx x) * ψ x‖`:
  have hpart2 : ‖T S_M - c_sign * ∫ x : Fin d → ℝ, T (Ψx x) * ψ x‖ ≤
      C_T * (C_bd * (I_tail / (1 + R)) + A_box / (M : ℝ)) :=
    riemannSum_part2_bound T hC_T hC_bd hC_lip hBψ_pos hLψ_pos Ψx ψ c_sign hc_sign
      hT_Ψ_bd hT_Ψ_lip hT_int hψ_bd hψ_lip hR_pos hM_pos hint_tail0 htail_est
  calc ‖T (φEps ε hε hε1 φ) - c_sign * ∫ x : Fin d → ℝ, T (Ψx x) * ψ x‖
      = ‖(T (φEps ε hε hε1 φ) - T S_M) +
          (T S_M - c_sign * ∫ x : Fin d → ℝ, T (Ψx x) * ψ x)‖ := by ring_nf
    _ ≤ ‖T (φEps ε hε hε1 φ) - T S_M‖ +
        ‖T S_M - c_sign * ∫ x : Fin d → ℝ, T (Ψx x) * ψ x‖ := norm_add_le _ _
    _ ≤ C_T * (C_bd * (I_tail / (1 + R)) + A_box / (M : ℝ)) +
        C_T * (C_bd * (I_tail / (1 + R)) + A_box / (M : ℝ)) := add_le_add hpart1 hpart2
    _ = 2 * (C_T * C_bd * (I_tail / (1 + R))) + 2 * (C_T * (A_box / (M : ℝ))) := by ring
    _ ≤ 2 * (δ / 4) + 2 * (δ / 4) := by linarith
    _ = δ := by ring

private lemma schwartz_dist_regularity_core {d : ℕ} (T : 𝓢'(Fin d → ℝ, ℂ))
    (op : (m : ℕ) → 𝓢(Fin d → ℝ, ℂ) → 𝓢(Fin d → ℝ, ℂ))
    (hinv : ∀ (m : ℕ), 2 ≤ m → ∀ (φ : 𝓢(Fin d → ℝ, ℂ)) (s : Fin d → ℝ),
      (-1 : ℂ) ^ (d * (m + 1)) *
        ∫ x : Fin d → ℝ, ((∏ j : Fin d, κ1D m (x j) (s j) : ℝ) : ℂ) * op m φ x = φ s) :
    ∃ (m : ℕ) (g : (Fin d → ℝ) → ℂ),
      Continuous g ∧
      (∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ x : Fin d → ℝ, ‖g x‖ ≤ C * (1 + ‖x‖) ^ N) ∧
      ∀ φ : 𝓢(Fin d → ℝ, ℂ),
        T φ = (-1 : ℂ) ^ (d * (m + 1)) * ∫ x : Fin d → ℝ, g x * op m φ x := by
  obtain ⟨C_T, P, K, hC_T, hT_bd⟩ := dist_exists_one_add_bound T
  set m := K + 2
  have hm1 : 1 ≤ m := by omega
  have hm2 : 2 ≤ m := by omega
  obtain ⟨C_bd, C_cau, C_lip, hC_bd, hC_cau, hC_lip, hΨ_bd, hΨ_cau, hΨ_lip⟩ :=
    ΨMap_uniform_bounds (d := d) P K
  let εSeq : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε_pos : ∀ n : ℕ, 0 < εSeq n := fun n => by dsimp [εSeq]; positivity
  have hε_le : ∀ n : ℕ, εSeq n ≤ 1 := fun n => by
    dsimp [εSeq]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  let g : (Fin d → ℝ) → ℂ := fun x =>
    Filter.atTop.limUnder (fun n : ℕ => T (ΨMap m hm1 (εSeq n) (hε_pos n) (hε_le n) x))
  have hT_Ψ_bd : ∀ (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (x : Fin d → ℝ),
      ‖T (ΨMap m hm1 ε hε hε1 x)‖ ≤ C_T * (C_bd * (1 + ‖x‖) ^ (P + d * m)) := fun ε hε hε1 x =>
    hT_bd _ _ (by positivity) (fun q hq y => hΨ_bd ε hε hε1 x y q hq)
  have hT_Ψ_cau : ∀ (ε₁ ε₂ : ℝ) (hε₁ : 0 < ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂ : 0 < ε₂) (hε₂1 : ε₂ ≤ 1)
      (x : Fin d → ℝ),
      ‖T (ΨMap m hm1 ε₁ hε₁ hε₁1 x) - T (ΨMap m hm1 ε₂ hε₂ hε₂1 x)‖ ≤
        C_T * (C_cau * (1 + ‖x‖) ^ (P + d * m) * (ε₁ + ε₂)) := fun ε₁ ε₂ hε₁ hε₁1 hε₂ hε₂1 x => by
    rw [← map_sub]
    exact hT_bd _ _ (by positivity) (fun q hq y => hΨ_cau ε₁ ε₂ hε₁ hε₁1 hε₂ hε₂1 x y q hq)
  have hT_Ψ_lip : ∀ (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (x₁ x₂ : Fin d → ℝ),
      ‖T (ΨMap m hm1 ε hε hε1 x₁) - T (ΨMap m hm1 ε hε hε1 x₂)‖ ≤
        C_T * (C_lip * (1 + ‖x₁‖ + ‖x₂‖) ^ (P + d * m) * ‖x₁ - x₂‖) := fun ε hε hε1 x₁ x₂ => by
    rw [← map_sub]
    exact hT_bd _ _ (by positivity) (fun q hq y => hΨ_lip ε hε hε1 x₁ x₂ y q hq)
  have hg_tendsto : ∀ x : Fin d → ℝ,
      Tendsto (fun n : ℕ => T (ΨMap m hm1 (εSeq n) (hε_pos n) (hε_le n) x)) atTop (nhds (g x)) := by
    intro x
    have hcauchy : CauchySeq (fun n : ℕ => T (ΨMap m hm1 (εSeq n) (hε_pos n) (hε_le n) x)) := by
      rw [Metric.cauchySeq_iff]
      intro δ hδ
      let A : ℝ := C_T * (C_cau * (1 + ‖x‖) ^ (P + d * m)) + 1
      obtain ⟨N, hN⟩ := exists_nat_gt (2 * A / δ)
      refine ⟨N, fun n hn k hk => ?_⟩
      rw [dist_eq_norm]
      have hεn : εSeq n ≤ 1 / ((N : ℝ) + 1) := by
        dsimp [εSeq]
        exact one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hn 1)
      have hεk : εSeq k ≤ 1 / ((N : ℝ) + 1) := by
        dsimp [εSeq]
        exact one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hk 1)
      have h1 := hT_Ψ_cau (εSeq n) (εSeq k) (hε_pos n) (hε_le n) (hε_pos k) (hε_le k) x
      have h2 : C_T * (C_cau * (1 + ‖x‖) ^ (P + d * m) * (εSeq n + εSeq k)) ≤
          A * (2 / ((N : ℝ) + 1)) := by
        have hA : C_T * (C_cau * (1 + ‖x‖) ^ (P + d * m)) ≤ A := by dsimp [A]; linarith
        calc C_T * (C_cau * (1 + ‖x‖) ^ (P + d * m) * (εSeq n + εSeq k))
            = (C_T * (C_cau * (1 + ‖x‖) ^ (P + d * m))) * (εSeq n + εSeq k) := by ring
          _ ≤ A * (1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1)) :=
              mul_le_mul hA (add_le_add hεn hεk) (by positivity) (by positivity)
          _ = A * (2 / ((N : ℝ) + 1)) := by ring
      have h3 : A * (2 / ((N : ℝ) + 1)) < δ := by
        rw [show A * (2 / ((N : ℝ) + 1)) = 2 * A / ((N : ℝ) + 1) by ring,
          div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
        have hmul := (div_lt_iff₀ hδ).mp hN
        nlinarith
      exact lt_of_le_of_lt (le_trans h1 h2) h3
    exact hcauchy.tendsto_limUnder
  have hg_approx : ∀ (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (x : Fin d → ℝ),
      ‖T (ΨMap m hm1 ε hε hε1 x) - g x‖ ≤
        C_T * (C_cau * (1 + ‖x‖) ^ (P + d * m) * ε) := by
    intro ε hε hε1 x
    have hL : Tendsto (fun n : ℕ =>
        ‖T (ΨMap m hm1 ε hε hε1 x) - T (ΨMap m hm1 (εSeq n) (hε_pos n) (hε_le n) x)‖)
        atTop (nhds ‖T (ΨMap m hm1 ε hε hε1 x) - g x‖) :=
      (tendsto_const_nhds.sub (hg_tendsto x)).norm
    have hR : Tendsto (fun n : ℕ =>
        C_T * (C_cau * (1 + ‖x‖) ^ (P + d * m) * (ε + εSeq n)))
        atTop (nhds (C_T * (C_cau * (1 + ‖x‖) ^ (P + d * m) * ε))) := by
      have h0 : Tendsto (fun n : ℕ => ε + εSeq n) atTop (nhds (ε + 0)) :=
        tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rw [add_zero] at h0
      exact tendsto_const_nhds.mul (tendsto_const_nhds.mul h0)
    exact le_of_tendsto_of_tendsto hL hR (Eventually.of_forall (fun n =>
      hT_Ψ_cau ε (εSeq n) hε hε1 (hε_pos n) (hε_le n) x))
  have hg_bd : ∀ x : Fin d → ℝ, ‖g x‖ ≤ (C_T * C_bd) * (1 + ‖x‖) ^ (P + d * m) := by
    intro x
    have hL := (hg_tendsto x).norm
    exact le_of_tendsto hL (Eventually.of_forall (fun n => by
      have := hT_Ψ_bd (εSeq n) (hε_pos n) (hε_le n) x; linarith))
  have hg_lip : ∀ x₁ x₂ : Fin d → ℝ,
      ‖g x₁ - g x₂‖ ≤ C_T * (C_lip * (1 + ‖x₁‖ + ‖x₂‖) ^ (P + d * m) * ‖x₁ - x₂‖) := by
    intro x₁ x₂
    have hL := ((hg_tendsto x₁).sub (hg_tendsto x₂)).norm
    exact le_of_tendsto hL (Eventually.of_forall (fun n =>
      hT_Ψ_lip (εSeq n) (hε_pos n) (hε_le n) x₁ x₂))
  have hg_cont : Continuous g := by
    rw [Metric.continuous_iff]
    intro x₀ δ hδ
    let L0 : ℝ := C_T * (C_lip * (2 + 2 * ‖x₀‖) ^ (P + d * m)) + 1
    refine ⟨min 1 (δ / L0), lt_min zero_lt_one (div_pos hδ (by positivity)), fun x hx => ?_⟩
    rw [dist_eq_norm] at hx ⊢
    have hx1 : ‖x - x₀‖ < 1 := lt_of_lt_of_le hx (min_le_left _ _)
    have hx2 : ‖x - x₀‖ < δ / L0 := lt_of_lt_of_le hx (min_le_right _ _)
    have hnx : 1 + ‖x‖ + ‖x₀‖ ≤ 2 + 2 * ‖x₀‖ := by
      have := norm_add_le (x - x₀) x₀; rw [sub_add_cancel] at this; linarith
    calc ‖g x - g x₀‖
        ≤ C_T * (C_lip * (1 + ‖x‖ + ‖x₀‖) ^ (P + d * m) * ‖x - x₀‖) := hg_lip x x₀
      _ ≤ C_T * (C_lip * (2 + 2 * ‖x₀‖) ^ (P + d * m) * ‖x - x₀‖) := by gcongr
      _ = (C_T * (C_lip * (2 + 2 * ‖x₀‖) ^ (P + d * m))) * ‖x - x₀‖ := by ring
      _ ≤ L0 * ‖x - x₀‖ := by
          have : C_T * (C_lip * (2 + 2 * ‖x₀‖) ^ (P + d * m)) ≤ L0 := by dsimp [L0]; linarith
          gcongr
      _ < L0 * (δ / L0) := mul_lt_mul_of_pos_left hx2 (by positivity)
      _ = δ := mul_div_cancel₀ δ (by positivity)
  refine ⟨m, g, hg_cont, ⟨C_T * C_bd, P + d * m, by positivity, hg_bd⟩, fun φ => ?_⟩
  set ψ : 𝓢(Fin d → ℝ, ℂ) := op m φ
  set c_sign : ℂ := (-1 : ℂ) ^ (d * (m + 1))
  have hc_sign : ‖c_sign‖ = 1 := by simp [c_sign]
  -- Pointwise kernel identity for `φEps ε φ`:
  have hrep : ∀ (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (y : Fin d → ℝ),
      φEps ε hε hε1 φ y = c_sign * ∫ x : Fin d → ℝ, ψ x * ΨMap m hm1 ε hε hε1 x y := by
    intro ε hε hε1 y
    change ∫ u : Fin d → ℝ, ((ρEpsProd d ε u : ℝ) : ℂ) * φ (y - u) = _
    have hcov : (∫ u : Fin d → ℝ, ((ρEpsProd d ε u : ℝ) : ℂ) * φ (y - u)) =
        ∫ s : Fin d → ℝ, ((ρEpsProd d ε (y - s) : ℝ) : ℂ) * φ s := by
      have h := integral_sub_left_eq_self
        (fun u : Fin d → ℝ => ((ρEpsProd d ε u : ℝ) : ℂ) * φ (y - u)) volume y
      simpa only [sub_sub_cancel] using h.symm
    rw [hcov]
    have hsub_inv : ∀ s : Fin d → ℝ, ((ρEpsProd d ε (y - s) : ℝ) : ℂ) * φ s =
        c_sign * ∫ x : Fin d → ℝ,
          ((ρEpsProd d ε (y - s) : ℝ) : ℂ) *
            (((∏ j : Fin d, κ1D m (x j) (s j) : ℝ) : ℂ) * ψ x) := by
      intro s
      rw [← hinv m hm2 φ s, ← mul_assoc, mul_comm ((ρEpsProd d ε (y - s) : ℝ) : ℂ) c_sign,
        mul_assoc, ← integral_const_mul]
    simp_rw [hsub_inv]
    rw [integral_const_mul]
    congr 1
    -- Fubini swap of `(s, x)`:
    obtain ⟨Cκ, hCκ, hκ_bd⟩ := iteratedDeriv_κ1D_bound m hm2
    have hprod_int : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
        ((ρEpsProd d ε (y - p.1) : ℝ) : ℂ) *
          (((∏ j : Fin d, κ1D m (p.2 j) (p.1 j) : ℝ) : ℂ) * ψ p.2)) (volume.prod volume) := by
      have hdom : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
          ρEpsProd d ε (y - p.1) * (Cκ ^ d * ((1 + ‖p.2‖) ^ (d * m) * ‖ψ p.2‖)))
          (volume.prod volume) :=
        ((ρEpsProd_integrable d hε).comp_sub_left y).mul_prod
          ((integrable_one_add_norm_pow_mul_schwartz_local ψ (d * m)).const_mul (Cκ ^ d))
      have hm_κ : Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
          ∏ j : Fin d, κ1D m (p.2 j) (p.1 j)) := by
        refine continuous_finsetProd _ (fun j _ => ?_)
        have hc1 : Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) => cutoff1D (p.1 j)) :=
          cutoff1D_contDiff.continuous.comp ((continuous_apply j).comp continuous_fst)
        have hcR : Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) => rampR m (p.2 j) (p.1 j)) := by
          unfold rampR; fun_prop
        have hcL : Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) => rampL m (p.2 j) (p.1 j)) := by
          unfold rampL; fun_prop
        exact (hc1.mul hcR).add ((continuous_const.mul (continuous_const.sub hc1)).mul hcL)
      have hm_ρ : Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) => ρEpsProd d ε (y - p.1)) :=
        (continuous_finsetProd _ (fun j _ =>
          (mollEps_contDiff hε).continuous.comp (continuous_apply j))).comp
          (continuous_const.sub continuous_fst)
      have hm_all : AEStronglyMeasurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
          ((ρEpsProd d ε (y - p.1) : ℝ) : ℂ) *
            (((∏ j : Fin d, κ1D m (p.2 j) (p.1 j) : ℝ) : ℂ) * ψ p.2)) (volume.prod volume) :=
        ((Complex.continuous_ofReal.comp hm_ρ).mul
          ((Complex.continuous_ofReal.comp hm_κ).mul
            (ψ.continuous.comp continuous_snd))).aestronglyMeasurable
      refine hdom.mono' hm_all (Eventually.of_forall (fun p => ?_))
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg (ρEpsProd_nonneg d hε _), Finset.abs_prod]
      have hκp : ∏ j : Fin d, |κ1D m (p.2 j) (p.1 j)| ≤ Cκ ^ d * (1 + ‖p.2‖) ^ (d * m) := by
        calc ∏ j : Fin d, |κ1D m (p.2 j) (p.1 j)|
            ≤ ∏ _j : Fin d, Cκ * (1 + ‖p.2‖) ^ m := by
              refine Finset.prod_le_prod (fun j _ => abs_nonneg _) (fun j _ => ?_)
              have h0 := hκ_bd 0 (by omega) (p.2 j) (p.1 j)
              rw [iteratedDeriv_zero] at h0
              exact le_trans h0 (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by positivity)
                  (by have := norm_le_pi_norm p.2 j; simp only [Real.norm_eq_abs] at this; linarith)
                  m) (le_of_lt hCκ))
          _ = (Cκ * (1 + ‖p.2‖) ^ m) ^ d := by rw [Finset.prod_const, Finset.card_fin]
          _ = Cκ ^ d * (1 + ‖p.2‖) ^ (d * m) := by rw [mul_pow, ← pow_mul, mul_comm m d]
      calc ρEpsProd d ε (y - p.1) * ((∏ j : Fin d, |κ1D m (p.2 j) (p.1 j)|) * ‖ψ p.2‖)
          ≤ ρEpsProd d ε (y - p.1) * ((Cκ ^ d * (1 + ‖p.2‖) ^ (d * m)) * ‖ψ p.2‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hκp (norm_nonneg _))
              (ρEpsProd_nonneg d hε _)
        _ = ρEpsProd d ε (y - p.1) * (Cκ ^ d * ((1 + ‖p.2‖) ^ (d * m) * ‖ψ p.2‖)) := by ring
    rw [integral_integral_swap hprod_int]
    refine integral_congr_ae (Eventually.of_forall (fun x => ?_))
    dsimp only
    have hfactor : (∫ s : Fin d → ℝ,
        ((ρEpsProd d ε (y - s) : ℝ) : ℂ) * (((∏ j : Fin d, κ1D m (x j) (s j) : ℝ) : ℂ) * ψ x)) =
        ψ x * ((∫ s : Fin d → ℝ,
          ∏ j : Fin d, (κ1D m (x j) (s j) * mollEps ε (y j - s j)) : ℝ) : ℂ) := by
      have h1 : ∀ s : Fin d → ℝ,
          ((ρEpsProd d ε (y - s) : ℝ) : ℂ) * (((∏ j : Fin d, κ1D m (x j) (s j) : ℝ) : ℂ) * ψ x) =
          ψ x * ((∏ j : Fin d, (κ1D m (x j) (s j) * mollEps ε (y j - s j)) : ℝ) : ℂ) := by
        intro s
        rw [Finset.prod_mul_distrib, Complex.ofReal_mul]
        unfold ρEpsProd
        simp only [Pi.sub_apply]
        ring
      simp_rw [h1]
      rw [integral_const_mul, ← ofReal_integral_eq]
    rw [hfactor, integral_prod_pi_eq (fun j t => κ1D m (x j) t * mollEps ε (y j - t))]
    congr 1
    change ((∏ j : Fin d, ∫ t : ℝ, κ1D m (x j) t * mollEps ε (y j - t) : ℝ) : ℂ) =
      ((∏ j : Fin d, κEps m ε (x j) (y j) : ℝ) : ℂ)
    congr 1
    refine Finset.prod_congr rfl (fun j _ => (κEps_eq_conv_left m ε (x j) (y j)).symm)
  -- For every `n`, `T (φEps (εSeq n) φ) = c_sign * ∫ x, T (ΨMap ... (εSeq n) x) * ψ x`:
  have hstep_n : ∀ n : ℕ,
      T (φEps (εSeq n) (hε_pos n) (hε_le n) φ) =
        c_sign * ∫ x : Fin d → ℝ, T (ΨMap m hm1 (εSeq n) (hε_pos n) (hε_le n) x) * ψ x := fun n =>
    dist_φEps_eq_integral_Ψ T hC_T hT_bd hC_bd hC_lip hΨ_bd hΨ_lip
      (hε_pos n) (hε_le n) φ ψ c_sign hc_sign (hrep (εSeq n) (hε_pos n) (hε_le n))
  -- Send `n → ∞` using quantitative `O(εSeq n)` bounds on BOTH sides:
  obtain ⟨Cφ, hCφ_nn, hφ_sub⟩ := φEps_sub_one_add_bound φ P K
  have hLHS_lim : Tendsto (fun n : ℕ => T (φEps (εSeq n) (hε_pos n) (hε_le n) φ))
      atTop (nhds (T φ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun n => C_T * (Cφ * εSeq n))
      (fun _ => norm_nonneg _) (fun n => ?_) ?_
    · rw [← map_sub]
      exact hT_bd _ (Cφ * εSeq n) (by positivity)
        (fun q hq y => hφ_sub (εSeq n) (hε_pos n) (hε_le n) q hq y)
    · have h0 : Tendsto (fun n : ℕ => C_T * (Cφ * εSeq n)) atTop (nhds (C_T * (Cφ * 0))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.mul
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      simpa using h0
  have hg_int : Integrable (fun x : Fin d → ℝ => g x * ψ x) volume := by
    refine ((integrable_one_add_norm_pow_mul_schwartz_local ψ (P + d * m)).const_mul
      (C_T * C_bd)).mono' (hg_cont.mul ψ.continuous).aestronglyMeasurable
      (Eventually.of_forall (fun x => ?_))
    rw [norm_mul]
    calc ‖g x‖ * ‖ψ x‖
        ≤ ((C_T * C_bd) * (1 + ‖x‖) ^ (P + d * m)) * ‖ψ x‖ :=
          mul_le_mul_of_nonneg_right (hg_bd x) (norm_nonneg _)
      _ = C_T * C_bd * ((1 + ‖x‖) ^ (P + d * m) * ‖ψ x‖) := by ring
  have hRHS_lim : Tendsto (fun n : ℕ =>
      c_sign * ∫ x : Fin d → ℝ, T (ΨMap m hm1 (εSeq n) (hε_pos n) (hε_le n) x) * ψ x)
      atTop (nhds (c_sign * ∫ x : Fin d → ℝ, g x * ψ x)) := by
    set I_cau : ℝ := ∫ x : Fin d → ℝ, (1 + ‖x‖) ^ (P + d * m) * ‖ψ x‖
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun n => (C_T * C_cau * εSeq n) * I_cau)
      (fun _ => norm_nonneg _) (fun n => ?_) ?_
    · have hTn_int : Integrable (fun x : Fin d → ℝ =>
          T (ΨMap m hm1 (εSeq n) (hε_pos n) (hε_le n) x) * ψ x) volume := by
        have hcont_n : Continuous (fun x : Fin d → ℝ =>
            T (ΨMap m hm1 (εSeq n) (hε_pos n) (hε_le n) x)) := by
          rw [Metric.continuous_iff]
          intro x₀ δ hδ
          let L0 : ℝ := C_T * (C_lip * (2 + 2 * ‖x₀‖) ^ (P + d * m)) + 1
          refine ⟨min 1 (δ / L0), lt_min zero_lt_one (div_pos hδ (by positivity)), fun x hx => ?_⟩
          rw [dist_eq_norm] at hx ⊢
          have hx1 : ‖x - x₀‖ < 1 := lt_of_lt_of_le hx (min_le_left _ _)
          have hx2 : ‖x - x₀‖ < δ / L0 := lt_of_lt_of_le hx (min_le_right _ _)
          have hnx : 1 + ‖x‖ + ‖x₀‖ ≤ 2 + 2 * ‖x₀‖ := by
            have := norm_add_le (x - x₀) x₀; rw [sub_add_cancel] at this; linarith
          calc ‖T (ΨMap m hm1 (εSeq n) (hε_pos n) (hε_le n) x) -
                T (ΨMap m hm1 (εSeq n) (hε_pos n) (hε_le n) x₀)‖
              ≤ C_T * (C_lip * (1 + ‖x‖ + ‖x₀‖) ^ (P + d * m) * ‖x - x₀‖) :=
                hT_Ψ_lip (εSeq n) (hε_pos n) (hε_le n) x x₀
            _ ≤ C_T * (C_lip * (2 + 2 * ‖x₀‖) ^ (P + d * m) * ‖x - x₀‖) := by gcongr
            _ = (C_T * (C_lip * (2 + 2 * ‖x₀‖) ^ (P + d * m))) * ‖x - x₀‖ := by ring
            _ ≤ L0 * ‖x - x₀‖ := by
                have : C_T * (C_lip * (2 + 2 * ‖x₀‖) ^ (P + d * m)) ≤ L0 := by dsimp [L0]; linarith
                gcongr
            _ < L0 * (δ / L0) := mul_lt_mul_of_pos_left hx2 (by positivity)
            _ = δ := mul_div_cancel₀ δ (by positivity)
        refine ((integrable_one_add_norm_pow_mul_schwartz_local ψ (P + d * m)).const_mul
          (C_T * C_bd)).mono' (hcont_n.mul ψ.continuous).aestronglyMeasurable
          (Eventually.of_forall (fun x => ?_))
        rw [norm_mul]
        calc ‖T (ΨMap m hm1 (εSeq n) (hε_pos n) (hε_le n) x)‖ * ‖ψ x‖
            ≤ (C_T * (C_bd * (1 + ‖x‖) ^ (P + d * m))) * ‖ψ x‖ :=
              mul_le_mul_of_nonneg_right (hT_Ψ_bd (εSeq n) (hε_pos n) (hε_le n) x) (norm_nonneg _)
          _ = C_T * C_bd * ((1 + ‖x‖) ^ (P + d * m) * ‖ψ x‖) := by ring
      rw [← mul_sub, norm_mul, hc_sign, one_mul, ← integral_sub hTn_int hg_int]
      calc ‖∫ x : Fin d → ℝ, (T (ΨMap m hm1 (εSeq n) (hε_pos n) (hε_le n) x) * ψ x - g x * ψ x)‖
          ≤ ∫ x : Fin d → ℝ, ‖T (ΨMap m hm1 (εSeq n) (hε_pos n) (hε_le n) x) * ψ x - g x * ψ x‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ x : Fin d → ℝ, (C_T * C_cau * εSeq n) * ((1 + ‖x‖) ^ (P + d * m) * ‖ψ x‖) := by
            refine integral_mono (hTn_int.sub hg_int).norm
              ((integrable_one_add_norm_pow_mul_schwartz_local ψ (P + d * m)).const_mul _)
              (fun x => ?_)
            rw [← sub_mul, norm_mul]
            calc ‖T (ΨMap m hm1 (εSeq n) (hε_pos n) (hε_le n) x) - g x‖ * ‖ψ x‖
                ≤ (C_T * (C_cau * (1 + ‖x‖) ^ (P + d * m) * εSeq n)) * ‖ψ x‖ :=
                  mul_le_mul_of_nonneg_right
                    (hg_approx (εSeq n) (hε_pos n) (hε_le n) x) (norm_nonneg _)
              _ = (C_T * C_cau * εSeq n) * ((1 + ‖x‖) ^ (P + d * m) * ‖ψ x‖) := by ring
        _ = (C_T * C_cau * εSeq n) * I_cau := integral_const_mul _ _
    · have h0 : Tendsto (fun n : ℕ => (C_T * C_cau * εSeq n) * I_cau)
          atTop (nhds ((C_T * C_cau * 0) * I_cau)) :=
        (tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).mul
          tendsto_const_nhds
      simpa using h0
  have heq_fun : (fun n : ℕ => T (φEps (εSeq n) (hε_pos n) (hε_le n) φ)) =
      fun n => c_sign * ∫ x : Fin d → ℝ, T (ΨMap m hm1 (εSeq n) (hε_pos n) (hε_le n) x) * ψ x :=
    funext hstep_n
  rw [heq_fun] at hLHS_lim
  exact tendsto_nhds_unique hLHS_lim hRHS_lim

/-! ### Section 5: Bridge from Section 4 kernel regularity to `IsWeakPartialDeriv` and `main` -/

private lemma κ1D_inv (m : ℕ) (hm : 2 ≤ m) (y : ℝ) (η : 𝓢(ℝ, ℂ)) :
    (-1 : ℂ) ^ (m + 1) * ∫ t : ℝ, (κ1D m t y : ℂ) * ((derivCLM ℂ ℂ)^[m + 1] η) t = η y := by
  have hR := integral_Ioi_ramp_mul_deriv m y η
  have hL := integral_Iio_ramp_mul_deriv m y η
  have hR_eq : ∫ t : ℝ, (rampR m t y : ℂ) * ((derivCLM ℂ ℂ)^[m + 1] η) t =
      ∫ t in Set.Ioi y, (((t - y) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) *
        ((derivCLM ℂ ℂ)^[m + 1] η) t := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Eventually.of_forall (fun t => ?_))
    dsimp only [rampR]
    by_cases ht : y < t
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr ht), max_eq_left (by linarith : 0 ≤ t - y)]
    · rw [Set.indicator_of_notMem (by simpa [Set.mem_Ioi] using ht),
        max_eq_right (by linarith : t - y ≤ 0), zero_pow (by omega), zero_div,
        Complex.ofReal_zero, zero_mul]
  have hL_eq : ∫ t : ℝ, (rampL m t y : ℂ) * ((derivCLM ℂ ℂ)^[m + 1] η) t =
      ∫ t in Set.Iio y, (((y - t) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) *
        ((derivCLM ℂ ℂ)^[m + 1] η) t := by
    rw [← integral_indicator measurableSet_Iio]
    refine integral_congr_ae (Eventually.of_forall (fun t => ?_))
    dsimp only [rampL]
    by_cases ht : t < y
    · rw [Set.indicator_of_mem (Set.mem_Iio.mpr ht), max_eq_left (by linarith : 0 ≤ y - t)]
    · rw [Set.indicator_of_notMem (by simpa [Set.mem_Iio] using ht),
        max_eq_right (by linarith : y - t ≤ 0), zero_pow (by omega), zero_div,
        Complex.ofReal_zero, zero_mul]
  have hintR : Integrable (fun t : ℝ => (rampR m t y : ℂ) * ((derivCLM ℂ ℂ)^[m + 1] η) t)
      volume := by
    obtain ⟨C, _, hbd⟩ := schwartz_bound_one_add ((derivCLM ℂ ℂ)^[m + 1] η) (m + 2)
    refine (integrable_rpow_neg_real_two.const_mul (C * (1 + |y|) ^ m)).mono'
      (by
        have hmR : Continuous (fun t : ℝ => rampR m t y) := by unfold rampR; fun_prop
        exact ((Complex.continuous_ofReal.comp hmR).mul
          ((derivCLM ℂ ℂ)^[m + 1] η).continuous).aestronglyMeasurable)
      (Eventually.of_forall (fun t => ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by unfold rampR; positivity)]
    have hrmp : rampR m t y ≤ (1 + |y|) ^ m * (1 + |t|) ^ m := by
      unfold rampR
      have hfac : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
      have hle : max (t - y) 0 ≤ (1 + |y|) * (1 + |t|) :=
        max_le (by
          have h1 := le_abs_self t
          have h2 := neg_le_abs y
          nlinarith [abs_nonneg t, abs_nonneg y]) (by positivity)
      calc (max (t - y) 0) ^ m / (m.factorial : ℝ)
          ≤ (max (t - y) 0) ^ m / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hfac
        _ = (max (t - y) 0) ^ m := div_one _
        _ ≤ ((1 + |y|) * (1 + |t|)) ^ m := pow_le_pow_left₀ (le_max_right _ _) hle m
        _ = (1 + |y|) ^ m * (1 + |t|) ^ m := mul_pow _ _ _
    have hp : 0 < 1 + |t| := by positivity
    have hrp : (1 + |t|) ^ (-2 : ℝ) = ((1 + |t|) ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (le_of_lt hp),
        Real.rpow_natCast]
    rw [hrp, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hp 2)]
    have h1 := hbd t; simp only [Real.norm_eq_abs] at h1
    calc rampR m t y * ‖((derivCLM ℂ ℂ)^[m + 1] η) t‖ * (1 + |t|) ^ 2
        ≤ ((1 + |y|) ^ m * (1 + |t|) ^ m) * ‖((derivCLM ℂ ℂ)^[m + 1] η) t‖ * (1 + |t|) ^ 2 := by
          gcongr
      _ = (1 + |y|) ^ m * ((1 + |t|) ^ (m + 2) * ‖((derivCLM ℂ ℂ)^[m + 1] η) t‖) := by
          rw [pow_add]; ring
      _ ≤ (1 + |y|) ^ m * C := by gcongr
      _ = C * (1 + |y|) ^ m := mul_comm _ _
  have hintL : Integrable (fun t : ℝ => (rampL m t y : ℂ) * ((derivCLM ℂ ℂ)^[m + 1] η) t)
      volume := by
    obtain ⟨C, _, hbd⟩ := schwartz_bound_one_add ((derivCLM ℂ ℂ)^[m + 1] η) (m + 2)
    refine (integrable_rpow_neg_real_two.const_mul (C * (1 + |y|) ^ m)).mono'
      (by
        have hmL : Continuous (fun t : ℝ => rampL m t y) := by unfold rampL; fun_prop
        exact ((Complex.continuous_ofReal.comp hmL).mul
          ((derivCLM ℂ ℂ)^[m + 1] η).continuous).aestronglyMeasurable)
      (Eventually.of_forall (fun t => ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by unfold rampL; positivity)]
    have hrmp : rampL m t y ≤ (1 + |y|) ^ m * (1 + |t|) ^ m := by
      unfold rampL
      have hfac : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
      have hle : max (y - t) 0 ≤ (1 + |y|) * (1 + |t|) :=
        max_le (by
          have h1 := le_abs_self y
          have h2 := neg_le_abs t
          nlinarith [abs_nonneg t, abs_nonneg y]) (by positivity)
      calc (max (y - t) 0) ^ m / (m.factorial : ℝ)
          ≤ (max (y - t) 0) ^ m / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hfac
        _ = (max (y - t) 0) ^ m := div_one _
        _ ≤ ((1 + |y|) * (1 + |t|)) ^ m := pow_le_pow_left₀ (le_max_right _ _) hle m
        _ = (1 + |y|) ^ m * (1 + |t|) ^ m := mul_pow _ _ _
    have hp : 0 < 1 + |t| := by positivity
    have hrp : (1 + |t|) ^ (-2 : ℝ) = ((1 + |t|) ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (le_of_lt hp),
        Real.rpow_natCast]
    rw [hrp, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hp 2)]
    have h1 := hbd t; simp only [Real.norm_eq_abs] at h1
    calc rampL m t y * ‖((derivCLM ℂ ℂ)^[m + 1] η) t‖ * (1 + |t|) ^ 2
        ≤ ((1 + |y|) ^ m * (1 + |t|) ^ m) * ‖((derivCLM ℂ ℂ)^[m + 1] η) t‖ * (1 + |t|) ^ 2 := by
          gcongr
      _ = (1 + |y|) ^ m * ((1 + |t|) ^ (m + 2) * ‖((derivCLM ℂ ℂ)^[m + 1] η) t‖) := by
          rw [pow_add]; ring
      _ ≤ (1 + |y|) ^ m * C := by gcongr
      _ = C * (1 + |y|) ^ m := mul_comm _ _
  have hsplit : (fun t : ℝ => (κ1D m t y : ℂ) * ((derivCLM ℂ ℂ)^[m + 1] η) t) =
      fun t => (cutoff1D y : ℂ) * ((rampR m t y : ℂ) * ((derivCLM ℂ ℂ)^[m + 1] η) t) +
        ((-1 : ℂ) ^ (m + 1) * (1 - (cutoff1D y : ℂ))) *
          ((rampL m t y : ℂ) * ((derivCLM ℂ ℂ)^[m + 1] η) t) := by
    funext t; unfold κ1D; push_cast; ring
  rw [hsplit, integral_add (hintR.const_mul _) (hintL.const_mul _),
    integral_const_mul, integral_const_mul, hR_eq, hL_eq, hR, hL]
  have hpow2 : (-1 : ℂ) ^ (m + 1) * (-1 : ℂ) ^ (m + 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc (-1 : ℂ) ^ (m + 1) *
        ((cutoff1D y : ℂ) * ((-1 : ℂ) ^ (m + 1) * η y) +
          (-1 : ℂ) ^ (m + 1) * (1 - (cutoff1D y : ℂ)) * η y)
      = ((-1 : ℂ) ^ (m + 1) * (-1 : ℂ) ^ (m + 1)) *
          ((cutoff1D y : ℂ) * η y + (1 - (cutoff1D y : ℂ)) * η y) := by ring
    _ = 1 * ((cutoff1D y : ℂ) * η y + (1 - (cutoff1D y : ℂ)) * η y) := by rw [hpow2]
    _ = η y := by ring

private lemma schwartz_dist_isWeakPartialDeriv {d : ℕ} (T : 𝓢'(Fin d → ℝ, ℂ)) :
    ∃ (α : Fin d → ℕ) (g : (Fin d → ℝ) → ℂ), IsWeakPartialDeriv α g T := by
  obtain ⟨m, g, hg_cont, hg_poly, hT_eq⟩ :=
    schwartz_dist_regularity_core T (fun m φ => partialDerivOp (fun _ : Fin d => m + 1) φ)
      (fun m hm φ s => by
        obtain ⟨Cκ, hCκ, hκ_bd⟩ := iteratedDeriv_κ1D_bound m hm
        refine integral_prod_kernel_partialDerivOp (m + 1) (κ1D m)
          (fun y => by
            unfold κ1D
            have h1 : Continuous (fun t : ℝ => rampR m t y) := by unfold rampR; fun_prop
            have h2 : Continuous (fun t : ℝ => rampL m t y) := by unfold rampL; fun_prop
            exact ((continuous_const.mul h1).add (continuous_const.mul h2)).measurable)
          (fun y => ⟨Cκ, m, le_of_lt hCκ, fun t => by
            have h0 := hκ_bd 0 (by omega) t y
            rwa [iteratedDeriv_zero] at h0⟩)
          (κ1D_inv m hm) φ s)
  refine ⟨fun _ : Fin d => m + 1, g, hg_cont, hg_poly, fun φ => ?_⟩
  rw [hT_eq φ]
  have hsum : (∑ _j : Fin d, (m + 1)) = d * (m + 1) := by
    rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
  rw [hsum]

end

theorem OMA.solution : type_of% @OMA.S_mo_438325.main := by
  refine ⟨fun _ T => schwartz_dist_isWeakPartialDeriv T,
    fun _ μ T hμ hT => measureAntideriv_isWeakPartialDeriv μ T hμ hT,
    measureAntideriv_dirac_one,
    existsUnique_isLightConeDist,
    fun T hT => ⟨lightConeAntideriv_isWeakPartialDeriv T hT,
      lightConeWavePot_continuous,
      lightConeWavePot_polyBounded,
      lightConeWavePot_pde T hT⟩⟩
