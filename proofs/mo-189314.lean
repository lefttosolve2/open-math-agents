import OMAStatements.S_mo_189314
import Mathlib

-- Problem: mo-189314
-- Upstream: https://mathoverflow.net/questions/189314
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_189314

open OMA.S_mo_189314 MeasureTheory
open scoped ENNReal ContDiff Topology

theorem memLp_mTest {n : ℕ} {χ : Rn n → ℝ} (hχ : IsCutoff χ)
    {f : Rn n → ℂ} (hf : ContDiff ℝ ∞ f) : MemLp (mTest χ f) 2 volume := by
  let c : Rn n → ℂ := fun x => (χ x : ℂ)
  have hc : ContDiff ℝ ∞ c := Complex.ofRealCLM.contDiff.comp hχ.1
  have hc_support : HasCompactSupport c :=
    hχ.2.1.mono fun x hx => by
      change c x ≠ 0 at hx
      change χ x ≠ 0
      exact fun he => hx (by simp [c, he])
  let g : Rn n → ℂ := fun x => c x * f x
  have hg : ContDiff ℝ ∞ g := hc.mul hf
  have hLap : Continuous (Laplacian.laplacian g) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    have hd := hg.continuous_iteratedFDeriv (m := 2) (WithTop.coe_le_coe.mpr le_top)
    exact continuous_finsetSum _ fun i _ => (continuous_eval_const _).comp hd
  change MemLp (c * (g - Laplacian.laplacian g)) 2 volume
  exact (hc.continuous.mul (hg.continuous.sub hLap)).memLp_of_hasCompactSupport
    hc_support.mul_right

theorem zero_mem_graph {n : ℕ} (χ : Rn n → ℝ) :
    ((0 : H n), (0 : H n)) ∈ mGraph χ := by
  apply subset_closure
  refine ⟨0, contDiff_const, HasCompactSupport.zero, Lp.coeFn_zero ℂ 2 volume, ?_⟩
  have hz : mTest χ (0 : Rn n → ℂ) = 0 := by
    funext x
    simp [mTest, InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  rw [hz]
  exact Lp.coeFn_zero ℂ 2 volume

theorem kSq_bound {n : ℕ} {χ : Rn n → ℝ} {u w : H n}
    (huw : (u, w) ∈ mGraph χ) {t : ℝ} (ht : 0 < t) :
    kSq χ 1 u t ≤
      ENNReal.ofReal (2 * (‖u‖ ^ 2 + ‖w‖ ^ 2)) * ENNReal.ofReal (t / (1 + t)) := by
  have hzero : powerGraph χ 1 (0 : H n) 0 :=
    ⟨0, rfl, zero_mem_graph χ⟩
  have hself : powerGraph χ 1 u w := ⟨u, rfl, huw⟩
  have ha : 0 ≤ ‖u‖ ^ 2 := sq_nonneg _
  have hb : 0 ≤ ‖w‖ ^ 2 := sq_nonneg _
  have hB : 0 ≤ 2 * (‖u‖ ^ 2 + ‖w‖ ^ 2) := by positivity
  rw [← ENNReal.ofReal_mul hB]
  have htrial (v z : H n) (hv : powerGraph χ 1 v z) :
      kSq χ 1 u t ≤ ENNReal.ofReal (‖u - v‖ ^ 2 + t * ‖z‖ ^ 2) :=
    iInf_le_of_le v (iInf_le_of_le z (iInf_le _ hv))
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (show
    min (‖u‖ ^ 2) (t * ‖w‖ ^ 2) ≤ 2 * (‖u‖ ^ 2 + ‖w‖ ^ 2) * (t / (1 + t)) from ?_))
  · rcases le_total (‖u‖ ^ 2) (t * ‖w‖ ^ 2) with h | h
    · rw [min_eq_left h]
      simpa using htrial 0 0 hzero
    · rw [min_eq_right h]
      simpa using htrial u w hself
  · rw [← mul_div_assoc]
    apply (le_div_iff₀ (by linarith : 0 < 1 + t)).mpr
    rcases le_total t 1 with h | h
    · calc
        _ ≤ (t * ‖w‖ ^ 2) * (1 + t) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
        _ ≤ (t * ‖w‖ ^ 2) * 2 :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg ht.le hb)
        _ ≤ _ := by nlinarith [mul_nonneg ht.le ha]
    · calc
        _ ≤ ‖u‖ ^ 2 * (1 + t) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
        _ ≤ ‖u‖ ^ 2 * (2 * t) :=
          mul_le_mul_of_nonneg_left (by linarith) ha
        _ ≤ _ := by nlinarith [mul_nonneg ht.le hb]

theorem power_bound {n : ℕ} {χ : Rn n → ℝ} {u w : H n}
    (huw : (u, w) ∈ mGraph χ) {s : ℝ} (hs1 : s < 1) :
    powerNormSq χ s u ≤ ENNReal.ofReal (2 * (‖u‖ ^ 2 + ‖w‖ ^ 2)) := by
  have hfloor : ⌊s⌋₊ = 0 := Nat.floor_eq_zero.mpr hs1
  simp only [powerNormSq, hfloor, zero_add, Nat.cast_one, div_one]
  apply ENNReal.div_le_of_le_mul
  let B := ENNReal.ofReal (2 * (‖u‖ ^ 2 + ‖w‖ ^ 2))
  change weightedIntegral s (kSq χ 1 u) ≤
    B * weightedIntegral s (fun t => ENNReal.ofReal (t / (1 + t)))
  unfold weightedIntegral
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
  rw [← mul_left_comm (ENNReal.ofReal (t ^ (-s - 1))) B]
  gcongr
  exact kSq_bound huw ht

end OMA.Aux_mo_189314

open OMA.S_mo_189314 OMA.Aux_mo_189314 MeasureTheory
open scoped ENNReal ContDiff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_189314.main) := by
  intro h
  let bump : ContDiffBump (0 : Rn 1) := ⟨1, 2, by norm_num, by norm_num⟩
  let χ : Rn 1 → ℝ := bump
  have hχ : IsCutoff χ :=
    ⟨bump.contDiff, bump.hasCompactSupport, fun _ => ⟨bump.nonneg, bump.le_one⟩,
      bump.eventuallyEq_one⟩
  let f : Rn 1 → ℂ := fun x => (χ x : ℂ)
  have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp hχ.1
  have hf_support : HasCompactSupport f :=
    hχ.2.1.mono fun x hx => by
      change f x ≠ 0 at hx
      change χ x ≠ 0
      exact fun he => hx (by simp [f, he])
  have hf0 : f 0 = 1 := by
    have hχ0 : χ 0 = 1 := bump.one_of_mem_closedBall (by simp [bump])
    simp [f, hχ0]
  have hfp : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hf_support
  have hmp := memLp_mTest hχ hf
  let u := hfp.toLp f
  let w := hmp.toLp (mTest χ f)
  have huw : (u, w) ∈ mGraph χ :=
    subset_closure ⟨f, hf, hf_support, hfp.coeFn_toLp, hmp.coeFn_toLp⟩
  obtain ⟨C, hC, hbound⟩ := h 1 (by norm_num) χ hχ
  let B : ℝ := 2 * (‖u‖ ^ 2 + ‖w‖ ^ 2)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let r := min (1 / 2 : ℝ) (C / (Real.sqrt B + 1))
  have hr : 0 < r := by
    exact lt_min (by norm_num) (div_pos hC (by positivity))
  have hr1 : r ≤ 1 / 2 := min_le_left _ _
  have hrC : r ≤ C / (Real.sqrt B + 1) := min_le_right _ _
  have hrs : r ^ 2 ≤ 1 / 4 := by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hr1)]
  let ε := r ^ 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  let s : ℝ := (↑(1 : ℕ) : ℝ) / 4 + ε
  have hs1 : s < 1 := by dsimp [s, ε]; norm_num; linarith
  let q := powerNormSq χ s u
  have hq : q ≤ ENNReal.ofReal B := power_bound huw hs1
  have hqfin : q < ⊤ := lt_of_le_of_lt hq ENNReal.ofReal_lt_top
  have hqreal : q.toReal ≤ B := by
    simpa [ENNReal.toReal_ofReal hB] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hq
  have hlow := hbound ε hε f hfp hf.continuous.continuousAt hqfin
  change C * ε ^ (-(1 / 2 : ℝ)) * ‖f 0‖ ≤ Real.sqrt q.toReal at hlow
  rw [hf0, norm_one, mul_one, Real.rpow_neg hε.le, ← Real.sqrt_eq_rpow,
    show Real.sqrt ε = r from Real.sqrt_sq hr.le, ← div_eq_mul_inv] at hlow
  have hupper := hlow.trans (Real.sqrt_le_sqrt hqreal)
  have hmul := (div_le_iff₀ hr).mp hupper
  have hmul' := (le_div_iff₀ (show 0 < Real.sqrt B + 1 by positivity)).mp hrC
  nlinarith
