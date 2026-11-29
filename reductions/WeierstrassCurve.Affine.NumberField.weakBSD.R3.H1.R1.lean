import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3
import Mathlib

/-! A power-log expansion of the exponentially smoothed coefficients gives meromorphic
continuation by subtracting each finite expansion on `(0,1]`. Its Mellin transform contributes
explicit rational functions; the remainder extends the transform to a larger half-plane.
The heat bounds and termwise Mellin calculation follow the rapid-decay argument by
@perturbedmuffin. The subtraction allows nonzero asymptotic terms and does not assume a
functional equation. -/

open Set Filter MeasureTheory Asymptotics
open scoped Topology

namespace BSDCutoffMellin

open Complex

private lemma log_cut_loc (m : ℕ) :
    LocallyIntegrableOn (indicator (Ioc 0 1) (fun t : ℝ => (Real.log t : ℂ)^m)) (Ioi 0) := by
  have hcont : ContinuousOn (fun t : ℝ => (Real.log t : ℂ)^m) (Ioi 0) :=
    (continuous_ofReal.comp_continuousOn (Real.continuousOn_log.mono
      (subset_compl_singleton_iff.mpr self_notMem_Ioi))).pow m
  intro t ht
  obtain ⟨U, hU, hi⟩ := hcont.locallyIntegrableOn (μ := volume) measurableSet_Ioi t ht
  exact ⟨U, hU, hi.indicator measurableSet_Ioc⟩

private lemma log_cut_succ (m : ℕ) :
    indicator (Ioc 0 1) (fun t : ℝ => (Real.log t : ℂ)^(m+1)) =
      fun t => Real.log t • indicator (Ioc 0 1) (fun t : ℝ => (Real.log t : ℂ)^m) t := by
  funext t
  by_cases ht : t ∈ Ioc (0 : ℝ) 1 <;> simp [ht, pow_succ', Complex.real_smul]

private lemma log_cut_bot (m : ℕ) (b : ℝ) (hb : 0 < b) :
    indicator (Ioc 0 1) (fun t : ℝ => (Real.log t : ℂ)^m) =O[𝓝[>] (0 : ℝ)] fun t => t^(-b) := by
  induction m generalizing b with
  | zero =>
    apply IsBigO.of_bound 1
    filter_upwards [eventually_mem_nhdsWithin,
      nhdsWithin_le_nhds (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht h1
    have ht : (0 : ℝ) < t := ht
    have h1 : t < (1 : ℝ) := h1
    simp [indicator_of_mem (show t ∈ Ioc (0 : ℝ) 1 from ⟨ht, h1.le⟩),
      Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht.le _)]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht h1.le (neg_nonpos.mpr hb.le)
  | succ m ih =>
    rw [log_cut_succ]
    exact isBigO_rpow_zero_log_smul (by linarith : b/2 < b) (ih (b/2) (by linarith))

private lemma hasMellin_log_pow_Ioc (m : ℕ) {s : ℂ} (hs : 0 < s.re) :
    HasMellin (indicator (Ioc 0 1) (fun t : ℝ => (Real.log t : ℂ)^m)) s
      ((-1 : ℂ)^m * (m.factorial : ℂ) / s^(m+1)) := by
  induction m generalizing s with
  | zero => simpa using hasMellin_one_Ioc hs
  | succ m ih =>
    have ht : indicator (Ioc 0 1) (fun t : ℝ => (Real.log t : ℂ)^m) =O[atTop]
        fun t : ℝ => t^(-(s.re+1)) := by
      apply IsBigO.of_bound 0
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with t h
      simp [indicator_of_notMem (show t ∉ Ioc (0 : ℝ) 1 from fun ht => h.not_ge ht.2)]
    have h := mellin_hasDerivAt_of_isBigO_rpow (log_cut_loc m) ht (lt_add_one _)
      (log_cut_bot m (s.re/2) (by linarith)) (by linarith : s.re/2 < s.re)
    rw [← log_cut_succ] at h
    refine ⟨h.1, ?_⟩
    have he : (fun z : ℂ => (-1 : ℂ)^m * (m.factorial : ℂ) / z^(m+1))
        =ᶠ[𝓝 s] mellin (indicator (Ioc 0 1) (fun t : ℝ => (Real.log t : ℂ)^m)) := by
      filter_upwards [(isOpen_re_gt 0).mem_nhds hs] with z hz
      exact (ih hz).2.symm
    have hs0 : s ≠ 0 := by rintro rfl; simp at hs
    have hd := (hasDerivAt_const s ((-1 : ℂ)^m * (m.factorial : ℂ))).fun_div
      ((hasDerivAt_id' s).pow (m+1)) (pow_ne_zero _ hs0)
    rw [h.2.unique (hd.congr_of_eventuallyEq he.symm), Nat.factorial_succ]
    simp only [Pi.pow_apply, zero_mul, zero_sub, Nat.add_sub_cancel, mul_one, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one, pow_succ s (m+1), pow_succ s m, pow_succ (-1 : ℂ) m]
    field_simp [hs0]

lemma hasMellin_cpow_log_pow_Ioc (a : ℂ) (m : ℕ) {s : ℂ} (hs : 0 < (s+a).re) :
    HasMellin (indicator (Ioc (0 : ℝ) 1) (fun t => (Real.log t : ℂ)^m * (t : ℂ)^a)) s
      ((-1 : ℂ)^m * (m.factorial : ℂ) / (s+a)^(m+1)) := by
  have h := hasMellin_log_pow_Ioc m hs
  simp_rw [HasMellin, ← MellinConvergent.cpow_smul, ← mellin_cpow_smul, ← indicator_smul,
    smul_eq_mul, mul_comm ((_:ℂ)^a)] at h
  exact h

lemma power_log_cutoff_loc (a : ℂ) (m : ℕ) :
    LocallyIntegrableOn (indicator (Ioc (0 : ℝ) 1) (fun t => (Real.log t : ℂ)^m * (t : ℂ)^a)) (Ioi 0) := by
  have hc : ContinuousOn (fun t : ℝ => (t : ℂ)^a) (Ioi 0) :=
    continuousOn_of_forall_continuousAt fun t ht =>
      continuousAt_ofReal_cpow_const t a (Or.inr (ne_of_gt ht))
  have hlog : ContinuousOn (fun t : ℝ => (Real.log t : ℂ)^m) (Ioi 0) :=
    (continuous_ofReal.comp_continuousOn (Real.continuousOn_log.mono
      (subset_compl_singleton_iff.mpr self_notMem_Ioi))).pow m
  intro t ht
  obtain ⟨U, hU, h⟩ := (hlog.mul hc).locallyIntegrableOn (μ := volume) measurableSet_Ioi t ht
  exact ⟨U, hU, h.indicator measurableSet_Ioc⟩

end BSDCutoffMellin

namespace BSDCofinalMellin

theorem meromorphic_of_cofinal_right_half_planes (σ : ℝ) (hσ : 0 ≤ σ) (L : ℂ → ℂ)
    (h : ∀ n : ℕ, ∃ A : ℂ → ℂ, MeromorphicOn A {z : ℂ | -(n : ℝ) < z.re} ∧
      ∀ z : ℂ, σ < z.re → A z = L z) :
    ∃ A : ℂ → ℂ, Meromorphic A ∧ ∀ z : ℂ, σ < z.re → A z = L z := by
  classical
  choose A hA hs using h
  let U (n : ℕ) : Set ℂ := {z | -(n : ℝ) < z.re}
  have hOpen (n : ℕ) : IsOpen (U n) := Complex.isOpen_re_gt _
  have hMono : Monotone U := by
    intro n m hnm z hz
    change -(m : ℝ) < z.re
    exact lt_of_le_of_lt (neg_le_neg (Nat.cast_le.mpr hnm)) hz
  have hCon (n : ℕ) : IsConnected (U n) := by
    refine ⟨⟨1, ?_⟩, (convex_halfSpace_re_gt _).isPreconnected⟩
    change -(n : ℝ) < (1 : ℂ).re
    simp only [Complex.one_re]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hDom (n : ℕ) (z : ℂ) (hz : σ < z.re) : z ∈ U n :=
    lt_of_le_of_lt ((neg_nonpos.mpr (Nat.cast_nonneg n)).trans hσ) hz
  have hCover (z : ℂ) : ∃ n : ℕ, z ∈ U n := by
    obtain ⟨n, hn⟩ := exists_nat_gt (-z.re)
    exact ⟨n, (neg_lt.1 hn)⟩
  choose pick hpick using hCover
  have hGerm (n m : ℕ) {z : ℂ} (hz₁ : z ∈ U n) (hz₂ : z ∈ U m) :
      A n =ᶠ[𝓝[≠] z] A m := by
    let i := min n m
    have hz : z ∈ U i := by
      rcases le_total n m with hn | hm
      · simpa [i, min_eq_left hn] using hz₁
      · simpa [i, min_eq_right hm] using hz₂
    have hDiff : MeromorphicOn (A n - A m) (U i) :=
      fun x hx => (hA n x (hMono (min_le_left n m) hx)).sub (hA m x (hMono (min_le_right n m) hx))
    let w : ℂ := ((σ + 1 : ℝ) : ℂ)
    have hw : σ < w.re := by simp [w]
    have hZero : meromorphicOrderAt (A n - A m) w = ⊤ := by
      apply meromorphicOrderAt_eq_top_iff.2
      have H := (Complex.isOpen_re_gt σ).mem_nhds hw
      filter_upwards [nhdsWithin_le_nhds H] with u hu
      exact sub_eq_zero.mpr ((hs n u hu).trans (hs m u hu).symm)
    have hTop : meromorphicOrderAt (A n - A m) z = ⊤ := by
      by_contra hne
      exact (hDiff.exists_meromorphicOrderAt_ne_top_iff_forall_mem (hCon i)).mp
        ⟨z, hz, hne⟩ w (hDom i w hw) hZero
    exact (meromorphicOrderAt_eq_top_iff.1 hTop).mono fun _ he => sub_eq_zero.mp he
  let N (n : ℕ) := toMeromorphicNFOn (A n) (U n)
  have hSame (n m : ℕ) {z : ℂ} (hn : z ∈ U n) (hm : z ∈ U m) : N n z = N m z := by
    unfold N
    rw [toMeromorphicNFOn_eq_toMeromorphicNFAt (hA n) hn,
      toMeromorphicNFOn_eq_toMeromorphicNFAt (hA m) hm]
    exact (toMeromorphicNFAt_eventuallyEq_nhds_congr (hGerm n m hn hm)).eq_of_nhds
  let F (z : ℂ) := if σ < z.re then L z else N (pick z) z
  refine ⟨F, ?_, fun z hz => if_pos hz⟩
  intro z
  let n := pick z
  have hNz : z ∈ U n := hpick z
  apply (hA n z hNz).congr
  have hNear : ∀ᶠ x in 𝓝[≠] z, x ∈ U n := nhdsWithin_le_nhds ((hOpen n).mem_nhds hNz)
  filter_upwards [hNear, (hA n).toMeromorphicNFOn_eq_self_on_nhdsNE hNz] with u hu he
  by_cases hr : σ < u.re
  · simpa [F, hr] using hs n u hr
  · simpa [F, hr] using he.symm.trans (hSame n (pick u) hu (hpick u))

end BSDCofinalMellin

namespace BSDHeatBounds

lemma mellin_heat_eq_gamma_LSeries {a : ℕ → ℂ} {F : ℝ → ℂ} {s : ℂ}
    (ha0 : a 0 = 0) (hs : 0 < s.re) (has : LSeriesSummable a s)
    (hF : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasSum (fun n : ℕ ↦ a n * (Real.exp (-(n:ℝ)*t) : ℂ)) (F t)) :
    mellin F s = Complex.Gamma s * LSeries a s := by
  have hnorm : Summable fun n : ℕ ↦ ‖a n‖ / (n : ℝ)^s.re := by
    have normsum : Summable (fun n ↦ ‖LSeries.term a s n‖) := has.norm
    apply normsum.congr
    intro n
    rw [LSeries.norm_term_eq]
    by_cases hn : n = 0 <;> simp [hn, ha0]
  have hG := hasSum_mellin (a := a) (p := fun n : ℕ ↦ (n:ℝ))
    (fun n ↦ by by_cases hn : n = 0; exact Or.inl (hn ▸ ha0); right; positivity)
    hs hF hnorm
  have hg : HasSum (fun n : ℕ ↦ Complex.Gamma s * a n / ((n : ℝ) : ℂ)^s)
      (Complex.Gamma s * LSeries a s) := by
    apply (has.hasSum.mul_left (Complex.Gamma s)).congr_fun
    intro n
    by_cases hn : n = 0 <;> simp [LSeries.term, hn, ha0, mul_div_assoc]
  exact hG.unique hg

private lemma exp_weight_bound {m d : ℝ} (hm : 0 < m) (hd : 0 < d) :
    Real.exp (-m * d) ≤ (2 / d ^ 2) / m ^ 2 := by
  have h := Real.pow_div_factorial_le_exp (m*d) (mul_nonneg hm.le hd.le) 2
  norm_num at h
  rw [neg_mul, Real.exp_neg, inv_eq_one_div]
  apply (div_le_div_iff₀ (Real.exp_pos _) (sq_pos_of_pos hm)).mpr
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (sq_pos_of_pos hd)).mpr
  nlinarith

private lemma weighted_term {z : ℂ} {m t d : ℝ} (hm : 0 < m) (hd : 0 < d) (ht : d ≤ t) :
    ‖z * (Real.exp (-m * t) : ℂ)‖ ≤ (‖z‖ / m ^ 2) * (2 / d ^ 2) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have he : Real.exp (-m*t) ≤ Real.exp (-m*d) := Real.exp_le_exp.mpr (by nlinarith)
  calc ‖z‖ * Real.exp (-m*t) ≤ ‖z‖ * ((2/d^2)/m^2) := mul_le_mul_of_nonneg_left (he.trans (exp_weight_bound hm hd)) (norm_nonneg z)
       _ = _ := by ring

lemma heat_hasSum {a : ℕ → ℂ} (h0 : a 0 = 0)
    (ha : Summable (fun n : ℕ => ‖a n‖ / (n : ℝ)^2)) {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ => a n * (Real.exp (-(n : ℝ)*t) : ℂ))
      (∑' n : ℕ, a n * (Real.exp (-(n : ℝ)*t) : ℂ)) := by
  apply Summable.hasSum
  apply Summable.of_norm_bounded (ha.mul_right (2 / t^2))
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [h0]
  exact weighted_term (by exact_mod_cast hn) ht le_rfl

lemma heat_locallyIntegrable {a : ℕ → ℂ} (h0 : a 0 = 0)
    (ha : Summable (fun n : ℕ => ‖a n‖ / ((n : ℝ)^2))) :
    LocallyIntegrableOn (fun t : ℝ => ∑' n : ℕ, a n * (Real.exp (-(n : ℝ)*t) : ℂ)) (Set.Ioi 0) := by
  apply ContinuousOn.locallyIntegrableOn _ measurableSet_Ioi
  intro t ht
  have ht' : 0 < t := ht
  let d := t / 2
  have hd : 0 < d := by dsimp [d]; positivity
  have hd' : d < t := by dsimp [d]; linarith
  have hc : ContinuousOn (fun u : ℝ => ∑' n : ℕ, a n * (Real.exp (-(n : ℝ)*u) : ℂ)) (Set.Ici d) := by
    apply continuousOn_tsum (fun n => by fun_prop) (ha.mul_right (2 / d^2))
    intro n u hu
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [h0]
    exact weighted_term (by exact_mod_cast hn) hd hu
  exact (hc.continuousAt (Ici_mem_nhds hd')).continuousWithinAt

lemma heat_exp_decay {a : ℕ → ℂ} (h0 : a 0 = 0)
    (ha : Summable (fun n : ℕ => ‖a n‖ / ((n : ℝ)^2))) :
    (fun t : ℝ => ∑' n : ℕ, a n * (Real.exp (-(n : ℝ)*t) : ℂ)) =O[atTop]
      (fun t : ℝ => Real.exp (-(1/2 : ℝ) * t)) := by
  let B := ∑' n : ℕ, ‖a n‖ / ((n : ℝ)^2)
  refine Asymptotics.IsBigO.of_bound (B * 2) ?_
  filter_upwards [eventually_ge_atTop (2:ℝ)] with t ht
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_assoc]
  apply tsum_of_norm_bounded (ha.hasSum.mul_right (2 * Real.exp (-(1/2 : ℝ)*t)))
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [h0]
  let m : ℝ := n
  have hm : 1 ≤ m := by dsimp [m]; exact_mod_cast (show 1 ≤ n by omega)
  have hp : 0 < m := by linarith
  have he : Real.exp (-m*t) ≤ Real.exp (-m*1) * Real.exp (-(1/2 : ℝ)*t) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr ht)]
  have h := exp_weight_bound hp zero_lt_one
  rw [one_pow, div_one] at h
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc ‖a n‖ * Real.exp (-m * t) ≤ ‖a n‖ * ((2 / m^2) * Real.exp (-(1/2 : ℝ)*t)) := by
         gcongr; exact he.trans (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)
       _ = _ := by dsimp [m]; ring

lemma heat_rapid_decay {a : ℕ → ℂ} (h0 : a 0 = 0)
    (ha : Summable (fun n : ℕ => ‖a n‖ / ((n : ℝ)^2))) (r : ℝ) :
    (fun t : ℝ => ∑' n : ℕ, a n * (Real.exp (-(n : ℝ)*t) : ℂ)) =O[atTop]
      (fun t : ℝ => t ^ r) :=
  (heat_exp_decay h0 ha).trans (isLittleO_exp_neg_mul_rpow_atTop (by norm_num : (0:ℝ)<1/2) r).isBigO

private lemma summable_weight_two {a : ℕ → ℂ} (h0 : a 0 = 0) (ha : LSeriesSummable a 2) :
    Summable (fun n : ℕ => ‖a n‖ / (n : ℝ)^2) := by
  apply ha.norm.congr
  intro n
  rw [LSeries.norm_term_eq]
  by_cases hn : n = 0 <;> simp [hn, h0]

lemma canonical_heat_bounds {a : ℕ → ℂ} (h0 : a 0 = 0) (ha : LSeriesSummable a 2) :
    let F := fun t : ℝ => ∑' n : ℕ, a n * (Real.exp (-(n : ℝ)*t) : ℂ)
    LocallyIntegrableOn F (Set.Ioi 0) ∧
      (∀ r : ℝ, F =O[atTop] (fun t : ℝ => t ^ r)) ∧
      (∀ t > 0, HasSum (fun n : ℕ => a n * (Real.exp (-(n : ℝ)*t) : ℂ)) (F t)) := by
  have hw := summable_weight_two h0 ha
  exact ⟨heat_locallyIntegrable h0 hw, heat_rapid_decay h0 hw, fun _ ht => heat_hasSum h0 hw ht⟩

end BSDHeatBounds

namespace BSDHeatExpansion

private lemma mellin_finset_sum {ι : Type*} (S : Finset ι) {s : ℂ}
    {f : ι → ℝ → ℂ} {b : ι → ℂ} (h : ∀ i ∈ S, HasMellin (f i) s (b i)) :
    HasMellin (fun t => ∑ i ∈ S, f i t) s (∑ i ∈ S, b i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [HasMellin, MellinConvergent, mellin]
  | @insert i S hi ih =>
    have hA := h i (Finset.mem_insert_self _ _)
    have hB := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert hi, hA.2, hB.2] using hasMellin_add hA.1 hB.1

private lemma locallyIntegrableOn_finset_sum {ι : Type*} (S : Finset ι) {f : ι → ℝ → ℂ}
    (h : ∀ i ∈ S, LocallyIntegrableOn (f i) (Ioi 0)) :
    LocallyIntegrableOn (fun t => ∑ i ∈ S, f i t) (Ioi 0) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const.continuousOn.locallyIntegrableOn measurableSet_Ioi
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

lemma meromorphic_half_plane (σ : ℝ) (hσ : 0 ≤ σ) (F : ℝ → ℂ) (M : ℂ → ℂ) (n : ℕ)
    (hloc : LocallyIntegrableOn F (Ioi 0))
    (htop : ∀ a : ℝ, F =O[atTop] fun t : ℝ => t^(-a))
    (hM : ∀ s : ℂ, σ < s.re → mellin F s = M s)
    {m : ℕ} (a c : Fin m → ℂ) (j : Fin m → ℕ) (ha : ∀ i, -σ ≤ (a i).re)
    (hR : (fun t : ℝ => F t - ∑ i, c i • indicator (Ioc (0 : ℝ) 1)
        (fun x => (Real.log x : ℂ) ^ j i * (x : ℂ) ^ a i) t) =O[𝓝[>] (0 : ℝ)]
      fun t : ℝ => t ^ (n : ℝ)) :
    ∃ A : ℂ → ℂ, MeromorphicOn A {z : ℂ | -(n : ℝ) < z.re} ∧
      ∀ z : ℂ, σ < z.re → A z = M z := by
  let J (i : Fin m) (t : ℝ) := c i • indicator (Ioc 0 1)
    (fun x : ℝ => (Real.log x : ℂ) ^ j i * (x : ℂ) ^ a i) t
  let R (t : ℝ) := F t - ∑ i, J i t
  have hi : LocallyIntegrableOn R (Ioi 0) := hloc.sub (locallyIntegrableOn_finset_sum _ fun i _ =>
      (BSDCutoffMellin.power_log_cutoff_loc (a i) (j i)).smul (c i))
  have hB : R =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t ^ (-(-(n : ℝ)))) := by
    simpa only [neg_neg] using hR
  have hRight : R =ᶠ[atTop] F := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    simp [R, J, indicator_of_notMem (show t ∉ Ioc (0 : ℝ) 1 from fun h => ht.not_ge h.2)]
  have hT (z : ℂ) : R =O[atTop] (fun t : ℝ => t ^ (-(z.re + 1))) :=
    (htop _).congr' hRight.symm EventuallyEq.rfl
  have hDiff (z : ℂ) (hz : -(n : ℝ) < z.re) : DifferentiableAt ℂ (mellin R) z :=
    mellin_differentiableAt_of_isBigO_rpow hi (hT z) (lt_add_one _) hB hz
  have hAnal : AnalyticOnNhd ℂ (mellin R) {z : ℂ | -(n : ℝ) < z.re} :=
    (show DifferentiableOn ℂ (mellin R) {z : ℂ | -(n : ℝ) < z.re} from
      fun z hz => (hDiff z hz).differentiableWithinAt).analyticOnNhd (Complex.isOpen_re_gt _)
  let Q (i : Fin m) (s : ℂ) := c i * ((-1 : ℂ)^j i * ((j i).factorial : ℂ) / (s+a i)^(j i+1))
  have hQ : Meromorphic (fun s => ∑ i, Q i s) := by
    rw [show (fun s => ∑ i, Q i s) = (∑ i, Q i) by funext z; simp [Finset.sum_apply]]
    apply Meromorphic.sum
    intro i _
    have hd : Differentiable ℂ (fun z : ℂ => (z+a i)^(j i+1)) := by fun_prop
    exact fun z => analyticAt_const.meromorphicAt.mul
      (analyticAt_const.meromorphicAt.div (hd.analyticAt z).meromorphicAt)
  refine ⟨fun s => mellin R s + ∑ i, Q i s, fun z hz => (hAnal z hz).meromorphicAt.add (hQ z), ?_⟩
  intro s hs
  have hJ (i : Fin m) : HasMellin (J i) s (Q i s) := by
    have hp := BSDCutoffMellin.hasMellin_cpow_log_pow_Ioc (a i) (j i) (s := s) (by
      rw [Complex.add_re]
      linarith [ha i])
    simpa only [J, Q, hp.2, smul_eq_mul] using hasMellin_const_smul hp.1 (c i)
  have hsum := mellin_finset_sum Finset.univ (fun i _ => hJ i)
  have hr : MellinConvergent R s := mellinConvergent_of_isBigO_rpow hi (hT s) (lt_add_one _) hB
    (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hop := (hasMellin_add hr hsum.1).2
  have he : (fun t => R t + ∑ i, J i t) = F := funext fun t => sub_add_cancel ..
  rw [he, hM s hs] at hop
  change mellin R s + ∑ i, Q i s = M s
  rw [← hsum.2, ← hop]

end BSDHeatExpansion

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1

/-- Absolute convergence of the registered Dirichlet series on its defining half-plane. -/
def H1 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (s : ℂ),
    3 / 2 < s.re → LSeriesSummable (fun n => (E.LFunction n : ℂ)) s

/-- At any prescribed order, finitely many power-log terms account for the behavior of the
smoothed coefficients as the damping tends to zero. The terms need not be real powers or
have distinct exponents, and their powers have real part at least `-3/2`. -/
def H2 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (n : ℕ),
    ∃ (m : ℕ) (a c : Fin m → ℂ) (j : Fin m → ℕ),
      (∀ i, -(3 / 2 : ℝ) ≤ (a i).re) ∧
      (fun t : ℝ => (∑' k : ℕ, (E.LFunction k : ℂ) * (Real.exp (-(k : ℝ)*t) : ℂ)) -
        ∑ i, c i * ((Real.log t : ℂ)^j i * (t : ℂ)^a i)) =O[𝓝[>] (0 : ℝ)]
        (fun t : ℝ => t^(n : ℝ))

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3.H1 := by
  intro hsum hpow K _ _ _ E _
  let b : ℕ → ℂ := fun n => E.LFunction n
  let F : ℝ → ℂ := fun t => ∑' n : ℕ, b n * (Real.exp (-(n:ℝ)*t) : ℂ)
  have h0 : b 0 = 0 := by simp [b]
  have hs : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable b s := hsum K E
  obtain ⟨hloc, htop, hF⟩ := BSDHeatBounds.canonical_heat_bounds h0 (hs 2 (by norm_num))
  let M : ℂ → ℂ := fun s => Complex.Gamma s * LSeries b s
  have hM (s : ℂ) (hs' : 3/2 < s.re) : mellin F s = M s :=
    BSDHeatBounds.mellin_heat_eq_gamma_LSeries h0 (by linarith) (hs s hs') hF
  have hCandidates (n : ℕ) : ∃ A : ℂ → ℂ, MeromorphicOn A {z : ℂ | -(n : ℝ) < z.re} ∧
      ∀ z : ℂ, 3/2 < z.re → A z = M z := by
    obtain ⟨m, a, c, j, ha, hR⟩ := hpow K E n
    refine BSDHeatExpansion.meromorphic_half_plane _ (by norm_num) F M n hloc
      (fun x => htop (-x)) hM a c j ha ?_
    apply hR.congr' _ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht ht1
    have ht' : (0 : ℝ) < t := ht
    have ht1' : t < (1 : ℝ) := ht1
    simp [F, b, indicator_of_mem (show t ∈ Ioc (0 : ℝ) 1 from ⟨ht', ht1'.le⟩), smul_eq_mul]
  obtain ⟨A, hA, hAm⟩ := BSDCofinalMellin.meromorphic_of_cofinal_right_half_planes (3/2) (by norm_num) M hCandidates
  refine ⟨fun z => (Complex.Gamma z)⁻¹ * A z,
    fun z => (Complex.differentiable_one_div_Gamma.analyticAt z).meromorphicAt.mul (hA z), ?_⟩
  intro z hz
  change (Complex.Gamma z)⁻¹ * A z = LSeries b z
  rw [hAm z hz, show M z = Complex.Gamma z * LSeries b z from rfl, ← mul_assoc,
    inv_mul_cancel₀ (Complex.Gamma_ne_zero_of_re_pos (by linarith)), one_mul]

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1
