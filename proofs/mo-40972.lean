import OMAStatements.S_mo_40972
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic

open OMA.S_mo_40972
open MeasureTheory Set Filter Finset
open scoped Topology BigOperators ENNReal

namespace OMA.P_mo_40972

theorem primitive_sub {ν : Measure ℝ} {f : ℝ → ℝ} (hf : Integrable f ν)
    {a b : ℝ} (hab : a ≤ b) :
    (∫ x in Iic b, f x ∂ν) - (∫ x in Iic a, f x ∂ν) = ∫ x in Ioc a b, f x ∂ν := by
  rw [intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn,
    intervalIntegral.integral_of_le hab]

theorem cross_zero {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {f g : Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hgm : StronglyMeasurable[m] g) :
    (∫ ω, g ω * (f ω - (μ[f | m]) ω) ∂μ) = 0 := by
  let c := μ[f | m]
  have hc : MemLp c 2 μ := hf.condExp one_le_two
  have hgF : Integrable (g * f) μ := memLp_one_iff_integrable.mp (hf.mul hg)
  have hgC : Integrable (g * c) μ := memLp_one_iff_integrable.mp (hc.mul hg)
  have hfI := memLp_one_iff_integrable.mp (hf.mono_exponent one_le_two)
  have h := condExp_mul_of_stronglyMeasurable_left hgm hgF hfI
  have he : (∫ ω, (g * f) ω ∂μ) = ∫ ω, (g * c) ω ∂μ :=
    (integral_condExp hm).symm.trans (integral_congr_ae h)
  change (∫ ω, g ω * (f ω - c ω) ∂μ) = 0
  simp_rw [mul_sub]
  change (∫ ω, (g * f) ω - (g * c) ω ∂μ) = 0
  rw [integral_sub hgF hgC, sub_eq_zero]
  exact he

theorem energy_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {g d : Ω → ℝ}
    (hg : MemLp g 2 μ) (hd : MemLp d 2 μ)
    (h : (∫ ω, g ω * d ω ∂μ) = 0) :
    (∫ ω, (g ω + d ω)^2 ∂μ) = (∫ ω, g ω^2 ∂μ) + ∫ ω, d ω^2 ∂μ := by
  have hp : Integrable (fun ω => g ω * d ω) μ :=
    memLp_one_iff_integrable.mp (hd.mul hg)
  have hs : Integrable (fun ω => g ω^2 + d ω^2) μ := hg.integrable_sq.add hd.integrable_sq
  calc
    _ = ∫ ω, (g ω^2 + d ω^2) + 2 * (g ω * d ω) ∂μ := by congr 1; funext ω; ring
    _ = _ := by
      rw [integral_add hs (hp.const_mul 2),
        integral_add hg.integrable_sq hd.integrable_sq, integral_const_mul, h]
      ring

theorem energy_bound {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (m : ℕ → MeasurableSpace Ω) (hm : Monotone m)
    (hle : ∀ j, m j ≤ mΩ) (f : ℕ → Ω → ℝ) (n : ℕ)
    (hf : ∀ j < n, MemLp (f j) 2 μ)
    (hfm : ∀ j < n, StronglyMeasurable[m (j + 1)] (f j)) :
    (∫ ω, (∑ j ∈ range n, (f j ω - (μ[f j | m j]) ω))^2 ∂μ) ≤
      ∑ j ∈ range n, ∫ ω, f j ω^2 ∂μ := by
  let d : ℕ → Ω → ℝ := fun j => f j - μ[f j | m j]
  have hd j (hj : j < n) : MemLp (d j) 2 μ := (hf j hj).sub ((hf j hj).condExp one_le_two)
  have hdm j (hj : j < n) : StronglyMeasurable[m (j + 1)] (d j) :=
    (hfm j hj).sub (stronglyMeasurable_condExp.mono (hm (Nat.le_succ j)))
  change (∫ ω, (∑ j ∈ range n, d j ω)^2 ∂μ) ≤ _
  suffices ∀ k ≤ n, (∫ ω, (∑ j ∈ range k, d j ω)^2 ∂μ) ≤
      ∑ j ∈ range k, ∫ ω, f j ω^2 ∂μ from this n le_rfl
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hk
    have hkn : k < n := hk
    let g : Ω → ℝ := fun ω => ∑ j ∈ range k, d j ω
    have hg : MemLp g 2 μ := by
      dsimp [g]
      exact memLp_finsetSum _ (fun j hj => hd j (lt_trans (mem_range.mp hj) hkn))
    have hgm : StronglyMeasurable[m k] g := by
      dsimp [g]
      exact Finset.stronglyMeasurable_fun_sum _ fun j hj =>
        (hdm j (lt_trans (mem_range.mp hj) hkn)).mono (hm (mem_range.mp hj))
    have hc : MemLp (μ[f k | m k]) 2 μ := (hf k hkn).condExp one_le_two
    have hstep : (∫ ω, d k ω^2 ∂μ) ≤ ∫ ω, f k ω^2 ∂μ := by
      have he := energy_add hc (hd k hkn)
        (cross_zero (hle k) (hf k hkn) hc stronglyMeasurable_condExp)
      have hEq : (fun ω => (μ[f k | m k]) ω + d k ω) = f k := by
        funext ω
        change _ + (f k ω - _) = _
        ring
      change (∫ ω, ((fun x => (μ[f k | m k]) x + d k x) ω)^2 ∂μ) = _ at he
      rw [hEq] at he
      linarith [integral_nonneg (μ := μ) (f := fun ω => ((μ[f k | m k]) ω)^2) fun ω => sq_nonneg _]
    simp only [sum_range_succ]
    rw [energy_add hg (hd k hkn) (cross_zero (hle k) (hf k hkn) hg hgm)]
    exact add_le_add (ih (Nat.le_of_succ_le hk)) hstep

end OMA.P_mo_40972

open OMA.P_mo_40972

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_40972.main := by
  intro Ω mΩ μ hμ ℱ hmono hle T hT p q hp hq hpna hqna K hKm C hKC had hvar
  letI (ω : Ω) : IsFiniteMeasure (p ω) := hp ω
  letI (ω : Ω) : IsFiniteMeasure (q ω) := hq ω
  letI (ω : Ω) : NullSingletonClass (p ω) := hpna ω
  letI (ω : Ω) : NullSingletonClass (q ω) := hqna ω
  let t (n j : ℕ) : ℝ := (j : ℝ) * T / (n : ℝ)
  let X (a b : ℝ) (ω : Ω) := (∫ s in Ioc a b, K s ω ∂(p ω)) -
    ∫ s in Ioc a b, K s ω ∂(q ω)
  let V (ω : Ω) := (p ω).real (Ioc 0 T) + (q ω).real (Ioc 0 T)
  let F n j := X (t n j) (t n (j + 1))
  let S (n : ℕ) (ω : Ω) := ∑ j ∈ range n, (F n j ω)^2
  have ht0 n j : 0 ≤ t n j := by dsimp [t]; positivity
  have htm n : Monotone (t n) := by
    intro a b hab
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hab) hT.le) (by positivity)
  have htz n : t n 0 = 0 := by simp [t]
  have htt n (hn : n ≠ 0) : t n n = T := by
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    simp [t, mul_div_cancel_left₀, hn']
  have htT n j (hj : j ≤ n) : t n j ≤ T := by
    by_cases hn : n = 0
    · simp [t, hn, hT.le]
    · exact (htm n hj).trans_eq (htt n hn)
  have hC : 0 ≤ C := (abs_nonneg _).trans (hKC 0 (Classical.choice (nonempty_of_isProbabilityMeasure μ)))
  have hVN ω : 0 ≤ V ω := add_nonneg measureReal_nonneg measureReal_nonneg
  have hA n j (hj : j < n) : StronglyMeasurable[ℱ (t n (j+1))] (F n j) :=
    (had _ _ (ht0 n j) (htm n (Nat.le_succ _)) (htT n _ hj)).stronglyMeasurable
  let B (a : ℝ) (ω : Ω) := C * ((p ω).real (Iic a) + (q ω).real (Iic a))
  have hRB (ν : Measure ℝ) [IsFiniteMeasure ν] (a : ℝ) :
      (∫ _ in Iic a, (1 : ℝ) ∂ν) = ν.real (Iic a) := by
    simp [integral_const, Measure.real, Measure.restrict_apply_univ]
  have hBsub ω a b (hab : a ≤ b) :
      B b ω - B a ω = C * ((p ω).real (Ioc a b) + (q ω).real (Ioc a b)) := by
    have he (ν : Measure ℝ) [IsFiniteMeasure ν] :
        ν.real (Iic b) - ν.real (Iic a) = ν.real (Ioc a b) := by
      rw [← hRB ν b, ← hRB ν a, primitive_sub (integrable_const (1 : ℝ)) hab]
      simp [integral_const, Measure.real, Measure.restrict_apply_univ]
    dsimp [B]
    rw [← he (p ω), ← he (q ω)]
    ring
  have hBcont ω : ContinuousOn (fun x => B x ω) (Icc 0 T) := by
    have aux (ν : Measure ℝ) [IsFiniteMeasure ν] [NullSingletonClass ν] :
        ContinuousOn (fun x => ν.real (Iic x)) (Icc 0 T) := by
      simp_rw [← hRB ν]
      exact ((integrable_const (μ := ν) (1 : ℝ)).integrableOn.continuousOn_Iic_primitive_Iic
        (a₀ := T)).mono Icc_subset_Iic_self
    exact (ContinuousOn.add (aux (p ω)) (aux (q ω))).const_mul C
  have hX ω a b (hab : a ≤ b) : |X a b ω| ≤ B b ω - B a ω := by
    rw [hBsub ω a b hab]
    have aux (ν : Measure ℝ) [IsFiniteMeasure ν] :
        |∫ s in Ioc a b, K s ω ∂ν| ≤ C * ν.real (Ioc a b) := by
      simpa only [Real.norm_eq_abs] using
        norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top ν (Ioc a b))
          (f := fun s => K s ω) (ae_of_all _ fun s => hKC s ω)
    dsimp [X]
    have h := norm_sub_le (∫ s in Ioc a b, K s ω ∂(p ω))
      (∫ s in Ioc a b, K s ω ∂(q ω))
    simp only [Real.norm_eq_abs] at h
    linarith [aux (p ω), aux (q ω)]
  have hsum ω n : ∑ j ∈ range n, |F n j ω| ≤ C * V ω := by
    by_cases hn : n = 0
    · simpa [hn] using mul_nonneg hC (hVN ω)
    calc
      _ ≤ ∑ j ∈ range n, (B (t n (j + 1)) ω - B (t n j) ω) :=
        sum_le_sum fun j _ => hX ω _ _ (htm n (Nat.le_succ j))
      _ = _ := by rw [sum_range_sub (fun j => B (t n j) ω), htt n hn, htz, hBsub ω _ _ hT.le]
  have hFB n j (hj : j < n) ω : |F n j ω| ≤ C * V ω :=
    (single_le_sum (fun i _ => abs_nonneg (F n i ω)) (mem_range.mpr hj)).trans (hsum ω n)
  have hbound : Integrable (fun ω => C^2 * (V ω)^2) μ := hvar.const_mul _
  have hInt n j (hj : j < n) : MemLp (F n j) 2 μ := by
    have ha : AEStronglyMeasurable (F n j) μ := ((hA n j hj).mono (hle _)).aestronglyMeasurable
    apply (memLp_two_iff_integrable_sq ha).2
    refine hbound.mono (by fun_prop) (ae_of_all _ fun ω => ?_)
    change ‖(F n j ω)^2‖ ≤ ‖C^2 * (V ω)^2‖
    rw [← mul_pow, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg (F n j ω)), abs_of_nonneg (sq_nonneg (C * V ω))]
    exact sq_le_sq.mpr ((hFB n j hj ω).trans (le_abs_self _))
  have hS n ω (D : ℝ) (hD : 0 ≤ D) (hd : ∀ j < n, |F n j ω| ≤ D) :
      S n ω ≤ D * (C * V ω) := calc
    _ ≤ ∑ j ∈ range n, D * |F n j ω| := sum_le_sum fun j hj => by
      rw [← sq_abs, pow_two]
      exact mul_le_mul_of_nonneg_right (hd _ (mem_range.mp hj)) (abs_nonneg _)
    _ = D * ∑ j ∈ range n, |F n j ω| := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (hsum ω n) hD
  have hSL ω : Tendsto (fun n => S n ω) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n =>
      ha.trans_le (sum_nonneg fun j _ => sq_nonneg (F n j ω)), fun ε hε => ?_⟩
    let D := ε / (C * V ω + 1)
    have hden : 0 < C * V ω + 1 := by positivity
    have hD : 0 < D := div_pos hε hden
    obtain ⟨δ, hδ, hUC⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous (hBcont ω)) D hD
    filter_upwards [(tendsto_order.1 (tendsto_const_div_atTop_nhds_zero_nat T)).2 δ hδ]
      with n hn
    have hd j (hj : j < n) : |F n j ω| ≤ D := by
      apply (hX ω _ _ (htm n (Nat.le_succ _))).trans
      apply le_of_lt
      have he := hUC (x := t n (j+1)) ⟨ht0 _ _, htT _ _ hj⟩
        (y := t n j) ⟨ht0 _ _, htT _ _ hj.le⟩
      have hdist : dist (t n (j+1)) (t n j) < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (htm n (Nat.le_succ _)))]
        change ((↑(j + 1) : ℝ) * T / ↑n - ↑j * T / ↑n) < δ
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_div, add_sub_cancel_left]
        exact hn
      exact (le_abs_self _).trans_lt (by simpa only [Real.dist_eq] using he hdist)
    apply (hS n ω D hD.le hd).trans_lt
    dsimp [D]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
    nlinarith
  have hlim : Tendsto (fun n => ∫ ω, S n ω ∂μ) atTop (𝓝 0) := by
    simpa using (tendsto_integral_of_dominated_convergence (F := S) (f := fun _ => (0 : ℝ))
      (fun ω => C^2 * (V ω)^2)
      (fun n => (Finset.stronglyMeasurable_fun_sum _ fun j hj =>
        (((hA n j (mem_range.mp hj)).mono (hle _)).pow 2)).aestronglyMeasurable)
      hbound (fun n => ae_of_all _ fun ω => by
        change |∑ j ∈ range n, F n j ω ^ 2| ≤ _
        rw [abs_of_nonneg (sum_nonneg fun j _ => sq_nonneg (F n j ω)), ← mul_pow, pow_two]
        exact hS n ω (C * V ω) (mul_nonneg hC (hVN ω)) (fun j hj => hFB n j hj ω))
      (ae_of_all _ hSL))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : n ≠ 0 := by omega
    have hsplit ω : ∑ j ∈ range n, F n j ω = X 0 T ω := by
      have aux (ν : Measure ℝ) [IsFiniteMeasure ν] :
          ∑ j ∈ range n, (∫ s in Ioc (t n j) (t n (j+1)), K s ω ∂ν) =
            ∫ s in Ioc 0 T, K s ω ∂ν := by
        have hK : Integrable (fun s => K s ω) ν :=
          Integrable.of_bound (hKm ω).aestronglyMeasurable C (ae_of_all _ fun s => hKC s ω)
        simp_rw [← primitive_sub hK (htm n (Nat.le_succ _))]
        rw [sum_range_sub (fun j => ∫ s in Iic (t n j), K s ω ∂ν), htt n hn', htz]
        exact primitive_sub hK hT.le
      simp [F, X, sum_sub_distrib, aux]
    calc
      _ = ∫ ω, (∑ j ∈ range n, (F n j ω - (μ[F n j | ℱ (t n j)]) ω))^2 ∂μ := by
        congr 1
        funext ω
        rw [sum_sub_distrib, hsplit]
      _ ≤ ∑ j ∈ range n, ∫ ω, F n j ω^2 ∂μ :=
        energy_bound (fun j => ℱ (t n j)) (fun _ _ hij => hmono (htm n hij))
          (fun _ => hle _) (F n) n (hInt n) (hA n)
      _ = ∫ ω, S n ω ∂μ := (integral_finsetSum _ fun j hj => (hInt n j (mem_range.mp hj)).integrable_sq).symm
