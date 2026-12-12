import OMAStatements.S_mo_40972
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open MeasureTheory Set Filter
open scoped Topology

namespace OMA.Prediction

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma predict {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {u x : Ω → ℝ}
    (hu : StronglyMeasurable[m] u) (iu : MemLp u 2 μ) (ix : MemLp x 2 μ) :
    (∫ w, (u w + (x w - μ[x | m] w)) ^ 2 ∂μ) ≤
      (∫ w, u w ^ 2 ∂μ) + ∫ w, x w ^ 2 ∂μ := by
  let z := μ[x | m]
  have iz : MemLp z 2 μ := ix.condExp (by norm_num)
  have hz : StronglyMeasurable[m] z := stronglyMeasurable_condExp
  have e : (∫ w, ((u-z) * x) w ∂μ) = ∫ w, ((u-z) * z) w ∂μ := by
    rw [← integral_condExp hm (f := (u-z)*x)]
    exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_left (hu.sub hz)
      ((iu.sub iz).integrable_mul ix) (ix.integrable (by norm_num)))
  have h : (fun w => (u w + (x w - z w)) ^ 2) =
      fun w => (u w ^ 2 + x w ^ 2 - z w ^ 2) +
        2 * (((u-z)*x) w - ((u-z)*z) w) := by
    funext w
    simp only [Pi.mul_apply, Pi.sub_apply]
    ring
  have ip := (iu.sub iz).integrable_mul ix
  have iq := (iu.sub iz).integrable_mul iz
  change (∫ w, (u w + (x w - z w)) ^ 2 ∂μ) ≤ _
  erw [h, integral_add ((iu.integrable_sq.add ix.integrable_sq).sub iz.integrable_sq)
    ((ip.sub iq).const_mul 2), integral_const_mul, integral_sub ip iq, e, sub_self,
    mul_zero, add_zero, integral_sub (iu.integrable_sq.add ix.integrable_sq) iz.integrable_sq,
    integral_add iu.integrable_sq ix.integrable_sq]
  exact sub_le_self _ (integral_nonneg fun _ => sq_nonneg _)

private lemma discrete (m : ℕ → MeasurableSpace Ω)
    (hm : Monotone m) (hle : ∀ j, m j ≤ mΩ) (x : ℕ → Ω → ℝ) (n : ℕ)
    (hx : ∀ j < n, StronglyMeasurable[m (j+1)] (x j))
    (hi : ∀ j < n, MemLp (x j) 2 μ) :
    let r := fun j : ℕ => x j - μ[x j | m j]
    let a := ∑ j ∈ Finset.range n, r j
    StronglyMeasurable[m n] a ∧ MemLp a 2 μ ∧
      (∫ w, a w ^ 2 ∂μ) ≤ ∑ j ∈ Finset.range n, ∫ w, x j w ^ 2 ∂μ := by
  induction n with
  | zero => simp [stronglyMeasurable_zero]
  | succ n ih =>
    obtain ⟨hu,iu,h⟩ := ih (fun j hj => hx j (by omega)) (fun j hj => hi j (by omega))
    have hz : StronglyMeasurable[m n] μ[x n | m n] := stronglyMeasurable_condExp
    have ix := hi n (by omega)
    have le := hm (Nat.le_succ n)
    simp only [Finset.sum_range_succ]
    exact ⟨(hu.mono le).add ((hx n (by omega)).sub (hz.mono le)),
      iu.add (ix.sub (ix.condExp (by norm_num))),
      (predict (hle n) hu iu ix).trans (add_le_add_left h _)⟩

private noncomputable def grid (T : ℝ) (n j : ℕ) := (j : ℝ) * T / (n : ℝ)

private lemma gridMono {T : ℝ} (ht : 0 < T) (n : ℕ) : Monotone (grid T n) := by
  intro i j h
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) ht.le) (Nat.cast_nonneg n)

private lemma ends {T : ℝ} {n : ℕ} (hn : 0 < n) : grid T n n = T := by
  unfold grid
  have h : (n : ℝ) ≠ 0 := ne_of_gt (by positivity)
  exact mul_div_cancel_left₀ T h

private lemma inside {T : ℝ} (ht : 0 < T) {n j : ℕ} (hn : 0 < n) (hj : j ≤ n) :
    grid T n j ∈ Icc (0 : ℝ) T := by
  refine ⟨by unfold grid; positivity, ?_⟩
  exact (gridMono ht n hj).trans_eq (ends hn)

private lemma smallSquares {T : ℝ} (ht : 0 < T) (f v : ℝ → ℝ)
    (hf : Continuous f) (hv : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T → |f b - f a| ≤ v b - v a)
    (h0 : v 0 = 0) :
    let x := fun n j => f (grid T n (j+1)) - f (grid T n j)
    (∀ n, ∑ j ∈ Finset.range n, x n j ^ 2 ≤ v T ^ 2) ∧
    Tendsto (fun n => ∑ j ∈ Finset.range n, x n j ^ 2) atTop (𝓝 0) := by
  intro x
  have hvt : 0 ≤ v T := by
    have := hv 0 T le_rfl ht.le le_rfl
    rw [h0, sub_zero] at this
    exact (abs_nonneg _).trans this
  have variation (n : ℕ) : ∑ j ∈ Finset.range n, |x n j| ≤ v T := by
    by_cases hn : 0 < n
    · calc
        _ ≤ ∑ j ∈ Finset.range n, (v (grid T n (j+1)) - v (grid T n j)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjn := Finset.mem_range.mp hj
          exact hv _ _ (inside ht hn hjn.le).1 (gridMono ht _ (Nat.le_succ j))
            (inside ht hn hjn).2
        _ = v T := by
          rw [Finset.sum_range_sub (fun i => v (grid T n i)), ends hn]
          simp [grid, h0]
    · rw [show n = 0 by omega]
      simpa using hvt
  have estimate (n : ℕ) (c : ℝ) (hc : 0 ≤ c)
      (h : ∀ j < n, |x n j| ≤ c) :
      ∑ j ∈ Finset.range n, x n j ^ 2 ≤ c * v T := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (variation n) hc)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right (h j (Finset.mem_range.mp hj)) (abs_nonneg _)
  constructor
  · intro n
    rw [sq (v T)]
    apply estimate n _ hvt
    intro j hj
    exact le_trans (Finset.single_le_sum (fun i _ => abs_nonneg (x n i))
      (Finset.mem_range.mpr hj)) (variation n)
  apply tendsto_order.2
  constructor
  · intro r hr
    exact Eventually.of_forall fun n => hr.trans_le (Finset.sum_nonneg fun i _ => sq_nonneg _)
  · intro ε he
    let c := ε / (v T + 1)
    have hc : 0 < c := by unfold c; positivity
    obtain ⟨δ, hd, close⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc 0 T) hf.continuousOn) c hc
    filter_upwards [eventually_gt_atTop 0,
      (tendsto_const_div_atTop_nhds_zero_nat T).eventually (gt_mem_nhds hd)] with n hn h
    have hc' : c * (v T + 1) = ε := div_mul_cancel₀ _ (by positivity)
    apply lt_of_le_of_lt _ (show c * v T < ε by nlinarith)
    apply estimate n c hc.le
    intro j hj
    have eq : grid T n (j+1) - grid T n j = T / (n : ℝ) := by
      simp only [grid, Nat.cast_add, Nat.cast_one]
      ring
    rw [show x n j = f (grid T n (j+1)) - f (grid T n j) by rfl, ← Real.dist_eq]
    apply le_of_lt (close _ (inside ht hn hj) _ (inside ht hn hj.le) ?_)
    rw [Real.dist_eq, eq, abs_of_nonneg (by positivity)]
    exact h

private noncomputable def part (p q : Measure ℝ) (k : ℝ → ℝ) (a b : ℝ) :=
  (∫ s in Ioc a b, k s ∂p) - (∫ s in Ioc a b, k s ∂q)

private noncomputable def mass (p q : Measure ℝ) (t : ℝ) :=
  p.real (Ioc 0 t) + q.real (Ioc 0 t)

private noncomputable def prim (p q : Measure ℝ) (k : ℝ → ℝ) (t : ℝ) :=
  (∫ s in (0 : ℝ)..t, k s ∂p) - (∫ s in (0 : ℝ)..t, k s ∂q)

private lemma inc {p q : Measure ℝ} {k : ℝ → ℝ} (hp : Integrable k p) (hq : Integrable k q)
    {a b : ℝ} (hab : a ≤ b) :
    prim p q k b - prim p q k a = part p q k a b := by
  unfold prim part
  rw [sub_sub_sub_comm,
    intervalIntegral.integral_interval_sub_left (hp.intervalIntegrable) (hp.intervalIntegrable),
    intervalIntegral.integral_interval_sub_left (hq.intervalIntegrable) (hq.intervalIntegrable),
    intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]

private lemma massInc (p : Measure ℝ) [IsFiniteMeasure p] {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    p.real (Ioc 0 b) - p.real (Ioc 0 a) = p.real (Ioc a b) := by
  have h := intervalIntegral.integral_interval_sub_left
    ((integrable_const (μ := p) (1 : ℝ)).intervalIntegrable (a := 0) (b := b))
    ((integrable_const (μ := p) (1 : ℝ)).intervalIntegrable (a := 0) (b := a))
  simpa only [intervalIntegral.integral_of_le (ha.trans hab), intervalIntegral.integral_of_le ha,
    intervalIntegral.integral_of_le hab, setIntegral_const, smul_eq_mul, mul_one] using h

private lemma deterministic {T C : ℝ} (ht : 0 < T)
    (p q : Measure ℝ) [IsFiniteMeasure p] [IsFiniteMeasure q]
    [NullSingletonClass p] [NullSingletonClass q]
    (k : ℝ → ℝ) (hk : Measurable k) (hc : ∀ s, |k s| ≤ C) :
    let x := fun n j => part p q k (grid T n j) (grid T n (j+1))
    (∀ n, ∑ j ∈ Finset.range n, x n j ^ 2 ≤ (C * mass p q T) ^ 2) ∧
    Tendsto (fun n => ∑ j ∈ Finset.range n, x n j ^ 2) atTop (𝓝 0) ∧
    ∀ n, 0 < n → ∑ j ∈ Finset.range n, x n j = part p q k 0 T := by
  intro x
  have integ (ν : Measure ℝ) [IsFiniteMeasure ν] : Integrable k ν := by
    refine (integrable_const C).mono' hk.aestronglyMeasurable (Eventually.of_forall fun s => ?_)
    exact (Real.norm_eq_abs _).le.trans (hc s)
  let f := prim p q k
  have hf : Continuous f := (intervalIntegral.continuous_primitive
    (fun _ _ => (integ p).intervalIntegrable) 0).sub (intervalIntegral.continuous_primitive
      (fun _ _ => (integ q).intervalIntegrable) 0)
  have eq (n j : ℕ) : x n j = f (grid T n (j+1)) - f (grid T n j) :=
    (inc (integ p) (integ q) (gridMono ht n (Nat.le_succ j))).symm
  have control (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (_hb : b ≤ T) :
      |f b - f a| ≤ C * mass p q b - C * mass p q a := by
    have bd (ν : Measure ℝ) [IsFiniteMeasure ν] :
        |∫ s in Ioc a b, k s ∂ν| ≤ C * ν.real (Ioc a b) := by
      rw [← Real.norm_eq_abs]
      exact norm_setIntegral_le_of_norm_le_const (measure_lt_top ν _) fun s _ =>
        (Real.norm_eq_abs _).le.trans (hc s)
    unfold f mass
    rw [inc (integ p) (integ q) hab, ← mul_sub, add_sub_add_comm,
      massInc p ha hab, massInc q ha hab, mul_add]
    exact (abs_sub _ _).trans (add_le_add (bd p) (bd q))
  have hs := smallSquares ht f (fun t => C * mass p q t) hf control
    (by simp [mass, Measure.real])
  simp only [eq]
  refine ⟨hs.1, hs.2, fun n hn => ?_⟩
  rw [Finset.sum_range_sub (fun i => f (grid T n i)), ends hn,
    show grid T n 0 = 0 by simp [grid]]
  exact inc (integ p) (integ q) ht.le

end OMA.Prediction

open OMA.Prediction

theorem OMA.solution : type_of% @OMA.S_mo_40972.main := by
  intro Ω mΩ μ _ ℱ hmono hle T ht p q hp hq ha hb K hk C hc hadapt hv
  let x := fun n j w => part (p w) (q w) (fun s => K s w) (grid T n j) (grid T n (j+1))
  let v := fun w => (C * mass (p w) (q w) T) ^ 2
  let Q := fun n w => ∑ j ∈ Finset.range n, x n j w ^ 2
  have hpath (w : Ω) :
      (∀ n, Q n w ≤ v w) ∧ Tendsto (fun n => Q n w) atTop (𝓝 0) ∧
      ∀ n, 0 < n → ∑ j ∈ Finset.range n, x n j w =
        part (p w) (q w) (fun s => K s w) 0 T := by
    let _ : IsFiniteMeasure (p w) := hp w
    let _ : IsFiniteMeasure (q w) := hq w
    let _ : NullSingletonClass (p w) := ha w
    let _ : NullSingletonClass (q w) := hb w
    exact deterministic ht (p w) (q w) _ (hk w) (fun s => hc s w)
  have iv : Integrable v μ := by
    simp only [v, mul_pow]
    exact hv.const_mul _
  have sm (n j : ℕ) (hj : j < n) : StronglyMeasurable[ℱ (grid T n (j+1))] (x n j) := by
    have hn : 0 < n := by omega
    exact (hadapt _ _ (inside ht hn hj.le).1 (gridMono ht n (Nat.le_succ j))
      (inside ht hn hj).2).stronglyMeasurable
  have hi (n j : ℕ) (hj : j < n) : MemLp (x n j) 2 μ := by
    have hm := ((sm n j hj).mono (hle _)).aestronglyMeasurable (μ := μ)
    apply (memLp_two_iff_integrable_sq hm).mpr
    apply iv.mono' (hm.pow 2)
    refine Eventually.of_forall fun w => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact le_trans (Finset.single_le_sum (fun i _ => sq_nonneg (x n i w))
      (Finset.mem_range.mpr hj)) ((hpath w).1 n)
  have isq (n j : ℕ) (hj : j ∈ Finset.range n) : Integrable (fun w => x n j w ^ 2) μ :=
    (hi n j (Finset.mem_range.mp hj)).integrable_sq
  have iq (n : ℕ) : Integrable (Q n) μ := integrable_finsetSum _ (isq n)
  have vanish : Tendsto (fun n => ∫ w, Q n w ∂μ) atTop (𝓝 0) := by
    have lim := tendsto_integral_of_dominated_convergence (F := Q) (f := fun _ => (0 : ℝ)) v
      (fun n => (iq n).aestronglyMeasurable) iv (fun n => Eventually.of_forall fun w => by
        have h : 0 ≤ Q n w := Finset.sum_nonneg fun i _ => sq_nonneg _
        rw [Real.norm_eq_abs, abs_of_nonneg h]
        exact (hpath w).1 n) (Eventually.of_forall fun w => (hpath w).2.1)
    simpa only [integral_zero] using lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds vanish
    (Eventually.of_forall fun n => integral_nonneg fun w => sq_nonneg _) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  let m := fun j => ℱ (grid T n j)
  have bound := (discrete m (fun _ _ hij => hmono (gridMono ht n hij))
    (fun _ => hle _) (x n) n (sm n) (hi n)).2.2
  let r := fun j => x n j - μ[x n j | m j]
  change (∫ w, (part (p w) (q w) (fun s => K s w) 0 T -
    ∑ j ∈ Finset.range n, μ[x n j | m j] w) ^ 2 ∂μ) ≤ ∫ w, Q n w ∂μ
  have eq (w : Ω) : part (p w) (q w) (fun s => K s w) 0 T -
      ∑ j ∈ Finset.range n, μ[x n j | m j] w = (∑ j ∈ Finset.range n, r j) w := by
    rw [← (hpath w).2.2 n hn, Finset.sum_apply, ← Finset.sum_sub_distrib]
    rfl
  simp only [eq, Q]
  rw [integral_finsetSum _ (isq n)]
  exact bound
