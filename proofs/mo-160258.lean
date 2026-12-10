import OMAStatements.S_mo_160258
import Mathlib

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal

namespace OMARandomTape

private abbrev Tape := ℕ → Bool
private abbrev qa := ℕ → ℝ

private noncomputable def q0 : Measure ℝ := volume.restrict (Ioc 0 1)

private theorem q4 : IsProbabilityMeasure q0 := by
  constructor
  simp [q0, Real.volume_Ioc]

private noncomputable def bit (u : ℝ) : Bool := decide (u ≤ 1/2)
private noncomputable def query (u : ℝ) : ℕ := ⌊u⁻¹⌋₊

private noncomputable def q3 (u : ℝ) (x : Tape) : Tape
  | 0 => x (query u + 1)
  | 1 => bit u
  | j + 2 => x (j + 1)

private noncomputable def point (u : qa) : Tape
  | 0 => bit (u (query (u 0) + 1))
  | j + 1 => bit (u j)

private theorem q5 : Measurable bit := by
  change Measurable fun u : ℝ => if u ≤ 1/2 then true else false
  exact Measurable.ite measurableSet_Iic measurable_const measurable_const

private theorem qb : Measurable query :=
  Nat.measurable_floor.comp measurable_inv

private theorem qd {E : Type*} [MeasurableSpace E] :
    Measurable (fun p : (ℕ → E) × ℕ => p.1 p.2) :=
  measurable_from_prod_countable_left fun j => measurable_pi_apply j

private theorem qf (u : ℝ) : Continuous (q3 u) := by
  apply continuous_pi
  intro j
  rcases j with _ | _ | j
  · exact continuous_apply _
  · exact continuous_const
  · exact continuous_apply _

private theorem q9 : Measurable (fun p : ℝ × Tape => q3 p.1 p.2) := by
  apply measurable_pi_lambda
  intro j
  rcases j with _ | _ | j
  · exact qd.comp (measurable_snd.prodMk (qb.comp measurable_fst |>.add_const 1))
  · exact q5.comp measurable_fst
  · exact (measurable_pi_apply (j+1)).comp measurable_snd

private theorem q6 : Measurable point := by
  apply measurable_pi_lambda
  intro j
  rcases j with _ | j
  · exact q5.comp (qd.comp (measurable_id.prodMk
      ((qb.comp (measurable_pi_apply 0)).add_const 1)))
  · exact q5.comp (measurable_pi_apply j)

private theorem qh (u : qa) :
    q3 (u 0) (point (fun n => u (n+1))) = point u := by
  funext j
  rcases j with _ | _ | j <;> rfl

open OMA.S_mo_160258

private theorem qm (u : qa) (x : Tape) (n j : ℕ) :
    forward q3 u x n (n+j+1) = x (j+1) := by
  induction n with
  | zero => simp only [forward, Nat.zero_add]
  | succ n ih =>
    rw [forward, show n+1+j+1 = (n+j)+2 by omega]
    change forward q3 u x n (n+j+1) = x (j+1)
    exact ih

private theorem ql (u : qa) (x : Tape) (n : ℕ) (h : n ≤ query (u n)) :
    forward q3 u x (n+1) 0 = x (query (u n)-n+1) := by
  rw [forward]
  change forward q3 u x n (query (u n)+1) = _
  have hh : n + (query (u n)-n) = query (u n) := Nat.add_sub_of_le h
  simpa only [hh] using qm u x n (query (u n)-n)

private theorem q8 (n : ℕ) :
    Measurable (fun p : qa × Tape => forward q3 p.1 p.2 n) := by
  induction n with
  | zero => exact measurable_snd
  | succ n ih =>
    exact q9.comp (((measurable_pi_apply n).comp measurable_fst).prodMk ih)

private def q2 (n : ℕ) : Set ℝ := Ioc 0 (1 / ((n : ℝ) + 1))

private theorem q1 (n : ℕ) : MeasurableSet (q2 n) :=
  measurableSet_Ioc

private theorem qe (n : ℕ) : q0 (q2 n) =
    ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
  have hbound : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [q0, Measure.restrict_apply (q1 n)]
  unfold q2
  rw [inter_eq_left.mpr (Ioc_subset_Ioc_right hbound), Real.volume_Ioc, sub_zero]

private theorem qk {u : ℝ} {n : ℕ} (h : u ∈ q2 n) : n ≤ query u := by
  change 0 < u ∧ u ≤ 1 / ((n : ℝ) + 1) at h
  change n ≤ ⌊u⁻¹⌋₊
  apply (Nat.le_floor_iff (inv_nonneg.mpr h.1.le)).2
  rw [inv_eq_one_div, le_div_iff₀ h.1]
  have hn : (n : ℝ) + 1 > 0 := by positivity
  have hb := (le_div_iff₀ hn).1 h.2
  nlinarith [h.1]

private theorem qj :
    (∑' n : ℕ, ENNReal.ofReal (1 / ((n : ℝ) + 1))) = ∞ := by
  let f : ℕ → ℝ≥0 := fun n => ⟨1 / ((n : ℝ)+1), by positivity⟩
  have hf (n : ℕ) : (f n : ℝ≥0∞) = ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    rfl
  simp_rw [← hf]
  apply ENNReal.tsum_coe_eq_top_iff_not_summable_coe.mpr
  change ¬ Summable (fun n : ℕ => 1 / ((n : ℝ) + 1))
  intro h
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  simpa only [Nat.cast_add, Nat.cast_one] using h

private theorem qc :
    ∀ᵐ u ∂Measure.infinitePi (fun _ : ℕ => q0), ∃ᶠ n in atTop, n ≤ query (u n) := by
  let : IsProbabilityMeasure q0 := q4
  let P := Measure.infinitePi (fun _ : ℕ => q0)
  let A : ℕ → Set qa := fun n => (fun u => u n) ⁻¹' q2 n
  have hm (n : ℕ) : MeasurableSet (A n) :=
    (measurable_pi_apply n) (q1 n)
  have hA (n : ℕ) : P (A n) = q0 (q2 n) := by
    change P ((fun u : qa => u n) ⁻¹' q2 n) = _
    rw [← Measure.map_apply (measurable_pi_apply n) (q1 n)]
    rw [Measure.infinitePi_map_eval]
  have hi : iIndepSet A P := by
    apply (iIndepSet_iff_meas_biInter hm).2
    intro t
    have hset : (⋂ i ∈ t, A i) = (t : Set ℕ).pi q2 := by
      ext u
      simp [A]
    rw [hset, Measure.infinitePi_pi _ (fun i _ => q1 i)]
    simp_rw [hA]
  have hsum : (∑' n, P (A n)) = ∞ := by
    simp_rw [hA, qe]
    exact qj
  have hlim := measure_limsup_eq_one hm hi hsum
  have hmeas : MeasurableSet (limsup A atTop) := MeasurableSet.measurableSet_limsup hm
  have hae := (mem_ae_iff_prob_eq_one hmeas).mpr hlim
  filter_upwards [hae] with u hu
  exact (mem_limsup_iff_frequently_mem.mp hu).mono fun n hn => qk hn

private def q7 (j : ℕ) (c : Bool) : Set Tape := {x | x (j+1) = c}

private theorem qi (c : Bool) :
    q0 {u | bit u = c} = ENNReal.ofReal (1/2) := by
  cases c with
  | false =>
    have hs : {u | bit u = false} = Ioi (1/2 : ℝ) := by
      ext u
      simp [bit, not_le]
    rw [hs, q0, Measure.restrict_apply measurableSet_Ioi]
    have hi : Ioi (1/2 : ℝ) ∩ Ioc 0 1 = Ioc (1/2) 1 := by
      ext u
      simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
      constructor
      · exact fun h => ⟨h.1, h.2.2⟩
      · exact fun h => ⟨h.1, by linarith [h.1], h.2⟩
    rw [hi, Real.volume_Ioc]
    norm_num
  | true =>
    have hs : {u | bit u = true} = Iic (1/2 : ℝ) := by
      ext u
      simp [bit]
    rw [hs, q0, Measure.restrict_apply measurableSet_Iic]
    have hi : Iic (1/2 : ℝ) ∩ Ioc 0 1 = Ioc 0 (1/2) := by
      ext u
      simp only [mem_inter_iff, mem_Iic, mem_Ioc]
      constructor
      · exact fun h => ⟨h.2.1, h.1⟩
      · exact fun h => ⟨h.2, h.1, by linarith [h.2]⟩
    rw [hi, Real.volume_Ioc, sub_zero]

private theorem qg (j : ℕ) (c : Bool) :
    (Measure.map point (Measure.infinitePi (fun _ : ℕ => q0))) (q7 j c) =
      ENNReal.ofReal (1/2) := by
  let : IsProbabilityMeasure q0 := q4
  let P := Measure.infinitePi (fun _ : ℕ => q0)
  have hmeas : MeasurableSet (q7 j c) := by
    change MeasurableSet ((fun x : Tape => x (j+1)) ⁻¹' {c})
    exact (measurable_pi_apply (X := fun _ : ℕ => Bool) (j+1)) (measurableSet_singleton c)
  rw [Measure.map_apply q6 hmeas]
  change P ((fun u : qa => u j) ⁻¹' {v | bit v = c}) = _
  rw [← Measure.map_apply (measurable_pi_apply j) (q5 (measurableSet_singleton c))]
  rw [Measure.infinitePi_map_eval]
  exact qi c

end OMARandomTape

open OMARandomTape OMA.S_mo_160258

theorem OMA.solution : type_of% @OMA.S_mo_160258.main := by
  classical
  let : MetricSpace Tape := PiNat.metricSpace
  let : IsProbabilityMeasure q0 := q4
  let P := Measure.infinitePi (fun _ : ℕ => q0)
  let ρ := Measure.map point P
  have : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map q6.aemeasurable
  intro hsync
  have hpoint : ∀ᵐ u ∂P, q3 (u 0) (point (fun n => u (n+1))) = point u :=
    Eventually.of_forall qh
  have hsync' := hsync Tape ℝ q0 q3 qf q9 point q6 hpoint
  let D (n : ℕ) (w : (Tape × Tape) × qa) : ℝ :=
    dist (forward q3 w.2 w.1.1 n) (forward q3 w.2 w.1.2 n)
  have hD (n : ℕ) : Measurable (D n) :=
    ((q8 n).comp (measurable_snd.prodMk measurable_fst.fst)).dist
      ((q8 n).comp (measurable_snd.prodMk measurable_fst.snd))
  have hset : MeasurableSet {w | Tendsto (fun n => D n w) atTop (𝓝 0)} :=
    measurableSet_tendsto_fun hD measurable_const
  have hsyncFixed : ∀ᵐ u ∂P, ∀ᵐ z ∂ρ.prod ρ,
      Tendsto (fun n => D n (z,u)) atTop (𝓝 0) :=
    (Measure.ae_ae_comm hset).mp ((Measure.ae_prod_iff_ae_ae hset).mp hsync')
  obtain ⟨u, hconv, hfreq⟩ := (hsyncFixed.and qc).exists
  let v (n : ℕ) (z : Tape × Tape) : ℝ := D n (z,u)
  have hV (n : ℕ) : Measurable (v n) :=
    (hD n).comp (measurable_id.prodMk measurable_const)
  have hlim := tendstoInMeasure_of_tendsto_ae (fun n => (hV n).aestronglyMeasurable)
    (g := fun _ => (0 : ℝ)) hconv
  have hvnon (n : ℕ) (z : Tape × Tape) : 0 ≤ v n z := dist_nonneg
  have hzero : Tendsto (fun n => (ρ.prod ρ).real {z | 1 ≤ v n z}) atTop (𝓝 0) := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (hvnon _ _)] using
      (tendstoInMeasure_iff_measureReal_dist.mp hlim) 1 (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 hzero).2 (1/4) (by norm_num))
  obtain ⟨n, hn, hquery⟩ := frequently_atTop.1 hfreq N
  let j := query (u n) - n
  have hsub : q7 j true ×ˢ q7 j false ⊆ {z | 1 ≤ v (n+1) z} := by
    intro z hz
    have heq : forward q3 u z.1 (n+1) 0 ≠ forward q3 u z.2 (n+1) 0 := by
      rw [ql u z.1 n hquery, ql u z.2 n hquery]
      have htrue : z.1 (j+1) = true := hz.1
      have hfalse : z.2 (j+1) = false := hz.2
      change z.1 (j+1) ≠ z.2 (j+1)
      rw [htrue, hfalse]
      decide
    change 1 ≤ dist (forward q3 u z.1 (n+1)) (forward q3 u z.2 (n+1))
    apply le_of_not_gt
    intro hdist
    exact heq (PiNat.apply_eq_of_dist_lt (n := 0) (by simpa using hdist) le_rfl)
  have hquarter : (ρ.prod ρ).real (q7 j true ×ˢ q7 j false) = 1/4 := by
    rw [measureReal_def, Measure.prod_prod]
    change ((Measure.map point P (q7 j true)) * (Measure.map point P (q7 j false))).toReal = _
    rw [qg j true, qg j false, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hbound := measureReal_mono (μ := ρ.prod ρ) hsub
  rw [hquarter] at hbound
  exact (not_lt_of_ge hbound) (hN (n+1) (by omega))

