import OMAStatements.S_oeis_a401897
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.BoxIntegral.UnitPartition
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries

open OMA.S_oeis_a401897
open ArithmeticFunction Finset Filter MeasureTheory Bornology WithLp
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Pointwise Topology

namespace OMA.S_oeis_a401897.Proof

private noncomputable def q90 (z : ℕ × ℕ) : Finset (ℤ × ℤ) :=
  let r : ℤ := normSq z
  (Finset.Icc (-r) r ×ˢ Finset.Icc (-r) r).filter (fun w => w.1 ^ 2 + w.2 ^ 2 < r)

private def q17 (z : ℕ × ℕ) (w : ℤ × ℤ) : ℕ :=
  Nat.gcd (w.1 - (z.1 : ℤ)).natAbs (w.2 - (z.2 : ℤ)).natAbs

private theorem q65 (g : ℕ) :
    (∑ d ∈ g.divisors, μ d) = if g = 1 then 1 else (0 : ℤ) := by
  rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, ArithmeticFunction.one_apply]

private theorem q18 (z : ℕ × ℕ) :
    (visible z : ℤ) = ∑ w ∈ q90 z, ∑ d ∈ (q17 z w).divisors, μ d := by
  simp_rw [q65]
  rw [Finset.sum_boole]
  have h : visible z = ((q90 z).filter (fun w => q17 z w = 1)).card := by
    unfold visible q90 q17 Nat.Coprime
    apply congrArg Finset.card
    ext w
    simp only [Finset.mem_filter]
    tauto
  exact_mod_cast h

private theorem q66 (z : ℕ × ℕ) (w : ℤ × ℤ) (hw : w ∈ q90 z) :
    q17 z w ≤ 2 * normSq z := by
  have bounds := Finset.mem_product.mp (Finset.mem_filter.mp hw).1
  obtain ⟨h1, h2⟩ := bounds
  have hX := Finset.mem_Icc.mp h1
  have hY := Finset.mem_Icc.mp h2
  have hz1 : z.1 ≤ normSq z := by
    unfold normSq
    have := Nat.le_self_pow (by decide : 2 ≠ 0) z.1
    omega
  have hz2 : z.2 ≤ normSq z := by
    unfold normSq
    have := Nat.le_self_pow (by decide : 2 ≠ 0) z.2
    omega
  have hx : (w.1 - (z.1 : ℤ)).natAbs ≤ 2 * normSq z := by omega
  have hy : (w.2 - (z.2 : ℤ)).natAbs ≤ 2 * normSq z := by omega
  unfold q17
  by_cases h0 : (w.1 - (z.1 : ℤ)).natAbs = 0
  · simpa [h0] using hy
  · exact (Nat.gcd_le_left _ (Nat.pos_of_ne_zero h0)).trans hx

private noncomputable def q67 (z : ℕ × ℕ) (d : ℕ) : ℕ :=
  ((q90 z).filter (fun w => d ∈ (q17 z w).divisors)).card

private theorem q4 (z : ℕ × ℕ) :
    (visible z : ℤ) = ∑ d ∈ range (2 * normSq z + 1), μ d * (q67 z d : ℤ) := by
  rw [q18]
  have step (w : ℤ × ℤ) (hw : w ∈ q90 z) :
      (∑ d ∈ (q17 z w).divisors, μ d) =
        ∑ d ∈ range (2 * normSq z + 1), if d ∈ (q17 z w).divisors then μ d else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext d
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => ⟨by
      have hd := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp h).2) (Nat.mem_divisors.mp h).1
      have hb := q66 z w hw
      omega, h⟩, And.right⟩
  rw [Finset.sum_congr rfl step, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [q67, Finset.natCast_card_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  split <;> simp_all

private noncomputable def q44 (d : ℕ) : ℝ := (μ d : ℝ) / (d : ℝ) ^ 2

private theorem q25 : HasSum q44 (6 / Real.pi ^ 2) := by
  have hre : 1 < (2 : ℂ).re := by norm_num
  have conj := LSeries_zeta_mul_Lseries_moebius hre
  rw [LSeries_zeta_eq_riemannZeta hre, riemannZeta_two] at conj
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hValue : LSeries (fun n => (μ n : ℂ)) 2 = 6 / (Real.pi : ℂ) ^ 2 := by
    apply mul_left_cancel₀ (a := (Real.pi : ℂ) ^ 2 / 6) (div_ne_zero (pow_ne_zero _ hpi) (by norm_num))
    rw [conj]
    field_simp
  have hS : HasSum (LSeries.term (fun n => (μ n : ℂ)) 2) (6 / (Real.pi : ℂ) ^ 2) := by
    rw [← hValue]
    exact (LSeriesSummable_moebius_iff.mpr hre).hasSum
  have hTerm (d : ℕ) : LSeries.term (fun n => (μ n : ℂ)) 2 d = (q44 d : ℂ) := by
    rw [LSeries.term_of_ne_zero' (by norm_num : (2 : ℂ) ≠ 0)]
    simp [q44]
  rw [funext hTerm] at hS
  apply Complex.hasSum_ofReal.mp
  push_cast
  exact hS

private abbrev q84 := EuclideanSpace ℝ (Fin 2)

private def q85 (w : ℤ × ℤ) : q84 := toLp 2 ![(w.1 : ℝ), (w.2 : ℝ)]

private theorem q35 (w : ℤ × ℤ) :
    ‖q85 w‖ ^ 2 = (w.1 : ℝ)^2 + (w.2 : ℝ)^2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [q85, sq_abs]

private def q53 : Set (Fin 2 → ℝ) :=
  (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).symm ⁻¹' Metric.ball (0 : q84) 1

private theorem q26 : IsBounded q53 := by
  have h := (isCompact_closedBall (0 : q84) 1).image (PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ))
  apply h.isBounded.subset
  intro x hx
  exact ⟨toLp 2 x, Metric.ball_subset_closedBall hx, rfl⟩

private theorem q1 : MeasurableSet q53 :=
  (Metric.isOpen_ball.preimage (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).symm.continuous).measurableSet

private theorem q5 : volume (frontier q53) = 0 := by
  unfold q53
  rw [← Homeomorph.preimage_frontier]
  change volume ((toLp 2 : (Fin 2 → ℝ) → q84) ⁻¹' frontier (Metric.ball 0 1)) = 0
  rw [(PiLp.volume_preserving_toLp (Fin 2)).measure_preimage measurableSet_frontier.nullMeasurableSet]
  exact measure_mono_null Metric.frontier_ball_subset_sphere (Measure.addHaar_sphere volume _ _)

private theorem q9 : volume.real q53 = Real.pi := by
  unfold q53
  change (volume ((toLp 2 : (Fin 2 → ℝ) → q84) ⁻¹' Metric.ball 0 1)).toReal = Real.pi
  rw [(PiLp.volume_preserving_toLp (Fin 2)).measure_preimage Metric.isOpen_ball.measurableSet.nullMeasurableSet,
    EuclideanSpace.volume_ball_fin_two]
  simp [Real.pi_nonneg]

private theorem q36 (r : ℝ) (hr : 0 < r) :
    r • q53 = (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).symm ⁻¹' Metric.ball (0 : q84) r := by
  ext v
  constructor
  · rintro ⟨x, hx, rfl⟩
    change dist (toLp 2 x) 0 < 1 at hx
    have hx' : ‖toLp 2 x‖ < 1 := by rwa [dist_zero_right] at hx
    change dist (toLp 2 (r • x)) 0 < r
    rw [dist_zero_right]
    change ‖r • toLp 2 x‖ < r
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    simpa using mul_lt_mul_of_pos_left hx' hr
  · intro hv
    change dist (toLp 2 v) 0 < r at hv
    rw [dist_zero_right] at hv
    refine ⟨r⁻¹ • v, ?_, smul_inv_smul₀ hr.ne' v⟩
    change dist (toLp 2 (r⁻¹ • v)) 0 < 1
    rw [dist_zero_right]
    change ‖r⁻¹ • toLp 2 v‖ < 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    simpa [inv_mul_cancel₀ hr.ne'] using mul_lt_mul_of_pos_left hv (inv_pos.mpr hr)

private theorem q54 {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : x • q53 ⊆ y • q53 := by
  rw [q36 x hx, q36 y (hx.trans_le hxy)]
  exact Set.preimage_mono (Metric.ball_subset_ball hxy)

private noncomputable def q68 (r : ℝ) : ℕ := Nat.card {w : ℤ × ℤ // ‖q85 w‖ < r}

private theorem q75 (v : Fin 2 → ℝ) :
    v ∈ Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2))) ↔
      ∀ i : Fin 2, ∃ t : ℤ, (t : ℝ) = v i := by
  rw [Module.Basis.mem_span_iff_repr_mem]
  simp [Pi.basisFun_repr, Set.mem_range, Int.castRingHom]

private theorem q19 : Function.Injective (fun w : ℤ × ℤ => ofLp (q85 w)) := by
  intro w v hv
  apply Prod.ext
  · have h := congrFun hv 0
    change (w.1 : ℝ) = v.1 at h
    exact_mod_cast h
  · have h := congrFun hv 1
    change (w.2 : ℝ) = v.2 at h
    exact_mod_cast h

private theorem q10 (r : ℝ) (hr : 0 < r) :
    q68 r = Nat.card ↑(q53 ∩ r⁻¹ • Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2)))) := by
  let f : {w : ℤ × ℤ // ‖q85 w‖ < r} →
      ↑(q53 ∩ r⁻¹ • Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2)))) :=
    fun w => ⟨r⁻¹ • ofLp (q85 w.val), ⟨by
      change dist (r⁻¹ • q85 w.val) 0 < 1
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
      simpa [inv_mul_cancel₀ hr.ne'] using mul_lt_mul_of_pos_left w.prop (inv_pos.mpr hr),
    ⟨ofLp (q85 w.val), (q75 _).mpr (fun i => by
      fin_cases i
      · exact ⟨w.val.1, rfl⟩
      · exact ⟨w.val.2, rfl⟩), rfl⟩⟩⟩
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · intro w v h
    apply Subtype.ext
    apply q19
    have hh := congrArg Subtype.val h
    change r⁻¹ • ofLp (q85 w.val) = r⁻¹ • ofLp (q85 v.val) at hh
    simpa only [smul_inv_smul₀ hr.ne'] using congrArg (r • ·) hh
  · rintro ⟨y, hyR, x, hxL, rfl⟩
    obtain ⟨a, ha⟩ := (q75 x).mp hxL 0
    obtain ⟨b, hb⟩ := (q75 x).mp hxL 1
    have hx : ofLp (q85 (a, b)) = x := by
      funext i
      fin_cases i
      · exact ha
      · exact hb
    have hR : x ∈ r • q53 := ⟨r⁻¹ • x, hyR, smul_inv_smul₀ hr.ne' x⟩
    rw [q36 r hr, ← hx] at hR
    have hNorm : ‖q85 (a, b)‖ < r := by
      change dist (q85 (a, b)) 0 < r at hR
      simpa only [dist_zero_right] using hR
    exact ⟨⟨(a, b), hNorm⟩, Subtype.ext (by simpa [f] using congrArg (r⁻¹ • ·) hx)⟩

private theorem q55 : Tendsto (fun r : ℝ => (q68 r : ℝ) / r ^ 2)
    atTop (𝓝 Real.pi) := by
  have h := tendsto_card_div_pow_atTop_volume' q53 q26 q1
    q5 (fun ⦃x y⦄ hx hxy => @q54 x y hx hxy)
  rw [q9] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  simp [q10 r hr]

private theorem q45 (r : ℝ) : Set.Finite {w : ℤ × ℤ | ‖q85 w‖ < r} := by
  let N : ℤ := ⌈r⌉
  apply ((Set.finite_Icc (-N) N).prod (Set.finite_Icc (-N) N)).subset
  intro w hw
  have hn : ‖q85 w‖ < r := hw
  have hc : r ≤ (N : ℝ) := Int.le_ceil r
  have habs (i : Fin 2) : ‖q85 w i‖ < N := (PiLp.norm_apply_le (q85 w) i).trans_lt (hn.trans_le hc)
  have h0 := habs 0
  have h1 := habs 1
  change ‖(w.1 : ℝ)‖ < (N : ℝ) at h0
  change ‖(w.2 : ℝ)‖ < (N : ℝ) at h1
  rw [Real.norm_eq_abs, abs_lt] at h0 h1
  exact ⟨⟨by exact_mod_cast h0.1.le, by exact_mod_cast h0.2.le⟩,
    ⟨by exact_mod_cast h1.1.le, by exact_mod_cast h1.2.le⟩⟩

private noncomputable def q82 (z : ℕ × ℕ) : ℝ := Real.sqrt (normSq z)

private theorem q69 (z : ℕ × ℕ) : (q82 z) ^ 2 = normSq z :=
  Real.sq_sqrt (by positivity)

private theorem q30 (z : ℕ × ℕ) : 0 ≤ q82 z := Real.sqrt_nonneg _

private theorem q31 (z : ℕ × ℕ) :
    ‖q85 ((z.1 : ℤ), (z.2 : ℤ))‖ = q82 z := by
  have h := q35 ((z.1 : ℤ), (z.2 : ℤ))
  simp only [Int.cast_natCast] at h
  have hr := q69 z
  push_cast [normSq] at hr
  nlinarith [norm_nonneg (q85 ((z.1 : ℤ), (z.2 : ℤ))), q30 z]

private theorem q76 (z : ℕ × ℕ) (w : ℤ × ℤ) : w ∈ q90 z ↔ ‖q85 w‖ < q82 z := by
  have hsq := q35 w
  have hr := q69 z
  have hn := norm_nonneg (q85 w)
  have hR := q30 z
  constructor
  · intro hw
    have hb : (w.1 : ℝ) ^ 2 + (w.2 : ℝ) ^ 2 < (normSq z : ℝ) := by
      exact_mod_cast (Finset.mem_filter.mp hw).2
    nlinarith
  · intro hw
    have hsq' : (w.1 : ℝ) ^ 2 + (w.2 : ℝ) ^ 2 < (normSq z : ℝ) := by
      nlinarith
    have hsz : (0 : ℝ) < normSq z := (by positivity : 0 ≤ (w.1 : ℝ)^2 + (w.2 : ℝ)^2).trans_lt hsq'
    have hN : (1 : ℝ) ≤ normSq z := by
      exact_mod_cast (Nat.succ_le_of_lt (by exact_mod_cast hsz : 0 < normSq z))
    have hRadius : q82 z ≤ (normSq z : ℝ) := by
      by_contra! hbad
      nlinarith
    have hcoord (i : Fin 2) : ‖q85 w i‖ < (normSq z : ℝ) :=
      (PiLp.norm_apply_le (q85 w) i).trans_lt (hw.trans_le hRadius)
    have h0 := hcoord 0
    have h1 := hcoord 1
    change ‖(w.1 : ℝ)‖ < _ at h0
    change ‖(w.2 : ℝ)‖ < _ at h1
    rw [Real.norm_eq_abs, abs_lt] at h0 h1
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ?_,
      Finset.mem_Icc.mpr ?_⟩, by exact_mod_cast hsq'⟩
    · exact ⟨by exact_mod_cast h0.1.le, by exact_mod_cast h0.2.le⟩
    · exact ⟨by exact_mod_cast h1.1.le, by exact_mod_cast h1.2.le⟩

private theorem q13 (z : ℕ × ℕ) (w : ℤ × ℤ) (hw : w ∈ q90 z) :
    q17 z w ≠ 0 := by
  intro h
  have h0 : w.1 = (z.1 : ℤ) ∧ w.2 = (z.2 : ℤ) := by
    simpa [q17, Nat.gcd_eq_zero_iff, Int.natAbs_eq_zero, sub_eq_zero] using h
  have he : w = ((z.1 : ℤ), (z.2 : ℤ)) := Prod.ext h0.1 h0.2
  have hd := (q76 z w).mp hw
  rw [he, q31] at hd
  exact (lt_irrefl _) hd

private theorem q20 (z : ℕ × ℕ) (w : ℤ × ℤ) (hw : w ∈ q90 z) :
    (q17 z w : ℝ) ≤ 2 * q82 z := by
  have hn := (q76 z w).mp hw
  have habs (i : Fin 2) :
      ‖q85 w i - q85 ((z.1 : ℤ), (z.2 : ℤ)) i‖ ≤ 2 * q82 z := by
    calc
      _ ≤ ‖q85 w i‖ + ‖q85 ((z.1 : ℤ), (z.2 : ℤ)) i‖ := norm_sub_le _ _
      _ ≤ ‖q85 w‖ + ‖q85 ((z.1 : ℤ), (z.2 : ℤ))‖ :=
        add_le_add (PiLp.norm_apply_le _ _) (PiLp.norm_apply_le _ _)
      _ ≤ _ := by rw [q31]; linarith
  have h0 := habs 0
  have h1 := habs 1
  change ‖(w.1 : ℝ) - ((z.1 : ℤ) : ℝ)‖ ≤ _ at h0
  change ‖(w.2 : ℝ) - ((z.2 : ℤ) : ℝ)‖ ≤ _ at h1
  rw [Real.norm_eq_abs, ← Int.cast_sub, ← Int.cast_abs, ← Int.natCast_natAbs] at h0 h1
  simp only [Int.cast_natCast] at h0 h1
  unfold q17
  by_cases ha : (w.1 - (z.1 : ℤ)).natAbs = 0
  · simpa [ha] using h1
  · exact (by exact_mod_cast Nat.gcd_le_left _ (Nat.pos_of_ne_zero ha) : _ ≤ ((w.1 - (z.1 : ℤ)).natAbs : ℝ)).trans h0

private theorem q2 (z : ℕ × ℕ) (d : ℕ) (hd : 2 * q82 z < d) :
    q67 z d = 0 := by
  unfold q67
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w hw
  obtain ⟨hw, hm⟩ := Finset.mem_filter.mp hw
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero (q13 z w hw)) (Nat.mem_divisors.mp hm).1
  exact (not_le_of_gt hd) ((by exact_mod_cast hle : (d : ℝ) ≤ (q17 z w : ℝ)).trans
    (q20 z w hw))

private theorem q27 (z : ℕ × ℕ) : q67 z 0 = 0 := by
  unfold q67
  simp

private def q79 (z : ℕ × ℕ) (d : ℕ) : ℤ × ℤ :=
  (((z.1 : ℤ) % d), ((z.2 : ℤ) % d))

private noncomputable def q86 (z : ℕ × ℕ) (d : ℕ) : q84 :=
  (d : ℝ)⁻¹ • q85 (q79 z d)

private theorem q46 (z : ℕ × ℕ) (d : ℕ) (hd : 0 < d) :
    ‖q86 z d‖ ≤ 2 := by
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  have hb (w : ℤ) : 0 ≤ w % (d : ℤ) ∧ w % (d : ℤ) < d :=
    ⟨Int.emod_nonneg _ hd'.ne', Int.emod_lt_of_pos _ hd'⟩
  have ha := hb z.1
  have hB := hb z.2
  have hrN := q35 (q79 z d)
  have hcastA : (0 : ℝ) ≤ ((q79 z d).1 : ℝ) ∧ ((q79 z d).1 : ℝ) ≤ d :=
    ⟨by simpa only [Int.cast_zero] using (Int.cast_le.mpr ha.1 : ((0 : ℤ) : ℝ) ≤ ((q79 z d).1 : ℝ)), Int.cast_le.mpr ha.2.le⟩
  have hcastB : (0 : ℝ) ≤ ((q79 z d).2 : ℝ) ∧ ((q79 z d).2 : ℝ) ≤ d :=
    ⟨by simpa only [Int.cast_zero] using (Int.cast_le.mpr hB.1 : ((0 : ℤ) : ℝ) ≤ ((q79 z d).2 : ℝ)), Int.cast_le.mpr hB.2.le⟩
  have hN : ‖q85 (q79 z d)‖ ≤ 2 * (d : ℝ) := by
    nlinarith [sq_nonneg (‖q85 (q79 z d)‖ - 2 * (d : ℝ)),
      mul_nonneg (sub_nonneg.mpr hcastA.2) hcastA.1,
      mul_nonneg (sub_nonneg.mpr hcastB.2) hcastB.1,
      mul_nonneg (sub_nonneg.mpr hcastA.2) (show 0 ≤ (d : ℝ) by positivity),
      mul_nonneg (sub_nonneg.mpr hcastB.2) (show 0 ≤ (d : ℝ) by positivity)]
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  unfold q86
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hdR), inv_mul_eq_div]
  exact (div_le_iff₀ hdR).mpr hN

private theorem q87 (a b d : ℤ) :
    d ∣ a - b ↔ ∃ j : ℤ, a = d * j + b % d := by
  have hmod := Int.emod_add_mul_ediv b d
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q + b / d, ?_⟩
    linarith [mul_add d q (b / d)]
  · rintro ⟨q, hq⟩
    refine ⟨q - b / d, ?_⟩
    linarith [mul_sub d q (b / d)]

private def q70 (z : ℕ × ℕ) (d : ℕ) (v : ℤ × ℤ) : ℤ × ℤ :=
  ((d : ℤ) * v.1 + (q79 z d).1, (d : ℤ) * v.2 + (q79 z d).2)

private theorem q37 (z : ℕ × ℕ) (d : ℕ) (hd : 0 < d) (v : ℤ × ℤ) :
    q85 (q70 z d v) = (d : ℝ) • (q85 v + q86 z d) := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  ext i
  fin_cases i <;> simp [q70, q85, q86, hdR]

private theorem q14 (z : ℕ × ℕ) (d : ℕ) (w : ℤ × ℤ) (hw : w ∈ q90 z) :
    d ∈ (q17 z w).divisors ↔
      (d : ℤ) ∣ w.1 - (z.1 : ℤ) ∧ (d : ℤ) ∣ w.2 - (z.2 : ℤ) := by
  rw [Nat.mem_divisors, and_iff_left (q13 z w hw), q17, Nat.dvd_gcd_iff]
  rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs]
  rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs]

private noncomputable def q56 (z : ℕ × ℕ) (d : ℕ) : Set (ℤ × ℤ) :=
  {v | ‖q85 v + q86 z d‖ < q82 z / d}

private theorem q57 (z : ℕ × ℕ) (d : ℕ) (hd : 0 < d) (v : ℤ × ℤ) :
    q70 z d v ∈ q90 z ↔ v ∈ q56 z d := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  rw [q76, q37 z d hd]
  change ‖(d : ℝ) • (q85 v + q86 z d)‖ < q82 z ↔ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hdR]
  change _ ↔ ‖q85 v + q86 z d‖ < q82 z / d
  rw [lt_div_iff₀ hdR, mul_comm (d : ℝ)]

private theorem q6 (z : ℕ × ℕ) (d : ℕ) (hd : 0 < d) :
    Function.Injective (q70 z d) := by
  have hn : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  intro v w h
  apply Prod.ext
  · have h' := congrArg Prod.fst h
    change (d : ℤ) * v.1 + (q79 z d).1 = (d : ℤ) * w.1 + (q79 z d).1 at h'
    exact mul_left_cancel₀ hn (add_right_cancel h')
  · have h' := congrArg Prod.snd h
    change (d : ℤ) * v.2 + (q79 z d).2 = (d : ℤ) * w.2 + (q79 z d).2 at h'
    exact mul_left_cancel₀ hn (add_right_cancel h')

private theorem q38 (z : ℕ × ℕ) (d : ℕ) (hd : 0 < d) :
    q67 z d = Nat.card ↑(q56 z d) := by
  let s := (q90 z).filter (fun w => d ∈ (q17 z w).divisors)
  have hf (v : ↑(q56 z d)) : q70 z d v.val ∈ s := by
    have hw := (q57 z d hd _).mpr v.prop
    refine Finset.mem_filter.mpr ⟨hw, (q14 _ _ _ hw).mpr ⟨?_, ?_⟩⟩
    · exact (q87 _ _ _).mpr ⟨v.val.1, rfl⟩
    · exact (q87 _ _ _).mpr ⟨v.val.2, rfl⟩
  let f : ↑(q56 z d) → ↑s := fun v => ⟨q70 z d v.val, hf v⟩
  change s.card = _
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  symm
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · intro a b h
    apply Subtype.ext
    exact q6 z d hd (congrArg Subtype.val h)
  · intro w
    have hw := Finset.mem_filter.mp w.prop
    have hdiv := (q14 z d w.val hw.1).mp hw.2
    obtain ⟨a, ha⟩ := (q87 _ _ _).mp hdiv.1
    obtain ⟨b, hb⟩ := (q87 _ _ _).mp hdiv.2
    have he : q70 z d (a,b) = w.val := Prod.ext ha.symm hb.symm
    refine ⟨⟨(a,b), (q57 z d hd _).mp (he ▸ hw.1)⟩, Subtype.ext he⟩

private theorem q7 (z : ℕ × ℕ) (d : ℕ) (hd : 0 < d) :
    q68 (q82 z / d - 2) ≤ q67 z d ∧
      q67 z d ≤ q68 (q82 z / d + 2) := by
  have hshift := q46 z d hd
  have hupper : q56 z d ⊆ {v | ‖q85 v‖ < q82 z / d + 2} := by
    intro w hw
    have h : ‖q85 w + q86 z d‖ < q82 z / d := hw
    change ‖q85 w‖ < _
    calc
      ‖q85 w‖ = ‖(q85 w + q86 z d) - q86 z d‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖q85 w + q86 z d‖ + ‖q86 z d‖ := norm_sub_le _ _
      _ < _ := add_lt_add_of_lt_of_le h hshift
  have hLower : {v | ‖q85 v‖ < q82 z / d - 2} ⊆ q56 z d := by
    intro w hw
    have hw' : ‖q85 w‖ < q82 z / d - 2 := hw
    change ‖q85 w + q86 z d‖ < _
    exact (norm_add_le _ _).trans_lt (by linarith)
  rw [q38 z d hd, q68, q68]
  exact ⟨Nat.card_mono ((q45 _).subset hupper) hLower, Nat.card_mono (q45 _) hupper⟩

private theorem q28 (r : ℝ) (hr : 0 ≤ r) :
    (q68 r : ℝ) ≤ (2 * r + 3)^2 := by
  let N : ℤ := ⌈r⌉
  let box := Finset.Icc (-N) N ×ˢ Finset.Icc (-N) N
  have hMem (w : ℤ × ℤ) (hw : ‖q85 w‖ < r) : w ∈ box := by
    have hc : r ≤ (N : ℝ) := Int.le_ceil r
    have habs (i : Fin 2) : ‖q85 w i‖ < N := (PiLp.norm_apply_le (q85 w) i).trans_lt (hw.trans_le hc)
    have h0 := habs 0
    have h1 := habs 1
    change ‖(w.1 : ℝ)‖ < (N : ℝ) at h0
    change ‖(w.2 : ℝ)‖ < (N : ℝ) at h1
    rw [Real.norm_eq_abs, abs_lt] at h0 h1
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by exact_mod_cast h0.1.le, by exact_mod_cast h0.2.le⟩,
      Finset.mem_Icc.mpr ⟨by exact_mod_cast h1.1.le, by exact_mod_cast h1.2.le⟩⟩
  have hb : q68 r ≤ box.card := by
    rw [q68, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine Nat.card_le_card_of_injective (fun w => ⟨w.val, hMem _ w.prop⟩) ?_
    intro w v h
    exact Subtype.ext (congrArg (fun q : ↑box => q.val) h)
  have hN0 : 0 ≤ (N : ℝ) := hr.trans (Int.le_ceil r)
  have hN' : (N : ℝ) ≤ r + 1 := (Int.ceil_lt_add_one r).le
  have hInt : (Finset.Icc (-N) N).card = (2 * N + 1).toNat := by
    rw [Int.card_Icc]
    congr 1
    omega
  have hcast : (((2 * N + 1).toNat : ℕ) : ℝ) = 2 * (N : ℝ) + 1 := by
    have hn : 0 ≤ 2 * N + 1 := by exact_mod_cast (by linarith : 0 ≤ 2 * (N : ℝ) + 1)
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hn]
    push_cast
    ring
  have hbR : (q68 r : ℝ) ≤ ((box.card : ℕ) : ℝ) := by exact_mod_cast hb
  dsimp only [box] at hbR
  rw [Finset.card_product, hInt] at hbR
  push_cast at hbR
  rw [hcast] at hbR
  nlinarith [mul_nonneg (show 0 ≤ 2 * (N : ℝ) + 2 * r + 4 by linarith)
    (show 0 ≤ 2 * (r + 1) - 2 * (N : ℝ) by linarith)]

private theorem q11 (d c : ℝ) (hd : 0 < d) :
    Tendsto (fun r : ℝ => (q68 (r / d + c) : ℝ) / r ^ 2)
      atTop (𝓝 (Real.pi / d ^ 2)) := by
  have hs : Tendsto (fun r : ℝ => r / d + c) atTop atTop :=
    tendsto_atTop_add_const_right _ c (tendsto_id.atTop_div_const hd)
  have hr : Tendsto (fun r : ℝ => (r / d + c) / r) atTop (𝓝 d⁻¹) := by
    have h : Tendsto (fun r : ℝ => d⁻¹ + c * r⁻¹) atTop (𝓝 (d⁻¹ + c * 0)) :=
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul c)
    simp only [mul_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    field_simp [hr.ne', hd.ne']
  have h := (q55.comp hs).mul (hr.pow 2)
  rw [inv_pow, ← div_eq_mul_inv] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hs.eventually (eventually_gt_atTop (0 : ℝ))] with r hr hrc
  change (q68 (r / d + c) : ℝ) / (r / d + c)^2 * (((r / d + c) / r)^2) =
    (q68 (r / d + c) : ℝ) / r^2
  rw [div_pow, ← mul_div_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hrc.ne')]

private noncomputable def q88 : Filter (ℕ × ℕ) := Filter.comap q82 atTop

private theorem q39 : Tendsto q82 q88 atTop := tendsto_comap

private theorem q21 (d : ℕ) (hd : 0 < d) :
    Tendsto (fun z : ℕ × ℕ => (q67 z d : ℝ) / (q82 z)^2)
      q88 (𝓝 (Real.pi / (d : ℝ)^2)) := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hL : Tendsto (fun z => (q68 (q82 z / (d : ℝ) - 2) : ℝ) / (q82 z)^2)
      q88 (𝓝 (Real.pi / (d : ℝ)^2)) := by
    simpa [Function.comp_def, sub_eq_add_neg] using ((q11 (d : ℝ) (-2) hdR).comp q39)
  have hU := (q11 (d : ℝ) 2 hdR).comp q39
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU
    (Eventually.of_forall (fun z => ?_)) (Eventually.of_forall (fun z => ?_))
  · exact div_le_div_of_nonneg_right (by exact_mod_cast (q7 z d hd).1) (sq_nonneg _)
  · exact div_le_div_of_nonneg_right (by exact_mod_cast (q7 z d hd).2) (sq_nonneg _)

private noncomputable def q40 (z : ℕ × ℕ) (d : ℕ) : ℝ :=
  (μ d : ℝ) * (q67 z d : ℝ) / (q82 z)^2

private theorem q8 (z : ℕ × ℕ) (d : ℕ) :
    ‖q40 z d‖ ≤ 256 / (d : ℝ)^2 := by
  by_cases hzero : d = 0
  · subst d
    simp [q40, q27]
  have hd : 0 < d := Nat.pos_of_ne_zero hzero
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  by_cases hlarge : 2 * q82 z < d
  · rw [q40, q2 z d hlarge]
    simp
    positivity
  have hR : 0 < q82 z := by linarith
  have hrd : 1 / 2 ≤ q82 z / (d : ℝ) := by
    rw [le_div_iff₀ hdR]
    linarith
  have hb : (q67 z d : ℝ) ≤ 256 * (q82 z / (d : ℝ)) ^ 2 := by
    have hs : (q67 z d : ℝ) ≤ q68 (q82 z / d + 2) := by
      exact_mod_cast (q7 z d hd).2
    have hu := q28 (q82 z / d + 2) (by positivity)
    have hle : 2 * (q82 z / (d : ℝ) + 2) + 3 ≤ 16 * (q82 z / (d : ℝ)) := by linarith
    calc
      _ ≤ _ := hs.trans hu
      _ ≤ (16 * (q82 z / (d : ℝ)))^2 := by gcongr
      _ = _ := by ring
  have hA : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := d))
  rw [q40, Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (q67 z d : ℝ)),
    abs_of_nonneg (show 0 ≤ (q82 z)^2 from sq_nonneg _)]
  apply (div_le_iff₀ (sq_pos_of_pos hR)).mpr
  have hB : |(μ d : ℝ)| * (q67 z d : ℝ) ≤ (q67 z d : ℝ) := by
    simpa using mul_le_mul_of_nonneg_right hA (show 0 ≤ (q67 z d : ℝ) by positivity)
  exact hB.trans (hb.trans_eq (by rw [div_pow]; ring))

private theorem q15 (z : ℕ × ℕ) :
    ∑' d, q40 z d = (visible z : ℝ) / (q82 z)^2 := by
  rw [tsum_eq_sum (s := range (2 * normSq z + 1))]
  · simp only [q40, ← Finset.sum_div]
    congr 1
    exact_mod_cast (q4 z).symm
  · intro d hd
    have hzero : q67 z d = 0 := by
      unfold q67
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro w hw
      obtain ⟨hw, hm⟩ := Finset.mem_filter.mp hw
      have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero ((Nat.mem_divisors.mp hm).2)) (Nat.mem_divisors.mp hm).1
      have hb := q66 z w hw
      simp only [Finset.mem_range, not_lt] at hd
      omega
    simp [q40, hzero]

private theorem q32 :
    Tendsto (fun z : ℕ × ℕ => (visible z : ℝ) / (q82 z)^2) q88 (𝓝 (6 / Real.pi)) := by
  have hbound : Summable (fun d : ℕ => 256 / (d : ℝ)^2) := by
    simpa only [mul_div, mul_one] using ((Real.summable_one_div_nat_pow).mpr (by decide : 1 < 2)).mul_left 256
  have hterm (d : ℕ) :
      Tendsto (q40 · d) q88 (𝓝 ((μ d : ℝ) * (Real.pi / (d : ℝ)^2))) := by
    by_cases hzero : d = 0
    · subst d
      simpa [q40, q27] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ × ℕ => (0 : ℝ)) q88 (𝓝 0))
    · simpa only [q40, mul_div_assoc] using (q21 d (Nat.pos_of_ne_zero hzero)).const_mul (μ d : ℝ)
  have hSum : HasSum (fun d : ℕ => (μ d : ℝ) * (Real.pi / (d : ℝ)^2)) (6 / Real.pi) := by
    have hs := q25.mul_left Real.pi
    have he : Real.pi * (6 / Real.pi^2) = 6 / Real.pi := by
      field_simp [Real.pi_ne_zero]
    rw [he] at hs
    exact hs.congr (fun d => by simp [q44, div_eq_mul_inv, mul_left_comm])
  have h := tendsto_tsum_of_dominated_convergence hbound hterm
    (Eventually.of_forall (fun z d => q8 z d))
  rw [hSum.tsum_eq] at h
  exact h.congr (fun z => q15 z)

private def q80 (z : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (normSq z + 1) ×ˢ Finset.range (normSq z + 1)).filter
    (fun w => 0 < w.1 ∧ w.2 ≤ w.1 ∧
      (normSq w < normSq z ∨ normSq w = normSq z ∧ w.2 ≤ z.2))

private theorem q58 (w : ℕ × ℕ) : w.1 ≤ normSq w ∧ w.2 ≤ normSq w := by
  have h1 := Nat.le_self_pow (by decide : 2 ≠ 0) w.1
  have h2 := Nat.le_self_pow (by decide : 2 ≠ 0) w.2
  unfold normSq
  omega

private theorem q77 (z w : ℕ × ℕ) :
    w ∈ q80 z ↔ sector w ∧ (normSq w < normSq z ∨ normSq w = normSq z ∧ w.2 ≤ z.2) := by
  unfold q80 sector
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨_, ha, hb, hc⟩
    exact ⟨⟨ha, hb⟩, hc⟩
  · rintro ⟨⟨ha, hb⟩, hc⟩
    have hs : normSq w ≤ normSq z := by rcases hc with h | ⟨h, _⟩ <;> omega
    have h := q58 w
    exact ⟨⟨by omega, by omega⟩, ha, hb, hc⟩

private def q71 (z : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  (q80 z).filter (fun w => 0 < w.2 ∧ w.2 < w.1 ∧ normSq w < normSq z)

private theorem q59 (z w : ℕ × ℕ) :
    w ∈ q71 z ↔ 0 < w.2 ∧ w.2 < w.1 ∧ normSq w < normSq z := by
  rw [q71, Finset.mem_filter, q77]
  constructor
  · exact And.right
  · intro h
    exact ⟨⟨⟨by omega, by omega⟩, Or.inl h.2.2⟩, h⟩

private noncomputable def q60 (z : ℕ × ℕ) : Finset (ℤ × ℤ) :=
  (q90 z).filter (fun w => 0 < w.1.natAbs ∧ 0 < w.2.natAbs ∧ w.1.natAbs ≠ w.2.natAbs)

private abbrev q47 := Bool × Bool × Bool

private def q83 (positive : Bool) (u : ℕ) : ℤ :=
  if positive then u else -(u : ℤ)

private theorem q61 (positive : Bool) (u : ℕ) : (q83 positive u).natAbs = u := by
  cases positive <;> simp [q83]

private theorem q48 (positive : Bool) (u : ℕ) (hu : 0 < u) :
    decide (0 < q83 positive u) = positive := by
  cases positive <;> simp [q83, hu]

private theorem q29 (a : ℤ) (ha : a ≠ 0) :
    q83 (decide (0 < a)) a.natAbs = a := by
  unfold q83
  by_cases h : 0 < a
  · simp [h, abs_of_pos]
  · have h' : a < 0 := lt_of_le_of_ne (le_of_not_gt h) ha
    simp [h, abs_of_neg h']

private def q81 (u : ℕ × ℕ) (flags : q47) : ℤ × ℤ :=
  if flags.1 then
    (q83 flags.2.1 u.2, q83 flags.2.2 u.1)
  else
    (q83 flags.2.1 u.1, q83 flags.2.2 u.2)

private def q72 (w : ℤ × ℤ) : ℕ × ℕ :=
  (max w.1.natAbs w.2.natAbs, min w.1.natAbs w.2.natAbs)

private def q41 (w : ℤ × ℤ) : q47 :=
  (decide (w.1.natAbs < w.2.natAbs), decide (0 < w.1), decide (0 < w.2))

private theorem q42 (u : ℕ × ℕ) (flags : q47) (hu : u.2 < u.1) :
    q72 (q81 u flags) = u := by
  rcases flags with ⟨s, a, b⟩
  cases s <;> simp [q81, q72, q61, min_eq_left hu.le, min_eq_right hu.le,
    max_eq_left hu.le, max_eq_right hu.le]

private theorem q3 (u : ℕ × ℕ) (flags : q47)
    (hu : u.2 < u.1) (hp : 0 < u.2) : q41 (q81 u flags) = flags := by
  have hp' : 0 < u.1 := by omega
  rcases flags with ⟨s, a, b⟩
  cases s <;> simp [q81, q41, q61, q48, hu, not_lt_of_ge hu.le, hp, hp']

private theorem q22 (w : ℤ × ℤ)
    (h : 0 < w.1.natAbs ∧ 0 < w.2.natAbs ∧ w.1.natAbs ≠ w.2.natAbs) :
    q81 (q72 w) (q41 w) = w := by
  have h1 : w.1 ≠ 0 := Int.natAbs_ne_zero.mp h.1.ne'
  have h2 : w.2 ≠ 0 := Int.natAbs_ne_zero.mp h.2.1.ne'
  by_cases hw : w.1.natAbs < w.2.natAbs
  · simp [q81, q72, q41, hw, min_eq_left hw.le, max_eq_right hw.le,
      q29, h1, h2]
  · have hb : w.2.natAbs ≤ w.1.natAbs := by omega
    simp [q81, q72, q41, hw, min_eq_right hb, max_eq_left hb,
      q29, h1, h2]

private theorem q49 (w : ℤ × ℤ) : (normSq (q72 w) : ℝ) = ‖q85 w‖^2 := by
  rw [q35]
  by_cases h : w.1.natAbs ≤ w.2.natAbs
  · simp [normSq, q72, min_eq_left h, max_eq_right h, add_comm]
  · have hh : w.2.natAbs ≤ w.1.natAbs := by omega
    simp [normSq, q72, min_eq_right hh, max_eq_left hh]

private theorem q23 (z : ℕ × ℕ) (u : ↑(q71 z)) (flags : q47) :
    q81 u.val flags ∈ q60 z := by
  obtain ⟨hP, hlt, hNorm⟩ := (q59 z u.val).mp u.prop
  apply Finset.mem_filter.mpr
  refine ⟨(q76 _ _).mpr ?_, ?_⟩
  · have hS := q49 (q81 u.val flags)
    rw [q42 _ _ hlt] at hS
    have hN : (normSq u.val : ℝ) < normSq z := by exact_mod_cast hNorm
    nlinarith [q69 z, q30 z, norm_nonneg (q85 (q81 u.val flags))]
  · rcases flags with ⟨s,a,b⟩
    cases s <;> simp [q81, q61] <;> omega

private theorem q50 (z : ℕ × ℕ) (w : ↑(q60 z)) :
    q72 w.val ∈ q71 z := by
  obtain ⟨hw, h⟩ := Finset.mem_filter.mp w.prop
  have hD := (q76 _ _).mp hw
  have hNorm : normSq (q72 w.val) < normSq z := by
    have hh : (normSq (q72 w.val) : ℝ) < normSq z := by
      nlinarith [q49 w.val, q69 z, q30 z, norm_nonneg (q85 w.val)]
    exact_mod_cast hh
  apply (q59 _ _).mpr
  refine ⟨?_, ?_, hNorm⟩
  · exact lt_min h.1 h.2.1
  · unfold q72
    rcases lt_or_gt_of_ne h.2.2 with ha | ha
    · rw [min_eq_left ha.le, max_eq_right ha.le]; exact ha
    · rw [min_eq_right ha.le, max_eq_left ha.le]; exact ha

private theorem q43 (z : ℕ × ℕ) : (q60 z).card = 8 * (q71 z).card := by
  classical
  let e : ↑(q71 z) × q47 ≃ ↑(q60 z) :=
    { toFun := fun t => ⟨q81 t.1.val t.2, q23 z t.1 t.2⟩
      invFun := fun w => (⟨q72 w.val, q50 z w⟩, q41 w.val)
      left_inv := fun ⟨a, f⟩ => by
        have ha := (q59 _ _).mp a.prop
        exact Prod.ext (Subtype.ext (q42 _ _ ha.2.1)) (q3 _ _ ha.2.1 ha.1)
      right_inv := fun w => Subtype.ext (q22 _ (Finset.mem_filter.mp w.prop).2) }
  have h := Fintype.card_congr e
  simpa [q47, Fintype.card_prod, Nat.mul_comm] using h.symm

private noncomputable def q89 (z : ℕ × ℕ) : ℕ := ⌈q82 z⌉₊

private def q51 {α : Type*} (first : Bool) (w : α × α) : α :=
  if first then w.1 else w.2

private theorem q62 (z : ℕ × ℕ) (w : ℤ × ℤ) (hw : w ∈ q90 z) (first : Bool) :
    q51 first w ∈ Finset.Icc (-(q89 z : ℤ)) (q89 z : ℤ) := by
  have hc : q82 z ≤ (q89 z : ℝ) := Nat.le_ceil _
  have hn := (q76 z w).mp hw
  have habs (i : Fin 2) : ‖q85 w i‖ < (q89 z : ℝ) :=
    (PiLp.norm_apply_le _ _).trans_lt (hn.trans_le hc)
  have h0 := habs 0
  have h1 := habs 1
  change ‖(w.1 : ℝ)‖ < _ at h0
  change ‖(w.2 : ℝ)‖ < _ at h1
  rw [Real.norm_eq_abs, abs_lt] at h0 h1
  apply Finset.mem_Icc.mpr
  cases first
  · change -((q89 z : ℕ) : ℤ) ≤ w.2 ∧ w.2 ≤ (q89 z : ℤ)
    exact ⟨by exact_mod_cast h1.1.le, by exact_mod_cast h1.2.le⟩
  · change -((q89 z : ℕ) : ℤ) ≤ w.1 ∧ w.1 ≤ (q89 z : ℤ)
    exact ⟨by exact_mod_cast h0.1.le, by exact_mod_cast h0.2.le⟩

private theorem q73 (z : ℕ × ℕ) (s : Finset (ℤ × ℤ)) (hs : s ⊆ q90 z) (first : Bool)
    (hi : Set.InjOn (q51 first) (↑s : Set (ℤ × ℤ))) : s.card ≤ 2 * q89 z + 1 := by
  have hcard : (Finset.Icc (-(q89 z : ℤ)) (q89 z : ℤ)).card = 2 * q89 z + 1 := by
    rw [Int.card_Icc]
    omega
  rw [← hcard]
  exact Finset.card_le_card_of_injOn (q51 first) (fun w hw => q62 z w (hs hw) first) hi

private theorem q33 (z : ℕ × ℕ) :
    ((q90 z) \ q60 z).card ≤ 4 * (2 * q89 z + 1) := by
  let s1 := (q90 z).filter (fun w => w.2 = 0)
  let s2 := (q90 z).filter (fun w => w.1 = 0)
  let s3 := (q90 z).filter (fun w => w.1 = w.2)
  let s4 := (q90 z).filter (fun w => w.1 = -w.2)
  have h1 : s1.card ≤ 2 * q89 z + 1 := by
    apply q73 z s1 (Finset.filter_subset _ _) true
    intro a ha b hb h
    exact Prod.ext h ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  have h2 : s2.card ≤ 2 * q89 z + 1 := by
    apply q73 z s2 (Finset.filter_subset _ _) false
    intro a ha b hb h
    exact Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) h
  have h3 : s3.card ≤ 2 * q89 z + 1 := by
    apply q73 z s3 (Finset.filter_subset _ _) true
    intro a ha b hb h
    exact Prod.ext h ((Finset.mem_filter.mp ha).2.symm.trans (h.trans (Finset.mem_filter.mp hb).2))
  have h4 : s4.card ≤ 2 * q89 z + 1 := by
    apply q73 z s4 (Finset.filter_subset _ _) false
    intro a ha b hb h
    exact Prod.ext ((Finset.mem_filter.mp ha).2.trans ((congrArg Neg.neg h).trans (Finset.mem_filter.mp hb).2.symm)) h
  have hs : (q90 z) \ q60 z ⊆ ((s1 ∪ s2) ∪ s3) ∪ s4 := by
    intro w hw
    obtain ⟨hd, hg⟩ := Finset.mem_sdiff.mp hw
    simp only [s1, s2, s3, s4, Finset.mem_union, Finset.mem_filter, hd, true_and]
    by_cases a : w.1 = 0
    · exact Or.inl (Or.inl (Or.inr a))
    by_cases b : w.2 = 0
    · exact Or.inl (Or.inl (Or.inl b))
    have hEq : w.1.natAbs = w.2.natAbs := by
      by_contra hNe
      exact hg (Finset.mem_filter.mpr ⟨hd, Int.natAbs_pos.mpr a, Int.natAbs_pos.mpr b, hNe⟩)
    rcases Int.natAbs_eq_natAbs_iff.mp hEq with h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hsub := Finset.card_le_card hs
  have h12 := Finset.card_union_le s1 s2
  have h123 := Finset.card_union_le (s1 ∪ s2) s3
  have h1234 := Finset.card_union_le ((s1 ∪ s2) ∪ s3) s4
  omega

private theorem q16 (z w : ℕ × ℕ) (hw : w ∈ q80 z) (first : Bool) :
    q51 first w ∈ Finset.range (q89 z + 1) := by
  have h := (q77 z w).mp hw
  have hNs : normSq w ≤ normSq z := by rcases h.2 with hs | ⟨hs, _⟩ <;> omega
  have hRs : q82 w ≤ q82 z := Real.sqrt_le_sqrt (by exact_mod_cast hNs)
  have hc (i : Fin 2) : ‖q85 ((w.1 : ℤ), (w.2 : ℤ)) i‖ ≤ (q89 z : ℝ) := by
    refine (PiLp.norm_apply_le _ _).trans ?_
    rw [q31]
    exact hRs.trans (Nat.le_ceil _)
  have h0 := hc 0
  have h1 := hc 1
  change ‖((w.1 : ℤ) : ℝ)‖ ≤ _ at h0
  change ‖((w.2 : ℤ) : ℝ)‖ ≤ _ at h1
  simp only [Int.cast_natCast, Real.norm_eq_abs] at h0 h1
  rw [abs_of_nonneg (Nat.cast_nonneg w.1)] at h0
  rw [abs_of_nonneg (Nat.cast_nonneg w.2)] at h1
  cases first
  · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (by exact_mod_cast h1))
  · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (by exact_mod_cast h0))

private theorem q74 (z : ℕ × ℕ) (s : Finset (ℕ × ℕ)) (hs : s ⊆ q80 z) (first : Bool)
    (hi : Set.InjOn (q51 first) (↑s : Set (ℕ × ℕ))) : s.card ≤ q89 z + 1 := by
  rw [← Finset.card_range (q89 z + 1)]
  exact Finset.card_le_card_of_injOn (q51 first) (fun w hw => q16 z w (hs hw) first) hi

private theorem q34 (z : ℕ × ℕ) :
    ((q80 z) \ q71 z).card ≤ 3 * (q89 z + 1) := by
  let s1 := (q80 z).filter (fun w => w.2 = 0)
  let s2 := (q80 z).filter (fun w => w.2 = w.1)
  let s3 := (q80 z).filter (fun w => normSq w = normSq z)
  have h1 : s1.card ≤ q89 z + 1 := by
    apply q74 z s1 (Finset.filter_subset _ _) true
    intro a ha b hb h
    exact Prod.ext h ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  have h2 : s2.card ≤ q89 z + 1 := by
    apply q74 z s2 (Finset.filter_subset _ _) true
    intro a ha b hb h
    exact Prod.ext h ((Finset.mem_filter.mp ha).2.trans (h.trans (Finset.mem_filter.mp hb).2.symm))
  have h3 : s3.card ≤ q89 z + 1 := by
    apply q74 z s3 (Finset.filter_subset _ _) false
    intro a ha b hb h
    change a.2 = b.2 at h
    have he := (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
    unfold normSq at he
    rw [h] at he
    exact Prod.ext (Nat.pow_left_injective (by decide : 2 ≠ 0) (Nat.add_right_cancel he)) h
  have hs : (q80 z) \ q71 z ⊆ (s1 ∪ s2) ∪ s3 := by
    intro w hw
    obtain ⟨hr, hp⟩ := Finset.mem_sdiff.mp hw
    have h := (q77 z w).mp hr
    have hn := h.2
    have hs := h.1.2
    simp only [s1, s2, s3, Finset.mem_union, Finset.mem_filter, hr, true_and]
    by_contra hneg
    apply hp
    apply (q59 z w).mpr
    rcases hn with hn | ⟨hn, _⟩ <;> grind
  have hsub := Finset.card_le_card hs
  have h12 := Finset.card_union_le s1 s2
  have h123 := Finset.card_union_le (s1 ∪ s2) s3
  omega

private theorem q24 (z : ℕ × ℕ) : q68 (q82 z) = (q90 z).card := by
  unfold q68
  let e : {w : ℤ × ℤ // ‖q85 w‖ < q82 z} ≃ ↑(q90 z) :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun w => (q76 z w).symm)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

private theorem q63 (z : ℕ × ℕ) :
    |8 * (rank z : ℝ) - (q68 (q82 z) : ℝ)| ≤ 24 * (q82 z + 2) := by
  have hR := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _ : q71 z ⊆ q80 z)
  have hD := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _ : q60 z ⊆ q90 z)
  have hbR := q34 z
  have hbD := q33 z
  change ((q90 z) \ q60 z).card + (q60 z).card = (q90 z).card at hD
  rw [q43, ← q24] at hD
  change ((q80 z) \ q71 z).card + (q71 z).card = rank z at hR
  have h1 : 8 * rank z ≤ q68 (q82 z) + 24 * (q89 z + 1) := by omega
  have h2 : q68 (q82 z) ≤ 8 * rank z + 24 * (q89 z + 1) := by omega
  have he : (q89 z : ℝ) ≤ q82 z + 1 := (Nat.ceil_lt_add_one (q30 z)).le
  apply abs_le.mpr
  constructor <;> first
    | have hn : (q68 (q82 z) : ℝ) ≤ 8 * (rank z : ℝ) + 24 * ((q89 z : ℝ) + 1) := by exact_mod_cast h2
      linarith
    | have hn : 8 * (rank z : ℝ) ≤ (q68 (q82 z) : ℝ) + 24 * ((q89 z : ℝ) + 1) := by exact_mod_cast h1
      linarith

private theorem q12 :
    Tendsto (fun z : ℕ × ℕ => (24 * (q82 z + 2)) / (q82 z)^2) q88 (𝓝 0) := by
  have hI := tendsto_inv_atTop_zero.comp q39
  have h := (hI.add ((hI.pow 2).const_mul (2 : ℝ))).const_mul (24 : ℝ)
  norm_num at h
  refine h.congr' ?_
  filter_upwards [q39.eventually (eventually_gt_atTop (0 : ℝ))] with z hz
  change 24 * ((q82 z)⁻¹ + 2 * ((q82 z)^2)⁻¹) = _
  field_simp [hz.ne']

private theorem q64 :
    Tendsto (fun z : ℕ × ℕ => (rank z : ℝ) / (q82 z)^2) q88 (𝓝 (Real.pi / 8)) := by
  have hNeg := q12.neg
  simp only [neg_zero] at hNeg
  have hE : Tendsto (fun z : ℕ × ℕ => (8 * (rank z : ℝ) - q68 (q82 z)) / (q82 z)^2)
      q88 (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hNeg q12
      (Eventually.of_forall (fun z => ?_)) (Eventually.of_forall (fun z => ?_))
    · rw [← neg_div]
      exact div_le_div_of_nonneg_right (abs_le.mp (q63 z)).1 (sq_nonneg _)
    · exact div_le_div_of_nonneg_right (abs_le.mp (q63 z)).2 (sq_nonneg _)
  have h := ((q55.comp q39).add hE).div_const (8 : ℝ)
  rw [add_zero] at h
  refine h.congr (fun z => ?_)
  change ((q68 (q82 z) : ℝ) / (q82 z)^2 +
    (8 * (rank z : ℝ) - q68 (q82 z)) / (q82 z)^2) / 8 = _
  ring

private theorem q52 :
    Tendsto (fun z : ℕ × ℕ => (visible z : ℝ) / (48 * (rank z : ℝ) / Real.pi^2)) q88 (𝓝 1) := by
  have hh := (q64.const_mul (48 : ℝ)).div_const (Real.pi^2)
  have he : 48 * (Real.pi / 8) / Real.pi^2 = 6 / Real.pi := by
    field_simp [Real.pi_ne_zero]
    norm_num
  rw [he] at hh
  have hne : ((6 : ℝ) / Real.pi) ≠ 0 := div_ne_zero (by norm_num) Real.pi_ne_zero
  have h := q32.div hh hne
  rw [div_self hne] at h
  refine h.congr' ?_
  filter_upwards [q39.eventually (eventually_gt_atTop (0 : ℝ))] with z hz
  change ((visible z : ℝ) / (q82 z)^2) / (48 * ((rank z : ℝ) / (q82 z)^2) / Real.pi^2) = _
  rw [show 48 * ((rank z : ℝ) / (q82 z)^2) / Real.pi^2 =
      (48 * (rank z : ℝ) / Real.pi^2) / (q82 z)^2 by ring]
  exact div_div_div_cancel_right₀ (pow_ne_zero _ hz.ne') _ _

private theorem q78 (z : ℕ × ℕ) : rank z ≤ (normSq z + 1)^2 := by
  have h := Finset.card_filter_le (Finset.range (normSq z + 1) ×ˢ Finset.range (normSq z + 1))
    (fun w : ℕ × ℕ => 0 < w.1 ∧ w.2 ≤ w.1 ∧
      (normSq w < normSq z ∨ normSq w = normSq z ∧ w.2 ≤ z.2))
  simpa [rank, pow_two] using h

end OMA.S_oeis_a401897.Proof

open OMA.S_oeis_a401897.Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a401897.main := by
  intro ε hε
  have h := Metric.tendsto_nhds.mp q52 ε hε
  change (∀ᶠ z in Filter.comap q82 atTop,
    dist ((visible z : ℝ) / (48 * (rank z : ℝ) / Real.pi^2)) 1 < ε) at h
  rw [Filter.eventually_comap] at h
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp h
  let N : ℕ := (⌈R⌉₊ ^ 2 + 1)^2 + 1
  refine ⟨N, ?_⟩
  intro z _ hz
  have hRad : R ≤ q82 z := by
    by_contra! hLt
    have hh : q82 z ≤ (⌈R⌉₊ : ℝ) := hLt.le.trans (Nat.le_ceil _)
    have hqR : (normSq z : ℝ) ≤ (⌈R⌉₊ : ℝ)^2 := by
      rw [← q69]
      gcongr
      exact q30 z
    have hq : normSq z ≤ ⌈R⌉₊ ^ 2 := by exact_mod_cast hqR
    have hB : rank z ≤ (⌈R⌉₊ ^ 2 + 1)^2 := (q78 z).trans (Nat.pow_le_pow_left (Nat.succ_le_succ hq) 2)
    exact (Nat.not_succ_le_self _) (hz.trans hB)
  simpa [Real.dist_eq] using hR (q82 z) hRad z rfl
