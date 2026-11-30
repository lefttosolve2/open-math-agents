import OMAStatements.S_mo_355861
import Mathlib

namespace OMA.P355861

open MeasureTheory OMA.S_mo_355861

/-- The half-open unit square centred at the lattice point `p`, as a subset of the plane `ℂ`. -/
def sq (p : ℤ × ℤ) : Set ℂ :=
  Complex.measurableEquivRealProd ⁻¹'
    (Set.Ico ((p.1 : ℝ) - 1 / 2) ((p.1 : ℝ) + 1 / 2) ×ˢ Set.Ico ((p.2 : ℝ) - 1 / 2) ((p.2 : ℝ) + 1 / 2))

theorem mem_sq (p : ℤ × ℤ) (z : ℂ) : z ∈ sq p ↔
    (((p.1 : ℝ) - 1 / 2 ≤ z.re ∧ z.re < (p.1 : ℝ) + 1 / 2) ∧
      ((p.2 : ℝ) - 1 / 2 ≤ z.im ∧ z.im < (p.2 : ℝ) + 1 / 2)) := by
  rfl

theorem meas_sq (p : ℤ × ℤ) : MeasurableSet (sq p) :=
  (measurableSet_Ico.prod measurableSet_Ico).preimage Complex.measurableEquivRealProd.measurable

theorem vol_sq (p : ℤ × ℤ) : volume (sq p) = 1 := by
  rw [sq, Complex.volume_preserving_equiv_real_prod.measure_preimage
      (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
  have h1 : (p.1 : ℝ) + 1 / 2 - ((p.1 : ℝ) - 1 / 2) = 1 := by ring
  have h2 : (p.2 : ℝ) + 1 / 2 - ((p.2 : ℝ) - 1 / 2) = 1 := by ring
  rw [h1, h2, ENNReal.ofReal_one, one_mul]

theorem floor_of_mem (a : ℝ) (k : ℤ) (h1 : (k : ℝ) - 1 / 2 ≤ a) (h2 : a < k + 1 / 2) :
    ⌊a + 1 / 2⌋ = k := by
  rw [Int.floor_eq_iff]
  constructor <;> linarith

theorem disj (s : Finset (ℤ × ℤ)) : Set.PairwiseDisjoint (↑s) sq := by
  intro p _ q _ hpq
  show Disjoint (sq p) (sq q)
  rw [Set.disjoint_left]
  intro z hzp hzq
  rw [mem_sq] at hzp hzq
  apply hpq
  have e1 := (floor_of_mem _ _ hzp.1.1 hzp.1.2).symm.trans (floor_of_mem _ _ hzq.1.1 hzq.1.2)
  have e2 := (floor_of_mem _ _ hzp.2.1 hzp.2.2).symm.trans (floor_of_mem _ _ hzq.2.1 hzq.2.2)
  exact Prod.ext e1 e2

theorem nsq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- The lattice point `p` as a complex number. -/
def pt (p : ℤ × ℤ) : ℂ := ⟨p.1, p.2⟩

theorem near (p : ℤ × ℤ) (z : ℂ) (h : z ∈ sq p) : ‖z - pt p‖ < 1 := by
  rw [mem_sq] at h
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := h
  have hs : ‖z - pt p‖ ^ 2 < 1 := by
    rw [nsq]
    simp only [Complex.sub_re, Complex.sub_im, pt]
    nlinarith
  nlinarith [norm_nonneg (z - pt p)]

theorem norm_pt (p : ℤ × ℤ) : ‖pt p‖ ^ 2 = (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
  rw [nsq]
  rfl

/-- The finset counted by `latticeCount`. -/
noncomputable def A (R : ℝ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-⌈R⌉) ⌈R⌉ ×ˢ Finset.Icc (-⌈R⌉) ⌈R⌉).filter
    (fun p : ℤ × ℤ => (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ R ^ 2)

theorem vol_union (R : ℝ) : volume (⋃ p ∈ A R, sq p) = ((A R).card : ENNReal) := by
  rw [measure_biUnion_finset (disj (A R)) (fun p _ => meas_sq p)]
  simp [vol_sq]

theorem vol_ball (r : ℝ) (hr : 0 ≤ r) :
    volume (Metric.ball (0 : ℂ) r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [Complex.volume_ball, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_coe_nnreal,
    NNReal.coe_real_pi, ← ENNReal.ofReal_mul (by positivity), mul_comm]

theorem upper (R : ℝ) (hR : 0 ≤ R) : ((A R).card : ℝ) ≤ Real.pi * (R + 1) ^ 2 := by
  have hsub : (⋃ p ∈ A R, sq p) ⊆ Metric.ball (0 : ℂ) (R + 1) := by
    intro z hz
    simp only [Set.mem_iUnion] at hz
    obtain ⟨p, hp, hzp⟩ := hz
    rw [A, Finset.mem_filter] at hp
    rw [Metric.mem_ball, dist_zero_right]
    have hw : ‖pt p‖ ≤ R := by
      have h2 : ‖pt p‖ ^ 2 ≤ R ^ 2 := by rw [norm_pt]; exact hp.2
      nlinarith [norm_nonneg (pt p)]
    have hd := near p z hzp
    calc ‖z‖ = ‖pt p + (z - pt p)‖ := by rw [add_sub_cancel]
      _ ≤ ‖pt p‖ + ‖z - pt p‖ := norm_add_le _ _
      _ < R + 1 := by linarith
  have hm := measure_mono (μ := volume) hsub
  rw [vol_union, vol_ball _ (by linarith), ← ENNReal.ofReal_natCast,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hm
  exact hm

theorem lower (R : ℝ) (hR : 1 ≤ R) : Real.pi * (R - 1) ^ 2 ≤ ((A R).card : ℝ) := by
  have hsub : Metric.ball (0 : ℂ) (R - 1) ⊆ (⋃ p ∈ A R, sq p) := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    simp only [Set.mem_iUnion]
    let p : ℤ × ℤ := (⌊z.re + 1 / 2⌋, ⌊z.im + 1 / 2⌋)
    have hzp : z ∈ sq p := by
      rw [mem_sq]
      have a1 := Int.floor_le (z.re + 1 / 2)
      have a2 := Int.lt_floor_add_one (z.re + 1 / 2)
      have b1 := Int.floor_le (z.im + 1 / 2)
      have b2 := Int.lt_floor_add_one (z.im + 1 / 2)
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [p] <;> linarith
    have hd := near p z hzp
    have hw : ‖pt p‖ < R := by
      calc ‖pt p‖ = ‖z - (z - pt p)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖z‖ + ‖z - pt p‖ := norm_sub_le _ _
        _ < R := by linarith
    have hw2 : (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ R ^ 2 := by
      rw [← norm_pt]
      nlinarith [norm_nonneg (pt p)]
    have hc : R ≤ (⌈R⌉ : ℝ) := Int.le_ceil R
    have h1a : (p.1 : ℝ) ≤ ⌈R⌉ := by nlinarith [sq_nonneg (p.2 : ℝ)]
    have h1b : -(⌈R⌉ : ℝ) ≤ p.1 := by nlinarith [sq_nonneg (p.2 : ℝ)]
    have h2a : (p.2 : ℝ) ≤ ⌈R⌉ := by nlinarith [sq_nonneg (p.1 : ℝ)]
    have h2b : -(⌈R⌉ : ℝ) ≤ p.2 := by nlinarith [sq_nonneg (p.1 : ℝ)]
    refine ⟨p, ?_, hzp⟩
    rw [A, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, hw2⟩
    · exact_mod_cast h1b
    · exact_mod_cast h1a
    · exact_mod_cast h2b
    · exact_mod_cast h2a
  have hm := measure_mono (μ := volume) hsub
  rw [vol_union, vol_ball _ (by linarith), ← ENNReal.ofReal_natCast,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hm
  exact hm

end OMA.P355861

open OMA.S_mo_355861 OMA.P355861 in
theorem OMA.solution : type_of% @OMA.S_mo_355861.main := by
  refine ⟨10, fun R hR => ?_⟩
  have hu := upper R (by linarith)
  have hl := lower R hR
  have hc : latticeCount R = (A R).card := rfl
  rw [hc]
  have hpi := Real.pi_gt_three
  have hpi2 := Real.pi_lt_d2
  rw [abs_le]
  constructor <;> nlinarith
