import OMAStatements.S_mo_229693
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecificLimits.Basic

open Filter MeasureTheory Set OMA.S_mo_229693
open scoped Topology ENNReal

private theorem improper {E : Type} [MetricSpace E] [CompleteSpace E]
    (I : ℕ → E) (V : ℕ → ℝ)
    (iso : ∀ m n, m ≤ n → dist (I m) (I n)^2 = V n - V m) :
    (∃ L, Tendsto I atTop (𝓝 L)) ↔ BddAbove (range V) := by
  constructor
  · rintro ⟨L,hL⟩
    have H : Tendsto V atTop (𝓝 (dist (I 0) L ^ 2 + V 0)) := by
      apply (((tendsto_const_nhds (x := I 0)).dist hL).pow 2 |>.add_const (V 0)).congr
      intro n
      simp only [iso 0 n (Nat.zero_le n),sub_add_cancel]
    exact H.bddAbove_range
  · intro hb
    have mono : Monotone V := by
      intro i j ij
      exact sub_nonneg.mp ((iso i j ij) ▸ sq_nonneg _)
    have hv := tendsto_atTop_ciSup mono hb
    apply cauchySeq_tendsto_of_complete
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hv.cauchySeq (ε^2) (by positivity)
    refine ⟨N,fun m hm n hn => ?_⟩
    have h := hN m hm n hn
    rw [Real.dist_eq, abs_lt] at h
    apply (sq_lt_sq₀ dist_nonneg hε.le).mp
    rcases le_total m n with he|he
    · rw [iso m n he]; linarith
    · rw [dist_comm,iso n m he]; linarith

private theorem boundedMeans {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hi : ∀ n, Measurable (Z n) ∧ Integrable (Z n) P ∧ Integrable (fun ω => (Z n ω)^2) P)
    (hs : ∀ n, (∫ ω, (Z n ω)^2 ∂P) ≤ a * (∫ ω, Z n ω ∂P)^2 + b)
    (ht : upperTight P Z) : ∃ B : ℝ, 0 ≤ B ∧ ∀ n, (∫ ω, Z n ω ∂P) ≤ B := by
  let A := a + b
  have ha' : 0 < A := add_pos_of_pos_of_nonneg ha hb
  obtain ⟨K,hK,tail⟩ := ht (1 / (4*A)) (by positivity)
  refine ⟨max 1 (2*K), zero_le_one.trans (le_max_left _ _),fun n => ?_⟩
  let m := ∫ ω, Z n ω ∂P
  change m ≤ _
  by_cases small : m ≤ 1
  · exact small.trans (le_max_left _ _)
  have big := lt_of_not_ge small
  have hm : 0 < m := zero_lt_one.trans big
  have moment : (∫ ω, (Z n ω)^2 ∂P) ≤ A*m^2 := by
    refine (hs n).trans ?_
    change a*m^2 + b ≤ (a+b)*m^2
    nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ m^2 by nlinarith) hb]
  let S := {ω | K < Z n ω}
  have hS : MeasurableSet S := measurableSet_lt measurable_const (hi n).1
  let L := A*m
  have hL : 0 < L := mul_pos ha' hm
  let R := S.indicator (fun _ => L)
  have hR : Integrable R P := (integrable_const L).indicator hS
  have point (ω : Ω) : Z n ω ≤ K + (Z n ω)^2/(4*L) + R ω := by
    by_cases hw : ω ∈ S
    · have eq : R ω = L := indicator_of_mem hw _
      rw [eq]
      have h : Z n ω - L ≤ (Z n ω)^2/(4*L) :=
        (le_div_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg (Z n ω - 2*L)])
      linarith
    · have eq : R ω = 0 := indicator_of_notMem hw _
      have h := le_of_not_gt (show ¬ K < Z n ω from hw)
      rw [eq,add_zero]
      exact h.trans (le_add_of_nonneg_right (by positivity))
  have hd : Integrable (fun ω => (Z n ω)^2 / (4*L)) P := (hi n).2.2.div_const _
  have mid := integral_mono (hi n).2.1 (((integrable_const K).add hd).add hR) point
  have meanR : (∫ ω, R ω ∂P) ≤ m/4 := by
    unfold R
    rw [integral_indicator_const _ hS,smul_eq_mul]
    apply (mul_le_mul_of_nonneg_right (tail n) hL.le).trans
    unfold L
    exact le_of_eq (by field_simp)
  have frac : (∫ ω, (Z n ω)^2 ∂P) / (4*L) ≤ m/4 := by
    apply (div_le_iff₀ (by positivity)).mpr
    unfold L
    linarith
  change (∫ ω, Z n ω ∂P) ≤ ∫ ω, K + (Z n ω)^2 / (4*L) + R ω ∂P at mid
  have hiK : Integrable (fun ω => K + (Z n ω)^2/(4*L)) P := (integrable_const K).add hd
  rw [integral_add hiK hR,integral_add (integrable_const K) hd,
    integral_div] at mid
  simp only [integral_const,probReal_univ,one_smul] at mid
  exact le_trans (show m ≤ 2*K by unfold m at *; linarith) (le_max_right _ _)

theorem OMA.solution : type_of% @OMA.S_mo_229693.main := by
  intro Ω _ P _ I V iso
  refine ⟨improper I V iso, ?_⟩
  intro g d Q Y C hc deriv md energy hQ hY sqQ sqY pos var tightQ tightY
  obtain ⟨B,hB,bnd⟩ := boundedMeans (a := 3) (b := 0) (by positivity) le_rfl hQ
    (by simpa using sqQ) tightQ
  obtain ⟨D,_,bnd'⟩ := boundedMeans hc (mul_nonneg hc.le hB) hY
    (fun n => (sqY n).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (bnd n) hc.le))) tightY
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  let F := fun (n : ℕ) (x : ℝ) => ENNReal.ofReal ((meshSlope g n x)^2)
  have bd (n : ℕ) : (∫⁻ x, F n x ∂ν) ≤ ENNReal.ofReal (C * D^2) := by
    unfold F ν
    rw [← ofReal_integral_eq_lintegral_ofReal (energy n) (Eventually.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal ((var n).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pos n) (bnd' n) 2) hc.le))
  have pt : ∀ᵐ x ∂ν, ENNReal.ofReal ((d x)^2) = liminf (fun n => F n x) atTop := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with x hx
    have seq : Tendsto (fun n : ℕ => x + 1 / ((n : ℝ)+1)) atTop (𝓝[≠] x) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add x
      · exact Eventually.of_forall fun n => ne_of_gt (lt_add_of_pos_right _ (by positivity))
    exact (ENNReal.tendsto_ofReal (((deriv x hx).tendsto_slope.comp seq).pow 2)).liminf_eq.symm
  have meas (n : ℕ) : AEMeasurable (F n) ν :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable (energy n).aemeasurable
  refine ⟨(md.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => sq_nonneg (d x))]
  rw [lintegral_congr_ae pt]
  exact ((lintegral_liminf_le' meas).trans (liminf_le_of_frequently_le'
    (Eventually.of_forall bd).frequently)).trans_lt ENNReal.ofReal_lt_top
