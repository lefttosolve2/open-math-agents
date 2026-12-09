import OMAStatements.S_mo_432716

/-! Joint-uniform disjoint-window inspection. The claimed maximum fails for three windows and one inspection point.
Source: https://mathoverflow.net/questions/432716
Statement credit: davidNbreslauer (PR #159018). Proof credit: @thomasharvey94. -/


open Set MeasureTheory OMA.S_mo_432716

namespace InspectionPacking

theorem placements_measurable {k : ℕ} (L : Fin k → ℝ) :
    MeasurableSet (placements L) := by
  have ev (i : Fin k) : Measurable (fun x : Starts k => x i) := measurable_pi_apply i
  unfold placements
  simp only [ofPred_and, ofPred_forall, ofPred_or]
  refine MeasurableSet.inter (.iInter fun i => ?_) (.iInter fun i => .iInter fun j => .iInter fun _ => ?_)
  · exact (measurableSet_le measurable_const (ev i)).inter
      (measurableSet_le ((ev i).add_const (L i)) measurable_const)
  · exact (measurableSet_lt ((ev i).add_const (L i)) (ev j)).union
      (measurableSet_lt ((ev j).add_const (L j)) (ev i))

theorem miss_measurable {k n : ℕ} (L : Fin k → ℝ) (P : Fin n → ℝ) (i : Fin k) :
    MeasurableSet (miss L P i) := by
  have ev (i : Fin k) : Measurable (fun x : Starts k => x i) := measurable_pi_apply i
  change MeasurableSet {x : Starts k | ∀ j, ¬ (x i ≤ P j ∧ P j ≤ x i + L i)}
  simp only [ofPred_forall]
  apply MeasurableSet.iInter
  intro j
  exact ((measurableSet_le (ev i) measurable_const).inter
    (measurableSet_le measurable_const ((ev i).add_const (L i)))).compl

theorem placements_finite {k : ℕ} (L : Fin k → ℝ) (hL : ∀ i, 0 ≤ L i) :
    volume (placements L) ≠ ⊤ := by
  have h : placements L ⊆ Icc (fun _ => (0 : ℝ)) (fun _ => 1) := by
    intro x hx
    exact ⟨fun i => (hx.1 i).1, fun i => (le_add_of_nonneg_right (hL i)).trans (hx.1 i).2⟩
  exact (lt_of_le_of_lt (measure_mono h) isCompact_Icc.measure_lt_top).ne

theorem equal_positive (l : ℝ) (hslack : 3*l < 1) :
    0 < volume (placements (fun _ : Fin 3 => l)) := by
  let a : Fin 3 → ℝ := fun i => (i.val : ℝ)/3
  let b : Fin 3 → ℝ := fun i => ((i.val : ℝ)+1)/3-l
  let box : Set (Starts 3) := pi univ fun i => Ioo (a i) (b i)
  have hbox : 0 < volume box := by
    change 0 < volume (pi univ fun i => Ioo (a i) (b i))
    rw [Real.volume_pi_Ioo]
    apply pos_iff_ne_zero.mpr
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply ne_of_gt
    apply ENNReal.ofReal_pos.mpr
    dsimp [a, b]
    linarith
  apply lt_of_lt_of_le hbox
  apply measure_mono
  intro x hx
  have hm (i : Fin 3) : (i.val : ℝ)/3 < x i ∧ x i < ((i.val : ℝ)+1)/3-l :=
    hx i (mem_univ _)
  have hord (i j : Fin 3) (hij : i < j) : x i + l < x j := by
    have hnat : i.val + 1 ≤ j.val := hij
    have hreal : (i.val : ℝ)+1 ≤ (j.val : ℝ) := by exact_mod_cast hnat
    linarith [(hm i).2, (hm j).1]
  constructor
  · intro i
    have hnat : i.val ≤ 2 := by omega
    have hreal : (i.val : ℝ) ≤ 2 := by exact_mod_cast hnat
    have hzero : (0 : ℝ) ≤ i.val := by positivity
    constructor <;> linarith [(hm i).1, (hm i).2]
  · intro i j hij
    exact (lt_or_gt_of_ne hij).imp (hord i j) (hord j i)

theorem equal_probability (l : ℝ) (hl : 0 < l) (hslack : 3*l < 1) :
    IsProbabilityMeasure (rodLaw (fun _ : Fin 3 => l)) :=
  ProbabilityTheory.cond_isProbabilityMeasure_of_finite (equal_positive l hslack).ne'
    (placements_finite _ (fun _ => hl.le))

private theorem miss_or_miss (L : Fin 3 → ℝ) (P : Fin 1 → ℝ) {x : Starts 3}
    (hx : x ∈ placements L) {i j : Fin 3} (hij : i ≠ j) :
    x ∈ miss L P i ∨ x ∈ miss L P j := by
  by_contra! h
  have hit (r : Fin 3) (hr : x ∉ miss L P r) : P 0 ∈ Icc (x r) (x r+L r) := by
    by_contra hn
    apply hr
    intro t
    simpa only [Subsingleton.elim t (0 : Fin 1)] using hn
  have hi := hit i h.1
  have hj := hit j h.2
  rcases hx.2 i j hij with hij' | hji'
  · linarith [hi.2, hj.1]
  · linarith [hj.2, hi.1]

theorem equal_lower (l : ℝ) (hl : 0 < l) (hslack : 3*l < 1) :
    2*l ≤ game 1 (fun _ : Fin 3 => l) := by
  classical
  let L : Fin 3 → ℝ := fun _ => l
  let μ := rodLaw L
  let _ : IsProbabilityMeasure μ := equal_probability l hl hslack
  apply le_csInf
  · let P : Fin 1 → ℝ := fun _ => 0
    exact ⟨score μ L P, P, ⟨fun _ => ⟨le_rfl, zero_le_one⟩, fun i j _ => Subsingleton.elim i j⟩, rfl⟩
  · rintro _ ⟨P, _, rfl⟩
    let f : Fin 3 → Starts 3 → ℝ := fun i => (miss L P i).indicator 1
    have hf (i : Fin 3) : Integrable (f i) μ :=
      (integrable_const (1 : ℝ)).indicator (miss_measurable L P i)
    have hpoint : ∀ᵐ x ∂μ, (2 : ℝ) ≤ ∑ i, f i x := by
      filter_upwards [ProbabilityTheory.ae_cond_mem (μ := volume) (placements_measurable L)] with x hx
      have h01 := miss_or_miss L P hx (show (0 : Fin 3) ≠ 1 by decide)
      have h02 := miss_or_miss L P hx (show (0 : Fin 3) ≠ 2 by decide)
      have h12 := miss_or_miss L P hx (show (1 : Fin 3) ≠ 2 by decide)
      rw [Fin.sum_univ_three]
      by_cases h0 : x ∈ miss L P 0 <;> by_cases h1 : x ∈ miss L P 1 <;> by_cases h2 : x ∈ miss L P 2 <;>
        simp_all [f, indicator_of_mem, indicator_of_notMem] <;> norm_num
    have hi := integral_mono_ae (integrable_const (2 : ℝ)) (integrable_finsetSum _ (fun i _ => hf i)) hpoint
    rw [integral_finsetSum _ (fun i _ => hf i)] at hi
    have heq (i : Fin 3) : (∫ x, f i x ∂μ) = μ.real (miss L P i) :=
      integral_indicator_one (miss_measurable L P i)
    have hμone : μ.real univ = 1 := by simp [measureReal_def]
    simp only [heq, integral_const, hμone, one_smul] at hi
    change 2*l ≤ ∑ i, l * μ.real (miss L P i)
    rw [← Finset.mul_sum, mul_comm 2 l]
    exact mul_le_mul_of_nonneg_left hi hl.le

end InspectionPacking

/-! One uniform inspection point misses any contained interval of length l
with probability 1-l, independently of the joint law of the window positions. -/
open Set MeasureTheory OMA.S_mo_432716
open scoped BigOperators
noncomputable section
namespace InspectionAverage

def scan : Measure ℝ := volume.restrict (Icc (0:ℝ) 1)
instance : IsProbabilityMeasure scan := ⟨by simp [scan, Real.volume_Icc]⟩

private def missed {k : ℕ} (L : Fin k → ℝ) (i : Fin k) :
    Set (ℝ × Starts k) := {z | z.1 ∉ Icc (z.2 i) (z.2 i + L i)}

private theorem mMissed {k : ℕ} (L : Fin k → ℝ) (i : Fin k) :
    MeasurableSet (missed L i) := by
  change MeasurableSet {z : ℝ × Starts k | z.2 i ≤ z.1 ∧ z.1 ≤ z.2 i + L i}ᶜ
  apply MeasurableSet.compl
  have hi : Measurable (fun z : ℝ × Starts k => z.2 i) := (measurable_pi_apply i).comp measurable_snd
  exact (measurableSet_le hi measurable_fst).inter (measurableSet_le measurable_fst (hi.add_const _))

private def indicatorMiss {k : ℕ} (L : Fin k → ℝ) (i : Fin k) (p : ℝ) (x : Starts k) : ℝ :=
  (missed L i).indicator (fun _ => (1:ℝ)) (p,x)

private theorem mi {k : ℕ} (L : Fin k → ℝ) (i : Fin k) (μ : Measure (Starts k)) [IsFiniteMeasure μ] :
    Integrable (Function.uncurry (indicatorMiss L i)) (scan.prod μ) :=
  (integrable_const 1).indicator (mMissed L i)

private theorem row {k : ℕ} (L : Fin k → ℝ) (i : Fin k) (p : ℝ) (μ : Measure (Starts k)) :
    (∫ x, indicatorMiss L i p x ∂μ) = μ.real (miss L (fun _ : Fin 1 => p) i) := by
  let E := (fun x : Starts k => (p,x)) ⁻¹' missed L i
  have hE : MeasurableSet E := (mMissed L i).preimage (by fun_prop)
  have eq : E = miss L (fun _ : Fin 1 => p) i := by ext x; simp [E,missed,miss]
  rw [← eq, ← integral_indicator_one hE]
  rfl

private theorem col {k : ℕ} (L : Fin k → ℝ) (i : Fin k) (x : Starts k) (hx : x ∈ placements L)
    (hL : 0 ≤ L i) : (∫ p, indicatorMiss L i p x ∂scan) = 1 - L i := by
  let I := Icc (x i) (x i + L i)
  have hI : I ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc (hx.1 i).1 (hx.1 i).2
  have hi : MeasurableSet I := measurableSet_Icc
  calc
    _ = scan.real Iᶜ := integral_indicator_one hi.compl
    _ = 1 - scan.real I := by rw [measureReal_compl hi, probReal_univ]
    _ = 1 - L i := by
      rw [scan, measureReal_restrict_apply' measurableSet_Icc, inter_eq_left.mpr hI]
      dsimp [I]
      rw [Real.volume_real_Icc_of_le (by linarith)]
      ring

theorem upperMean {k : ℕ} (L : Fin k → ℝ) (μ : Measure (Starts k)) [IsZeroOrProbabilityMeasure μ]
    (hL : admissible L) (supported : ∀ᵐ x ∂μ, x ∈ placements L) :
    (∫ p, score μ L (fun _ : Fin 1 => p) ∂scan) ≤ ∑ i, L i * (1-L i) := by
  have hInt (i : Fin k) :
      Integrable (fun p => μ.real (miss L (fun _ : Fin 1 => p) i)) scan := by
    simpa only [Function.uncurry, ← row] using (mi L i μ).integral_prod_left
  have hlen (i : Fin k) : L i ≤ 1 := by
    exact (Finset.single_le_sum (f := L) (fun j _ => (hL.1 j).le) (Finset.mem_univ i)).trans hL.2.le
  simp only [score]
  rw [integral_finsetSum _ (fun i _ => (hInt i).const_mul _)]
  apply Finset.sum_le_sum
  intro i _
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (hL.1 i).le
  simp_rw [← row]
  rw [integral_integral_swap (mi L i μ)]
  have eq : (fun x => ∫ p, indicatorMiss L i p x ∂scan) =ᵐ[μ] fun _ => 1-L i := by
    filter_upwards [supported] with x hx
    exact col L i x hx (hL.1 i).le
  rw [integral_congr_ae eq, integral_const, smul_eq_mul]
  exact mul_le_of_le_one_left (sub_nonneg.mpr (hlen i)) measureReal_le_one

theorem score_integrable {k : ℕ} (L : Fin k → ℝ) (μ : Measure (Starts k)) [IsFiniteMeasure μ] :
    Integrable (fun p => score μ L (fun _ : Fin 1 => p)) scan := by
  apply integrable_finsetSum
  intro i _
  apply Integrable.const_mul
  simpa only [Function.uncurry, ← row] using (mi L i μ).integral_prod_left

end InspectionAverage
open Set MeasureTheory OMA.S_mo_432716
open scoped BigOperators
noncomputable section
namespace InspectionUpper

theorem upperThree (L : Fin 3 → ℝ) (hL : admissible L) : game 1 L < 2/3 := by
  let μ := rodLaw L
  haveI : IsZeroOrProbabilityMeasure μ := by
    dsimp [μ,rodLaw]; infer_instance
  have hp := InspectionPacking.placements_measurable L
  have hs : ∀ᵐ x ∂μ, x ∈ placements L := by
    rw [ae_iff]
    change (ProbabilityTheory.cond volume (placements L)) (placements L)ᶜ = 0
    rw [ProbabilityTheory.cond_apply hp]; simp
  have hlow : BddBelow {v : ℝ | ∃ P : Fin 1 → ℝ, allowed P ∧ v = score μ L P} := by
    refine ⟨0, ?_⟩
    rintro v ⟨P, _, rfl⟩
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hL.1 i).le measureReal_nonneg)
  have hpt {p : ℝ} (hin : p ∈ Icc (0:ℝ) 1) : game 1 L ≤ score μ L (fun _ : Fin 1 => p) := by
    apply csInf_le hlow
    exact ⟨_, ⟨fun _ => hin, fun i j _ => Subsingleton.elim i j⟩, rfl⟩
  have havg : game 1 L ≤ ∫ p, score μ L (fun _ : Fin 1 => p) ∂InspectionAverage.scan := by
    have ae : ∀ᵐ p ∂InspectionAverage.scan, p ∈ Icc (0:ℝ) 1 := ae_restrict_mem measurableSet_Icc
    simpa using integral_mono_ae (integrable_const (game 1 L))
      (InspectionAverage.score_integrable L μ) (ae.mono (fun _ hx => hpt hx))
  apply lt_of_le_of_lt (havg.trans (InspectionAverage.upperMean L μ hL hs))
  have hsum := hL.2
  simp only [Fin.sum_univ_three] at hsum ⊢
  nlinarith [sq_nonneg (L 0 - 1/3),sq_nonneg (L 1 - 1/3),sq_nonneg (L 2 - 1/3)]

end InspectionUpper

open OMA.S_mo_432716 Set
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_432716.main) := by
  intro hm
  obtain ⟨v, hv, hgreat⟩ := hm 3 1 (by norm_num) (by norm_num) 1 (by norm_num)
  obtain ⟨w, ⟨L, hL, hw⟩, hwv⟩ := hv
  have hvlt : v < 2/3 := by
    have h := InspectionUpper.upperThree L hL
    simpa [← hw, ← hwv] using h
  let l := (max 0 (v/2) + 1/3) / 2
  have hmpos : 0 ≤ max 0 (v/2) := le_max_left _ _
  have hmlt : max 0 (v/2) < 1/3 := max_lt (by norm_num) (by linarith)
  have hl : 0 < l := by dsimp [l]; linarith
  have hsl : 3*l < 1 := by dsimp [l]; linarith
  have hne : v < 2*l := by
    have h := le_max_right 0 (v/2); dsimp [l]; linarith
  let E : Fin 3 → ℝ := fun _ => l
  have hE : admissible E := ⟨fun _ => hl, by simpa [E] using hsl⟩
  have hmem : game 1 E ∈ physicalValues 3 1 1 := by
    exact ⟨_, ⟨E,hE,rfl⟩, one_mul _⟩
  exact (not_lt_of_ge (hgreat hmem)) (hne.trans_le (InspectionPacking.equal_lower l hl hsl))
