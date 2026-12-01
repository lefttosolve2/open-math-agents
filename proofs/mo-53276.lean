import OMAStatements.S_mo_53276
import Mathlib

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace OMA.P_mo_53276

open OMA.S_mo_53276

def val (b : Bool) : ℝ := if b then 1 else 0

lemma val_not (b : Bool) : val (!b) = 1 - val b := by cases b <;> simp [val]

lemma val_meas : Measurable val := measurable_of_countable _

lemma coin_prob (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : IsProbabilityMeasure (coin p) := by
  constructor
  simp only [coin, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add h0 (by linarith)]
  simp

lemma coin_integral (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : ∫ b, val b ∂(coin p) = 1 - p := by
  unfold coin
  haveI : IsFiniteMeasure (ENNReal.ofReal p • Measure.dirac false) := ⟨by simp⟩
  haveI : IsFiniteMeasure (ENNReal.ofReal (1 - p) • Measure.dirac true) := ⟨by simp⟩
  rw [integral_add_measure (Integrable.of_finite) (Integrable.of_finite),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  have : (0 : ℝ) ≤ 1 - p := by linarith
  simp [val, ENNReal.toReal_ofReal this]

noncomputable def avg (n : ℕ) (x : ℤ → Bool) : ℝ := (n : ℝ)⁻¹ * ∑ i ∈ range n, val (x i)

def shiftBy (k : ℤ) (x : ℤ → Bool) : ℤ → Bool := fun i => x (i + k)

def Gset (p : ℝ) : Set (ℤ → Bool) := {x | Tendsto (fun n => avg n x) atTop (𝓝 (1 - p))}

lemma avg_meas (n : ℕ) : Measurable (avg n) := by
  unfold avg
  exact (Finset.measurable_sum _ fun i _ => val_meas.comp (measurable_pi_apply _)).const_mul _

lemma Gset_meas (p : ℝ) : MeasurableSet (Gset p) :=
  measurableSet_tendsto (𝓝 (1 - p)) avg_meas

lemma shiftBy_meas (k : ℤ) : Measurable (shiftBy k) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply _

lemma slln (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (k : ℤ) :
    ∀ᵐ x ∂bern p, shiftBy k x ∈ Gset p := by
  haveI := coin_prob p h0 h1
  have hind : iIndepFun (fun (i : ℤ) (ω : ℤ → Bool) => val (ω i)) (bern p) :=
    iIndepFun_infinitePi (P := fun _ : ℤ => coin p) (X := fun _ => val) (fun _ => val_meas)
  set X : ℕ → (ℤ → Bool) → ℝ := fun i ω => val (ω ((i : ℤ) + k)) with hX
  have hXm : ∀ i, Measurable (X i) := fun i => val_meas.comp (measurable_pi_apply _)
  have hmap : ∀ i, Measure.map (X i) (bern p) = Measure.map val (coin p) := by
    intro i
    have : X i = val ∘ fun ω : ℤ → Bool => ω ((i : ℤ) + k) := rfl
    rw [this, ← Measure.map_map val_meas (measurable_pi_apply _), bern,
      Measure.infinitePi_map_eval]
  have hint : Integrable (X 0) (bern p) := by
    haveI : IsProbabilityMeasure (bern p) := by unfold bern; infer_instance
    refine (integrable_const (1 : ℝ)).mono' (hXm 0).aestronglyMeasurable ?_
    exact Eventually.of_forall fun ω => by
      simp only [hX, val]; split_ifs <;> simp
  have hindep : Pairwise (Function.onFun (· ⟂ᵢ[bern p] ·) X) := by
    intro i j hij
    have hij' : ((i : ℤ) + k) ≠ ((j : ℤ) + k) := by
      intro h; apply hij; exact_mod_cast add_right_cancel h
    exact hind.indepFun hij'
  have hident : ∀ i, IdentDistrib (X i) (X 0) (bern p) (bern p) := fun i =>
    ⟨(hXm i).aemeasurable, (hXm 0).aemeasurable, by rw [hmap i, hmap 0]⟩
  have hmean : (bern p)[X 0] = 1 - p := by
    have h := integral_map (μ := bern p)
      (measurable_pi_apply (((0 : ℕ) : ℤ) + k)).aemeasurable (f := val)
      val_meas.aestronglyMeasurable
    show ∫ ω, val (ω (((0 : ℕ) : ℤ) + k)) ∂(bern p) = 1 - p
    rw [← h, bern, Measure.infinitePi_map_eval, coin_integral p h0 h1]
  have := strong_law_ae X hint hindep hident
  rw [hmean] at this
  filter_upwards [this] with ω hω
  show Tendsto (fun n => avg n (shiftBy k ω)) atTop (𝓝 (1 - p))
  convert hω using 2 with n
  simp [avg, shiftBy, hX, smul_eq_mul]

lemma avg_flip (x : ℤ → Bool) (n : ℕ) (hn : 1 ≤ n) : avg n (OMA.S_mo_53276.flip x) = 1 - avg n x := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp only [avg, OMA.S_mo_53276.flip, val_not, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one]
  field_simp

lemma flip_flip (x : ℤ → Bool) : OMA.S_mo_53276.flip (OMA.S_mo_53276.flip x) = x := by
  funext i; simp [OMA.S_mo_53276.flip]

lemma not_both (p : ℝ) (hp : p ≠ 1/2) (x : ℤ → Bool) (hx : x ∈ Gset p) : OMA.S_mo_53276.flip x ∉ Gset p := by
  intro hf
  have h1 : Tendsto (fun n => avg n (OMA.S_mo_53276.flip x)) atTop (𝓝 (1 - (1 - p))) := by
    have : Tendsto (fun n => 1 - avg n x) atTop (𝓝 (1 - (1 - p))) :=
      tendsto_const_nhds.sub hx
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (avg_flip x n hn).symm
  have := tendsto_nhds_unique h1 hf
  apply hp
  linarith

def G' (p : ℝ) : Set (ℤ → Bool) := {x | ∀ k, shiftBy k x ∈ Gset p}

lemma G'_meas (p : ℝ) : MeasurableSet (G' p) := by
  have : G' p = ⋂ k, shiftBy k ⁻¹' Gset p := by ext x; simp [G']
  rw [this]
  exact MeasurableSet.iInter fun k => shiftBy_meas k (Gset_meas p)

lemma flip_meas : Measurable OMA.S_mo_53276.flip := measurable_pi_lambda _ fun i => measurable_of_countable _ |>.comp (measurable_pi_apply i)

lemma shiftBy_flip (k : ℤ) (x : ℤ → Bool) : shiftBy k (OMA.S_mo_53276.flip x) = OMA.S_mo_53276.flip (shiftBy k x) := rfl

lemma shift_flip (x : ℤ → Bool) : shift (OMA.S_mo_53276.flip x) = OMA.S_mo_53276.flip (shift x) := rfl

lemma shiftBy_shift (k : ℤ) (x : ℤ → Bool) : shiftBy k (shift x) = shiftBy (k + 1) x := by
  funext i; simp [shiftBy, shift, add_assoc]

lemma G'_shift (p : ℝ) (x : ℤ → Bool) : shift x ∈ G' p ↔ x ∈ G' p := by
  constructor
  · intro h k
    have := h (k - 1)
    rw [shiftBy_shift, sub_add_cancel] at this
    exact this
  · intro h k
    rw [shiftBy_shift]
    exact h (k + 1)

lemma G'_flip (p : ℝ) (hp : p ≠ 1/2) (x : ℤ → Bool) (hx : x ∈ G' p) : OMA.S_mo_53276.flip x ∉ G' p := by
  intro hf
  have h0 := hx 0
  have h1 := hf 0
  rw [shiftBy_flip] at h1
  exact not_both p hp _ h0 h1

lemma G'_ae (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : ∀ᵐ x ∂bern p, x ∈ G' p := by
  have : ∀ᵐ x ∂bern p, ∀ k, shiftBy k x ∈ Gset p := ae_all_iff.mpr fun k => slln p h0 h1 k
  exact this

end OMA.P_mo_53276

open OMA.P_mo_53276 OMA.S_mo_53276 in

theorem OMA.solution : type_of% @OMA.S_mo_53276.main := by
  intro p h0 h1 hp
  classical
  let ψ : (ℤ → Bool) → (ℤ → Bool) := fun x => if OMA.S_mo_53276.flip x ∈ G' p then OMA.S_mo_53276.flip x else x
  have hψG : ∀ x ∈ G' p, ψ x = x := by
    intro x hx
    simp only [ψ, if_neg (G'_flip p hp x hx)]
  have hae := G'_ae p h0 h1
  refine ⟨ψ, ?_, ?_, ?_, ?_, ?_⟩
  · exact Measurable.ite (flip_meas (G'_meas p)) flip_meas measurable_id
  · intro x
    show (if OMA.S_mo_53276.flip (shift x) ∈ G' p then OMA.S_mo_53276.flip (shift x) else shift x) =
      shift (if OMA.S_mo_53276.flip x ∈ G' p then OMA.S_mo_53276.flip x else x)
    rw [← shift_flip, G'_shift]
    split_ifs <;> rfl
  · have : ψ =ᵐ[bern p] id := by
      filter_upwards [hae] with x hx
      exact hψG x hx
    rw [Measure.map_congr this, Measure.map_id]
  · filter_upwards [hae] with x hx
    refine ⟨0, 0, le_refl _, ?_⟩
    filter_upwards [hae] with x' hx' hagree
    rw [hψG x' hx', hψG x hx]
    exact hagree 0 (le_refl _) (le_refl _)
  · filter_upwards [hae] with x hx
    rw [hψG x hx]
    show x = if OMA.S_mo_53276.flip (OMA.S_mo_53276.flip x) ∈ G' p then OMA.S_mo_53276.flip (OMA.S_mo_53276.flip x) else OMA.S_mo_53276.flip x
    rw [OMA.P_mo_53276.flip_flip, if_pos hx]
