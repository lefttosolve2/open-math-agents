import OMAStatements.S_mo_338328
import Mathlib.Analysis.Real.Cardinality
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A bounded Borel counterexample for each parameter, by @rhys-3. -/

open Filter Set Polynomial
open scoped Topology IntermediateField

namespace OMA.MO338328

/-- Every element is a quotient of two rational polynomials evaluated at a. -/
private lemma field_countable (a : ℝ) : (ℚ⟮a⟯ : Set ℝ).Countable := by
  have : Countable (Polynomial ℚ) :=
    (AddMonoidAlgebra.coeff_injective.comp Polynomial.toFinsupp_injective).countable
  apply (Set.countable_range (fun p : Polynomial ℚ × Polynomial ℚ =>
    aeval a p.1 / aeval a p.2)).mono
  intro x hx
  obtain ⟨p, q, h⟩ := (IntermediateField.mem_adjoin_simple_iff ℚ x).mp hx
  exact ⟨(p, q), h.symm⟩

private noncomputable def fieldIndicator (K : IntermediateField ℚ ℝ) (x : ℝ) : ℝ := by
  classical
  exact if x ∈ K then 1 else 0

/-- After taking reciprocals, each branch is a translation followed by a scaling. -/
private lemma branch (K : IntermediateField ℚ ℝ) {a b x : ℝ}
    (ha : a ∈ K) (ha₀ : a ≠ 0) (hb : b ∈ K) (hx : x ≠ 0) :
    fieldIndicator K (a * x / (1 + b * x)) = fieldIndicator K x := by
  classical
  have ht : x⁻¹ + b = (1 + b * x) / x := by field_simp
  have he : a * x / (1 + b * x) = a / (x⁻¹ + b) := by rw [ht, div_div_eq_mul_div]
  have hm : a / (x⁻¹ + b) ∈ K ↔ x ∈ K := by
    constructor
    · intro h
      have hi : x⁻¹ + b ∈ K := by
        simpa [ha₀] using K.div_mem ha h
      simpa using K.inv_mem (show x⁻¹ ∈ K by simpa using K.sub_mem hi hb)
    · intro h
      exact K.div_mem ha (K.add_mem (K.inv_mem h) hb)
  simp only [fieldIndicator, he, hm]

private lemma no_limit (K : IntermediateField ℚ ℝ) (hK : (K : Set ℝ).Countable) :
    ¬ ∃ L : ℝ, Tendsto (fieldIndicator K) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  classical
  rintro ⟨L, h⟩
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (h (Metric.ball_mem_nhds L (by norm_num : (0 : ℝ) < 1 / 3)))
  obtain ⟨q, hq, hqu⟩ := exists_rat_btwn (show 0 < u from hu)
  have hex : ¬ Ioo 0 u ⊆ (K : Set ℝ) := fun hs =>
    (not_le.mpr (show 0 < u from hu)) (Cardinal.Real.Ioo_countable_iff.mp (hK.mono hs))
  obtain ⟨r, hr, hrK⟩ := Set.not_subset.mp hex
  have hq' : dist (fieldIndicator K q) L < 1 / 3 := hsub ⟨hq, hqu⟩
  have hr' : dist (fieldIndicator K r) L < 1 / 3 := hsub hr
  change r ∉ K at hrK
  simp [fieldIndicator, hrK, Real.dist_eq, abs_lt] at hq' hr'
  linarith

end OMA.MO338328

open OMA.MO338328 in
theorem OMA.solution : type_of% @OMA.S_mo_338328.main := by
  classical
  intro a ha _
  let K := ℚ⟮a⟯
  have hc := field_countable a
  have hm : Measurable (fieldIndicator K) :=
    Measurable.ite hc.measurableSet measurable_const measurable_const
  refine ⟨fieldIndicator K, fieldIndicator K, hm, hm, ?_, fun _ _ => rfl, ?_, no_limit K hc⟩
  · intro x
    by_cases h : x ∈ K <;> simp [fieldIndicator, h]
  · intro x hx
    have h {b : ℝ} (hb : b ∈ K) :=
      branch K (IntermediateField.mem_adjoin_simple_self ℚ a) (by linarith : a ≠ 0)
        hb hx.1.ne'
    have h₀ := h K.zero_mem
    have h₁ := h K.one_mem
    have h₂ := h (K.neg_mem K.one_mem)
    simp only [zero_mul, add_zero, div_one] at h₀
    simp only [one_mul] at h₁
    simp only [neg_one_mul, ← sub_eq_add_neg] at h₂
    rw [h₀, h₁, h₂]
    ring
