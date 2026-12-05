import OMAStatements.S_mo_188477
import Mathlib

namespace OMA.S_mo_188477

open Set Finset MeasureTheory

lemma bary_apply {d n : ℕ} (p : Fin n → Space d) (w : Fin n → ℝ) :
    barycenter p w = ∑ i, w i • p i := by
  simp [barycenter]

lemma bary_cont {d n : ℕ} (p : Fin n → Space d) : Continuous (barycenter p) :=
  LinearMap.continuous_of_finiteDimensional _

lemma L_cont {d n : ℕ} (p : Fin n → Space d) (f : Space d → ℝ) :
    Continuous (fun w : Fin n → ℝ => ∑ i, w i * f (p i)) := by
  fun_prop

lemma fiber_compact {d n : ℕ} (p : Fin n → Space d) (f : Space d → ℝ) (x : Space d) :
    IsCompact ((fun w : Fin n → ℝ => ∑ i, w i * f (p i)) ''
      (stdSimplex ℝ (Fin n) ∩ barycenter p ⁻¹' {x})) :=
  ((isCompact_stdSimplex ℝ (Fin n)).inter_right
    (isClosed_singleton.preimage (bary_cont p))).image (L_cont p f)

lemma hull_compact {d n : ℕ} (p : Fin n → Space d) : IsCompact (sampleHull p) :=
  (isCompact_stdSimplex ℝ (Fin n)).image (bary_cont p)

lemma interp_le {d n : ℕ} (p : Fin n → Space d) (f : Space d → ℝ) (w : Fin n → ℝ)
    (hw : w ∈ stdSimplex ℝ (Fin n)) :
    interpolant p f (barycenter p w) ≤ ∑ i, w i * f (p i) := by
  unfold interpolant
  exact csInf_le (fiber_compact p f _).bddBelow ⟨w, ⟨hw, rfl⟩, rfl⟩

lemma interp_attained {d n : ℕ} (p : Fin n → Space d) (f : Space d → ℝ) (x : Space d)
    (hx : x ∈ sampleHull p) :
    ∃ w ∈ stdSimplex ℝ (Fin n),
      barycenter p w = x ∧ ∑ i, w i * f (p i) = interpolant p f x := by
  obtain ⟨w₀, hw₀, rfl⟩ := hx
  have hne : ((fun w : Fin n → ℝ => ∑ i, w i * f (p i)) ''
      (stdSimplex ℝ (Fin n) ∩ barycenter p ⁻¹' {barycenter p w₀})).Nonempty :=
    ⟨_, w₀, ⟨hw₀, rfl⟩, rfl⟩
  obtain ⟨w, ⟨hw, hwx⟩, hL⟩ := (fiber_compact p f _).sInf_mem hne
  exact ⟨w, hw, hwx, hL⟩

lemma interp_outside {d n : ℕ} (p : Fin n → Space d) (f : Space d → ℝ) (x : Space d)
    (hx : x ∉ sampleHull p) : interpolant p f x = 0 := by
  unfold interpolant
  have h : stdSimplex ℝ (Fin n) ∩ barycenter p ⁻¹' {x} = ∅ := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro hw hwx
    exact hx ⟨w, hw, hwx⟩
  rw [h, Set.image_empty, Real.sInf_empty]

lemma interp_measurable {d n : ℕ} (p : Fin n → Space d) (f : Space d → ℝ) :
    Measurable (interpolant p f) := by
  refine measurable_of_Iic fun t => ?_
  have hA : IsCompact (barycenter p '' (stdSimplex ℝ (Fin n) ∩
      (fun w : Fin n → ℝ => ∑ i, w i * f (p i)) ⁻¹' Iic t)) :=
    ((isCompact_stdSimplex ℝ (Fin n)).inter_right
      (isClosed_Iic.preimage (L_cont p f))).image (bary_cont p)
  have heq : interpolant p f ⁻¹' Iic t = (barycenter p '' (stdSimplex ℝ (Fin n) ∩
      (fun w : Fin n → ℝ => ∑ i, w i * f (p i)) ⁻¹' Iic t)) ∪
        ((sampleHull p)ᶜ ∩ {_x | 0 ≤ t}) := by
    ext x
    by_cases hx : x ∈ sampleHull p
    · constructor
      · intro h
        obtain ⟨w, hw, hwx, hL⟩ := interp_attained p f x hx
        left
        refine ⟨w, ⟨hw, ?_⟩, hwx⟩
        have h' : interpolant p f x ≤ t := h
        show ∑ i, w i * f (p i) ≤ t
        rw [hL]
        exact h'
      · rintro (⟨w, ⟨hw, hL⟩, rfl⟩ | ⟨h, _⟩)
        · exact (interp_le p f w hw).trans hL
        · exact absurd hx h
    · rw [Set.mem_preimage, interp_outside p f x hx]
      constructor
      · intro h
        right
        exact ⟨hx, h⟩
      · rintro (⟨w, ⟨hw, _⟩, rfl⟩ | ⟨_, h⟩)
        · exact absurd ⟨w, hw, rfl⟩ hx
        · exact h
  rw [heq]
  exact hA.isClosed.measurableSet.union
    ((hull_compact p).isClosed.measurableSet.compl.inter (MeasurableSet.const _))

lemma interp_diff_le {d n : ℕ} (p : Fin n → Space d) (f g : Space d → ℝ) (B : ℝ)
    (hB : ∀ i, |f (p i) - g (p i)| ≤ B) (x : Space d) (hx : x ∈ sampleHull p) :
    interpolant p g x ≤ interpolant p f x + B := by
  obtain ⟨w, hw, rfl, hL⟩ := interp_attained p f x hx
  rw [← hL]
  refine (interp_le p g w hw).trans ?_
  have h1 : ∑ i, w i * g (p i) ≤ ∑ i, (w i * f (p i) + w i * B) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h2 := abs_le.mp (hB i)
    have h0 := hw.1 i
    nlinarith [mul_nonneg h0 (by linarith [h2.1] : 0 ≤ f (p i) + B - g (p i))]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw.2, one_mul] at h1
  exact h1

end OMA.S_mo_188477

open OMA.S_mo_188477 in
theorem OMA.solution : type_of% @OMA.S_mo_188477.main := by
  intro d n p f g c₁ c₂ B hn hinj hp hf hg hvol hB0 hB
  have hcompact := hull_compact p
  have hmeas : MeasurableSet (sampleHull p) := hcompact.isClosed.measurableSet
  have hfin : MeasureTheory.volume (sampleHull p) < ⊤ := hcompact.measure_lt_top
  have hbound : ∀ x ∈ sampleHull p,
      ‖(interpolant p f x - interpolant p g x) ^ 2‖ ≤ B ^ 2 := by
    intro x hx
    have h1 := interp_diff_le p f g B hB x hx
    have h2 := interp_diff_le p g f B (fun i => by rw [abs_sub_comm]; exact hB i) x hx
    rw [Real.norm_eq_abs, abs_pow]
    have h3 : |interpolant p f x - interpolant p g x| ≤ B :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    exact pow_le_pow_left₀ (abs_nonneg _) h3 2
  have hsm : Measurable (fun x => (interpolant p f x - interpolant p g x) ^ 2) :=
    ((interp_measurable p f).sub (interp_measurable p g)).pow_const 2
  have hint : MeasureTheory.IntegrableOn
      (fun x => (interpolant p f x - interpolant p g x) ^ 2) (sampleHull p) := by
    refine MeasureTheory.Measure.integrableOn_of_bounded (M := B ^ 2) hfin.ne
      hsm.aestronglyMeasurable ?_
    exact (MeasureTheory.ae_restrict_iff' hmeas).mpr (Filter.Eventually.of_forall hbound)
  refine ⟨hint, ?_⟩
  have hconv : Convex ℝ (sampleHull p) :=
    (convex_stdSimplex ℝ (Fin n)).linear_image (barycenter p)
  have hsub : sampleHull p ⊆ Set.Icc 0 1 := by
    rintro x ⟨w, hw, rfl⟩
    rw [bary_apply]
    exact (convex_Icc (0 : Space d) 1).sum_mem (fun i _ => hw.1 i) hw.2 (fun i _ => hp i)
  have hmem : ∀ i, p i ∈ sampleHull p := by
    intro i
    refine ⟨Pi.single i 1, single_mem_stdSimplex ℝ i, ?_⟩
    rw [bary_apply]
    simp [Pi.single_apply]
  have hcount : sampleCount p (sampleHull p) = n := by
    classical
    unfold sampleCount
    rw [Finset.filter_true_of_mem (fun i _ => hmem i)]
    simp
  have h := (hvol (sampleHull p) hconv hsub (by rw [hcount]; exact hn)).2
  rw [hcount] at h
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [mul_div_cancel_left₀ _ hnpos.ne'] at h
  calc ∫ x in sampleHull p, (interpolant p f x - interpolant p g x) ^ 2
      ≤ ‖∫ x in sampleHull p, (interpolant p f x - interpolant p g x) ^ 2‖ :=
        Real.le_norm_self _
    _ ≤ B ^ 2 * MeasureTheory.volume.real (sampleHull p) :=
        MeasureTheory.norm_setIntegral_le_of_norm_le_const hfin hbound
    _ ≤ B ^ 2 * c₂ := mul_le_mul_of_nonneg_left h (sq_nonneg B)
    _ = c₂ * B ^ 2 := mul_comm _ _
