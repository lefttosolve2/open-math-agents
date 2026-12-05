import OMAStatements.S_mo_188477

namespace OMA.S_mo_188477

open Set Finset MeasureTheory

lemma bary_apply {d n : ℕ} (p : Fin n → Space d) (w : Fin n → ℝ) :
    barycenter p w = ∑ i, w i • p i := by
  simp [barycenter, LinearMap.sum_apply]

lemma lower_bd {n : ℕ} (v : Fin n → ℝ) (w : Fin n → ℝ) (hw : w ∈ stdSimplex ℝ (Fin n)) :
    -(∑ i, |v i|) ≤ ∑ i, w i * v i := by
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h0 := hw.1 i
  have h1 : w i ≤ 1 := by
    rw [← hw.2]
    exact Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
  have := neg_abs_le (v i)
  have := abs_nonneg (v i)
  nlinarith [mul_le_mul_of_nonneg_left this h0]

lemma fiber_nonempty {d n : ℕ} (p : Fin n → Space d) (x : Space d) (hx : x ∈ sampleHull p) :
    (stdSimplex ℝ (Fin n) ∩ barycenter p ⁻¹' {x}).Nonempty := by
  obtain ⟨w, hw, rfl⟩ := hx
  exact ⟨w, hw, rfl⟩

lemma interp_le {d n : ℕ} (p : Fin n → Space d) (f g : Space d → ℝ) (B : ℝ)
    (hB : ∀ i, f (p i) ≤ g (p i) + B) (x : Space d) (hx : x ∈ sampleHull p) :
    interpolant p f x ≤ interpolant p g x + B := by
  unfold interpolant
  have hne := fiber_nonempty p x hx
  rw [← sub_le_iff_le_add]
  apply le_csInf (hne.image _)
  rintro _ ⟨w, hw, rfl⟩
  rw [sub_le_iff_le_add]
  have h1 : sInf ((fun w : Fin n → ℝ => ∑ i, w i * f (p i)) ''
      (stdSimplex ℝ (Fin n) ∩ barycenter p ⁻¹' {x})) ≤ ∑ i, w i * f (p i) := by
    apply csInf_le
    · refine ⟨-(∑ i, |f (p i)|), ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      exact lower_bd _ u hu.1
    · exact ⟨w, hw, rfl⟩
  have h2 : ∑ i, w i * f (p i) ≤ ∑ i, w i * g (p i) + B := by
    have : ∑ i, w i * f (p i) ≤ ∑ i, w i * (g (p i) + B) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hB i) (hw.1.1 i)
    have e : ∑ i, w i * (g (p i) + B) = ∑ i, w i * g (p i) + B := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw.1.2, one_mul]
    linarith
  linarith

lemma hull_convex {d n : ℕ} (p : Fin n → Space d) : Convex ℝ (sampleHull p) :=
  (convex_stdSimplex ℝ (Fin n)).linear_image (barycenter p)

lemma interp_convex {d n : ℕ} (p : Fin n → Space d) (f : Space d → ℝ) :
    ConvexOn ℝ (sampleHull p) (interpolant p f) := by
  refine ⟨hull_convex p, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  set V : (Fin n → ℝ) → ℝ := fun w => ∑ i, w i * f (p i) with hV
  set F : Space d → Set (Fin n → ℝ) := fun z => stdSimplex ℝ (Fin n) ∩ barycenter p ⁻¹' {z}
    with hF
  have hI : ∀ z, interpolant p f z = sInf (V '' F z) := fun z => rfl
  have bdd : ∀ z, BddBelow (V '' F z) := fun z => by
    refine ⟨-(∑ i, |f (p i)|), ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact lower_bd _ u hu.1
  have key : ∀ w ∈ F x, ∀ u ∈ F y,
      interpolant p f (a • x + b • y) ≤ a * V w + b * V u := by
    intro w hw u hu
    rw [hI]
    have hmem : a • w + b • u ∈ F (a • x + b • y) := by
      refine ⟨convex_stdSimplex ℝ (Fin n) hw.1 hu.1 ha hb hab, ?_⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, map_add, map_smul]
      rw [show barycenter p w = x from hw.2, show barycenter p u = y from hu.2]
    have := csInf_le (bdd _) ⟨_, hmem, rfl⟩
    refine this.trans (le_of_eq ?_)
    simp only [hV, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  rcases ha.lt_or_eq with ha' | ha'
  · rcases hb.lt_or_eq with hb' | hb'
    · have h1 : ∀ u ∈ F y,
          (interpolant p f (a • x + b • y) - b * V u) / a ≤ interpolant p f x := by
        intro u hu
        rw [hI x]
        apply le_csInf ((fiber_nonempty p x hx).image _)
        rintro _ ⟨w, hw, rfl⟩
        rw [div_le_iff₀ ha']
        linarith [key w hw u hu]
      have h2 : (interpolant p f (a • x + b • y) - a * interpolant p f x) / b
          ≤ interpolant p f y := by
        rw [hI y]
        apply le_csInf ((fiber_nonempty p y hy).image _)
        rintro _ ⟨u, hu, rfl⟩
        have := h1 u hu
        rw [div_le_iff₀ ha'] at this
        rw [div_le_iff₀ hb']
        linarith
      rw [div_le_iff₀ hb'] at h2
      linarith
    · subst hb'
      have : a = 1 := by linarith
      subst this
      simp
  · subst ha'
    have : b = 1 := by linarith
    subst this
    simp

end OMA.S_mo_188477

open Set Finset MeasureTheory OMA.S_mo_188477 in
theorem OMA.solution : type_of% @OMA.S_mo_188477.main := by
  intro d n p f g c₁ c₂ B hn hinj hp hf hg hK hB0 hB
  set H := sampleHull p with hH
  have hHc : Convex ℝ H := hull_convex p
  have hHcpt : IsCompact H :=
    (isCompact_stdSimplex (𝕜 := ℝ) (ι := Fin n)).image (LinearMap.continuous_of_finiteDimensional _)
  have hHsub : H ⊆ Set.Icc 0 1 := by
    rintro _ ⟨w, hw, rfl⟩
    rw [bary_apply]
    exact (convex_Icc (0 : Space d) 1).sum_mem (fun i _ => hw.1 i) hw.2 (fun i _ => hp i)
  have hpH : ∀ i, p i ∈ H := by
    intro i
    refine ⟨Pi.single i 1, ?_, ?_⟩
    · exact single_mem_stdSimplex ℝ i
    · rw [bary_apply]
      simp [Pi.single_apply]
  have hcount : sampleCount p H = n := by
    classical
    unfold sampleCount
    simp [hpH]
  have hvol : volume.real H ≤ c₂ := by
    have := (hK H hHc hHsub (by rw [hcount]; exact hn)).2
    rw [hcount] at this
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rwa [mul_div_assoc, mul_div_cancel₀ _ hnpos.ne'] at this
  have hbound : ∀ x ∈ H, ‖(interpolant p f x - interpolant p g x) ^ 2‖ ≤ B ^ 2 := by
    intro x hx
    have h1 := interp_le p f g B (fun i => by have := hB i; rw [abs_le] at this; linarith) x hx
    have h2 := interp_le p g f B (fun i => by have := hB i; rw [abs_le] at this; linarith) x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have : |interpolant p f x - interpolant p g x| ≤ B := by
      rw [abs_le]; constructor <;> linarith
    calc (interpolant p f x - interpolant p g x) ^ 2
        = |interpolant p f x - interpolant p g x| ^ 2 := (sq_abs _).symm
      _ ≤ B ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
  have hfin : volume H < ⊤ := hHcpt.measure_lt_top
  have hcont : ContinuousOn (fun x => (interpolant p f x - interpolant p g x) ^ 2)
      (interior H) :=
    (((interp_convex p f).continuousOn_interior).sub
      ((interp_convex p g).continuousOn_interior)).pow 2
  have hae : interior H =ᵐ[volume] H := by
    rw [ae_eq_set]
    constructor
    · simp [Set.sdiff_eq_empty.mpr interior_subset]
    · apply measure_mono_null _ (hHc.addHaar_frontier volume)
      intro x hx
      exact ⟨subset_closure hx.1, hx.2⟩
  have hmeas : AEStronglyMeasurable (fun x => (interpolant p f x - interpolant p g x) ^ 2)
      (volume.restrict H) := by
    rw [← Measure.restrict_congr_set hae]
    exact hcont.aestronglyMeasurable isOpen_interior.measurableSet
  refine ⟨⟨hmeas, HasFiniteIntegral.restrict_of_bounded (B ^ 2) hfin ?_⟩, ?_⟩
  · exact (ae_restrict_mem hHcpt.isClosed.measurableSet).mono hbound
  · have := norm_setIntegral_le_of_norm_le_const hfin hbound
    rw [Real.norm_eq_abs] at this
    have h3 := (le_abs_self _).trans this
    have : B ^ 2 * volume.real H ≤ c₂ * B ^ 2 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hvol (sq_nonneg B)
    linarith

