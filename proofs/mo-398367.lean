import OMAStatements.S_mo_398367

open scoped RealInnerProductSpace

lemma OMA.aux_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y z p : E) (h0 : dist x z = dist y z) (h1 : dist x p = dist y p) :
    ⟪x - y, p - z⟫ = 0 := by
  rw [dist_eq_norm, dist_eq_norm] at h0 h1
  have e1 : ‖x - p‖ ^ 2 = ‖y - p‖ ^ 2 := by rw [h1]
  have e0 : ‖x - z‖ ^ 2 = ‖y - z‖ ^ 2 := by rw [h0]
  have a1 : x - p = (x - z) - (p - z) := by abel
  have a2 : y - p = (y - z) - (p - z) := by abel
  have b1 := norm_sub_sq_real (x - z) (p - z)
  have b2 := norm_sub_sq_real (y - z) (p - z)
  rw [← a1] at b1
  rw [← a2] at b2
  have : x - y = (x - z) - (y - z) := by abel
  rw [this, inner_sub_left]
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_398367.main := by
  intro E _ _ X hX x₀ hfd m hm
  set f : X → E := fun x => x.1 - x₀.1 with hf
  have hfg : (Submodule.span ℝ (Set.range f)).FG := by
    rw [← Module.Finite.iff_fg]; exact hfd
  obtain ⟨s, hs, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 hfg
  have hc : ∀ v : s, ∃ x : X, f x = v.1 := fun v => hs v.2
  choose g hg using hc
  let k := s.card
  let p : Fin (k + 3) → X := fun i =>
    if h : i.val < k then g (s.equivFin.symm ⟨i.val, h⟩) else x₀
  refine ⟨k + 3, by omega, p, ?_⟩
  have hempty : {x : X | ∃ y : X, y ≠ x ∧ ∀ i, dist x (p i) = dist y (p i)} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro y hyx hd
    apply hyx
    have h0 : dist x.1 x₀.1 = dist y.1 x₀.1 := by
      have := hd ⟨k, by omega⟩
      simpa [p, Subtype.dist_eq] using this
    have hv : ∀ v ∈ (s : Set E), ⟪x.1 - y.1, v⟫ = 0 := by
      intro v hv
      have := hd ⟨(s.equivFin ⟨v, hv⟩).val, by omega⟩
      have hp : p ⟨(s.equivFin ⟨v, hv⟩).val, by omega⟩ = g ⟨v, hv⟩ := by
        simp only [p]
        rw [dif_pos (Fin.is_lt _)]
        simp
      rw [hp, Subtype.dist_eq, Subtype.dist_eq] at this
      have h := OMA.aux_inner x.1 y.1 x₀.1 (g ⟨v, hv⟩).1 h0 this
      have := hg ⟨v, hv⟩
      simp only [hf] at this
      rw [this] at h
      exact h
    have hmem : x.1 - y.1 ∈ Submodule.span ℝ (s : Set E) := by
      rw [← hspan]
      have : x.1 - y.1 = f x - f y := by simp [hf]
      rw [this]
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨x, rfl⟩) (Submodule.subset_span ⟨y, rfl⟩)
    have hall : ∀ w ∈ Submodule.span ℝ (s : Set E), ⟪x.1 - y.1, w⟫ = 0 := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem v hv' => exact hv v hv'
      | zero => simp
      | add a b _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
      | smul c a _ ha => rw [inner_smul_right, ha, mul_zero]
    have := hall _ hmem
    rw [real_inner_self_eq_norm_sq] at this
    have : x.1 - y.1 = 0 := by
      have : ‖x.1 - y.1‖ = 0 := by nlinarith [norm_nonneg (x.1 - y.1)]
      exact norm_eq_zero.1 this
    exact (Subtype.ext (sub_eq_zero.1 this)).symm
  rw [hempty]; exact MeasureTheory.measure_empty
