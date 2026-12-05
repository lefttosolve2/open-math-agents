import OMAStatements.S_arxiv_2609_00777
import Mathlib

theorem SpanEq {Ω : Type*} (A B : Set (Ω → ℝ))
    (hA : ∀ a ∈ A, a ∈ Submodule.span ℝ (insert 1 B))
    (hB : ∀ b ∈ B, b ∈ Submodule.span ℝ (insert 1 A)) :
    Submodule.span ℝ (insert 1 A) = Submodule.span ℝ (insert 1 B) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    exact Set.insert_subset (Submodule.subset_span (Set.mem_insert _ _)) hA
  · rw [Submodule.span_le]
    exact Set.insert_subset (Submodule.subset_span (Set.mem_insert _ _)) hB

theorem ObsEq {Ω : Type*} (T : Finset Ω) (c : Ω → OMA.S_arxiv_2609_00777.Cell) (F : ℝ → ℝ) :
    OMA.S_arxiv_2609_00777.observed T (fun ω => OMA.S_arxiv_2609_00777.numericMap F (c ω)) =
      OMA.S_arxiv_2609_00777.observed T c := by
  unfold OMA.S_arxiv_2609_00777.observed
  apply Finset.filter_congr
  intro x _
  show (OMA.S_arxiv_2609_00777.numericMap F (c x)).isLeft = true ↔ (c x).isLeft = true
  cases c x <;> rfl

theorem Imp {Ω : Type*} (T : Finset Ω) (c : Ω → OMA.S_arxiv_2609_00777.Cell)
    (hne : (OMA.S_arxiv_2609_00777.observed T c).Nonempty) (F G : ℝ → ℝ) (α γ : ℝ)
    (hFG : ∀ x, F x = G x + α * x + γ) (ω : Ω) :
    OMA.S_arxiv_2609_00777.impute T (fun ω => OMA.S_arxiv_2609_00777.numericMap F (c ω)) ω =
      OMA.S_arxiv_2609_00777.impute T (fun ω => OMA.S_arxiv_2609_00777.numericMap G (c ω)) ω
        + α * OMA.S_arxiv_2609_00777.impute T c ω + γ := by
  unfold OMA.S_arxiv_2609_00777.impute
  rw [ObsEq, ObsEq]
  set O := OMA.S_arxiv_2609_00777.observed T c with hO
  have hcard : (O.card : ℝ) ≠ 0 := by
    have := hne.card_pos; positivity
  have hs : ∀ s ∈ O, ∃ r, c s = Sum.inl r := by
    intro s hs
    rw [hO, OMA.S_arxiv_2609_00777.observed, Finset.mem_filter] at hs
    rcases h : c s with r | u
    · exact ⟨r, rfl⟩
    · rw [h] at hs; simp at hs
  have hsum : (∑ s ∈ O, (OMA.S_arxiv_2609_00777.numericMap F (c s)).elim id (fun _ => (0:ℝ))) =
      (∑ s ∈ O, (OMA.S_arxiv_2609_00777.numericMap G (c s)).elim id (fun _ => (0:ℝ)))
        + α * (∑ s ∈ O, (c s).elim id (fun _ => (0:ℝ))) + O.card * γ := by
    rw [Finset.mul_sum]
    have : (O.card : ℝ) * γ = ∑ s ∈ O, γ := by simp
    rw [this, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s hs'
    obtain ⟨r, hr⟩ := hs s hs'
    simp [hr, OMA.S_arxiv_2609_00777.numericMap, hFG]
  rcases h : c ω with r | u
  · simp [h, OMA.S_arxiv_2609_00777.numericMap, hFG]
  · simp only [OMA.S_arxiv_2609_00777.numericMap] at hsum
    simp only [h, OMA.S_arxiv_2609_00777.numericMap, Sum.elim_inr, Function.comp_apply]
    rw [hsum]
    field_simp

theorem MeasNM (f : ℝ → ℝ) (hf : Measurable f) :
    Measurable (OMA.S_arxiv_2609_00777.numericMap f) := by
  unfold OMA.S_arxiv_2609_00777.numericMap
  exact Measurable.sumElim (measurable_inl.comp hf) measurable_inr

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_00777.main := by
  intro Ω ι J₂ J₃ T X p₂ p₃ hne Z₂ Z₃ base h₂ h₃
  have m2 : Measurable OMA.S_arxiv_2609_00777.H₂ := by
    unfold OMA.S_arxiv_2609_00777.H₂; fun_prop
  have m3 : Measurable OMA.S_arxiv_2609_00777.H₃ := by
    unfold OMA.S_arxiv_2609_00777.H₃; fun_prop
  refine ⟨?_, ?_, ?_, ?_⟩
  · set G : (ι → OMA.S_arxiv_2609_00777.Cell) → (ι → OMA.S_arxiv_2609_00777.Cell) ×
        (J₂ → OMA.S_arxiv_2609_00777.Cell) × (J₃ → OMA.S_arxiv_2609_00777.Cell) :=
      fun x => (x, fun j => OMA.S_arxiv_2609_00777.numericMap OMA.S_arxiv_2609_00777.H₂ (x (p₂ j)),
        fun j => OMA.S_arxiv_2609_00777.numericMap OMA.S_arxiv_2609_00777.H₃ (x (p₃ j))) with hGdef
    have hG : Measurable G := by
      refine Measurable.prodMk measurable_id (Measurable.prodMk ?_ ?_)
      · exact measurable_pi_lambda _ fun j => (MeasNM _ m2).comp (measurable_pi_apply _)
      · exact measurable_pi_lambda _ fun j => (MeasNM _ m3).comp (measurable_pi_apply _)
    have hF : (fun ω => (X ω, Z₂ ω, Z₃ ω)) = G ∘ X := rfl
    rw [hF]
    apply le_antisymm
    · rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hG.comap_le
    · calc MeasurableSpace.comap X inferInstance
          = MeasurableSpace.comap (Prod.fst ∘ (G ∘ X)) inferInstance := rfl
        _ = MeasurableSpace.comap (G ∘ X) (MeasurableSpace.comap Prod.fst inferInstance) :=
            MeasurableSpace.comap_comp.symm
        _ ≤ _ := MeasurableSpace.comap_mono measurable_fst.comap_le
  · unfold OMA.S_arxiv_2609_00777.affineSpan
    have key : ∀ j, h₂ j = (fun ω => OMA.S_arxiv_2609_00777.impute T (fun ω =>
        OMA.S_arxiv_2609_00777.numericMap (fun x => x ^ 2) (X ω (p₂ j))) ω) - 1 := by
      intro j; funext ω
      have := Imp T (fun ω => X ω (p₂ j)) (hne _) OMA.S_arxiv_2609_00777.H₂ (fun x => x ^ 2) 0 (-1)
        (fun x => by unfold OMA.S_arxiv_2609_00777.H₂; ring) ω
      simp only [Pi.sub_apply, Pi.one_apply]
      rw [show h₂ j ω = _ from this]; ring
    apply SpanEq
    · rintro a (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Or.inl ⟨i, rfl⟩))
      · rw [key]
        exact Submodule.sub_mem _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Or.inr ⟨j, rfl⟩)))
          (Submodule.subset_span (Set.mem_insert _ _))
    · rintro a (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Or.inl ⟨i, rfl⟩))
      · have : OMA.S_arxiv_2609_00777.impute T (fun ω =>
          OMA.S_arxiv_2609_00777.numericMap (fun x => x ^ 2) (X ω (p₂ j))) = h₂ j + 1 := by
          rw [key]; ext ω; simp
        beta_reduce
        rw [this]
        exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Or.inr ⟨j, rfl⟩)))
          (Submodule.subset_span (Set.mem_insert _ _))
  · unfold OMA.S_arxiv_2609_00777.affineSpan
    have key : ∀ j, h₃ j = (fun ω => OMA.S_arxiv_2609_00777.impute T (fun ω =>
        OMA.S_arxiv_2609_00777.numericMap (fun x => x ^ 3) (X ω (p₃ j))) ω) - (2:ℝ) • base (p₃ j) := by
      intro j; funext ω
      have := Imp T (fun ω => X ω (p₃ j)) (hne _) OMA.S_arxiv_2609_00777.H₃ (fun x => x ^ 3) (-2) 0
        (fun x => by unfold OMA.S_arxiv_2609_00777.H₃; ring) ω
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [show h₃ j ω = _ from this]; ring
    apply SpanEq
    · rintro a (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Or.inl ⟨i, rfl⟩))
      · rw [key]
        exact Submodule.sub_mem _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Or.inr ⟨j, rfl⟩)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Or.inl ⟨_, rfl⟩))))
    · rintro a (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Or.inl ⟨i, rfl⟩))
      · have : OMA.S_arxiv_2609_00777.impute T (fun ω =>
          OMA.S_arxiv_2609_00777.numericMap (fun x => x ^ 3) (X ω (p₃ j))) = h₃ j + (2:ℝ) • base (p₃ j) := by
          rw [key]; ext ω; simp
        beta_reduce
        rw [this]
        exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Or.inr ⟨j, rfl⟩)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Or.inl ⟨_, rfl⟩))))
  · intro C m s hs
    unfold OMA.S_arxiv_2609_00777.affineSpan
    apply SpanEq
    · rintro a ⟨j, rfl⟩
      have : (fun ω => (C j ω - m j) / s j) = (1 / s j) • C j - (m j / s j) • (1 : Ω → ℝ) := by
        funext ω; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply]; ring
      beta_reduce
      rw [this]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
    · rintro a ⟨j, rfl⟩
      have : C j = s j • (fun ω => (C j ω - m j) / s j) + m j • (1 : Ω → ℝ) := by
        funext ω
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
        have := hs j
        field_simp
        ring_nf
      rw [this]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
