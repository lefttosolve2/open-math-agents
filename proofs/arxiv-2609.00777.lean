import OMAStatements.S_arxiv_2609_00777
import Mathlib

open OMA.S_arxiv_2609_00777

lemma OMA.aux_obs {Ω : Type*} (T : Finset Ω) (c : Ω → Cell) (f : ℝ → ℝ) :
    observed T (fun ω => numericMap f (c ω)) = observed T c := by
  unfold observed
  apply Finset.filter_congr
  intro ω _
  have h : ∀ y : Cell, (numericMap f y).isLeft = y.isLeft := by
    intro y
    cases y <;> rfl
  simp only [h]

lemma OMA.aux_elim (f : ℝ → ℝ) (y : Cell) :
    (numericMap f y).elim id (fun _ => (0 : ℝ)) = y.elim f (fun _ => 0) := by
  cases y <;> rfl

lemma OMA.aux_impute {Ω : Type*} (T : Finset Ω) (c : Ω → Cell) (f : ℝ → ℝ) (ω : Ω) :
    impute T (fun ω => numericMap f (c ω)) ω =
      (c ω).elim f (fun _ => (∑ s ∈ observed T c, (c s).elim f (fun _ => 0)) /
        (observed T c).card) := by
  simp only [impute, OMA.aux_obs, OMA.aux_elim]
  cases c ω <;> rfl

lemma OMA.aux_lin {Ω : Type*} (T : Finset Ω) (c : Ω → Cell) (hne : (observed T c).Nonempty)
    (F f g : ℝ → ℝ) (b k : ℝ) (hF : ∀ x, F x = f x + b * g x + k) (ω : Ω) :
    impute T (fun ω => numericMap F (c ω)) ω =
      impute T (fun ω => numericMap f (c ω)) ω +
        b * impute T (fun ω => numericMap g (c ω)) ω + k := by
  have hcard : ((observed T c).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hne).ne'
  have key : ∑ s ∈ observed T c, (c s).elim F (fun _ => (0 : ℝ)) =
      ∑ s ∈ observed T c, (c s).elim f (fun _ => (0 : ℝ)) +
        b * ∑ s ∈ observed T c, (c s).elim g (fun _ => (0 : ℝ)) +
          (observed T c).card * k := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← nsmul_eq_mul, ← Finset.sum_const,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s hs
    have hs' : (c s).isLeft = true := by
      unfold observed at hs
      exact (Finset.mem_filter.mp hs).2
    cases hcs : c s with
    | inl x => exact hF x
    | inr u => rw [hcs] at hs'; simp at hs'
  rw [OMA.aux_impute, OMA.aux_impute, OMA.aux_impute, key]
  cases c ω with
  | inl x => exact hF x
  | inr u =>
    simp only [Sum.elim_inr]
    field_simp

lemma OMA.aux_id (y : Cell) : numericMap (fun x => x) y = y := by
  cases y <;> rfl

lemma OMA.aux_span {M : Type*} [AddCommGroup M] [Module ℝ M] (A B : Set M)
    (h1 : A ⊆ Submodule.span ℝ B) (h2 : B ⊆ Submodule.span ℝ A) :
    Submodule.span ℝ A = Submodule.span ℝ B :=
  le_antisymm (Submodule.span_le.2 h1) (Submodule.span_le.2 h2)

lemma OMA.aux_meas (f : ℝ → ℝ) (hf : Measurable f) : Measurable (numericMap f) := by
  unfold numericMap
  exact Measurable.sumElim (measurable_inl.comp hf) measurable_inr

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_00777.main := by
  intro Ω ι J₂ J₃ T X p₂ p₃ hne Z₂ Z₃ base h₂ h₃
  have e2 : ∀ j, h₂ j =
      (impute T fun ω => numericMap (fun x => x ^ 2) (X ω (p₂ j))) - 1 := by
    intro j
    funext ω
    have := OMA.aux_lin T (fun ω => X ω (p₂ j)) (hne _) H₂ (fun x => x ^ 2) (fun _ => 0) 0 (-1)
      (by intro x; unfold H₂; ring) ω
    show impute T (fun ω => numericMap H₂ (X ω (p₂ j))) ω =
      impute T (fun ω => numericMap (fun x => x ^ 2) (X ω (p₂ j))) ω - 1
    linarith [this]
  have e3 : ∀ j, h₃ j =
      (impute T fun ω => numericMap (fun x => x ^ 3) (X ω (p₃ j))) -
        (2 : ℝ) • base (p₃ j) := by
    intro j
    funext ω
    have := OMA.aux_lin T (fun ω => X ω (p₃ j)) (hne _) H₃ (fun x => x ^ 3) (fun x => x) (-2) 0
      (by intro x; unfold H₃; ring) ω
    simp only [OMA.aux_id] at this
    show impute T (fun ω => numericMap H₃ (X ω (p₃ j))) ω =
      impute T (fun ω => numericMap (fun x => x ^ 3) (X ω (p₃ j))) ω -
        2 * impute T (fun ω => X ω (p₃ j)) ω
    linarith [this]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hg : Measurable (fun x : ι → Cell =>
        (x, (fun j => numericMap H₂ (x (p₂ j))), (fun j => numericMap H₃ (x (p₃ j))))) := by
      refine Measurable.prodMk measurable_id (Measurable.prodMk ?_ ?_)
      · exact measurable_pi_lambda _ fun j =>
          (OMA.aux_meas H₂ (by unfold H₂; fun_prop)).comp (measurable_pi_apply _)
      · exact measurable_pi_lambda _ fun j =>
          (OMA.aux_meas H₃ (by unfold H₃; fun_prop)).comp (measurable_pi_apply _)
    apply le_antisymm
    · have := MeasurableSpace.comap_mono (g := X) hg.comap_le
      rw [MeasurableSpace.comap_comp] at this
      exact this
    · have h1 : MeasurableSpace.comap X inferInstance =
          MeasurableSpace.comap (fun ω => (X ω, Z₂ ω, Z₃ ω))
            (MeasurableSpace.comap Prod.fst inferInstance) := by
        rw [MeasurableSpace.comap_comp]
        rfl
      rw [h1]
      exact MeasurableSpace.comap_mono le_sup_left
  · unfold OMA.S_arxiv_2609_00777.affineSpan
    apply OMA.aux_span
    · rintro f (rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact Submodule.subset_span (Set.mem_insert _ _)
      · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Or.inl ⟨i, rfl⟩))
      · rw [e2 j]
        exact Submodule.sub_mem _
          (Submodule.subset_span (Set.mem_insert_of_mem _ (Or.inr ⟨j, rfl⟩)))
          (Submodule.subset_span (Set.mem_insert _ _))
    · rintro f (rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact Submodule.subset_span (Set.mem_insert _ _)
      · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Or.inl ⟨i, rfl⟩))
      · have h : (impute T fun ω => numericMap (fun x => x ^ 2) (X ω (p₂ j))) = h₂ j + 1 := by
          rw [e2 j, sub_add_cancel]
        show (impute T fun ω => numericMap (fun x => x ^ 2) (X ω (p₂ j))) ∈ _
        rw [h]
        exact Submodule.add_mem _
          (Submodule.subset_span (Set.mem_insert_of_mem _ (Or.inr ⟨j, rfl⟩)))
          (Submodule.subset_span (Set.mem_insert _ _))
  · unfold OMA.S_arxiv_2609_00777.affineSpan
    apply OMA.aux_span
    · rintro f (rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact Submodule.subset_span (Set.mem_insert _ _)
      · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Or.inl ⟨i, rfl⟩))
      · rw [e3 j]
        exact Submodule.sub_mem _
          (Submodule.subset_span (Set.mem_insert_of_mem _ (Or.inr ⟨j, rfl⟩)))
          (Submodule.smul_mem _ _
            (Submodule.subset_span (Set.mem_insert_of_mem _ (Or.inl ⟨p₃ j, rfl⟩))))
    · rintro f (rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact Submodule.subset_span (Set.mem_insert _ _)
      · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Or.inl ⟨i, rfl⟩))
      · have h : (impute T fun ω => numericMap (fun x => x ^ 3) (X ω (p₃ j))) =
            h₃ j + (2 : ℝ) • base (p₃ j) := by
          rw [e3 j, sub_add_cancel]
        show (impute T fun ω => numericMap (fun x => x ^ 3) (X ω (p₃ j))) ∈ _
        rw [h]
        exact Submodule.add_mem _
          (Submodule.subset_span (Set.mem_insert_of_mem _ (Or.inr ⟨j, rfl⟩)))
          (Submodule.smul_mem _ _
            (Submodule.subset_span (Set.mem_insert_of_mem _ (Or.inl ⟨p₃ j, rfl⟩))))
  · intro C m s hs
    unfold OMA.S_arxiv_2609_00777.affineSpan
    have e4 : ∀ j, (fun ω => (C j ω - m j) / s j) =
        (1 / s j) • C j - (m j / s j) • (1 : Ω → ℝ) := by
      intro j
      funext ω
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]
      ring
    have e5 : ∀ j, C j =
        s j • (fun ω => (C j ω - m j) / s j) + m j • (1 : Ω → ℝ) := by
      intro j
      funext ω
      have hsj := hs j
      simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]
      field_simp
      ring
    apply OMA.aux_span
    · rintro f (rfl | ⟨j, rfl⟩)
      · exact Submodule.subset_span (Set.mem_insert _ _)
      · show (fun ω => (C j ω - m j) / s j) ∈ _
        rw [e4 j]
        exact Submodule.sub_mem _
          (Submodule.smul_mem _ _
            (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
    · rintro f (rfl | ⟨j, rfl⟩)
      · exact Submodule.subset_span (Set.mem_insert _ _)
      · have h : s j • (fun ω => (C j ω - m j) / s j) + m j • (1 : Ω → ℝ) ∈
            Submodule.span ℝ (insert 1 (Set.range fun j ω => (C j ω - m j) / s j)) :=
          Submodule.add_mem _
            (Submodule.smul_mem _ _
              (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩)))
            (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
        rw [← e5 j] at h
        exact h
