import OMAStatements.S_arxiv_2609_00777

open OMA.S_arxiv_2609_00777

private lemma measurable_numericMap {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (numericMap f) := by
  unfold numericMap
  exact (measurable_inl.comp hf).sumElim measurable_inr

private lemma observed_numericMap {Ω : Type*} (T : Finset Ω) (f : ℝ → ℝ) (c : Ω → Cell) :
    observed T (fun ω => numericMap f (c ω)) = observed T c := by
  ext ω
  simp only [observed, Finset.mem_filter]
  cases c ω <;> simp [numericMap]

private lemma numericMap_id (x : Cell) : numericMap id x = x := by
  cases x <;> rfl

private lemma impute_linear {Ω : Type*} (T : Finset Ω) (f₁ f₂ : ℝ → ℝ) (a b : ℝ)
    (c : Ω → Cell) :
    impute T (fun ω => numericMap (fun x => a * f₁ x + b * f₂ x) (c ω)) =
      a • impute T (fun ω => numericMap f₁ (c ω)) +
        b • impute T (fun ω => numericMap f₂ (c ω)) := by
  funext ω
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, impute, observed_numericMap]
  cases h : c ω with
  | inl x =>
    simp [numericMap]
  | inr u =>
    have hnr : ∀ g : ℝ → ℝ, (numericMap g (Sum.inr u)).elim id (fun _ =>
        (∑ s ∈ observed T c, (numericMap g (c s)).elim id (fun _ => 0)) / (observed T c).card) =
        (∑ s ∈ observed T c, (numericMap g (c s)).elim id (fun _ => 0)) / (observed T c).card :=
      fun _ => rfl
    rw [hnr, hnr, hnr]
    have hsum :
        (∑ s ∈ observed T c, (numericMap (fun x => a * f₁ x + b * f₂ x) (c s)).elim id (fun _ => 0)) =
        a * (∑ s ∈ observed T c, (numericMap f₁ (c s)).elim id (fun _ => 0)) +
        b * (∑ s ∈ observed T c, (numericMap f₂ (c s)).elim id (fun _ => 0)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      cases c s <;> simp [numericMap]
    rw [hsum]
    ring

private lemma impute_const {Ω : Type*} (T : Finset Ω) (r : ℝ) (c : Ω → Cell)
    (hc : (observed T c).Nonempty) :
    impute T (fun ω => numericMap (fun _ => r) (c ω)) = fun _ => r := by
  funext ω
  simp only [impute, observed_numericMap]
  cases h : c ω with
  | inl x =>
    simp [numericMap]
  | inr u =>
    have hnr : (numericMap (fun _ => r) (Sum.inr u)).elim id (fun _ =>
        (∑ s ∈ observed T c, (numericMap (fun _ => r) (c s)).elim id (fun _ => 0)) / (observed T c).card) =
        (∑ s ∈ observed T c, (numericMap (fun _ => r) (c s)).elim id (fun _ => 0)) / (observed T c).card := rfl
    rw [hnr]
    have hsum :
        (∑ s ∈ observed T c, (numericMap (fun _ => r) (c s)).elim id (fun _ => 0)) =
        ((observed T c).card : ℝ) * r := by
      have hterm : ∀ s ∈ observed T c,
          (numericMap (fun _ => r) (c s)).elim id (fun _ => 0) = r := by
        intro s hs
        have hleft : (c s).isLeft = true := (Finset.mem_filter.1 hs).2
        cases hcs : c s with
        | inl x => simp [numericMap]
        | inr _ => simp [hcs] at hleft
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hne : ((observed T c).card : ℝ) ≠ 0 := by
      exact_mod_cast hc.card_pos.ne'
    rw [hsum]
    field_simp [hne]

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_00777.main := by
  intro Ω ι J₂ J₃ T X p₂ p₃ hobs
  dsimp only
  set Z₂ : Ω → J₂ → Cell := fun ω j => numericMap H₂ (X ω (p₂ j))
  set Z₃ : Ω → J₃ → Cell := fun ω j => numericMap H₃ (X ω (p₃ j))
  set base : ι → Ω → ℝ := fun i => impute T fun ω => X ω i
  set h₂ : J₂ → Ω → ℝ := fun j => impute T fun ω => Z₂ ω j
  set h₃ : J₃ → Ω → ℝ := fun j => impute T fun ω => Z₃ ω j
  refine ⟨?_, ?_, ?_, ?_⟩
  · let Φ : (ι → Cell) → (ι → Cell) × (J₂ → Cell) × (J₃ → Cell) :=
      fun x => (x, fun j => numericMap H₂ (x (p₂ j)), fun j => numericMap H₃ (x (p₃ j)))
    have hH₂ : Measurable H₂ := (measurable_id.pow_const 2).sub measurable_const
    have hH₃ : Measurable H₃ := (measurable_id.pow_const 3).sub (measurable_const.mul measurable_id)
    have hΦ : Measurable Φ := by
      refine measurable_id.prodMk (Measurable.prodMk ?_ ?_)
      · exact measurable_pi_lambda _ fun j =>
          (measurable_numericMap hH₂).comp (measurable_pi_apply (p₂ j))
      · exact measurable_pi_lambda _ fun j =>
          (measurable_numericMap hH₃).comp (measurable_pi_apply (p₃ j))
    have hcomp : (fun ω => (X ω, Z₂ ω, Z₃ ω)) = Φ ∘ X := rfl
    apply le_antisymm
    · rw [hcomp, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hΦ.comap_le
    · have hfst : X = Prod.fst ∘ (fun ω => (X ω, Z₂ ω, Z₃ ω)) := rfl
      conv_lhs => rw [hfst]
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono measurable_fst.comap_le
  · set sq : J₂ → Ω → ℝ := fun j => impute T fun ω => numericMap (fun x => x ^ 2) (X ω (p₂ j))
    have hh₂_eq : ∀ j, h₂ j = sq j - 1 := by
      intro j
      have hlin := impute_linear T (fun x => x ^ 2) (fun _ => 1) 1 (-1) (fun ω => X ω (p₂ j))
      have hfn : (fun x : ℝ => 1 * x ^ 2 + (-1) * 1) = H₂ := by
        funext x; simp [H₂]; ring
      rw [hfn, impute_const T 1 _ (hobs (p₂ j))] at hlin
      have h1 : (fun _ : Ω => (1 : ℝ)) = (1 : Ω → ℝ) := rfl
      rw [h1] at hlin
      simpa [h₂, sq, Z₂, sub_eq_add_neg] using hlin
    apply le_antisymm
    · rw [OMA.S_arxiv_2609_00777.affineSpan, Submodule.span_le]
      rintro v (rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact Submodule.subset_span (Set.mem_insert 1 _)
      · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Or.inl ⟨i, rfl⟩))
      · rw [hh₂_eq j]
        exact Submodule.sub_mem _
          (Submodule.subset_span (Set.mem_insert_of_mem _ (Or.inr ⟨j, rfl⟩)))
          (Submodule.subset_span (Set.mem_insert 1 _))
    · rw [OMA.S_arxiv_2609_00777.affineSpan, Submodule.span_le]
      rintro v (rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact Submodule.subset_span (Set.mem_insert 1 _)
      · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Or.inl ⟨i, rfl⟩))
      · have hsq : sq j = h₂ j + 1 := by rw [hh₂_eq j]; abel
        rw [hsq]
        exact Submodule.add_mem _
          (Submodule.subset_span (Set.mem_insert_of_mem _ (Or.inr ⟨j, rfl⟩)))
          (Submodule.subset_span (Set.mem_insert 1 _))
  · set cu : J₃ → Ω → ℝ := fun j => impute T fun ω => numericMap (fun x => x ^ 3) (X ω (p₃ j))
    have hh₃_eq : ∀ j, h₃ j = cu j - (2 : ℝ) • base (p₃ j) := by
      intro j
      have hlin := impute_linear T (fun x => x ^ 3) id 1 (-2) (fun ω => X ω (p₃ j))
      have hfn : (fun x : ℝ => 1 * x ^ 3 + (-2) * id x) = H₃ := by
        funext x; simp [H₃]; ring
      have hid : (fun ω => numericMap id (X ω (p₃ j))) = (fun ω => X ω (p₃ j)) := by
        funext ω; exact numericMap_id _
      rw [hfn, hid] at hlin
      simpa [h₃, cu, base, Z₃, sub_eq_add_neg, neg_smul] using hlin
    apply le_antisymm
    · rw [OMA.S_arxiv_2609_00777.affineSpan, Submodule.span_le]
      rintro v (rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact Submodule.subset_span (Set.mem_insert 1 _)
      · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Or.inl ⟨i, rfl⟩))
      · rw [hh₃_eq j]
        exact Submodule.sub_mem _
          (Submodule.subset_span (Set.mem_insert_of_mem _ (Or.inr ⟨j, rfl⟩)))
          (Submodule.smul_mem _ 2 (Submodule.subset_span (Set.mem_insert_of_mem _ (Or.inl ⟨p₃ j, rfl⟩))))
    · rw [OMA.S_arxiv_2609_00777.affineSpan, Submodule.span_le]
      rintro v (rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact Submodule.subset_span (Set.mem_insert 1 _)
      · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Or.inl ⟨i, rfl⟩))
      · have hcu : cu j = h₃ j + (2 : ℝ) • base (p₃ j) := by rw [hh₃_eq j]; abel
        rw [hcu]
        exact Submodule.add_mem _
          (Submodule.subset_span (Set.mem_insert_of_mem _ (Or.inr ⟨j, rfl⟩)))
          (Submodule.smul_mem _ 2 (Submodule.subset_span (Set.mem_insert_of_mem _ (Or.inl ⟨p₃ j, rfl⟩))))
  · intro C m s hs
    set G : ι ⊕ J₂ ⊕ J₃ → Ω → ℝ := fun j ω => (C j ω - m j) / s j
    apply le_antisymm
    · rw [OMA.S_arxiv_2609_00777.affineSpan, Submodule.span_le]
      rintro v (rfl | ⟨j, rfl⟩)
      · exact Submodule.subset_span (Set.mem_insert 1 _)
      · have hG : G j = (s j)⁻¹ • (C j - m j • (1 : Ω → ℝ)) := by
          funext ω
          simp [G, div_eq_inv_mul]
        rw [hG]
        exact Submodule.smul_mem _ _ (Submodule.sub_mem _
          (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert 1 _))))
    · rw [OMA.S_arxiv_2609_00777.affineSpan, Submodule.span_le]
      rintro v (rfl | ⟨j, rfl⟩)
      · exact Submodule.subset_span (Set.mem_insert 1 _)
      · have hC : C j = s j • G j + m j • (1 : Ω → ℝ) := by
          funext ω
          have hne := hs j
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, G]
          field_simp [hne]
          ring
        rw [hC]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert 1 _)))
