import OMAStatements.S_arxiv_2609_00777
import Mathlib

/-!
(1) The augmented panel is a measurable function of the raw panel and conversely (first projection).
(2), (3) After mean imputation the Hecke columns are affine combinations of the power columns and
the base columns (H₂ = x² - 1, H₃ = x³ - 2x, and imputation by the mean commutes with affine maps),
so both families span the same space together with the constant 1.
(4) Standardization is an invertible affine change of each column.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_00777.main := by
  intro Ω ι J₂ J₃ T X p₂ p₃ hne Z₂ Z₃ base h₂ h₃
  have hL : ∀ (c : Ω → OMA.S_arxiv_2609_00777.Cell) (s : Ω),
      s ∈ OMA.S_arxiv_2609_00777.observed T c → ∃ x, c s = Sum.inl x := by
    intro c s hs
    have h := (Finset.mem_filter.1 hs).2
    cases hc : c s with
    | inl x => exact ⟨x, rfl⟩
    | inr u => simp [hc] at h
  have key : ∀ (c : Ω → OMA.S_arxiv_2609_00777.Cell) (f : ℝ → ℝ) (ω : Ω),
      OMA.S_arxiv_2609_00777.impute T
          (fun ω => OMA.S_arxiv_2609_00777.numericMap f (c ω)) ω
        = (c ω).elim f (fun _ => (∑ s ∈ OMA.S_arxiv_2609_00777.observed T c,
            (c s).elim f (fun _ => 0)) / ((OMA.S_arxiv_2609_00777.observed T c).card : ℝ)) := by
    intro c f ω
    have hobs : OMA.S_arxiv_2609_00777.observed T
        (fun ω => OMA.S_arxiv_2609_00777.numericMap f (c ω))
          = OMA.S_arxiv_2609_00777.observed T c :=
      Finset.filter_congr fun x _ => by
        show (OMA.S_arxiv_2609_00777.numericMap f (c x)).isLeft = true ↔ (c x).isLeft = true
        cases c x <;> rfl
    simp only [OMA.S_arxiv_2609_00777.impute, hobs]
    cases c ω with
    | inl a => rfl
    | inr u =>
      exact congrArg (· / _) (Finset.sum_congr rfl fun s _ => by cases c s <;> rfl)
  have hcard : ∀ i, ((OMA.S_arxiv_2609_00777.observed T (fun ω => X ω i)).card : ℝ) ≠ 0 :=
    fun i => Nat.cast_ne_zero.2 (Finset.card_pos.2 (hne i)).ne'
  have h1 : ∀ B : Set (Ω → ℝ), (1 : Ω → ℝ) ∈ OMA.S_arxiv_2609_00777.affineSpan B :=
    fun B => Submodule.subset_span (Set.mem_insert _ _)
  have hgen : ∀ (B : Set (Ω → ℝ)) (x : Ω → ℝ), x ∈ B →
      x ∈ OMA.S_arxiv_2609_00777.affineSpan B :=
    fun B x hx => Submodule.subset_span (Set.mem_insert_of_mem _ hx)
  have hmem : ∀ (B : Set (Ω → ℝ)) (x y : Ω → ℝ), x = y →
      y ∈ OMA.S_arxiv_2609_00777.affineSpan B → x ∈ OMA.S_arxiv_2609_00777.affineSpan B :=
    fun B x y h hy => h ▸ hy
  have hspan : ∀ A B : Set (Ω → ℝ), (∀ x ∈ A, x ∈ OMA.S_arxiv_2609_00777.affineSpan B) →
      (∀ x ∈ B, x ∈ OMA.S_arxiv_2609_00777.affineSpan A) →
      OMA.S_arxiv_2609_00777.affineSpan A = OMA.S_arxiv_2609_00777.affineSpan B :=
    fun A B hA hB => le_antisymm
      (Submodule.span_le.2 (Set.insert_subset (h1 B) fun x hx => hA x hx))
      (Submodule.span_le.2 (Set.insert_subset (h1 A) fun x hx => hB x hx))
  have hN : ∀ f : ℝ → ℝ, Measurable f → Measurable (OMA.S_arxiv_2609_00777.numericMap f) :=
    fun f hf => (measurable_inl.comp hf).sumElim measurable_inr
  have hH₂ : Measurable OMA.S_arxiv_2609_00777.H₂ :=
    (by fun_prop : Measurable fun x : ℝ => x ^ 2 - 1)
  have hH₃ : Measurable OMA.S_arxiv_2609_00777.H₃ :=
    (by fun_prop : Measurable fun x : ℝ => x ^ 3 - 2 * x)
  have hS₂ : ∀ i, ∑ s ∈ OMA.S_arxiv_2609_00777.observed T (fun ω => X ω i),
      (X s i).elim OMA.S_arxiv_2609_00777.H₂ (fun _ => 0)
        = ∑ s ∈ OMA.S_arxiv_2609_00777.observed T (fun ω => X ω i),
            (X s i).elim (fun x => x ^ 2) (fun _ => 0)
          - ((OMA.S_arxiv_2609_00777.observed T (fun ω => X ω i)).card : ℝ) := by
    intro i
    have hpt : ∀ s ∈ OMA.S_arxiv_2609_00777.observed T (fun ω => X ω i),
        (X s i).elim OMA.S_arxiv_2609_00777.H₂ (fun _ => 0)
          = (X s i).elim (fun x => x ^ 2) (fun _ => 0) - 1 := fun s hs => by
      obtain ⟨x, hx⟩ := hL _ s hs
      simp only [hx, Sum.elim_inl, OMA.S_arxiv_2609_00777.H₂]
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_one]
  have hS₃ : ∀ i, ∑ s ∈ OMA.S_arxiv_2609_00777.observed T (fun ω => X ω i),
      (X s i).elim OMA.S_arxiv_2609_00777.H₃ (fun _ => 0)
        = ∑ s ∈ OMA.S_arxiv_2609_00777.observed T (fun ω => X ω i),
            (X s i).elim (fun x => x ^ 3) (fun _ => 0)
          - 2 * ∑ s ∈ OMA.S_arxiv_2609_00777.observed T (fun ω => X ω i),
            (X s i).elim id (fun _ => 0) := by
    intro i
    have hpt : ∀ s ∈ OMA.S_arxiv_2609_00777.observed T (fun ω => X ω i),
        (X s i).elim OMA.S_arxiv_2609_00777.H₃ (fun _ => 0)
          = (X s i).elim (fun x => x ^ 3) (fun _ => 0) - 2 * (X s i).elim id (fun _ => 0) :=
      fun s hs => by
        obtain ⟨x, hx⟩ := hL _ s hs
        simp only [hx, Sum.elim_inl, OMA.S_arxiv_2609_00777.H₃, id_eq]
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.mul_sum]
  have hrel₂ : ∀ j, h₂ j = (OMA.S_arxiv_2609_00777.impute T fun ω =>
      OMA.S_arxiv_2609_00777.numericMap (fun x => x ^ 2) (X ω (p₂ j))) - 1 := by
    intro j
    funext ω
    show OMA.S_arxiv_2609_00777.impute T
        (fun ω => OMA.S_arxiv_2609_00777.numericMap OMA.S_arxiv_2609_00777.H₂ (X ω (p₂ j))) ω
      = OMA.S_arxiv_2609_00777.impute T
        (fun ω => OMA.S_arxiv_2609_00777.numericMap (fun x => x ^ 2) (X ω (p₂ j))) ω - 1
    rw [key (fun ω => X ω (p₂ j)) _ ω, key (fun ω => X ω (p₂ j)) _ ω]
    cases X ω (p₂ j) with
    | inl x => rfl
    | inr u =>
      simp only [Sum.elim_inr]
      rw [hS₂, sub_div, div_self (hcard _)]
  have hrel₃ : ∀ j, h₃ j = (OMA.S_arxiv_2609_00777.impute T fun ω =>
      OMA.S_arxiv_2609_00777.numericMap (fun x => x ^ 3) (X ω (p₃ j))) - (2 : ℝ) • base (p₃ j) := by
    intro j
    funext ω
    show OMA.S_arxiv_2609_00777.impute T
        (fun ω => OMA.S_arxiv_2609_00777.numericMap OMA.S_arxiv_2609_00777.H₃ (X ω (p₃ j))) ω
      = OMA.S_arxiv_2609_00777.impute T
        (fun ω => OMA.S_arxiv_2609_00777.numericMap (fun x => x ^ 3) (X ω (p₃ j))) ω
        - 2 * OMA.S_arxiv_2609_00777.impute T (fun ω => X ω (p₃ j)) ω
    rw [key (fun ω => X ω (p₃ j)) _ ω, key (fun ω => X ω (p₃ j)) _ ω]
    simp only [OMA.S_arxiv_2609_00777.impute]
    cases X ω (p₃ j) with
    | inl x => rfl
    | inr u =>
      simp only [Sum.elim_inr]
      rw [hS₃]
      ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine le_antisymm (MeasurableSpace.comap_le_comap_of_eq_comp
      (fun x : ι → OMA.S_arxiv_2609_00777.Cell =>
        (x, fun j => OMA.S_arxiv_2609_00777.numericMap OMA.S_arxiv_2609_00777.H₂ (x (p₂ j)),
          fun j => OMA.S_arxiv_2609_00777.numericMap OMA.S_arxiv_2609_00777.H₃ (x (p₃ j))))
      ?_ rfl) (MeasurableSpace.comap_le_comap_of_eq_comp Prod.fst measurable_fst rfl)
    exact measurable_id.prodMk ((measurable_pi_lambda _ fun j =>
      Measurable.comp (g := OMA.S_arxiv_2609_00777.numericMap OMA.S_arxiv_2609_00777.H₂)
        (hN _ hH₂) (measurable_pi_apply (p₂ j))).prodMk
      (measurable_pi_lambda _ fun j =>
      Measurable.comp (g := OMA.S_arxiv_2609_00777.numericMap OMA.S_arxiv_2609_00777.H₃)
        (hN _ hH₃) (measurable_pi_apply (p₃ j))))
  · refine hspan _ _ (fun x hx => ?_) (fun x hx => ?_)
    · rcases hx with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact hgen _ _ (Set.mem_union_left _ (Set.mem_range_self i))
      · exact hmem _ _ _ (hrel₂ j) (Submodule.sub_mem _
          (hgen _ _ (Set.mem_union_right _ (Set.mem_range_self j))) (h1 _))
    · rcases hx with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact hgen _ _ (Set.mem_union_left _ (Set.mem_range_self i))
      · exact hmem _ _ _ (by rw [hrel₂ j, sub_add_cancel]) (Submodule.add_mem _
          (hgen _ _ (Set.mem_union_right _ (Set.mem_range_self j))) (h1 _))
  · refine hspan _ _ (fun x hx => ?_) (fun x hx => ?_)
    · rcases hx with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact hgen _ _ (Set.mem_union_left _ (Set.mem_range_self i))
      · exact hmem _ _ _ (hrel₃ j) (Submodule.sub_mem _
          (hgen _ _ (Set.mem_union_right _ (Set.mem_range_self j)))
          (Submodule.smul_mem _ _ (hgen _ _ (Set.mem_union_left _ (Set.mem_range_self _)))))
    · rcases hx with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact hgen _ _ (Set.mem_union_left _ (Set.mem_range_self i))
      · exact hmem _ _ _ (by rw [hrel₃ j, sub_add_cancel]) (Submodule.add_mem _
          (hgen _ _ (Set.mem_union_right _ (Set.mem_range_self j)))
          (Submodule.smul_mem _ _ (hgen _ _ (Set.mem_union_left _ (Set.mem_range_self _)))))
  · intro C m s hs
    refine hspan _ _ (fun x hx => ?_) (fun x hx => ?_)
    · obtain ⟨j, rfl⟩ := hx
      have e : (fun ω => (C j ω - m j) / s j) = (s j)⁻¹ • C j - (m j / s j) • (1 : Ω → ℝ) := by
        funext ω
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
        ring
      exact hmem _ _ _ e (Submodule.sub_mem _
        (Submodule.smul_mem _ _ (hgen _ _ (Set.mem_range_self j)))
        (Submodule.smul_mem _ _ (h1 _)))
    · obtain ⟨j, rfl⟩ := hx
      have e : C j = s j • (fun ω => (C j ω - m j) / s j) + m j • (1 : Ω → ℝ) := by
        funext ω
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
        linear_combination (m j - C j ω) * mul_inv_cancel₀ (hs j)
      exact hmem _ _ _ e (Submodule.add_mem _
        (Submodule.smul_mem _ _ (hgen _ _ (Set.mem_range_self j)))
        (Submodule.smul_mem _ _ (h1 _)))
