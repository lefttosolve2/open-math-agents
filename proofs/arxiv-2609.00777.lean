import OMAStatements.S_arxiv_2609_00777
import Mathlib

namespace Ax260900777

open OMA.S_arxiv_2609_00777

theorem obs_num {Ω : Type*} (T : Finset Ω) (c : Ω → Cell) (f : ℝ → ℝ) :
    observed T (fun ω => numericMap f (c ω)) = observed T c := by
  unfold observed
  apply Finset.filter_congr
  intro ω _
  show (numericMap f (c ω)).isLeft = true ↔ (c ω).isLeft = true
  cases c ω <;> rfl

theorem elim_num (f : ℝ → ℝ) (z : Cell) :
    (numericMap f z).elim id (fun _ => (0:ℝ)) = z.elim f (fun _ => 0) := by
  cases z <;> rfl

theorem num_id (z : Cell) : numericMap id z = z := by
  cases z <;> rfl

theorem impute_lin {Ω : Type*} (T : Finset Ω) (c : Ω → Cell) (hne : (observed T c).Nonempty)
    (f g h : ℝ → ℝ) (a b : ℝ) (hf : ∀ x, f x = g x + a * h x + b) (ω : Ω) :
    impute T (fun ω => numericMap f (c ω)) ω
      = impute T (fun ω => numericMap g (c ω)) ω
        + a * impute T (fun ω => numericMap h (c ω)) ω + b := by
  unfold impute
  rw [obs_num, obs_num, obs_num]
  simp only [elim_num]
  have hN : ((observed T c).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hne).ne'
  have hsum : ∑ s ∈ observed T c, (c s).elim f (fun _ => 0)
      = ∑ s ∈ observed T c, (c s).elim g (fun _ => 0)
        + a * ∑ s ∈ observed T c, (c s).elim h (fun _ => 0)
        + (observed T c).card * b := by
    have h1 : ∑ s ∈ observed T c, (c s).elim f (fun _ => 0)
        = ∑ s ∈ observed T c, ((c s).elim g (fun _ => 0)
          + a * (c s).elim h (fun _ => 0) + b) := by
      apply Finset.sum_congr rfl
      intro s hs
      have hl : (c s).isLeft = true := (Finset.mem_filter.mp hs).2
      cases hcs : c s with
      | inl x => exact hf x
      | inr u =>
        rw [hcs] at hl
        exact absurd hl (by simp)
    rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.mul_sum]
  cases hc : c ω with
  | inl x => exact hf x
  | inr u =>
    show (∑ s ∈ observed T c, (c s).elim f (fun _ => 0)) / ((observed T c).card : ℝ)
      = (∑ s ∈ observed T c, (c s).elim g (fun _ => 0)) / ((observed T c).card : ℝ)
        + a * ((∑ s ∈ observed T c, (c s).elim h (fun _ => 0)) / ((observed T c).card : ℝ)) + b
    rw [hsum]
    field_simp

theorem span_eq {Ω ι J : Type*} (base : ι → Ω → ℝ) (u v : J → Ω → ℝ) (a b : ℝ) (q : J → ι)
    (hrel : ∀ j, u j = v j + a • base (q j) + b • (1 : Ω → ℝ)) :
    OMA.S_arxiv_2609_00777.affineSpan (Set.range base ∪ Set.range u) = OMA.S_arxiv_2609_00777.affineSpan (Set.range base ∪ Set.range v) := by
  unfold OMA.S_arxiv_2609_00777.affineSpan
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ (rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact Submodule.subset_span (Set.mem_insert _ _)
    · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Or.inl ⟨i, rfl⟩))
    · rw [hrel j]
      exact Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Or.inr ⟨j, rfl⟩)))
        (Submodule.smul_mem _ _
          (Submodule.subset_span (Set.mem_insert_of_mem _ (Or.inl ⟨q j, rfl⟩)))))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
  · rw [Submodule.span_le]
    rintro _ (rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact Submodule.subset_span (Set.mem_insert _ _)
    · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Or.inl ⟨i, rfl⟩))
    · have e : v j = u j - a • base (q j) - b • (1 : Ω → ℝ) := by
        rw [hrel j]
        abel
      rw [e]
      exact Submodule.sub_mem _ (Submodule.sub_mem _
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Or.inr ⟨j, rfl⟩)))
        (Submodule.smul_mem _ _
          (Submodule.subset_span (Set.mem_insert_of_mem _ (Or.inl ⟨q j, rfl⟩)))))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))

theorem part4 {Ω K : Type*} (C : K → Ω → ℝ) (m s : K → ℝ) (hs : ∀ j, s j ≠ 0) :
    OMA.S_arxiv_2609_00777.affineSpan (Set.range (fun j ω => (C j ω - m j) / s j)) = OMA.S_arxiv_2609_00777.affineSpan (Set.range C) := by
  unfold OMA.S_arxiv_2609_00777.affineSpan
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ (rfl | ⟨j, rfl⟩)
    · exact Submodule.subset_span (Set.mem_insert _ _)
    · have e : (fun ω => (C j ω - m j) / s j)
          = (1 / s j) • C j - (m j / s j) • (1 : Ω → ℝ) := by
        funext ω
        simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]
        ring
      show (fun ω => (C j ω - m j) / s j) ∈ Submodule.span ℝ (insert 1 (Set.range C))
      rw [e]
      exact Submodule.sub_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
  · rw [Submodule.span_le]
    rintro _ (rfl | ⟨j, rfl⟩)
    · exact Submodule.subset_span (Set.mem_insert _ _)
    · have e : C j = s j • (fun ω => (C j ω - m j) / s j) + m j • (1 : Ω → ℝ) := by
        funext ω
        simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]
        have h0 := hs j
        field_simp
        ring
      have hmem : s j • (fun ω => (C j ω - m j) / s j) + m j • (1 : Ω → ℝ)
          ∈ Submodule.span ℝ (insert 1 (Set.range (fun j ω => (C j ω - m j) / s j))) :=
        Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      exact e ▸ hmem

theorem main' {Ω ι J₂ J₃ : Type*} (T : Finset Ω) (X : Ω → ι → Cell)
    (p₂ : J₂ → ι) (p₃ : J₃ → ι)
    (hobs : ∀ i, (observed T (fun ω => X ω i)).Nonempty) :
    let Z₂ ω j := numericMap H₂ (X ω (p₂ j))
    let Z₃ ω j := numericMap H₃ (X ω (p₃ j))
    let base i := impute T fun ω => X ω i
    let h₂ j := impute T fun ω => Z₂ ω j
    let h₃ j := impute T fun ω => Z₃ ω j
    (MeasurableSpace.comap (fun ω => (X ω, Z₂ ω, Z₃ ω)) inferInstance =
      MeasurableSpace.comap X inferInstance) ∧
    OMA.S_arxiv_2609_00777.affineSpan (Set.range base ∪ Set.range h₂) =
      OMA.S_arxiv_2609_00777.affineSpan (Set.range base ∪ Set.range (fun j =>
        impute T fun ω => numericMap (fun x => x ^ 2) (X ω (p₂ j)))) ∧
    OMA.S_arxiv_2609_00777.affineSpan (Set.range base ∪ Set.range h₃) =
      OMA.S_arxiv_2609_00777.affineSpan (Set.range base ∪ Set.range (fun j =>
        impute T fun ω => numericMap (fun x => x ^ 3) (X ω (p₃ j)))) ∧
    (∀ (C : ι ⊕ J₂ ⊕ J₃ → Ω → ℝ) (m s : ι ⊕ J₂ ⊕ J₃ → ℝ),
      (∀ j, s j ≠ 0) →
      OMA.S_arxiv_2609_00777.affineSpan (Set.range (fun j ω => (C j ω - m j) / s j)) = OMA.S_arxiv_2609_00777.affineSpan (Set.range C)) := by
  intro Z₂ Z₃ base h₂ h₃
  refine ⟨?_, ?_, ?_, fun C m s hs => part4 C m s hs⟩
  · have hH2 : Measurable H₂ := by
      unfold H₂
      fun_prop
    have hH3 : Measurable H₃ := by
      unfold H₃
      fun_prop
    have hn2 : Measurable (numericMap H₂) := (measurable_inl.comp hH2).sumElim measurable_inr
    have hn3 : Measurable (numericMap H₃) := (measurable_inl.comp hH3).sumElim measurable_inr
    have hG : Measurable (fun x : ι → Cell =>
        (x, (fun j => numericMap H₂ (x (p₂ j))), (fun j => numericMap H₃ (x (p₃ j))))) :=
      measurable_id.prodMk
        ((measurable_pi_lambda _ (fun j => hn2.comp (measurable_pi_apply _))).prodMk
          (measurable_pi_lambda _ (fun j => hn3.comp (measurable_pi_apply _))))
    apply le_antisymm
    · have e : (fun ω => (X ω, Z₂ ω, Z₃ ω)) = (fun x : ι → Cell =>
          (x, (fun j => numericMap H₂ (x (p₂ j))), (fun j => numericMap H₃ (x (p₃ j))))) ∘ X :=
        rfl
      rw [e, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hG.comap_le
    · calc MeasurableSpace.comap X inferInstance
          = MeasurableSpace.comap (Prod.fst ∘ (fun ω => (X ω, Z₂ ω, Z₃ ω))) inferInstance := rfl
        _ = (MeasurableSpace.comap Prod.fst inferInstance).comap
              (fun ω => (X ω, Z₂ ω, Z₃ ω)) := MeasurableSpace.comap_comp.symm
        _ ≤ _ := MeasurableSpace.comap_mono measurable_fst.comap_le
  · have rel2 : ∀ j, h₂ j = (impute T fun ω => numericMap (fun x => x ^ 2) (X ω (p₂ j)))
        + (0:ℝ) • base (p₂ j) + (-1:ℝ) • (1 : Ω → ℝ) := by
      intro j
      funext ω
      have h := impute_lin T (fun ω => X ω (p₂ j)) (hobs (p₂ j)) H₂ (fun x => x ^ 2) id 0 (-1)
        (fun x => by show x ^ 2 - 1 = x ^ 2 + 0 * x + -1; ring) ω
      show impute T (fun ω => numericMap H₂ (X ω (p₂ j))) ω = _
      rw [h]
      simp
    exact span_eq base h₂ (fun j => impute T fun ω => numericMap (fun x => x ^ 2) (X ω (p₂ j)))
      0 (-1) p₂ rel2
  · have rel3 : ∀ j, h₃ j = (impute T fun ω => numericMap (fun x => x ^ 3) (X ω (p₃ j)))
        + (-2:ℝ) • base (p₃ j) + (0:ℝ) • (1 : Ω → ℝ) := by
      intro j
      funext ω
      have h := impute_lin T (fun ω => X ω (p₃ j)) (hobs (p₃ j)) H₃ (fun x => x ^ 3) id (-2) 0
        (fun x => by show x ^ 3 - 2 * x = x ^ 3 + -2 * x + 0; ring) ω
      have hid : impute T (fun ω => numericMap id (X ω (p₃ j))) ω = base (p₃ j) ω := by
        have e : (fun ω => numericMap id (X ω (p₃ j))) = fun ω => X ω (p₃ j) := by
          funext ω'
          exact num_id _
        rw [e]
      show impute T (fun ω => numericMap H₃ (X ω (p₃ j))) ω = _
      rw [h, hid]
      simp
    exact span_eq base h₃ (fun j => impute T fun ω => numericMap (fun x => x ^ 3) (X ω (p₃ j)))
      (-2) 0 p₃ rel3

end Ax260900777

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_00777.main := fun T X p₂ p₃ hobs => Ax260900777.main' T X p₂ p₃ hobs
