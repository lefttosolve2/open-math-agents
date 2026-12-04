import OMAStatements.S_arxiv_2609_00777
import Mathlib

namespace OMA.D260900

open OMA.S_arxiv_2609_00777

lemma obs_map {Ω : Type*} (T : Finset Ω) (c : Ω → Cell) (f : ℝ → ℝ) :
    observed T (fun ω => numericMap f (c ω)) = observed T c := by
  unfold observed
  congr 1
  funext ω
  rcases h : c ω with x | u <;> simp [numericMap, h]

/-- Imputation of a mapped column, written through the original column. -/
lemma impute_map {Ω : Type*} (T : Finset Ω) (c : Ω → Cell) (f : ℝ → ℝ) (ω : Ω) :
    impute T (fun ω => numericMap f (c ω)) ω =
      (c ω).elim f (fun _ =>
        (∑ s ∈ observed T c, (c s).elim f (fun _ => 0)) / (observed T c).card) := by
  unfold impute
  rw [obs_map]
  have hs : ∀ s, (numericMap f (c s)).elim id (fun _ => (0:ℝ)) = (c s).elim f (fun _ => 0) := by
    intro s; cases c s <;> rfl
  simp only [hs]
  cases c ω <;> rfl

lemma impute_id {Ω : Type*} (T : Finset Ω) (c : Ω → Cell) (ω : Ω) :
    impute T c ω = (c ω).elim id (fun _ =>
        (∑ s ∈ observed T c, (c s).elim id (fun _ => 0)) / (observed T c).card) := rfl

/-- Affine combination of maps passes through imputation (observed set nonempty). -/
lemma impute_affine {Ω : Type*} (T : Finset Ω) (c : Ω → Cell) (hne : (observed T c).Nonempty)
    (g : ℝ → ℝ) (a b d : ℝ) :
    impute T (fun ω => numericMap (fun x => a * g x + b * x + d) (c ω)) =
      a • impute T (fun ω => numericMap g (c ω)) + b • impute T c + fun _ => d := by
  funext ω
  rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, impute_map, impute_map, impute_id]
  have hn : ((observed T c).card : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
  have key : ∀ s ∈ observed T c, (c s).elim (fun x => a * g x + b * x + d) (fun _ => (0:ℝ)) =
      a * (c s).elim g (fun _ => 0) + b * (c s).elim id (fun _ => 0) + d := by
    intro s hs
    unfold observed at hs
    rw [Finset.mem_filter] at hs
    rcases h : c s with x | u
    · rfl
    · rw [h] at hs; simp at hs
  cases c ω with
  | inl x => simp [smul_eq_mul]
  | inr u =>
    simp only [Sum.elim_inr, smul_eq_mul]
    rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    field_simp

lemma meas_nm (f : ℝ → ℝ) (hf : Measurable f) : Measurable (numericMap f) :=
  measurable_fun_sum (measurable_inl.comp hf) measurable_inr

lemma span_aux {Ω : Type*} (A B : Set (Ω → ℝ)) (hA : A ⊆ Submodule.span ℝ (insert 1 B))
    (hB : B ⊆ Submodule.span ℝ (insert 1 A)) :
    OMA.S_arxiv_2609_00777.affineSpan A = OMA.S_arxiv_2609_00777.affineSpan B := by
  unfold OMA.S_arxiv_2609_00777.affineSpan
  apply le_antisymm
  · rw [Submodule.span_le, Set.insert_subset_iff]
    exact ⟨Submodule.subset_span (Set.mem_insert _ _), hA⟩
  · rw [Submodule.span_le, Set.insert_subset_iff]
    exact ⟨Submodule.subset_span (Set.mem_insert _ _), hB⟩

theorem key_main : type_of% @OMA.S_arxiv_2609_00777.main := by
  intro Ω ι J₂ J₃ T X p₂ p₃ hne Z₂ Z₃ base h₂ h₃
  have one_mem : ∀ (B : Set (Ω → ℝ)), (1 : Ω → ℝ) ∈ Submodule.span ℝ (insert 1 B) :=
    fun B => Submodule.subset_span (Set.mem_insert _ _)
  have in_mem : ∀ (B : Set (Ω → ℝ)) (x : Ω → ℝ), x ∈ B → x ∈ Submodule.span ℝ (insert 1 B) :=
    fun B x hx => Submodule.subset_span (Set.mem_insert_of_mem _ hx)
  have hconst : ∀ d : ℝ, (fun _ : Ω => d) = d • (1 : Ω → ℝ) := by
    intro d; funext ω; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- the sigma-fields
    have hm2 : Measurable (fun x : ι → Cell => fun j => numericMap H₂ (x (p₂ j))) :=
      measurable_pi_lambda _ fun j =>
        (meas_nm H₂ (by unfold H₂; fun_prop)).comp (measurable_pi_apply (p₂ j))
    have hm3 : Measurable (fun x : ι → Cell => fun j => numericMap H₃ (x (p₃ j))) :=
      measurable_pi_lambda _ fun j =>
        (meas_nm H₃ (by unfold H₃; fun_prop)).comp (measurable_pi_apply (p₃ j))
    have hφ := measurable_id.prodMk (hm2.prodMk hm3)
    apply le_antisymm
    · have e : (fun ω => (X ω, Z₂ ω, Z₃ ω)) =
          (fun x : ι → Cell => (x, (fun j => numericMap H₂ (x (p₂ j)),
            fun j => numericMap H₃ (x (p₃ j))))) ∘ X := rfl
      rw [e, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hφ.comap_le
    · have e : X = Prod.fst ∘ (fun ω => (X ω, Z₂ ω, Z₃ ω)) := rfl
      conv_lhs => rw [e]
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono measurable_fst.comap_le
  · -- squares
    have key : ∀ j, h₂ j = impute T (fun ω => numericMap (fun x => x ^ 2) (X ω (p₂ j))) +
        (-1 : ℝ) • (1 : Ω → ℝ) := by
      intro j
      have eH : H₂ = fun x => 1 * (fun x : ℝ => x ^ 2) x + 0 * x + (-1) := by
        funext x; simp [H₂]; ring
      show impute T (fun ω => numericMap H₂ (X ω (p₂ j))) = _
      rw [eH, impute_affine T _ (hne (p₂ j)), hconst]
      simp
    apply span_aux
    · rintro x (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact in_mem _ _ (Or.inl ⟨i, rfl⟩)
      · rw [key j]
        exact Submodule.add_mem _ (in_mem _ _ (Or.inr ⟨j, rfl⟩))
          (Submodule.smul_mem _ _ (one_mem _))
    · rintro x (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact in_mem _ _ (Or.inl ⟨i, rfl⟩)
      · have : impute T (fun ω => numericMap (fun x => x ^ 2) (X ω (p₂ j))) =
            h₂ j + (1 : ℝ) • (1 : Ω → ℝ) := by rw [key j]; module
        dsimp only
        rw [this]
        exact Submodule.add_mem _ (in_mem _ _ (Or.inr ⟨j, rfl⟩))
          (Submodule.smul_mem _ _ (one_mem _))
  · -- cubes
    have key : ∀ j, h₃ j = impute T (fun ω => numericMap (fun x => x ^ 3) (X ω (p₃ j))) +
        (-2 : ℝ) • base (p₃ j) := by
      intro j
      have eH : H₃ = fun x => 1 * (fun x : ℝ => x ^ 3) x + (-2) * x + 0 := by
        funext x; simp [H₃]; ring
      show impute T (fun ω => numericMap H₃ (X ω (p₃ j))) = _
      rw [eH, impute_affine T _ (hne (p₃ j))]
      funext ω
      simp [base]
    apply span_aux
    · rintro x (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact in_mem _ _ (Or.inl ⟨i, rfl⟩)
      · rw [key j]
        exact Submodule.add_mem _ (in_mem _ _ (Or.inr ⟨j, rfl⟩))
          (Submodule.smul_mem _ _ (in_mem _ _ (Or.inl ⟨p₃ j, rfl⟩)))
    · rintro x (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact in_mem _ _ (Or.inl ⟨i, rfl⟩)
      · have : impute T (fun ω => numericMap (fun x => x ^ 3) (X ω (p₃ j))) =
            h₃ j + (2 : ℝ) • base (p₃ j) := by rw [key j]; module
        dsimp only
        rw [this]
        exact Submodule.add_mem _ (in_mem _ _ (Or.inr ⟨j, rfl⟩))
          (Submodule.smul_mem _ _ (in_mem _ _ (Or.inl ⟨p₃ j, rfl⟩)))
  · -- standardization
    intro C m s hs
    apply span_aux
    · rintro x ⟨j, rfl⟩
      have : (fun ω => (C j ω - m j) / s j) = (s j)⁻¹ • C j + (-(m j / s j)) • (1 : Ω → ℝ) := by
        funext ω; simp; ring
      dsimp only
      rw [this]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (in_mem _ _ ⟨j, rfl⟩))
        (Submodule.smul_mem _ _ (one_mem _))
    · rintro x ⟨j, rfl⟩
      have : C j = s j • (fun ω => (C j ω - m j) / s j) + m j • (1 : Ω → ℝ) := by
        funext ω; simp; field_simp [hs j]; ring
      rw [this]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (in_mem _ _ ⟨j, rfl⟩))
        (Submodule.smul_mem _ _ (one_mem _))

end OMA.D260900

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_00777.main := OMA.D260900.key_main
