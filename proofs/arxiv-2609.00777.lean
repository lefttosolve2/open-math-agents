import OMAStatements.S_arxiv_2609_00777

open Finset Set OMA.S_arxiv_2609_00777

namespace OMA.X_arxiv_2609_00777

lemma measurable_numericMap {f : ℝ → ℝ} (hf : Measurable f) : Measurable (numericMap f) :=
  (measurable_inl.comp hf).sumElim measurable_inr

lemma observed_map {Ω : Type*} (T : Finset Ω) (c : Ω → Cell) (f : ℝ → ℝ) :
    observed T (fun ω => numericMap f (c ω)) = observed T c := by
  ext x
  simp only [observed, Finset.mem_filter]
  cases hx : c x <;> simp [numericMap, hx]

def zeroFilled (u : Cell) : ℝ := u.elim id fun _ => 0

lemma impute_affine {Ω : Type*} (T : Finset Ω) (c : Ω → Cell)
    (hc : (observed T c).Nonempty) (g : ℝ → ℝ) (a b : ℝ) :
    impute T (fun ω => numericMap (fun x => g x + a * x + b) (c ω)) =
      impute T (fun ω => numericMap g (c ω)) + a • impute T c + b • (1 : Ω → ℝ) := by
  let S := observed T c
  have hcard : (S.card : ℝ) ≠ 0 := by exact_mod_cast hc.card_ne_zero
  have hequal (ω : Ω) (hw : ω ∈ S) :
      zeroFilled (numericMap (fun x => g x + a * x + b) (c ω)) =
        zeroFilled (numericMap g (c ω)) + a * zeroFilled (c ω) + b := by
    cases hx : c ω with
    | inl x => simp [zeroFilled, numericMap, hx]
    | inr x => simp [S, observed, hx] at hw
  have hsum :
      ∑ ω ∈ S, zeroFilled (numericMap (fun x => g x + a * x + b) (c ω)) =
        (∑ ω ∈ S, zeroFilled (numericMap g (c ω))) +
          a * (∑ ω ∈ S, zeroFilled (c ω)) + (S.card : ℝ) * b := by
    calc
      _ = ∑ ω ∈ S, (zeroFilled (numericMap g (c ω)) + a * zeroFilled (c ω) + b) :=
        Finset.sum_congr rfl hequal
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
  funext ω
  change (impute T _ ω) = impute T _ ω + a * impute T c ω + b * 1
  cases hω : c ω with
  | inl x => simp [impute, hω, numericMap]
  | inr x =>
    simp only [impute, observed_map, hω, mul_one]
    simp only [numericMap, Sum.elim_inr]
    change (∑ ω ∈ S, zeroFilled (numericMap (fun x => g x + a * x + b) (c ω))) /
      (S.card : ℝ) = _
    rw [hsum]
    change ((∑ ω ∈ S, zeroFilled (numericMap g (c ω))) +
      a * (∑ ω ∈ S, zeroFilled (c ω)) + (S.card : ℝ) * b) / (S.card : ℝ) =
      (∑ ω ∈ S, zeroFilled (numericMap g (c ω))) / (S.card : ℝ) +
        a * ((∑ ω ∈ S, zeroFilled (c ω)) / (S.card : ℝ)) + b
    field_simp

lemma affine_one {Ω : Type*} (S : Set (Ω → ℝ)) : 1 ∈ affineSpan S :=
  Submodule.subset_span (Set.mem_insert _ _)

lemma affine_mono {Ω : Type*} {S T : Set (Ω → ℝ)} (h : S ⊆ T) :
    affineSpan S ≤ affineSpan T :=
  Submodule.span_mono (Set.insert_subset_insert h)

lemma affine_mem {Ω : Type*} {S : Set (Ω → ℝ)} {x : Ω → ℝ} (h : x ∈ S) :
    x ∈ affineSpan S := Submodule.subset_span (Set.mem_insert_of_mem _ h)

lemma affine_le {Ω : Type*} {S T : Set (Ω → ℝ)} (h : ∀ x ∈ S, x ∈ affineSpan T) :
    affineSpan S ≤ affineSpan T := by
  apply Submodule.span_le.mpr
  intro x hx
  rcases Set.mem_insert_iff.mp hx with rfl | hx
  · exact affine_one T
  · exact h x hx

lemma affine_translate {Ω J : Type*} (S : Set (Ω → ℝ)) (p e : J → Ω → ℝ)
    (he : ∀ j, e j ∈ affineSpan S) :
    affineSpan (S ∪ Set.range (fun j => p j + e j)) = affineSpan (S ∪ Set.range p) := by
  refine le_antisymm (affine_le ?_) (affine_le ?_)
  · rintro x (hx | ⟨j, rfl⟩)
    · exact affine_mem (Or.inl hx)
    · exact Submodule.add_mem _ (affine_mem (Or.inr (Set.mem_range_self j)))
        (affine_mono Set.subset_union_left (he j))
  · rintro x (hx | ⟨j, rfl⟩)
    · exact affine_mem (Or.inl hx)
    · have h := Submodule.sub_mem (affineSpan (S ∪ Set.range (fun j => p j + e j)))
        (affine_mem (Or.inr (Set.mem_range_self j))) (affine_mono Set.subset_union_left (he j))
      simpa using h

lemma affine_standardize {Ω J : Type*} (C : J → Ω → ℝ) (m s : J → ℝ)
    (hs : ∀ j, s j ≠ 0) :
    affineSpan (Set.range (fun j ω => (C j ω - m j) / s j)) = affineSpan (Set.range C) := by
  let Z (j : J) (ω : Ω) := (C j ω - m j) / s j
  have hZ (j : J) : Z j = (s j)⁻¹ • (C j - m j • (1 : Ω → ℝ)) := by
    funext ω
    change (C j ω - m j) / s j = _
    simp [div_eq_inv_mul]
  have hC (j : J) : C j = s j • Z j + m j • (1 : Ω → ℝ) := by
    rw [hZ, smul_smul, mul_inv_cancel₀ (hs j), one_smul]
    exact (sub_add_cancel (C j) (m j • (1 : Ω → ℝ))).symm
  change affineSpan (Set.range Z) = _
  refine le_antisymm (affine_le ?_) (affine_le ?_)
  · rintro _ ⟨j, rfl⟩
    rw [hZ]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _
      (affine_mem (Set.mem_range_self j)) (Submodule.smul_mem _ _ (affine_one _)))
  · rintro _ ⟨j, rfl⟩
    rw [hC]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (affine_mem (Set.mem_range_self j)))
      (Submodule.smul_mem _ _ (affine_one _))

end OMA.X_arxiv_2609_00777

open OMA.X_arxiv_2609_00777

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_00777.main := by
  intro Ω ι J₂ J₃ T X p₂ p₃ hobs
  dsimp only
  refine ⟨?_, ?_, ?_, fun C m s hs => affine_standardize C m s hs⟩
  · let aug (x : ι → Cell) :=
      (x, fun j : J₂ => numericMap H₂ (x (p₂ j)), fun j : J₃ => numericMap H₃ (x (p₃ j)))
    have h₂ : Measurable H₂ := by unfold H₂; fun_prop
    have h₃ : Measurable H₃ := by unfold H₃; fun_prop
    have ha : Measurable aug := measurable_id.prodMk
      ((measurable_pi_lambda _ fun j => (measurable_numericMap h₂).comp
        (measurable_pi_apply (p₂ j))).prodMk
      (measurable_pi_lambda _ fun j => (measurable_numericMap h₃).comp
        (measurable_pi_apply (p₃ j))))
    change MeasurableSpace.comap (aug ∘ X) _ = MeasurableSpace.comap X _
    exact le_antisymm (MeasurableSpace.comap_le_comap_of_eq_comp aug ha rfl)
      (MeasurableSpace.comap_le_comap_of_eq_comp Prod.fst measurable_fst rfl)
  · let S := Set.range fun i => impute T fun ω => X ω i
    let p (j : J₂) := impute T fun ω => numericMap (fun x => x ^ 2) (X ω (p₂ j))
    let e (_ : J₂) := -(1 : Ω → ℝ)
    have he (j : J₂) : e j ∈ affineSpan S := Submodule.neg_mem _ (affine_one _)
    have hp (j : J₂) : impute T (fun ω => numericMap H₂ (X ω (p₂ j))) = p j + e j := by
      rw [show H₂ = (fun x => x ^ 2 + (0 : ℝ) * x + (-1)) by
        funext x; simp [H₂, sub_eq_add_neg]]
      simpa [p, e] using impute_affine T (fun ω => X ω (p₂ j))
        (hobs (p₂ j)) (fun x => x ^ 2) 0 (-1)
    simp_rw [hp]
    exact affine_translate S p e he
  · let S := Set.range fun i => impute T fun ω => X ω i
    let p (j : J₃) := impute T fun ω => numericMap (fun x => x ^ 3) (X ω (p₃ j))
    let e (j : J₃) := (-2 : ℝ) • impute T fun ω => X ω (p₃ j)
    have he (j : J₃) : e j ∈ affineSpan S :=
      Submodule.smul_mem _ _ (affine_mem (Set.mem_range_self (p₃ j)))
    have hp (j : J₃) : impute T (fun ω => numericMap H₃ (X ω (p₃ j))) = p j + e j := by
      rw [show H₃ = (fun x => x ^ 3 + (-2 : ℝ) * x + 0) by
        funext x; unfold H₃; ring]
      simpa [p, e] using impute_affine T (fun ω => X ω (p₃ j))
        (hobs (p₃ j)) (fun x => x ^ 3) (-2) 0
    simp_rw [hp]
    exact affine_translate S p e he
