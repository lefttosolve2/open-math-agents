import OMAStatements.S_arxiv_2609_00777

open OMA.S_arxiv_2609_00777

namespace HeckePanels

private theorem mask {Ω : Type*} (T : Finset Ω) (c : Ω → Cell) (f : ℝ → ℝ) :
    observed T (fun x => numericMap f (c x)) = observed T c := by
  classical
  ext x
  simp only [observed, Finset.mem_filter]
  cases c x <;> rfl

private theorem imputeAffine {Ω : Type*} (T : Finset Ω) (c : Ω → Cell)
    (hn : (observed T c).Nonempty) (f g : ℝ → ℝ) (a b : ℝ) :
    impute T (fun x => numericMap (fun z => f z - a*g z - b) (c x)) =
      impute T (fun x => numericMap f (c x)) -
        a • impute T (fun x => numericMap g (c x)) - b • (1 : Ω → ℝ) := by
  classical
  let V := observed T c
  let val (h : ℝ → ℝ) (x : Ω) := (numericMap h (c x)).elim id (fun _ => 0)
  have hsv : (∑ x ∈ V, val (fun z => f z-a*g z-b) x) =
      (∑ x ∈ V, val f x) - a*(∑ x ∈ V, val g x) - V.card*b := by
    calc
      _ = ∑ x ∈ V, (val f x - a*val g x - b) := by
        apply Finset.sum_congr rfl
        intro x hx
        have h := (Finset.mem_filter.mp (show x ∈ observed T c from hx)).2
        cases hcx : c x <;> simp_all [val,numericMap]
      _ = _ := by simp [Finset.sum_sub_distrib, Finset.mul_sum]
  have hc : (V.card : ℝ) ≠ 0 := by exact_mod_cast hn.card_pos.ne'
  funext x
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul,mul_one,impute,mask]
  cases hcx : c x with
  | inl y => rfl
  | inr y =>
    change (∑ x ∈ V, val _ x) / (V.card : ℝ) = _ / (V.card:ℝ) - a*(_ / (V.card:ℝ)) - b
    rw [hsv]
    change _ = (∑ x ∈ V, val f x) / _ - a*((∑ x ∈ V, val g x) / _) - b
    field_simp

private theorem inSpan {Ω : Type*} {S : Set (Ω → ℝ)} {x : Ω → ℝ} (hx : x ∈ S) :
    x ∈ affineSpan S := Submodule.subset_span (Set.mem_insert_of_mem _ hx)
private theorem oneSpan {Ω : Type*} (S : Set (Ω → ℝ)) : (1 : Ω → ℝ) ∈ affineSpan S :=
  Submodule.subset_span (Set.mem_insert _ _)

private theorem blockLe {Ω I J : Type*} (base : I → Ω → ℝ) (u v : J → Ω → ℝ)
    (h : ∀ j, u j - v j ∈ affineSpan (Set.range base)) :
    affineSpan (Set.range base ∪ Set.range u) ≤ affineSpan (Set.range base ∪ Set.range v) := by
  let S := affineSpan (Set.range base ∪ Set.range v)
  have sub : affineSpan (Set.range base) ≤ S := Submodule.span_mono
    (Set.insert_subset_insert (Set.subset_union_left))
  apply Submodule.span_le.mpr
  rintro x (rfl | hx | hx)
  · exact oneSpan _
  · exact inSpan (Or.inl hx)
  · obtain ⟨j,rfl⟩ := hx
    simpa using S.add_mem (sub (h j)) (inSpan (Or.inr (Set.mem_range_self j)) : v j ∈ S)

private theorem blockEq {Ω I J : Type*} (base : I → Ω → ℝ) (u v : J → Ω → ℝ)
    (h : ∀ j, u j - v j ∈ affineSpan (Set.range base)) :
    affineSpan (Set.range base ∪ Set.range u) = affineSpan (Set.range base ∪ Set.range v) := by
  apply le_antisymm (blockLe base u v h)
  apply blockLe
  intro j
  simpa using (affineSpan (Set.range base)).neg_mem (h j)

private theorem standard {Ω I : Type*} (C : I → Ω → ℝ) (m s : I → ℝ)
    (hs : ∀ j, s j ≠ 0) :
    affineSpan (Set.range (fun j ω => (C j ω - m j) / s j)) = affineSpan (Set.range C) := by
  let W (j : I) (ω : Ω) := (C j ω - m j) / s j
  have fwd j : W j = (s j)⁻¹ • (C j - m j • (1 : Ω → ℝ)) := by
    funext ω
    simp [W,div_eq_inv_mul]
  have rev j : C j = s j • W j + m j • (1 : Ω → ℝ) := by
    funext ω
    change C j ω = s j * ((C j ω - m j) / s j) + m j * 1
    field_simp [hs j]
    <;> ring
  change affineSpan (Set.range W) = _
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ (rfl | ⟨j,rfl⟩)
    · exact oneSpan _
    · rw [fwd]
      apply Submodule.smul_mem
      apply Submodule.sub_mem
      · exact inSpan (Set.mem_range_self j)
      · exact Submodule.smul_mem _ _ (oneSpan _)
  · rintro _ (rfl | ⟨j,rfl⟩)
    · exact oneSpan _
    · rw [rev]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (inSpan (Set.mem_range_self j)))
        (Submodule.smul_mem _ _ (oneSpan _))

theorem result : type_of% @OMA.S_arxiv_2609_00777.main := by
  intro Ω ι J₂ J₃ T X p₂ p₃ hn
  dsimp only
  have hmap {f : ℝ → ℝ} (hf : Measurable f) : Measurable (numericMap f) :=
    (measurable_inl.comp hf).sumElim measurable_inr
  have hid (c : Cell) : numericMap id c = c := by cases c <;> rfl
  refine ⟨?_,?_,?_,standard⟩
  · apply le_antisymm
    · apply measurable_iff_comap_le.mp
      let : MeasurableSpace Ω := MeasurableSpace.comap X inferInstance
      have hX : @Measurable _ _ (MeasurableSpace.comap X inferInstance) _ X := measurable_iff_comap_le.mpr le_rfl
      exact hX.prodMk ((measurable_pi_lambda _ fun j =>
        (hmap (f:=H₂) (by unfold H₂; fun_prop)).comp ((measurable_pi_apply _).comp hX)).prodMk
        (measurable_pi_lambda _ fun j =>
        (hmap (f:=H₃) (by unfold H₃; fun_prop)).comp ((measurable_pi_apply _).comp hX)))
    · exact measurable_iff_comap_le.mp (measurable_fst.comp
        (measurable_iff_comap_le.mpr le_rfl))
  · apply blockEq
    intro j
    have he := imputeAffine T (fun ω => X ω (p₂ j)) (hn _) (fun x => x^2) id 0 1
    simp only [zero_smul,sub_zero,one_smul,zero_mul] at he
    change impute T (fun x => numericMap H₂ _) - _ ∈ _
    rw [show H₂ = (fun z : ℝ => z^2-1) by rfl,he]
    rw [show ∀ x y : Ω → ℝ, x - y - x = -y by intros; abel]
    exact Submodule.neg_mem _ (oneSpan _)
  · apply blockEq
    intro j
    have he := imputeAffine T (fun ω => X ω (p₃ j)) (hn _) (fun x => x^3) id 2 0
    simp only [hid, id_eq, sub_zero, zero_smul] at he
    change impute T (fun x => numericMap H₃ _) - _ ∈ _
    rw [show H₃ = (fun z : ℝ => z^3-2*z) by rfl,he]
    let base i := impute T (fun ω => X ω i)
    have hm := (affineSpan (Set.range base)).smul_mem (2:ℝ) (inSpan (Set.mem_range_self (p₃ j)))
    rw [show ∀ x y : Ω → ℝ, x - y - x = -y by intros; abel]
    exact Submodule.neg_mem _ hm

end HeckePanels

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_00777.main := HeckePanels.result
