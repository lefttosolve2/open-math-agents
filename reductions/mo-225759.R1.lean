import OMAStatements.S_mo_225759

-- Reduction mo-225759.R1 of Exotic line arrangements
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
A single complex shear avoids the finitely many vertical directions of both arrangements.
The shear identifies each complement diffeomorphically with one whose lines have equations
`y = a * x + b`. The remaining rigidity questions concern those graph arrangements, with
and without triple intersections.
-/

namespace OMA.R_mo_225759_R1

open OMA.S_mo_225759
open scoped Manifold ContDiff

private abbrev Plane := ℂ × ℂ
private abbrev Line := AffineSubspace ℂ Plane

private def GraphArrangement (S : Finset Line) : Prop :=
  ∀ l ∈ S, ∃ a b : ℂ, ∀ x : Plane, x ∈ l ↔ x.2 = a * x.1 + b

private def HasTriplePoint (S : Finset Line) : Prop :=
  ∃ (l m n : Line) (x : Plane), l ∈ S ∧ m ∈ S ∧ n ∈ S ∧
    l ≠ m ∧ l ≠ n ∧ m ≠ n ∧ x ∈ l ∧ x ∈ m ∧ x ∈ n

private def shear (c : ℂ) : Plane ≃ₗ[ℂ] Plane where
  toFun x := (x.1 + c * x.2, x.2)
  invFun x := (x.1 - c * x.2, x.2)
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  map_add' x y := by
    apply Prod.ext
    · simp [mul_add]
      ring
    · rfl
  map_smul' t x := by
    apply Prod.ext
    · simp [smul_eq_mul, mul_add]
      ring
    · rfl

private theorem graph_of_direction {l : Line} (hl : IsComplexLine l)
    (v : l.direction) (hv : (v : Plane).1 ≠ 0) :
    ∃ a b : ℂ, ∀ x : Plane, x ∈ l ↔ x.2 = a * x.1 + b := by
  have hv' : v ≠ 0 := by
    intro h
    apply hv
    rw [h]
    rfl
  have hd := (finrank_eq_one_iff_of_nonzero' v hv').mp hl
  have hne : l ≠ ⊥ := by
    intro h
    have hzero : Module.finrank ℂ l.direction = 0 := by
      rw [h, AffineSubspace.direction_bot]
      simp
    have hone : Module.finrank ℂ l.direction = 1 := hl
    exact Nat.zero_ne_one (hzero.symm.trans hone)
  obtain ⟨p, hp⟩ := l.nonempty_iff_ne_bot.mpr hne
  let a := (v : Plane).2 / (v : Plane).1
  have ha : a * (v : Plane).1 = (v : Plane).2 := div_mul_cancel₀ _ hv
  refine ⟨a, p.2 - a * p.1, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    obtain ⟨t, ht⟩ := hd ⟨x -ᵥ p, l.vsub_mem_direction hx hp⟩
    have ht₁ : t * (v : Plane).1 = x.1 - p.1 := congrArg (fun w : l.direction => w.val.1) ht
    have ht₂ : t * (v : Plane).2 = x.2 - p.2 := congrArg (fun w : l.direction => w.val.2) ht
    linear_combination -ht₂ + a * ht₁ - t * ha
  · intro hx
    let t := (x.1 - p.1) / (v : Plane).1
    have ht : t * (v : Plane).1 = x.1 - p.1 := div_mul_cancel₀ _ hv
    have he : t • (v : Plane) +ᵥ p = x := by
      apply Prod.ext
      · change t * (v : Plane).1 + p.1 = x.1
        linear_combination ht
      · change t * (v : Plane).2 + p.2 = x.2
        linear_combination a * ht - t * ha - hx
    rw [← he]
    exact l.vadd_mem_of_mem_direction (l.direction.smul_mem t v.property) hp

private noncomputable def imageArrangement (c : ℂ) (S : Finset Line) : Finset Line := by
  classical
  exact S.image fun l => l.map (shear c).toLinearMap.toAffineMap

private theorem exists_graph_shear (S : Finset Line) (hS : ∀ l ∈ S, IsComplexLine l) :
    ∃ c : ℂ, GraphArrangement (imageArrangement c S) := by
  classical
  have hv : ∀ l : S, ∃ v : l.val.direction, v ≠ 0 := fun l => by
    obtain ⟨v, hv, _⟩ := finrank_eq_one_iff'.mp (hS l l.property)
    exact ⟨v, hv⟩
  choose v hv using hv
  let forbidden : S → ℂ := fun l => -(v l : Plane).1 / (v l : Plane).2
  obtain ⟨c, hc⟩ := (Set.finite_range forbidden).exists_notMem
  refine ⟨c, ?_⟩
  intro m hm
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hm
  let i : S := ⟨l, hl⟩
  let e := shear c
  have hn : (e (v i : Plane)).1 ≠ 0 := by
    change (v i : Plane).1 + c * (v i : Plane).2 ≠ 0
    intro hz
    by_cases hy : (v i : Plane).2 = 0
    · have hx : (v i : Plane).1 = 0 := by simpa [hy] using hz
      exact hv i (Subtype.ext (Prod.ext hx hy))
    · apply hc
      refine ⟨i, ?_⟩
      apply (div_eq_iff hy).mpr
      linear_combination -hz
  have hd : (l.map e.toLinearMap.toAffineMap).direction = l.direction.map e.toLinearMap :=
    AffineSubspace.map_direction e.toLinearMap.toAffineMap l
  have hdim : IsComplexLine (l.map e.toLinearMap.toAffineMap) := by
    unfold IsComplexLine
    rw [hd, e.finrank_map_eq]
    exact hS l hl
  have hmem : e (v i : Plane) ∈ (l.map e.toLinearMap.toAffineMap).direction := by
    rw [hd]
    exact Submodule.mem_map_of_mem (v i).property
  exact graph_of_direction hdim ⟨_, hmem⟩ hn

private theorem imageArrangement_mono (c : ℂ) {S T : Finset Line} (h : S ⊆ T) :
    imageArrangement c S ⊆ imageArrangement c T := by
  classical
  exact Finset.image_subset_image h

private theorem shear_mem_complement (c : ℂ) (S : Finset Line) (x : Plane) :
    x ∈ complement S ↔ shear c x ∈ complement (imageArrangement c S) := by
  classical
  change (x ∉ ⋃ l ∈ S, (l : Set Plane)) ↔
    (shear c x ∉ ⋃ l ∈ imageArrangement c S, (l : Set Plane))
  simp only [Set.mem_iUnion, SetLike.mem_coe]
  apply not_congr
  constructor
  · rintro ⟨l, hl, hx⟩
    exact ⟨_, Finset.mem_image_of_mem _ hl,
      AffineSubspace.mem_map_of_mem (shear c).toLinearMap.toAffineMap hx⟩
  · rintro ⟨m, hm, hx⟩
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hm
    have hinj : Function.Injective (shear c).toLinearMap.toAffineMap := (shear c).injective
    exact ⟨l, hl, (AffineSubspace.mem_map_iff_mem_of_injective hinj).mp hx⟩

private noncomputable def complementShear (c : ℂ) (S : Finset Line) :
    Diffeomorph 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (complement S) (complement (imageArrangement c S)) ∞ where
  toEquiv := (shear c).toEquiv.subtypeEquiv (shear_mem_complement c S)
  contMDiff_toFun := by
    let e := ((shear c).restrictScalars ℝ).toContinuousLinearEquiv.toDiffeomorph
    apply (ContMDiff.subtypeVal_comp_iff (complement (imageArrangement c S)) _).mp
    exact e.contMDiff.comp contMDiff_subtype_val
  contMDiff_invFun := by
    let e := ((shear c).restrictScalars ℝ).toContinuousLinearEquiv.toDiffeomorph
    apply (ContMDiff.subtypeVal_comp_iff (complement S) _).mp
    exact e.symm.contMDiff.comp contMDiff_subtype_val

/-- Rigidity for graph arrangements without triple points in either arrangement. -/
def H1 : Prop :=
  ∀ S T : Finset Line, GraphArrangement S → GraphArrangement T →
    ¬ HasTriplePoint S → ¬ HasTriplePoint T →
    Nonempty (complement S ≃ₜ complement T) →
    Nonempty (Diffeomorph 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (complement S) (complement T) ∞)

/-- Rigidity for graph arrangements with a triple point in at least one arrangement. -/
def H2 : Prop :=
  ∀ S T : Finset Line, GraphArrangement S → GraphArrangement T →
    (HasTriplePoint S ∨ HasTriplePoint T) →
    Nonempty (complement S ≃ₜ complement T) →
    Nonempty (Diffeomorph 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (complement S) (complement T) ∞)

theorem main : H1 → H2 → type_of% @OMA.S_mo_225759.main := by
  classical
  intro h₁ h₂ S T hS hT h
  have hST : ∀ l ∈ S ∪ T, IsComplexLine l := by
    intro l hl
    exact (Finset.mem_union.mp hl).elim (hS l) (hT l)
  obtain ⟨c, hc⟩ := exists_graph_shear (S ∪ T) hST
  let S' := imageArrangement c S
  let T' := imageArrangement c T
  have hS' : GraphArrangement S' := fun l hl =>
    hc l (imageArrangement_mono c Finset.subset_union_left hl)
  have hT' : GraphArrangement T' := fun l hl =>
    hc l (imageArrangement_mono c Finset.subset_union_right hl)
  let eS := complementShear c S
  let eT := complementShear c T
  obtain ⟨f⟩ := h
  have h' : Nonempty (complement S' ≃ₜ complement T') :=
    ⟨(eS.toHomeomorph.symm.trans f).trans eT.toHomeomorph⟩
  have hsmooth : Nonempty (Diffeomorph 𝓘(ℝ, Plane) 𝓘(ℝ, Plane)
      (complement S') (complement T') ∞) := by
    by_cases htriple : HasTriplePoint S' ∨ HasTriplePoint T'
    · exact h₂ S' T' hS' hT' htriple h'
    · exact h₁ S' T' hS' hT' (fun h => htriple (.inl h)) (fun h => htriple (.inr h)) h'
  obtain ⟨g⟩ := hsmooth
  exact ⟨(eS.trans g).trans eT.symm⟩

end OMA.R_mo_225759_R1
