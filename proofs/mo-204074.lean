import OMAStatements.S_mo_204074

/-!
# Finite canonical signatures for unordered vector families

Align the vectors one at a time by reflecting across bisectors. For proper
rotations, a basis minor detects the sign when the input spans the space.
Otherwise a reflection fixing the input corrects that sign. Finally take
the lexicographic minimum of the joint signature over all labellings.
-/

open Module OMA.S_mo_204074
open scoped InnerProductSpace RealInnerProductSpace

namespace Shape204074

variable {n d : ℕ} {x y : Family n d} {proper : Bool}

/-- Equal Gram entries let us align any finite subfamily. The next
reflection fixes every vector that has already been aligned. -/
theorem match_on (h : ∀ i j, ⟪x i, x j⟫ = ⟪y i, y j⟫) (s : Finset (Fin n)) :
    ∃ U : Space d ≃ₗᵢ[ℝ] Space d, ∀ j ∈ s, U (x j) = y j := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨LinearIsometryEquiv.refl ℝ _, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨U, hU⟩ := ih
    let H := (ℝ ∙ (U (x i) - y i))ᗮ
    have hn : ‖U (x i)‖ = ‖y i‖ := by
      rw [U.norm_map, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
        ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, h]
    refine ⟨U.trans H.reflection, ?_⟩
    intro j hj
    rw [LinearIsometryEquiv.trans_apply]
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact Submodule.reflection_sub hn
    · have hmem : U (x j) ∈ H := by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_right,
          U.inner_map_map, hU j hj, h, sub_self]
      exact (Submodule.reflection_mem_subspace_eq_self hmem).trans (hU j hj)

/-- Select a nonsingular ordered minor from a spanning family, even
if the original list contains repeated or zero vectors. -/
theorem nonzero_minor (hs : Submodule.span ℝ (Set.range x) = ⊤) :
    ∃ a : Fin d → Fin n, (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.det (x ∘ a) ≠ 0 := by
  obtain ⟨κ, f, _, hf, hi⟩ := exists_linearIndependent' ℝ x
  let b := Basis.mk hi (hf.trans hs).ge
  let e := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let σ := b.indexEquiv e
  refine ⟨f ∘ σ.symm, ?_⟩
  have he : x ∘ (f ∘ σ.symm) = ⇑(b.reindex σ) := by
    funext i
    rw [Basis.reindex_apply]
    simp only [b, Basis.coe_mk, Function.comp_apply]
  rw [he]
  exact (e.isUnit_det (b.reindex σ)).ne_zero

/-- A reflection in a hyperplane containing the entire input changes
orientation without changing a single input vector. -/
theorem fixing_reflection (hs : Submodule.span ℝ (Set.range x) ≠ ⊤) :
    ∃ R : Space d ≃ₗᵢ[ℝ] Space d, LinearMap.det R.toLinearMap = -1 ∧
      ∀ i, R (x i) = x i := by
  let S := Submodule.span ℝ (Set.range x)
  have ho : Sᗮ ≠ ⊥ := fun h => hs (Submodule.orthogonal_eq_bot_iff.mp h)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ho
  refine ⟨(ℝ ∙ v)ᗮ.reflection, ?_, ?_⟩
  · rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal,
      finrank_span_singleton hv0, pow_one]
  · intro i
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    exact (Submodule.mem_orthogonal S v).mp hv (x i)
      (Submodule.subset_span (Set.mem_range_self i))

/-- Drop the flattening bijection without any ambiguity about slot order. -/
theorem same_entries (h : code proper x = code proper y) :
    entries proper x = entries proper y := by
  funext i
  have ha := congrFun (congrArg ofLex h) (Fintype.equivFin (Slot n d) i)
  simpa only [code, ofLex_toLex, Function.comp_apply, Equiv.symm_apply_apply] using ha

/-- The ordered code is unchanged by a common allowed transformation. -/
theorem preserve (U : Space d ≃ₗᵢ[ℝ] Space d)
    (hd : proper = true → LinearMap.det U.toLinearMap = 1)
    (hU : ∀ i, U (x i) = y i) : code proper x = code proper y := by
  have hentries : entries proper x = entries proper y := by
    funext z
    cases z with
    | inl ij =>
      change ⟪x ij.1, x ij.2⟫ = ⟪y ij.1, y ij.2⟫
      rw [← hU, ← hU, U.inner_map_map]
    | inr a =>
      let e := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
      have hmap : U.toLinearMap ∘ (x ∘ a) = y ∘ a := by
        funext i
        exact hU (a i)
      by_cases hp : proper = true
      · have he := e.det_comp U.toLinearMap (x ∘ a)
        rw [hmap, hd hp, one_mul] at he
        subst proper
        exact he.symm
      · simp only [entries, Sum.elim_inr, if_neg hp]
  unfold code
  rw [hentries]

/-- Conversely, equal ordered codes give a single allowed map.
This includes the rank-deficient case where all maximal minors vanish. -/
theorem align (hc : code proper x = code proper y) :
    ∃ U : Space d ≃ₗᵢ[ℝ] Space d, (proper = true → LinearMap.det U.toLinearMap = 1) ∧
      ∀ i, U (x i) = y i := by
  have he := same_entries hc
  have hg : ∀ i j, ⟪x i, x j⟫ = ⟪y i, y j⟫ :=
    fun i j => congrFun he (Sum.inl (i, j))
  obtain ⟨U, hu⟩ := match_on hg Finset.univ
  have hU : ∀ i, U (x i) = y i := fun i => hu i (Finset.mem_univ i)
  by_cases hp : proper = true
  · subst proper
    by_cases hs : Submodule.span ℝ (Set.range x) = ⊤
    · obtain ⟨a, ha⟩ := nonzero_minor hs
      let e := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
      have hvol : e.det (x ∘ a) = e.det (y ∘ a) := congrFun he (Sum.inr a)
      have hmap : U.toLinearMap ∘ (x ∘ a) = y ∘ a := by
        funext i
        exact hU (a i)
      have hdet := e.det_comp U.toLinearMap (x ∘ a)
      rw [hmap, ← hvol] at hdet
      refine ⟨U, fun _ => ?_, hU⟩
      exact mul_right_cancel₀ ha (hdet.symm.trans (one_mul _).symm)
    · have habs : |LinearMap.det U.toLinearMap| = 1 := by
        rw [← LinearMap.normDet_eq_abs_det]
        exact U.toLinearIsometry.normDet_eq_one
      rcases (abs_eq zero_le_one).mp habs with hd | hd
      · exact ⟨U, fun _ => hd, hU⟩
      · obtain ⟨R, hR, hfix⟩ := fixing_reflection hs
        refine ⟨R.trans U, fun _ => ?_, ?_⟩
        · change LinearMap.det (U.toLinearMap.comp R.toLinearMap) = 1
          rw [LinearMap.det_comp, hd, hR, neg_mul_neg, one_mul]
        · intro i
          rw [LinearIsometryEquiv.trans_apply, hfix, hU]
  · exact ⟨U, fun h => (hp h).elim, hU⟩

/-- Pick the least joint code, never minimizing Gram and volume
coordinates independently. Tied minimizing permutations are harmless. -/
theorem minimizing (proper : Bool) (x : Family n d) :
    ∃ p : Equiv.Perm (Fin n), ∀ q : Equiv.Perm (Fin n),
      code proper (x ∘ p) ≤ code proper (x ∘ q) := by
  classical
  obtain ⟨p, _, hp⟩ := Finset.exists_min_image (Finset.univ : Finset (Equiv.Perm (Fin n)))
    (fun p => code proper (x ∘ p)) Finset.univ_nonempty
  exact ⟨p, fun q => hp q (Finset.mem_univ q)⟩

end Shape204074

open Shape204074

theorem OMA.solution : type_of% @OMA.S_mo_204074.main := by
  intro n d proper
  choose p hmin using fun x : Family n d => minimizing proper x
  refine ⟨fun x => code proper (x ∘ p x), fun x => ⟨p x, rfl⟩, ?_⟩
  intro x y
  constructor
  · intro h
    obtain ⟨U, hd, hU⟩ := align h
    refine ⟨(p y).symm.trans (p x), U, hd, ?_⟩
    intro i
    simpa only [Function.comp_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
      using hU ((p y).symm i)
  · rintro ⟨q, U, hd, hU⟩
    apply le_antisymm
    · apply (hmin x ((p y).trans q)).trans
      exact le_of_eq (preserve U hd (fun i => hU (p y i)))
    · apply (hmin y ((p x).trans q.symm)).trans
      apply le_of_eq
      symm
      apply preserve U hd
      intro i
      simpa only [Function.comp_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
        using hU (q.symm (p x i))
