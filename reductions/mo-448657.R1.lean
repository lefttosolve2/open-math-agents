import OMAStatements.S_mo_448657

-- Target: mo-448657
-- Source: https://mathoverflow.net/questions/448657 (LoliDeveloper)

namespace OMA.R_mo_448657_R1

open Set Topology

/-- Finite-dimensional cube fixed points impose every finite initial block of the
fixed-point equations in the Hilbert cube. Compactness imposes them simultaneously. -/
theorem hilbert_cube_fixed_point
    (hfinite : ∀ n : ℕ, ∀ g : (Fin n → unitInterval) → (Fin n → unitInterval),
      Continuous g → ∃ x, g x = x)
    (f : (ℕ → unitInterval) → (ℕ → unitInterval)) (hf : Continuous f) : ∃ x, f x = x := by
  classical
  let T : ℕ → Set (ℕ → unitInterval) := fun n => {x | ∀ i : Fin n, f x i = x i}
  have hclosed (n : ℕ) : IsClosed (T n) := by
    change IsClosed {x | ∀ i : Fin n, f x i = x i}
    rw [show {x | ∀ i : Fin n, f x i = x i} = ⋂ i : Fin n, {x | f x i = x i} by ext; simp]
    exact isClosed_iInter fun i => isClosed_eq ((continuous_apply i.val).comp hf) (continuous_apply i.val)
  have hnonempty (n : ℕ) : (T n).Nonempty := by
    let j (x : Fin n → unitInterval) (i : ℕ) : unitInterval :=
      if h : i < n then x ⟨i, h⟩ else 0
    have hj : Continuous j := by
      apply continuous_pi
      intro i
      by_cases h : i < n
      · simpa only [j, dif_pos h] using (continuous_apply (⟨i, h⟩ : Fin n) :
          Continuous (fun x : Fin n → unitInterval => x ⟨i, h⟩))
      · simpa only [j, dif_neg h] using (continuous_const :
          Continuous (fun _ : Fin n → unitInterval => (0 : unitInterval)))
    let g (x : Fin n → unitInterval) (i : Fin n) := f (j x) i
    obtain ⟨x, hx⟩ := hfinite n g (continuous_pi fun i => (continuous_apply i.val).comp (hf.comp hj))
    refine ⟨j x, fun i => ?_⟩
    simpa only [g, j, dif_pos i.isLt, Fin.eta] using congrFun hx i
  have hdecreasing (n : ℕ) : T (n + 1) ⊆ T n :=
    fun _ hx i => hx ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    T hdecreasing hnonempty (hclosed 0).isCompact hclosed
  exact ⟨x, funext fun i => mem_iInter.mp hx (i + 1) ⟨i, Nat.lt_succ_self i⟩⟩

/-- A map from an open neighborhood of a compact set to a contractible target
extends to the whole regular normal ambient space while preserving its values on that set. -/
theorem extend_near_compact {Y X : Type*} [TopologicalSpace Y] [RegularSpace Y]
    [NormalSpace Y] [TopologicalSpace X] [ContractibleSpace X]
    {K U : Set Y} (hK : IsCompact K) (hKclosed : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U)
    (r : U → X) (hr : Continuous r) :
    ∃ g : Y → X, Continuous g ∧ ∀ y (hy : y ∈ K), g y = r ⟨y, hKU hy⟩ := by
  classical
  obtain ⟨V, hV, hKV, hVU⟩ := hK.exists_isOpen_closure_subset (hU.mem_nhdsSet.mpr hKU)
  obtain ⟨t, ht0, ht1, htrange⟩ := exists_continuous_zero_one_of_isClosed hKclosed hV.isClosed_compl
    (disjoint_compl_right_iff_subset.mpr hKV)
  let φ : C(Y, unitInterval) := ⟨fun y => ⟨t y, htrange y⟩, t.continuous.subtype_mk _⟩
  obtain ⟨x₀, ⟨H⟩⟩ := id_nullhomotopic X
  let g (y : Y) : X := if hy : y ∈ closure V then H (φ y, r ⟨y, hVU hy⟩) else x₀
  have hgc : ContinuousOn g (closure V) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hh : Continuous (fun y : closure V => H (φ y, r (inclusion hVU y))) :=
      H.continuous.comp ((φ.continuous.comp continuous_subtype_val).prodMk
        (hr.comp (continuous_inclusion hVU)))
    convert hh using 1
    funext y
    simp only [Set.domRestrict_apply, g, dif_pos y.property]
  have hgo : EqOn g (fun _ => x₀) Vᶜ := by
    intro y hy
    by_cases hycl : y ∈ closure V
    · have hφ : φ y = 1 := Subtype.ext (ht1 hy)
      simpa only [g, dif_pos hycl, hφ, ContinuousMap.const_apply] using H.apply_one (r ⟨y, hVU hycl⟩)
    · simp [g, hycl]
  have hgu : ContinuousOn g (closure V ∪ Vᶜ) :=
    hgc.union_of_isClosed (continuous_const.continuousOn.congr hgo) isClosed_closure hV.isClosed_compl
  have hcover : closure V ∪ Vᶜ = univ := eq_univ_iff_forall.mpr fun y => by
    by_cases hy : y ∈ V
    · exact Or.inl (subset_closure hy)
    · exact Or.inr hy
  refine ⟨g, continuousOn_univ.mp (hcover ▸ hgu), fun y hy => ?_⟩
  have hycl : y ∈ closure V := subset_closure (hKV hy)
  have hφ : φ y = 0 := Subtype.ext (ht0 hy)
  simpa only [g, dif_pos hycl, hφ, ContinuousMap.id_apply] using H.apply_zero (r ⟨y, hKU hy⟩)

/-- The finite-dimensional Brouwer theorem. -/
def H1 : Prop :=
  ∀ n : ℕ, ∀ g : (Fin n → unitInterval) → (Fin n → unitInterval),
    Continuous g → ∃ x, g x = x

/-- Approximate neighborhood retractions of compact contractible locally connected
subspaces of the Hilbert cube, with closeness expressed by diagonal neighborhoods. -/
def H2 : Prop :=
  ∀ K : Set (ℕ → unitInterval), IsCompact K → ConnectedSpace K → LocallyConnectedSpace K →
    ContractibleSpace K → ∀ W : Set (K × K), IsOpen W → (∀ x : K, (x, x) ∈ W) →
    ∃ U : Set (ℕ → unitInterval), IsOpen U ∧ ∃ hKU : K ⊆ U,
      ∃ r : U → K, Continuous r ∧ ∀ x : K, (r (inclusion hKU x), x) ∈ W

theorem main : H1 → H2 → type_of% @OMA.S_mo_448657.main := by
  intro hfinite hlocal X _ _ _ _ _ f hf
  obtain ⟨e, he⟩ := Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X := X)
  let K := range e
  let E : X ≃ₜ K := he.toHomeomorph
  have hK : IsCompact K := isCompact_range he.continuous
  have : ConnectedSpace K := E.surjective.connectedSpace E.continuous
  have : LocallyConnectedSpace K := E.symm.isOpenEmbedding.locallyConnectedSpace
  have : ContractibleSpace K := E.symm.contractibleSpace
  let F : K → K := E ∘ f ∘ E.symm
  have hF : Continuous F := E.continuous.comp (hf.comp E.symm.continuous)
  by_contra! hno
  let W : Set (K × K) := {p | F p.1 ≠ p.2}
  have hW : IsOpen W := (isClosed_eq (hF.comp continuous_fst) continuous_snd).isOpen_compl
  have hdiag (x : K) : (x, x) ∈ W := fun hx => hno (E.symm x) (by
    simpa only [F, Function.comp_apply, E.symm_apply_apply] using congrArg E.symm hx)
  obtain ⟨U, hU, hKU, r, hr, hgood⟩ := hlocal K hK ‹ConnectedSpace K› ‹LocallyConnectedSpace K›
    ‹ContractibleSpace K› W hW hdiag
  obtain ⟨g, hg, hgr⟩ := extend_near_compact hK hK.isClosed hU hKU r hr
  obtain ⟨y, hy⟩ := hilbert_cube_fixed_point hfinite (fun y => (F (g y) : ℕ → unitInterval))
    (continuous_subtype_val.comp (hF.comp hg))
  have hyK : y ∈ K := hy ▸ (F (g y)).property
  let x : K := ⟨y, hyK⟩
  have hfx : F (g y) = x := Subtype.ext hy
  have hrg : g y = r (inclusion hKU x) := hgr y hyK
  exact (hgood x) (hrg ▸ hfx)

end OMA.R_mo_448657_R1
