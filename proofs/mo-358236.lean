import OMAStatements.S_mo_358236

/-!
The counterexample: `Option ℕ`, where the open sets are `univ` and the subsets not containing
`none` (so `ℕ` is discrete and `none` has `univ` as its only neighbourhood). It is compact and
`T₀`, every subset is locally connected, and `range some` is not compact, so the space is not
Noetherian.
-/

namespace OMA.P_mo_358236

open Set Topology

/-- `ℕ` with the discrete topology and an extra point `none` whose only neighbourhood is
everything. -/
instance T : TopologicalSpace (Option ℕ) where
  IsOpen U := U = univ ∨ none ∉ U
  isOpen_univ := Or.inl rfl
  isOpen_inter s t hs ht := by
    rcases hs with rfl | hs
    · simpa using ht
    · right; intro h; exact hs h.1
  isOpen_sUnion S hS := by
    by_cases h : none ∈ ⋃₀ S
    · left
      obtain ⟨s, hs, hn⟩ := mem_sUnion.1 h
      rcases hS s hs with rfl | h'
      · exact eq_univ_of_univ_subset (subset_sUnion_of_mem hs)
      · exact absurd hn h'
    · exact Or.inr h

theorem isOpen_iff' (U : Set (Option ℕ)) : IsOpen U ↔ U = univ ∨ none ∉ U := Iff.rfl

theorem compact : CompactSpace (Option ℕ) := by
  constructor
  rw [isCompact_iff_finite_subcover]
  intro ι U hU hcov
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov (mem_univ none))
  refine ⟨{i}, ?_⟩
  rcases hU i with h | h
  · intro x _
    simp [h]
  · exact absurd hi h

theorem t0 : T0Space (Option ℕ) := by
  rw [t0Space_iff_exists_isOpen_xor_mem]
  intro x y hxy
  cases x with
  | some a =>
    refine ⟨{some a}, Or.inr (by simp), ?_⟩
    simp [Ne.symm hxy]
  | none =>
    cases y with
    | none => exact absurd rfl hxy
    | some b =>
      refine ⟨{some b}, Or.inr (by simp), ?_⟩
      simp

theorem open_none (C : Set (Option ℕ)) (V : Set C) (hV : IsOpen V) (x : C) (hx : x.1 = none)
    (hxV : x ∈ V) : V = univ := by
  obtain ⟨t, ht, rfl⟩ := isOpen_induced_iff.1 hV
  rcases ht with rfl | ht
  · simp
  · exfalso
    apply ht
    rw [← hx]
    exact hxV

theorem basis_of_min {Y : Type} [TopologicalSpace Y] (x : Y) (U : Set Y) (hUo : IsOpen U)
    (hxU : x ∈ U) (hUc : IsConnected U) (hmin : ∀ V : Set Y, IsOpen V → x ∈ V → U ⊆ V) :
    (𝓝 x).HasBasis (fun s : Set Y => IsOpen s ∧ x ∈ s ∧ IsConnected s) id := by
  refine ⟨fun t => ⟨fun ht => ?_, ?_⟩⟩
  · obtain ⟨V, hVt, hVo, hxV⟩ := mem_nhds_iff.1 ht
    exact ⟨U, ⟨hUo, hxU, hUc⟩, (hmin V hVo hxV).trans hVt⟩
  · rintro ⟨s, ⟨hso, hxs, _⟩, hst⟩
    exact Filter.mem_of_superset (hso.mem_nhds hxs) hst

theorem lc (C : Set (Option ℕ)) : LocallyConnectedSpace C := by
  constructor
  intro x
  rcases hx : x.1 with _ | a
  · apply basis_of_min x univ isOpen_univ (mem_univ x)
    · refine ⟨⟨x, mem_univ x⟩, ?_⟩
      intro u v hu hv hcov hu' hv'
      rcases hcov (mem_univ x) with hxu | hxv
      · have := open_none C u hu x hx hxu
        obtain ⟨q, _, hq⟩ := hv'
        exact ⟨q, mem_univ q, by rw [this]; exact mem_univ q, hq⟩
      · have := open_none C v hv x hx hxv
        obtain ⟨q, _, hq⟩ := hu'
        exact ⟨q, mem_univ q, hq, by rw [this]; exact mem_univ q⟩
    · intro V hV hxV
      rw [open_none C V hV x hx hxV]
  · apply basis_of_min x {x}
    · rw [isOpen_induced_iff]
      refine ⟨{some a}, Or.inr (by simp), ?_⟩
      ext y
      simp only [mem_preimage, mem_singleton_iff]
      constructor
      · intro hy; exact Subtype.ext (hy.trans hx.symm)
      · rintro rfl; exact hx
    · exact mem_singleton x
    · exact isConnected_singleton
    · intro V _ hxV
      exact singleton_subset_iff.2 hxV

theorem not_noeth : ¬ TopologicalSpace.NoetherianSpace (Option ℕ) := by
  intro hN
  have hc := (TopologicalSpace.noetherianSpace_iff_isCompact.1 hN) (range (some : ℕ → Option ℕ))
  rw [isCompact_iff_finite_subcover] at hc
  obtain ⟨t, ht⟩ := hc (fun a : ℕ => ({some a} : Set (Option ℕ))) (fun a => Or.inr (by simp))
    (by
      rintro _ ⟨a, rfl⟩
      exact mem_iUnion.2 ⟨a, mem_singleton _⟩)
  have := ht (mem_range_self (t.sup id + 1))
  simp only [mem_iUnion, mem_singleton_iff, Option.some.injEq] at this
  obtain ⟨a, ha, hEq⟩ := this
  have := Finset.le_sup (f := id) ha
  simp only [id] at this
  omega

theorem key : ¬ ∀ (X : Type) [TopologicalSpace X], CompactSpace X → T0Space X →
    (∀ C : Set X, IsClosed C → LocallyConnectedSpace C) →
    TopologicalSpace.NoetherianSpace X := by
  intro h
  exact not_noeth (h (Option ℕ) compact t0 (fun C _ => lc C))

end OMA.P_mo_358236

theorem OMA.solution : type_of% @OMA.S_mo_358236.main := OMA.P_mo_358236.key
