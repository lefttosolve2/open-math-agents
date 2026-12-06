import OMAStatements.S_mo_488858

open Set

namespace OMA.S_mo_488858

/-- Ordinary points are isolated. Every neighborhood of `limit` contains
`shadow` and all ordinary points in some real interval around zero. -/
private inductive Space where
  | limit
  | shadow
  | ordinary (r : ℝ)

private instance : TopologicalSpace Space where
  IsOpen U := Space.limit ∈ U → Space.shadow ∈ U ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, |r| < ε → Space.ordinary r ∈ U
  isOpen_univ := fun _ => ⟨mem_univ _, 1, zero_lt_one, fun _ _ => mem_univ _⟩
  isOpen_inter := by
    intro U V hU hV h
    obtain ⟨hu, ε, hε, hεU⟩ := hU h.1
    obtain ⟨hv, δ, hδ, hδV⟩ := hV h.2
    exact ⟨⟨hu, hv⟩, min ε δ, lt_min hε hδ, fun r hr =>
      ⟨hεU r (hr.trans_le (min_le_left _ _)), hδV r (hr.trans_le (min_le_right _ _))⟩⟩
  isOpen_sUnion := by
    intro S hS h
    obtain ⟨U, huS, hu⟩ := mem_sUnion.mp h
    obtain ⟨hs, ε, hε, hεU⟩ := hS U huS hu
    exact ⟨mem_sUnion.mpr ⟨U, huS, hs⟩, ε, hε,
      fun r hr => mem_sUnion.mpr ⟨U, huS, hεU r hr⟩⟩

private theorem shadow_mem {U : Set Space} (hU : IsOpen U) (h : Space.limit ∈ U) :
    Space.shadow ∈ U :=
  (hU h).1

private theorem isolated_subtype {U : Set Space} (x : U) (hx : x.val ≠ Space.limit) :
    IsOpen ({x} : Set U) := by
  have ho : IsOpen ({x.val} : Set Space) := fun h => (hx (mem_singleton_iff.mp h).symm).elim
  convert ho.preimage continuous_subtype_val using 1
  ext y
  change y = x ↔ y.val = x.val
  exact ⟨congrArg Subtype.val, Subtype.ext⟩

private theorem shadow_of_open {U : Set Space} {x : U} (hx : x.val = Space.limit)
    (hU : IsOpen U) {V : Set U} (hV : IsOpen V) (hxV : x ∈ V) :
    ∃ y : U, y.val = Space.shadow ∧ y ∈ V := by
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hV
  have hlimU : Space.limit ∈ U := hx ▸ x.property
  have hlimW : Space.limit ∈ W := hx ▸ hxV
  exact ⟨⟨Space.shadow, shadow_mem hU hlimU⟩, rfl, shadow_mem hW hlimW⟩

private theorem weak : WLLPO Space := by
  intro U hU f
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hn := hx.1.1
  have hp := hx.1.2
  have hi := hx.2
  by_cases hlim : x.val = Space.limit
  · have hnonpos : f x ≤ 0 :=
      closure_minimal (fun _ hz => le_of_lt hz)
        (isClosed_le (map_continuous f) continuous_const) hn
    have hnonneg : 0 ≤ f x :=
      closure_minimal (fun _ hz => le_of_lt hz)
        (isClosed_le continuous_const (map_continuous f)) hp
    have hz : f x = 0 := le_antisymm hnonpos hnonneg
    obtain ⟨y, hys, hyi⟩ := shadow_of_open hlim hU isOpen_interior hi
    have hyz : f y = 0 := by
      by_contra hy
      have ho : IsOpen (f ⁻¹' ({f y} : Set ℝ)ᶜ) :=
        isClosed_singleton.isOpen_compl.preimage (map_continuous f)
      have hxo : x ∈ f ⁻¹' ({f y} : Set ℝ)ᶜ := by
        change f x ≠ f y
        simpa [hz] using Ne.symm hy
      obtain ⟨z, hzs, hzo⟩ := shadow_of_open hlim hU ho hxo
      have hzy : z = y := Subtype.ext (hzs.trans hys.symm)
      subst z
      exact hzo (mem_singleton _)
    have hyc := interior_subset hyi
    have hysingle := isolated_subtype y (by simpa [hys])
    obtain ⟨z, hz₁, hz₂⟩ := mem_closure_iff.mp hyc _ hysingle (mem_singleton _)
    have hzy : z = y := mem_singleton_iff.mp hz₁
    subst z
    exact hz₂ hyz
  · have ho := isolated_subtype x hlim
    obtain ⟨y, hy, hyneg⟩ := mem_closure_iff.mp hn _ ho (mem_singleton _)
    obtain ⟨z, hz, hzpos⟩ := mem_closure_iff.mp hp _ ho (mem_singleton _)
    have hyx : y = x := mem_singleton_iff.mp hy
    have hzx : z = x := mem_singleton_iff.mp hz
    subst y
    subst z
    exact (not_lt_of_ge (show 0 < f x from hzpos).le) hyneg

private def value : Space → ℝ
  | .limit => 0
  | .shadow => 0
  | .ordinary r => r

private theorem value_continuous : Continuous value := by
  rw [continuous_def]
  intro V hV h
  have h0 : (0 : ℝ) ∈ V := h
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV 0 h0
  refine ⟨h0, ε, hε, fun r hr => hball ?_⟩
  simpa [Metric.mem_ball, Real.dist_eq, value] using hr

private theorem not_strong : ¬ LLPO Space := by
  intro h
  let f : C((univ : Set Space), ℝ) := ⟨value ∘ Subtype.val,
    value_continuous.comp continuous_subtype_val⟩
  let x : (univ : Set Space) := ⟨Space.limit, mem_univ _⟩
  have hit (V : Set (univ : Set Space)) (hV : IsOpen V) (hx : x ∈ V) :
      ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, |r| < ε → ⟨Space.ordinary r, mem_univ _⟩ ∈ V := by
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hV
    exact (hW (show Space.limit ∈ W from hx)).2
  have hn : x ∈ closure {y | f y < 0} := by
    apply mem_closure_iff.mpr
    intro V hV hx
    obtain ⟨ε, hε, he⟩ := hit V hV hx
    refine ⟨⟨Space.ordinary (-(ε / 2)), mem_univ _⟩, he _ ?_, ?_⟩
    · rw [abs_neg, abs_of_pos (half_pos hε)]
      linarith
    · change -(ε / 2) < 0
      linarith
  have hp : x ∈ closure {y | 0 < f y} := by
    apply mem_closure_iff.mpr
    intro V hV hx
    obtain ⟨ε, hε, he⟩ := hit V hV hx
    refine ⟨⟨Space.ordinary (ε / 2), mem_univ _⟩, he _ ?_, half_pos hε⟩
    rw [abs_of_pos (half_pos hε)]
    linarith
  have hx : x ∈ closure {y | f y < 0} ∩ closure {y | 0 < f y} := ⟨hn, hp⟩
  rw [h univ isOpen_univ f] at hx
  exact hx

private theorem counterexample : ∃ (X : Type) (_ : TopologicalSpace X),
    WLLPO X ∧ ¬ LLPO X :=
  ⟨Space, inferInstance, weak, not_strong⟩

end OMA.S_mo_488858

theorem OMA.solution : type_of% @OMA.S_mo_488858.main :=
  OMA.S_mo_488858.counterexample
