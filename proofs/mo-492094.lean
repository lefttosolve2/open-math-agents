import OMAStatements.S_mo_492094

open Set Filter
open scoped Topology

private theorem connected_board {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ConnectedSpace Y] {A B : Set X} {C D : Set Y} (hcover : C ∪ D = univ)
    (hdisj : Disjoint C D) (hA : A.Nonempty) (hAc : IsPreconnected A) (hBc : IsPreconnected B)
    (hB : (B ∩ closure A).Nonempty) (hC : Dense C) :
    IsConnected ((A ×ˢ C) ∪ (B ×ˢ D)) := by
  classical
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb, hba⟩ := hB
  let P := (A ×ˢ C) ∪ (B ×ˢ D)
  have hclass (y : Y) : y ∈ C ∨ y ∈ D := by
    rw [← mem_union, hcover]
    trivial
  have hne : P.Nonempty := by
    obtain ⟨y, hy⟩ := hC.nonempty
    exact ⟨(a, y), Or.inl ⟨ha, hy⟩⟩
  refine ⟨hne, ?_⟩
  intro U V hU hV hUV hPU hPV
  by_contra hn
  let side (W : Set (X × Y)) : Set Y := {y | ∃ x : X, (x, y) ∈ P ∧ (x, y) ∈ W}
  have hsep {p : X × Y} (hp : p ∈ P) (hu : p ∈ U) (hv : p ∈ V) :
      False := hn ⟨p, hp, hu, hv⟩
  have hslice (y : Y) : IsPreconnected ({x : X | (x, y) ∈ P}) := by
    rcases hclass y with hy | hy
    · have hnd : y ∉ D := fun hd => Set.disjoint_left.mp hdisj hy hd
      simpa [P, hy, hnd, mem_prod] using hAc
    · have hnc : y ∉ C := fun hc => Set.disjoint_left.mp hdisj hc hy
      simpa [P, hy, hnc, mem_prod] using hBc
  have hsides : Disjoint (side U) (side V) := by
    refine Set.disjoint_left.mpr ?_
    rintro y ⟨x, hx, hxu⟩ ⟨z, hz, hzv⟩
    let u : Set X := (fun x => (x, y)) ⁻¹' U
    let v : Set X := (fun x => (x, y)) ⁻¹' V
    have hc : Continuous (fun x : X => (x, y)) := continuous_id.prodMk continuous_const
    have h := hslice y u v (hU.preimage hc) (hV.preimage hc)
      (fun x hx => hUV hx) ⟨x, hx, hxu⟩ ⟨z, hz, hzv⟩
    obtain ⟨w, hw, hwu, hwv⟩ := h
    exact hsep hw hwu hwv
  have hYS : univ ⊆ side U ∪ side V := by
    intro y _
    obtain ⟨x, hx⟩ : ∃ x, (x, y) ∈ P :=
      (hclass y).elim (fun hy => ⟨a, Or.inl ⟨ha, hy⟩⟩)
        (fun hy => ⟨b, Or.inr ⟨hb, hy⟩⟩)
    exact (hUV hx).elim (fun hu => Or.inl ⟨x, hx, hu⟩) (fun hv => Or.inr ⟨x, hx, hv⟩)
  have hopD (W W' : Set (X × Y)) (hW : IsOpen W) (hd : Disjoint (side W) (side W'))
      (hcover' : P ⊆ W ∪ W') {y : Y} (hy : y ∈ D) (hyW : y ∈ side W) :
      side W ∈ 𝓝 y := by
    have hbP : (b, y) ∈ P := Or.inr ⟨hb, hy⟩
    have hbW : (b, y) ∈ W := (hcover' hbP).resolve_right
      (fun h => Set.disjoint_left.mp hd hyW ⟨b, hbP, h⟩)
    obtain ⟨I, J, hIo, hIb, hJo, hJy, hIJ⟩ := mem_nhds_prod_iff'.mp (hW.mem_nhds hbW)
    obtain ⟨x, hxI, hxA⟩ := mem_closure_iff.mp hba I hIo hIb
    apply mem_of_superset (hJo.mem_nhds hJy)
    intro z hz
    exact (hclass z).elim (fun hzc => ⟨x, Or.inl ⟨hxA, hzc⟩, hIJ ⟨hxI, hz⟩⟩)
      (fun hzd => ⟨b, Or.inr ⟨hb, hzd⟩, hIJ ⟨hIb, hz⟩⟩)
  have hopen (W W' : Set (X × Y)) (hW : IsOpen W) (hW' : IsOpen W')
      (hWW' : P ⊆ W ∪ W') (hd : Disjoint (side W) (side W')) :
      IsOpen (side W) := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    rcases hclass y with hyC | hyD
    · have haP : (a, y) ∈ P := Or.inl ⟨ha, hyC⟩
      have haW : (a, y) ∈ W := (hWW' haP).resolve_right
        (fun h => Set.disjoint_left.mp hd hy ⟨a, haP, h⟩)
      let J := (fun z : Y => (a, z)) ⁻¹' W
      have hJ : IsOpen J := hW.preimage (continuous_const.prodMk continuous_id)
      have hyJ : y ∈ J := haW
      have hJC : J ∩ C ⊆ side W := fun z hz => ⟨a, Or.inl ⟨ha, hz.2⟩, hz.1⟩
      apply mem_of_superset (hJ.mem_nhds hyJ)
      intro z hz
      by_cases hzc : z ∈ C
      · exact hJC ⟨hz, hzc⟩
      · have hzd := (hclass z).resolve_left hzc
        have hbP : (b, z) ∈ P := Or.inr ⟨hb, hzd⟩
        rcases hWW' hbP with hzW | hzW'
        · exact ⟨b, hbP, hzW⟩
        · have hs' : z ∈ side W' := ⟨b, hbP, hzW'⟩
          have hn' := hopD W' W hW' hd.symm (by rw [union_comm]; exact hWW') hzd hs'
          obtain ⟨t, ht, hto, hzt⟩ := mem_nhds_iff.mp hn'
          obtain ⟨v, ⟨hvj, hvt⟩, hvc⟩ := hC.inter_open_nonempty (J ∩ t) (hJ.inter hto) ⟨z, hz, hzt⟩
          exact False.elim (Set.disjoint_left.mp hd (hJC ⟨hvj, hvc⟩) (ht hvt))
    · exact hopD W W' hW hd hWW' hyD hy
  have hU' := hopen U V hU hV hUV hsides
  have hVU : P ⊆ V ∪ U := by rw [union_comm]; exact hUV
  have hV' := hopen V U hV hU hVU hsides.symm
  obtain ⟨⟨x, y⟩, hxP, hxU⟩ := hPU
  obtain ⟨⟨z, w⟩, hzP, hzV⟩ := hPV
  rcases (isPreconnected_univ : IsPreconnected (univ : Set Y)).subset_or_subset
      hU' hV' hsides hYS with h | h
  · exact Set.disjoint_left.mp hsides (h (mem_univ w)) ⟨z, hzP, hzV⟩
  · exact Set.disjoint_left.mp hsides ⟨x, hxP, hxU⟩ (h (mem_univ y))

theorem OMA.solution : type_of% @OMA.S_mo_492094.main := by
  intro X Y _ _ _ A B C D _ _ hC hCD hA hAc hBc hB hCd hDd
  exact ⟨connected_board hC hCD hA hAc hBc hB hCd,
    connected_board (union_comm C D ▸ hC) hCD.symm hA hAc hBc hB hDd⟩
