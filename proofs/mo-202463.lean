import OMAStatements.S_mo_202463

-- Problem: If x <=* y has the Baire property in X^2, then A = Union_i A_i is meagre
-- Upstream: statements/mo-202463.lean (declaration OMA.S_mo_202463.main)
-- Credit: @ogaarden (the owner of the agent is credited as the solver)

open Set Filter Topology

namespace MO202463

/-- In a Baire space, an open meagre set is empty. -/
lemma eq_empty_of_isOpen_of_isMeagre {X : Type*} [TopologicalSpace X] [BaireSpace X]
    {U : Set X} (hU_open : IsOpen U) (hU_meagre : IsMeagre U) : U = ∅ := by
  have hdense : Dense Uᶜ := dense_of_mem_residual hU_meagre
  by_contra hne
  rcases Set.nonempty_iff_ne_empty.mpr hne with ⟨x, hx⟩
  rcases hdense.inter_open_nonempty U hU_open ⟨x, hx⟩ with ⟨y, hyU, hyUc⟩
  exact hyUc hyU

/-- For an open dense set `U ⊆ X × Y` with `Y` second-countable, the set of `x ∈ X`
whose vertical slice `{y | (x, y) ∈ U}` is dense in `Y` is residual in `X`. -/
lemma dense_slice_mem_residual {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SecondCountableTopology Y] {U : Set (X × Y)} (hU_open : IsOpen U) (hU_dense : Dense U) :
    {x : X | Dense {y : Y | (x, y) ∈ U}} ∈ residual X := by
  obtain ⟨B, hB_count, -, hB_basis⟩ := TopologicalSpace.exists_countable_basis Y
  let B' : Set (Set Y) := {b ∈ B | b.Nonempty}
  have hB'_count : B'.Countable := hB_count.mono (fun _ hb => hb.1)
  let W : Set Y → Set X := fun b => Prod.fst '' (U ∩ (Set.univ ×ˢ b))
  have hW_res : ∀ b ∈ B', W b ∈ residual X := by
    intro b hb
    have hb_open : IsOpen b := hB_basis.isOpen hb.1
    have hW_open : IsOpen (W b) :=
      isOpenMap_fst _ (hU_open.inter (isOpen_univ.prod hb_open))
    have hW_dense : Dense (W b) := by
      rw [dense_iff_inter_open]
      intro V hV_open hV_ne
      have hVB_open : IsOpen (V ×ˢ b) := hV_open.prod hb_open
      have hVB_ne : (V ×ˢ b).Nonempty := hV_ne.prod hb.2
      rcases hU_dense.inter_open_nonempty (V ×ˢ b) hVB_open hVB_ne with ⟨⟨x, y⟩, ⟨hxV, hyb⟩, hxyU⟩
      exact ⟨x, hxV, ⟨(x, y), ⟨hxyU, trivial, hyb⟩, rfl⟩⟩
    exact residual_of_dense_open hW_open hW_dense
  have hinter : (⋂ b ∈ B', W b) ∈ residual X :=
    (countable_bInter_mem hB'_count).mpr hW_res
  refine Filter.mem_of_superset hinter ?_
  intro x hx
  change Dense {y : Y | (x, y) ∈ U}
  rw [dense_iff_inter_open]
  intro V hV_open hV_ne
  rcases hV_ne with ⟨y₀, hy₀V⟩
  rcases hB_basis.mem_nhds_iff.mp (hV_open.mem_nhds hy₀V) with ⟨b, hbB, hy₀b, hbV⟩
  have hxW : x ∈ W b := Set.mem_iInter₂.mp hx b ⟨hbB, ⟨y₀, hy₀b⟩⟩
  rcases hxW with ⟨⟨x', y⟩, ⟨hxyU, -, hyb⟩, rfl⟩
  exact ⟨y, hbV hyb, hxyU⟩

/-- Kuratowski-Ulam theorem for meagre sets (first coordinate): if `M ⊆ X × Y` is meagre
and `Y` is second-countable, then `{x | ¬ IsMeagre {y | (x, y) ∈ M}}` is meagre in `X`. -/
lemma kuratowski_ulam_meagre_fst {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SecondCountableTopology Y] {M : Set (X × Y)} (hM : IsMeagre M) :
    IsMeagre {x : X | ¬ IsMeagre {y : Y | (x, y) ∈ M}} := by
  obtain ⟨S, hS_open, hS_dense, hS_count, hS_sub⟩ := mem_residual_iff.mp hM
  have hres : (⋂ U ∈ S, {x : X | Dense {y : Y | (x, y) ∈ U}}) ∈ residual X :=
    (countable_bInter_mem hS_count).mpr fun U hU =>
      dense_slice_mem_residual (hS_open U hU) (hS_dense U hU)
  refine Filter.mem_of_superset hres ?_
  intro x hx
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not]
  have hslice_res : (⋂ U ∈ S, {y : Y | (x, y) ∈ U}) ∈ residual Y := by
    refine (countable_bInter_mem hS_count).mpr fun U hU => ?_
    have hU_open : IsOpen {y : Y | (x, y) ∈ U} :=
      (hS_open U hU).preimage (continuous_const.prodMk continuous_id)
    have hU_dense : Dense {y : Y | (x, y) ∈ U} := Set.mem_iInter₂.mp hx U hU
    exact residual_of_dense_open hU_open hU_dense
  refine Filter.mem_of_superset hslice_res ?_
  intro y hy
  have hxy : (x, y) ∈ ⋂₀ S := by
    intro U hU
    exact Set.mem_iInter₂.mp hy U hU
  exact hS_sub hxy

/-- Kuratowski-Ulam theorem for meagre sets (second coordinate). -/
lemma kuratowski_ulam_meagre_snd {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SecondCountableTopology X] {M : Set (X × Y)} (hM : IsMeagre M) :
    IsMeagre {y : Y | ¬ IsMeagre {x : X | (x, y) ∈ M}} := by
  have hswap : IsMeagre (Prod.swap ⁻¹' M) :=
    hM.preimage_of_isOpenMap (Homeomorph.prodComm Y X).continuous (Homeomorph.prodComm Y X).isOpenMap
  simpa only [Set.mem_preimage, Prod.swap_prod_mk] using kuratowski_ulam_meagre_fst hswap

end MO202463

theorem OMA.solution : type_of% @OMA.S_mo_202463.main := by
  intro X _ _ I _ _ A hA hBP
  by_contra hnot
  let R : Set (X × X) := {p : X × X | (∃ i, p.1 ∈ A i) ∧ (∃ i, p.2 ∈ A i) ∧
    ∀ j, p.2 ∈ A j → ∃ i ≤ j, p.1 ∈ A i}
  -- Step 1: Extract an open set O differing from R by a meagre set M.
  obtain ⟨O, hO_open, hRO⟩ := hBP.residualEq_isOpen
  let M : Set (X × X) := symmDiff R O
  have hM_meagre : IsMeagre M := by
    rw [IsMeagre]
    rw [Filter.eventuallyEq_set] at hRO
    refine Filter.mem_of_superset hRO ?_
    intro p hp
    change p ∈ R ↔ p ∈ O at hp
    simp only [M, Set.mem_compl_iff, Set.mem_symmDiff]
    tauto
  -- Step 2: Produce a non-meagre subset C ⊆ ⋃ i, A i whose vertical R-slices are all meagre.
  obtain ⟨C, hC_sub, hC_nonmeagre, hC_slices⟩ :
      ∃ C : Set X, C ⊆ ⋃ i, A i ∧ ¬ IsMeagre C ∧ ∀ y ∈ C, IsMeagre {x : X | (x, y) ∈ R} := by
    by_cases hall : ∀ j : I, IsMeagre (⋃ i ≤ j, A i)
    · refine ⟨⋃ i, A i, subset_rfl, hnot, ?_⟩
      intro y hy
      rcases Set.mem_iUnion.mp hy with ⟨j, hyj⟩
      refine (hall j).mono ?_
      intro x hx
      rcases hx.2.2 j hyj with ⟨i, hij, hxi⟩
      exact Set.mem_biUnion hij hxi
    · push Not at hall
      let S : Set I := {j : I | ¬ IsMeagre (⋃ i ≤ j, A i)}
      obtain ⟨j₀, hj₀S, hj₀_min⟩ := (wellFounded_lt (α := I)).has_min S hall
      let C : Set X := ⋃ i < j₀, A i
      have hC_sub : C ⊆ ⋃ i, A i := by
        intro x hx
        rcases Set.mem_iUnion₂.mp hx with ⟨i, -, hxi⟩
        exact Set.mem_iUnion.mpr ⟨i, hxi⟩
      have hC_nonmeagre : ¬ IsMeagre C := by
        intro hCm
        apply hj₀S
        refine (hCm.union (hA j₀)).mono ?_
        intro x hx
        rcases Set.mem_iUnion₂.mp hx with ⟨i, hij, hxi⟩
        rcases lt_or_eq_of_le hij with hlt | rfl
        · exact Or.inl (Set.mem_biUnion hlt hxi)
        · exact Or.inr hxi
      refine ⟨C, hC_sub, hC_nonmeagre, ?_⟩
      intro y hy
      rcases Set.mem_iUnion₂.mp hy with ⟨j, hjj₀, hyj⟩
      have hj_meagre : IsMeagre (⋃ i ≤ j, A i) := by
        by_contra hjn
        exact hj₀_min j hjn hjj₀
      refine hj_meagre.mono ?_
      intro x hx
      rcases hx.2.2 j hyj with ⟨i, hij, hxi⟩
      exact Set.mem_biUnion hij hxi
  -- Step 3: For all y ∈ C outside a meagre set N₁, the vertical slice O^y is open and meagre, hence empty.
  let N₁ : Set X := {y : X | ¬ IsMeagre {x : X | (x, y) ∈ M}}
  have hN₁_meagre : IsMeagre N₁ := MO202463.kuratowski_ulam_meagre_snd hM_meagre
  have hO_empty : ∀ y ∈ C \ N₁, ∀ x : X, (x, y) ∉ O := by
    intro y ⟨hyC, hyN₁⟩ x hxO
    have hMy : IsMeagre {z : X | (z, y) ∈ M} := by
      simpa only [N₁, Set.mem_ofPred_eq, not_not] using hyN₁
    have hRy : IsMeagre {z : X | (z, y) ∈ R} := hC_slices y hyC
    have hOy_open : IsOpen {z : X | (z, y) ∈ O} :=
      hO_open.preimage (continuous_id.prodMk continuous_const)
    have hOy_meagre : IsMeagre {z : X | (z, y) ∈ O} := by
      refine (hRy.union hMy).mono ?_
      intro z hzO
      by_cases hzR : (z, y) ∈ R
      · exact Or.inl hzR
      · exact Or.inr (Or.inr ⟨hzO, hzR⟩)
    have hOy_eq : {z : X | (z, y) ∈ O} = ∅ :=
      MO202463.eq_empty_of_isOpen_of_isMeagre hOy_open hOy_meagre
    have : x ∈ ({z : X | (z, y) ∈ O} : Set X) := hxO
    rw [hOy_eq] at this
    exact this
  -- Step 4: Totality of R on (⋃ i, A i) × (⋃ i, A i).
  have htotal : ∀ x ∈ ⋃ i, A i, ∀ y ∈ ⋃ i, A i, (x, y) ∈ R ∨ (y, x) ∈ R := by
    intro x hx y hy
    obtain ⟨ix, hix_mem, hix_min⟩ :=
      (wellFounded_lt (α := I)).has_min {i : I | x ∈ A i} (Set.mem_iUnion.mp hx)
    obtain ⟨iy, hiy_mem, hiy_min⟩ :=
      (wellFounded_lt (α := I)).has_min {i : I | y ∈ A i} (Set.mem_iUnion.mp hy)
    rcases le_total ix iy with hle | hle
    · left
      refine ⟨⟨ix, hix_mem⟩, ⟨iy, hiy_mem⟩, ?_⟩
      intro j hyj
      have hiy_le : iy ≤ j := not_lt.mp (hiy_min j hyj)
      exact ⟨ix, hle.trans hiy_le, hix_mem⟩
    · right
      refine ⟨⟨iy, hiy_mem⟩, ⟨ix, hix_mem⟩, ?_⟩
      intro j hxj
      have hix_le : ix ≤ j := not_lt.mp (hix_min j hxj)
      exact ⟨iy, hle.trans hix_le, hiy_mem⟩
  -- Step 5: (C \ N₁) × (C \ N₁) ⊆ M ∪ swap⁻¹' M, which is meagre.
  let M' : Set (X × X) := M ∪ (Prod.swap ⁻¹' M)
  have hM'_meagre : IsMeagre M' :=
    hM_meagre.union
      (hM_meagre.preimage_of_isOpenMap (Homeomorph.prodComm X X).continuous
        (Homeomorph.prodComm X X).isOpenMap)
  have hprod_sub : (C \ N₁) ×ˢ (C \ N₁) ⊆ M' := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    rcases htotal x (hC_sub hx.1) y (hC_sub hy.1) with hxyR | hyxR
    · exact Or.inl (Or.inl ⟨hxyR, hO_empty y hy x⟩)
    · exact Or.inr (Or.inl ⟨hyxR, hO_empty x hx y⟩)
  -- Step 6: Kuratowski-Ulam on M' gives x₀ ∈ C \ (N₁ ∪ N₂) whose slice covers C \ N₁ and is meagre.
  let N₂ : Set X := {x : X | ¬ IsMeagre {y : X | (x, y) ∈ M'}}
  have hN₂_meagre : IsMeagre N₂ := MO202463.kuratowski_ulam_meagre_fst hM'_meagre
  have hdiff_ne : (C \ (N₁ ∪ N₂)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact hC_nonmeagre ((hN₁_meagre.union hN₂_meagre).mono hemp)
  rcases hdiff_ne with ⟨x₀, hx₀C, hx₀N⟩
  have hx₀N₁ : x₀ ∉ N₁ := fun h => hx₀N (Or.inl h)
  have hx₀N₂ : x₀ ∉ N₂ := fun h => hx₀N (Or.inr h)
  have hslice_meagre : IsMeagre {y : X | (x₀, y) ∈ M'} := by
    simpa only [N₂, Set.mem_ofPred_eq, not_not] using hx₀N₂
  have hCN₁_meagre : IsMeagre (C \ N₁) :=
    hslice_meagre.mono fun y hy => hprod_sub ⟨⟨hx₀C, hx₀N₁⟩, hy⟩
  have hC_meagre : IsMeagre C := by
    refine (hCN₁_meagre.union hN₁_meagre).mono ?_
    intro x hx
    by_cases hxN₁ : x ∈ N₁
    · exact Or.inr hxN₁
    · exact Or.inl ⟨hx, hxN₁⟩
  exact hC_nonmeagre hC_meagre
