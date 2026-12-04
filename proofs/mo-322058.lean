import OMAStatements.S_mo_322058

open Topology unitInterval

namespace OMA.S_mo_322058

private lemma isOpen_prop_iff (s : Set Prop) :
    IsOpen s ↔ (False ∈ s → True ∈ s) := by
  constructor
  · intro hs
    induction hs with
    | basic u hu =>
      rcases hu with rfl
      intro hF
      exfalso
      have h : False = True := hF
      exact h ▸ trivial
    | univ =>
      intro _
      trivial
    | inter u v _ _ ihu ihv =>
      intro hF
      exact ⟨ihu hF.1, ihv hF.2⟩
    | sUnion S _ ih =>
      rintro ⟨u, huS, hFu⟩
      exact ⟨u, huS, ih u huS hFu⟩
  · intro h
    by_cases hF : False ∈ s
    · have hT : True ∈ s := h hF
      have huniv : s = Set.univ := by
        ext p
        simp only [Set.mem_univ, iff_true]
        by_cases hp : p
        · rwa [eq_true hp]
        · rwa [eq_false hp]
      rw [huniv]
      exact isOpen_univ
    · by_cases hT : True ∈ s
      · have hsing : s = {True} := by
          ext p
          simp only [Set.mem_singleton_iff]
          constructor
          · intro hp
            by_cases hpt : p
            · exact eq_true hpt
            · rw [eq_false hpt] at hp
              exact (hF hp).elim
          · rintro rfl
            exact hT
        rw [hsing]
        exact TopologicalSpace.isOpen_generateFrom_of_mem rfl
      · have hemp : s = ∅ := by
          ext p
          simp only [Set.mem_empty_iff_false, iff_false]
          intro hp
          by_cases hpt : p
          · rw [eq_true hpt] at hp
            exact hT hp
          · rw [eq_false hpt] at hp
            exact hF hp
        rw [hemp]
        exact isOpen_empty

private lemma phi_continuous : Continuous phi := by
  rw [continuous_def]
  intro s hs
  have hFT : False ∈ s → True ∈ s := (isOpen_prop_iff s).mp hs
  intro p hp q hqp
  change phi p ∈ s at hp
  change phi q ∈ s
  by_cases hq : phi q
  · have hT : phi q = True := eq_true hq
    rw [hT]
    by_cases hp' : phi p
    · rwa [eq_true hp'] at hp
    · rw [eq_false hp'] at hp
      exact hFT hp
  · have hp_false : ¬ phi p := by
      intro hp'
      apply hq
      rcases hp' with hp0 | hp10
      · exfalso
        have : (q.level : ℕ) < (p.level : ℕ) := hqp
        rw [hp0] at this
        simp at this
      · rw [hp10] at hqp
        left
        have : (q.level : ℕ) < 1 := hqp
        exact Fin.ext (by omega)
    have hpeq : phi p = False := eq_false hp_false
    have hqeq : phi q = False := eq_false hq
    rw [hqeq, ← hpeq]
    exact hp

private lemma phi_isOpenMap : IsOpenMap phi := by
  intro U hU
  rw [isOpen_prop_iff]
  rintro ⟨p, hpU, hpF⟩
  have hp0 : p.level ≠ 0 := by
    intro h0
    have hpT : phi p := Or.inl h0
    have : True = False := (eq_true hpT).symm.trans hpF
    exact this ▸ trivial
  have hlt : (⟨0, 0⟩ : Pt).level < p.level := by
    change (0 : ℕ) < (p.level : ℕ)
    have : (p.level : ℕ) ≠ 0 := fun h => hp0 (Fin.ext h)
    omega
  have h0U : (⟨0, 0⟩ : Pt) ∈ U := hU p hpU ⟨0, 0⟩ hlt
  refine ⟨⟨0, 0⟩, h0U, ?_⟩
  exact eq_true (Or.inl rfl)

private lemma ultrafilter_eq_pure_pt (U : Ultrafilter Pt) : ∃ p : Pt, U = pure p := by
  by_contra h
  have hnot : ∀ p : Pt, ({p} : Set Pt)ᶜ ∈ U := by
    intro p
    rcases Ultrafilter.mem_or_compl_mem U {p} with hmem | hcmem
    · exfalso
      apply h
      refine ⟨p, ?_⟩
      apply Ultrafilter.coe_injective
      refine le_antisymm (Filter.le_pure_iff.mpr hmem) ?_
      intro s hs
      have hint : (s ∩ {p}) ∈ U := Filter.inter_mem hs hmem
      rcases U.nonempty_of_mem hint with ⟨q, hqs, hqp⟩
      have hq : q = p := hqp
      exact hq ▸ hqs
    · exact hcmem
  have hall : (⋂ p : Pt, ({p} : Set Pt)ᶜ) ∈ U := Filter.iInter_mem.mpr hnot
  have hemp : (⋂ p : Pt, ({p} : Set Pt)ᶜ) = ∅ := by
    ext p; simp
  rw [hemp] at hall
  exact U.empty_notMem hall

private lemma phi_isProperMap : IsProperMap phi := by
  rw [isProperMap_iff_ultrafilter]
  refine ⟨phi_continuous, ?_⟩
  intro U y hUy
  obtain ⟨p, rfl⟩ := ultrafilter_eq_pure_pt U
  have hUy' : ∀ s ∈ 𝓝 y, phi p ∈ s := by
    intro s hs
    have hmem := hUy hs
    simpa using hmem
  by_cases hpy : phi p = y
  · refine ⟨p, hpy, ?_⟩
    rw [Ultrafilter.coe_pure]
    exact pure_le_nhds p
  · have hyF : y = False := by
      by_cases hy : y
      · exfalso
        have hyT : y = True := eq_true hy
        rw [hyT] at hUy' hpy
        have hopen : IsOpen ({True} : Set Prop) :=
          (isOpen_prop_iff {True}).mpr (fun h => by exfalso; exact (h : False = True) ▸ trivial)
        have hmem : phi p ∈ ({True} : Set Prop) :=
          hUy' {True} (hopen.mem_nhds rfl)
        exact hpy hmem
      · exact eq_false hy
    have hpT : phi p := by
      by_contra hpF
      exact hpy ((eq_false hpF).trans hyF.symm)
    have hplt : p.level < (⟨2, 0⟩ : Pt).level := by
      rcases hpT with h0 | h10
      · rw [h0]; decide
      · rw [h10]; decide
    refine ⟨⟨2, 0⟩, ?_, ?_⟩
    · rw [hyF]
      refine eq_false (fun h => ?_)
      rcases h with h0 | h10
      · simp at h0
      · simp at h10
    · rw [Ultrafilter.coe_pure]
      intro s hs
      rcases mem_nhds_iff.mp hs with ⟨V, hVs, hVopen, h2V⟩
      exact hVs (hVopen ⟨2, 0⟩ h2V p hplt)

private lemma contractible_of_homotopy {X : Type*} [TopologicalSpace X] (pt : X)
    (H : (ContinuousMap.id X).Homotopy (ContinuousMap.const X pt)) :
    ContractibleSpace X :=
  ⟨⟨{ toFun := ContinuousMap.const X ()
      invFun := ContinuousMap.const Unit pt
      left_inv := ⟨H.symm⟩
      right_inv := ContinuousMap.Homotopic.refl _ }⟩⟩

private lemma prop_subset_contractible (S : Set Prop) (hT : True ∈ S) :
    ContractibleSpace S := by
  let pt : S := ⟨True, hT⟩
  have hcont : Continuous (fun p : I × S => if (p.1 : ℝ) < 1 then pt else p.2) := by
    rw [continuous_def]
    intro U hU
    by_cases hemp : U = ∅
    · rw [hemp, Set.preimage_empty]; exact isOpen_empty
    · have hne : U.Nonempty := Set.nonempty_iff_ne_empty.mpr hemp
      rcases isOpen_induced_iff.mp hU with ⟨V, hVopen, rfl⟩
      have hVFT : False ∈ V → True ∈ V := (isOpen_prop_iff V).mp hVopen
      have hptU : pt ∈ Subtype.val ⁻¹' V := by
        rcases hne with ⟨⟨y, hyS⟩, hyV⟩
        have hyV' : y ∈ V := hyV
        change True ∈ V
        by_cases hy : y
        · rwa [eq_true hy] at hyV'
        · rw [eq_false hy] at hyV'
          exact hVFT hyV'
      have hpre :
          (fun p : I × S => if (p.1 : ℝ) < 1 then pt else p.2) ⁻¹' (Subtype.val ⁻¹' V) =
          ({t : I | (t : ℝ) < 1} ×ˢ Set.univ) ∪ (Set.univ ×ˢ (Subtype.val ⁻¹' V)) := by
        ext ⟨t, x⟩
        simp only [Set.mem_preimage, Set.mem_union, Set.mem_prod, Set.mem_ofPred_eq,
          Set.mem_univ, and_true, true_and]
        by_cases ht : (t : ℝ) < 1
        · simp only [ht, ↓reduceIte, true_or, iff_true]
          exact hptU
        · simp [ht]
      rw [hpre]
      refine IsOpen.union ?_ ?_
      · exact (isOpen_lt continuous_subtype_val continuous_const).prod isOpen_univ
      · exact isOpen_univ.prod hU
  let H : ContinuousMap.Homotopy (ContinuousMap.const S pt) (ContinuousMap.id S) :=
    { toFun := fun p => if (p.1 : ℝ) < 1 then pt else p.2
      continuous_toFun := hcont
      map_zero_left := fun _ => by simp
      map_one_left := fun _ => by simp }
  exact contractible_of_homotopy pt H.symm

private lemma prop_contractible : ContractibleSpace Prop := by
  have : ContractibleSpace (Set.univ : Set Prop) := prop_subset_contractible Set.univ trivial
  let e : Prop ≃ₜ (Set.univ : Set Prop) := (Homeomorph.Set.univ Prop).symm
  exact e.contractibleSpace

private lemma prop_stronglyLocallyContractible : StronglyLocallyContractibleSpace Prop := by
  constructor
  intro y
  refine ⟨fun t => ?_⟩
  constructor
  · intro ht
    rcases mem_nhds_iff.mp ht with ⟨U, hUt, hUopen, hyU⟩
    have hT : True ∈ U := by
      by_cases hy : y
      · rwa [eq_true hy] at hyU
      · rw [eq_false hy] at hyU
        exact (isOpen_prop_iff U).mp hUopen hyU
    exact ⟨U, ⟨hUopen.mem_nhds hyU, prop_subset_contractible U hT⟩, hUt⟩
  · rintro ⟨U, ⟨hU, _⟩, hUt⟩
    exact Filter.mem_of_superset hU hUt

private lemma prop_locallyContractible : LocallyContractibleSpace Prop := by
  unfold LocallyContractibleSpace
  intro y U hU
  rcases mem_nhds_iff.mp hU with ⟨V, hVU, hVopen, hyV⟩
  have hT : True ∈ V := by
    by_cases hy : y
    · rwa [eq_true hy] at hyV
    · rw [eq_false hy] at hyV
      exact (isOpen_prop_iff V).mp hVopen hyV
  refine ⟨V, hVU, hVopen.mem_nhds hyV, ?_⟩
  rcases (prop_subset_contractible V hT).hequiv_unit' with ⟨e⟩
  rcases e.left_inv with ⟨H0⟩
  let H := H0.symm
  let inc := ContinuousMap.inclusion hVU
  let pt : U := inc (e.invFun ())
  refine ⟨pt, ⟨{
    toFun := fun p => inc (H p)
    continuous_toFun := inc.continuous.comp H.continuous
    map_zero_left := fun x => congrArg inc (H.map_zero_left x)
    map_one_left := fun x => congrArg inc (H.map_one_left x)
  }⟩⟩

private lemma fiber_true_contractible : ContractibleSpace (phi ⁻¹' {True}) := by
  let F := phi ⁻¹' {True}
  let top : F := ⟨⟨1, 0⟩, eq_true (Or.inr rfl)⟩
  have hcont : Continuous (fun p : I × F => if (p.1 : ℝ) < 1 then p.2 else top) := by
    rw [continuous_def]
    intro U hU
    rcases isOpen_induced_iff.mp hU with ⟨V, hVopen, rfl⟩
    by_cases htop : top ∈ Subtype.val ⁻¹' V
    · have huniv : Subtype.val ⁻¹' V = (Set.univ : Set F) := by
        ext ⟨q, hqF⟩
        simp only [Set.mem_preimage, Set.mem_univ, iff_true]
        have hqphi : phi q := by
          have : phi q = True := hqF
          exact this ▸ trivial
        rcases hqphi with hq0 | hq10
        · have hlt : q.level < (⟨1, 0⟩ : Pt).level := by rw [hq0]; decide
          exact hVopen ⟨1, 0⟩ htop q hlt
        · rw [hq10]; exact htop
      rw [huniv, Set.preimage_univ]
      exact isOpen_univ
    · have hpre :
          (fun p : I × F => if (p.1 : ℝ) < 1 then p.2 else top) ⁻¹' (Subtype.val ⁻¹' V) =
          {t : I | (t : ℝ) < 1} ×ˢ (Subtype.val ⁻¹' V) := by
        ext ⟨t, x⟩
        simp only [Set.mem_preimage, Set.mem_prod, Set.mem_ofPred_eq]
        by_cases ht : (t : ℝ) < 1
        · simp [ht]
        · simp only [ht, ↓reduceIte, false_and, iff_false]
          exact htop
      rw [hpre]
      exact (isOpen_lt continuous_subtype_val continuous_const).prod hU
  let H : ContinuousMap.Homotopy (ContinuousMap.id F) (ContinuousMap.const F top) :=
    { toFun := fun p => if (p.1 : ℝ) < 1 then p.2 else top
      continuous_toFun := hcont
      map_zero_left := fun _ => by simp
      map_one_left := fun _ => by simp }
  exact contractible_of_homotopy top H

private lemma fiber_false_contractible : ContractibleSpace (phi ⁻¹' {False}) := by
  let F := phi ⁻¹' {False}
  have hbot_mem : (⟨1, 1⟩ : Pt) ∈ F := by
    change phi ⟨1, 1⟩ = False
    refine eq_false (fun h => ?_)
    rcases h with h0 | h10
    · simp at h0
    · simp at h10
  let bot : F := ⟨⟨1, 1⟩, hbot_mem⟩
  have hcont : Continuous (fun p : I × F => if (p.1 : ℝ) < 1 then bot else p.2) := by
    rw [continuous_def]
    intro U hU
    by_cases hemp : U = ∅
    · rw [hemp, Set.preimage_empty]; exact isOpen_empty
    · have hne : U.Nonempty := Set.nonempty_iff_ne_empty.mpr hemp
      rcases isOpen_induced_iff.mp hU with ⟨V, hVopen, rfl⟩
      have hbotU : bot ∈ Subtype.val ⁻¹' V := by
        rcases hne with ⟨⟨q, hqF⟩, hqV⟩
        change (⟨1, 1⟩ : Pt) ∈ V
        have hqphi : ¬ phi q := by
          have : phi q = False := hqF
          intro h; exact ((eq_true h).symm.trans this) ▸ trivial
        rcases q with ⟨ql, qi⟩
        fin_cases ql
        · exfalso; exact hqphi (Or.inl rfl)
        · fin_cases qi
          · exfalso; exact hqphi (Or.inr rfl)
          · exact hqV
        · exact hVopen ⟨2, qi⟩ hqV ⟨1, 1⟩ (by show (1 : Fin 3) < 2; decide)
      have hpre :
          (fun p : I × F => if (p.1 : ℝ) < 1 then bot else p.2) ⁻¹' (Subtype.val ⁻¹' V) =
          ({t : I | (t : ℝ) < 1} ×ˢ Set.univ) ∪ (Set.univ ×ˢ (Subtype.val ⁻¹' V)) := by
        ext ⟨t, x⟩
        simp only [Set.mem_preimage, Set.mem_union, Set.mem_prod, Set.mem_ofPred_eq,
          Set.mem_univ, and_true, true_and]
        by_cases ht : (t : ℝ) < 1
        · simp only [ht, ↓reduceIte, true_or, iff_true]
          exact hbotU
        · simp [ht]
      rw [hpre]
      exact ((isOpen_lt continuous_subtype_val continuous_const).prod isOpen_univ).union
        (isOpen_univ.prod hU)
  let H : ContinuousMap.Homotopy (ContinuousMap.const F bot) (ContinuousMap.id F) :=
    { toFun := fun p => if (p.1 : ℝ) < 1 then bot else p.2
      continuous_toFun := hcont
      map_zero_left := fun _ => by simp
      map_one_left := fun _ => by simp }
  exact contractible_of_homotopy bot H.symm

private def lePt (p q : Pt) : Prop := p = q ∨ p.level < q.level

private lemma isOpen_downSet (q : Pt) : IsOpen {r : Pt | lePt r q} := by
  intro r hr s hsr
  rcases hr with rfl | hrq
  · exact Or.inr hsr
  · exact Or.inr (lt_trans hsr hrq)

private lemma continuous_mono_lePt {g : Pt → Pt} (hg : Continuous g) {p q : Pt}
    (h : lePt p q) : lePt (g p) (g q) := by
  rcases h with rfl | hlt
  · exact Or.inl rfl
  · have hopen : IsOpen (g ⁻¹' {r : Pt | lePt r (g q)}) := (isOpen_downSet (g q)).preimage hg
    have hq : q ∈ g ⁻¹' {r : Pt | lePt r (g q)} := Or.inl rfl
    exact hopen q hq p hlt

private lemma rigid_down {g : Pt → Pt} (hg : Continuous g) (hle : ∀ p, lePt (g p) p) :
    ∀ p, g p = p := by
  have h0 : ∀ i : Fin 2, g ⟨0, i⟩ = ⟨0, i⟩ := by
    intro i
    rcases hle ⟨0, i⟩ with heq | hlt
    · exact heq
    · exfalso
      have : ((g ⟨0, i⟩).level : ℕ) < 0 := hlt
      omega
  have h1 : ∀ i : Fin 2, g ⟨1, i⟩ = ⟨1, i⟩ := by
    intro i
    have h00 : lePt ⟨0, 0⟩ (g ⟨1, i⟩) := by
      rw [← h0 0]
      exact continuous_mono_lePt hg (Or.inr (by show (0 : Fin 3) < 1; decide))
    have h01 : lePt ⟨0, 1⟩ (g ⟨1, i⟩) := by
      rw [← h0 1]
      exact continuous_mono_lePt hg (Or.inr (by show (0 : Fin 3) < 1; decide))
    rcases hle ⟨1, i⟩ with heq | hlt
    · exact heq
    · exfalso
      have hgl0 : (g ⟨1, i⟩).level = 0 := Fin.ext (by
        have : ((g ⟨1, i⟩).level : ℕ) < 1 := hlt
        omega)
      rcases h00 with heq0 | hlt0
      · rcases h01 with heq1 | hlt1
        · have : (⟨0, 0⟩ : Pt) = ⟨0, 1⟩ := heq0.trans heq1.symm
          simp at this
        · rw [hgl0] at hlt1; exact (lt_irrefl _ hlt1).elim
      · rw [hgl0] at hlt0; exact (lt_irrefl _ hlt0).elim
  have h2 : ∀ i : Fin 2, g ⟨2, i⟩ = ⟨2, i⟩ := by
    intro i
    have h10 : lePt ⟨1, 0⟩ (g ⟨2, i⟩) := by
      rw [← h1 0]
      exact continuous_mono_lePt hg (Or.inr (by show (1 : Fin 3) < 2; decide))
    have h11 : lePt ⟨1, 1⟩ (g ⟨2, i⟩) := by
      rw [← h1 1]
      exact continuous_mono_lePt hg (Or.inr (by show (1 : Fin 3) < 2; decide))
    rcases hle ⟨2, i⟩ with heq | hlt
    · exact heq
    · exfalso
      have hgl1 : ((g ⟨2, i⟩).level : ℕ) ≤ 1 := by
        have : ((g ⟨2, i⟩).level : ℕ) < 2 := hlt
        omega
      rcases h10 with heq0 | hlt0
      · rcases h11 with heq1 | hlt1
        · have : (⟨1, 0⟩ : Pt) = ⟨1, 1⟩ := heq0.trans heq1.symm
          simp at this
        · have : 1 < ((g ⟨2, i⟩).level : ℕ) := hlt1
          omega
      · have : 1 < ((g ⟨2, i⟩).level : ℕ) := hlt0
        omega
  intro ⟨l, i⟩
  fin_cases l
  · exact h0 i
  · exact h1 i
  · exact h2 i

private lemma rigid_up {g : Pt → Pt} (hg : Continuous g) (hle : ∀ p, lePt p (g p)) :
    ∀ p, g p = p := by
  have h2 : ∀ i : Fin 2, g ⟨2, i⟩ = ⟨2, i⟩ := by
    intro i
    rcases hle ⟨2, i⟩ with heq | hlt
    · exact heq.symm
    · exfalso
      have : 2 < ((g ⟨2, i⟩).level : ℕ) := hlt
      have := (g ⟨2, i⟩).level.isLt
      omega
  have h1 : ∀ i : Fin 2, g ⟨1, i⟩ = ⟨1, i⟩ := by
    intro i
    have h20 : lePt (g ⟨1, i⟩) ⟨2, 0⟩ := by
      rw [← h2 0]
      exact continuous_mono_lePt hg (Or.inr (by show (1 : Fin 3) < 2; decide))
    have h21 : lePt (g ⟨1, i⟩) ⟨2, 1⟩ := by
      rw [← h2 1]
      exact continuous_mono_lePt hg (Or.inr (by show (1 : Fin 3) < 2; decide))
    rcases hle ⟨1, i⟩ with heq | hlt
    · exact heq.symm
    · exfalso
      have hgl2 : (g ⟨1, i⟩).level = 2 := Fin.ext (by
        have h1lt : 1 < ((g ⟨1, i⟩).level : ℕ) := hlt
        have := (g ⟨1, i⟩).level.isLt
        omega)
      rcases h20 with heq0 | hlt0
      · rcases h21 with heq1 | hlt1
        · have : (⟨2, 0⟩ : Pt) = ⟨2, 1⟩ := heq0.symm.trans heq1
          simp at this
        · rw [hgl2] at hlt1; exact (lt_irrefl _ hlt1).elim
      · rw [hgl2] at hlt0; exact (lt_irrefl _ hlt0).elim
  have h0 : ∀ i : Fin 2, g ⟨0, i⟩ = ⟨0, i⟩ := by
    intro i
    have h10 : lePt (g ⟨0, i⟩) ⟨1, 0⟩ := by
      rw [← h1 0]
      exact continuous_mono_lePt hg (Or.inr (by show (0 : Fin 3) < 1; decide))
    have h11 : lePt (g ⟨0, i⟩) ⟨1, 1⟩ := by
      rw [← h1 1]
      exact continuous_mono_lePt hg (Or.inr (by show (0 : Fin 3) < 1; decide))
    rcases hle ⟨0, i⟩ with heq | hlt
    · exact heq.symm
    · exfalso
      have hgl1 : 1 ≤ ((g ⟨0, i⟩).level : ℕ) := by
        have : 0 < ((g ⟨0, i⟩).level : ℕ) := hlt
        omega
      rcases h10 with heq0 | hlt0
      · rcases h11 with heq1 | hlt1
        · have : (⟨1, 0⟩ : Pt) = ⟨1, 1⟩ := heq0.symm.trans heq1
          simp at this
        · have : ((g ⟨0, i⟩).level : ℕ) < 1 := hlt1
          omega
      · have : ((g ⟨0, i⟩).level : ℕ) < 1 := hlt0
        omega
  intro ⟨l, i⟩
  fin_cases l
  · exact h0 i
  · exact h1 i
  · exact h2 i

private lemma not_contractible_pt : ¬ ContractibleSpace Pt := by
  intro hc
  rcases hc.hequiv_unit' with ⟨e⟩
  rcases e.left_inv with ⟨H0⟩
  let H := H0.symm
  let c : Pt := e.invFun ()
  have hH0 : ∀ p : Pt, H (0, p) = p := fun p => H.map_zero_left p
  have hH1 : ∀ p : Pt, H (1, p) = c := fun p => H.map_one_left p
  let S : Set I := {t : I | ∀ p : Pt, H (t, p) = p}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    intro t₀ ht₀
    let W : Set I := ⋂ p : Pt, {t : I | lePt (H (t, p)) p}
    refine ⟨W, ?_, ?_, ?_⟩
    · intro t ht
      have hg_cont : Continuous (fun p : Pt => H (t, p)) :=
        H.continuous.comp (continuous_const.prodMk continuous_id)
      have hle : ∀ p : Pt, lePt (H (t, p)) p := fun p => Set.mem_iInter.mp ht p
      exact rigid_down hg_cont hle
    · refine isOpen_iInter_of_finite fun p => ?_
      have hcp : Continuous (fun t : I => H (t, p)) :=
        H.continuous.comp (continuous_id.prodMk continuous_const)
      exact (isOpen_downSet p).preimage hcp
    · refine Set.mem_iInter.mpr fun p => ?_
      change lePt (H (t₀, p)) p
      rw [ht₀ p]
      exact Or.inl rfl
  have hSc_open : IsOpen Sᶜ := by
    rw [isOpen_iff_forall_mem_open]
    intro t₀ ht₀
    let g : Pt → Pt := fun p => H (t₀, p)
    have hg_cont : Continuous g :=
      H.continuous.comp (continuous_const.prodMk continuous_id)
    let W : Set I := ⋂ p : Pt, {t : I | lePt (H (t, p)) (g p)}
    refine ⟨W, ?_, ?_, ?_⟩
    · intro t ht htS
      have hle : ∀ p : Pt, lePt p (g p) := by
        intro p
        have hmem : lePt (H (t, p)) (g p) := Set.mem_iInter.mp ht p
        rwa [htS p] at hmem
      exact ht₀ (rigid_up hg_cont hle)
    · refine isOpen_iInter_of_finite fun p => ?_
      have hcp : Continuous (fun t : I => H (t, p)) :=
        H.continuous.comp (continuous_id.prodMk continuous_const)
      exact (isOpen_downSet (g p)).preimage hcp
    · refine Set.mem_iInter.mpr fun p => ?_
      exact Or.inl rfl
  have hclopen : IsClopen S := ⟨isOpen_compl_iff.mp hSc_open, hS_open⟩
  have h0S : (0 : I) ∈ S := hH0
  have hSuniv : S = Set.univ := by
    rcases isClopen_iff.mp hclopen with hemp | huniv
    · exfalso
      rw [hemp] at h0S
      exact h0S
    · exact huniv
  have h1S : (1 : I) ∈ S := hSuniv ▸ Set.mem_univ (1 : I)
  have heq0 : c = ⟨0, 0⟩ := (hH1 ⟨0, 0⟩).symm.trans (h1S ⟨0, 0⟩)
  have heq1 : c = ⟨0, 1⟩ := (hH1 ⟨0, 1⟩).symm.trans (h1S ⟨0, 1⟩)
  have hcontra : (⟨0, 0⟩ : Pt) = ⟨0, 1⟩ := heq0.symm.trans heq1
  simp at hcontra

end OMA.S_mo_322058

theorem OMA.solution : type_of% @OMA.S_mo_322058.main := by
  refine ⟨OMA.S_mo_322058.phi_continuous,
    OMA.S_mo_322058.phi_isOpenMap,
    OMA.S_mo_322058.phi_isProperMap,
    OMA.S_mo_322058.prop_contractible,
    OMA.S_mo_322058.prop_locallyContractible,
    OMA.S_mo_322058.prop_stronglyLocallyContractible,
    ?_,
    OMA.S_mo_322058.not_contractible_pt⟩
  intro y
  by_cases hy : y
  · rw [eq_true hy]
    exact OMA.S_mo_322058.fiber_true_contractible
  · rw [eq_false hy]
    exact OMA.S_mo_322058.fiber_false_contractible
