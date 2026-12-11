import OMAStatements.S_mo_366685

namespace OMA.P_mo_366685

open SimpleGraph OMA.S_mo_366685

/-! ### Part 1: Hyperplane–Cocircuit Duality -/

private lemma dual_indep_sdiff_iff_closure_eq {α : Type*} (M : Matroid α)
    {X : Set α} (hXE : X ⊆ M.E) :
    M✶.Indep (M.E \ X) ↔ M.closure X = M.E := by
  rw [Matroid.dual_indep_iff_exists']
  constructor
  · rintro ⟨_, B, hB, hdisj⟩
    have hBX : B ⊆ X := by
      intro e heB
      by_contra heX
      exact Set.disjoint_left.mp hdisj ⟨hB.subset_ground heB, heX⟩ heB
    exact subset_antisymm (M.closure_subset_ground X)
      (hB.closure_eq ▸ M.closure_subset_closure hBX)
  · intro hcl
    refine ⟨Set.sdiff_subset, ?_⟩
    obtain ⟨B, hB⟩ := M.exists_isBasis X
    have hBbase : M.IsBase B := by
      rw [Matroid.isBase_iff_indep_closure_eq]
      exact ⟨hB.indep, hB.closure_eq_closure.trans hcl⟩
    refine ⟨B, hBbase, ?_⟩
    rw [Set.disjoint_left]
    intro e he heB
    exact he.2 (hB.subset heB)

private theorem part1 {α : Type} (M : Matroid α) (H : Set α) :
    IsHyperplane M H ↔ H ⊆ M.E ∧ M✶.IsCircuit (M.E \ H) := by
  constructor
  · rintro ⟨hflat, hne, hmax⟩
    have hHE : H ⊆ M.E := hflat.subset_ground
    refine ⟨hHE, ?_⟩
    rw [Matroid.isCircuit_iff_forall_ssubset]
    constructor
    · rw [Matroid.dep_iff]
      refine ⟨?_, Set.sdiff_subset⟩
      rw [dual_indep_sdiff_iff_closure_eq M hHE, hflat.closure]
      exact hne
    · intro I hI
      have hIE : I ⊆ M.E := hI.subset.trans Set.sdiff_subset
      let X := M.E \ I
      have hXE : X ⊆ M.E := Set.sdiff_subset
      have hIeq : M.E \ X = I := Set.sdiff_sdiff_cancel_left hIE
      rw [← hIeq, dual_indep_sdiff_iff_closure_eq M hXE]
      have hHX : H ⊂ X := by
        constructor
        · intro e heH
          refine ⟨hHE heH, fun heI => (hI.subset heI).2 heH⟩
        · intro hXH
          apply hI.not_subset
          intro e he
          by_contra heI
          exact he.2 (hXH ⟨he.1, heI⟩)
      have hHcl : H ⊂ M.closure X :=
        lt_of_lt_of_le hHX (M.subset_closure X hXE)
      exact hmax (M.closure X) (M.isFlat_closure X) hHcl
  · rintro ⟨hHE, hcirc⟩
    rw [Matroid.isCircuit_iff_forall_ssubset] at hcirc
    have hcl_ne : M.closure H ≠ M.E := by
      intro hcl
      exact hcirc.1.not_indep ((dual_indep_sdiff_iff_closure_eq M hHE).mpr hcl)
    have hssup : ∀ X : Set α, X ⊆ M.E → H ⊂ X → M.closure X = M.E := by
      intro X hXE hHX
      have hsub : M.E \ X ⊂ M.E \ H := by
        constructor
        · intro e he
          exact ⟨he.1, fun heH => he.2 (hHX.subset heH)⟩
        · intro h
          apply hHX.not_subset
          intro e heX
          by_contra heH
          exact (h ⟨hXE heX, heH⟩).2 heX
      exact (dual_indep_sdiff_iff_closure_eq M hXE).mp (hcirc.2 hsub)
    have hflat : M.IsFlat H := by
      rw [Matroid.isFlat_iff_closure_eq]
      by_contra hneq
      have hHlt : H ⊂ M.closure H :=
        lt_of_le_of_ne (M.subset_closure H hHE) (Ne.symm hneq)
      have hcl2 := hssup (M.closure H) (M.closure_subset_ground H) hHlt
      rw [M.closure_closure] at hcl2
      exact hcl_ne hcl2
    refine ⟨hflat, fun h => hcl_ne (hflat.closure.trans h), fun F hF hHF => ?_⟩
    rw [← hF.closure]
    exact hssup F hF.subset_ground hHF

/-! ### Part 2: Faithfulness of All Four Bipartite Incidence Graphs -/

private lemma adj_inl_inr_iff {α : Type*} (E : Set α) (ℱ : Set (Set α))
    (x : E) (S : {S : Set α // S ∈ ℱ}) :
    (bipartiteIncidenceGraph E ℱ).Adj (Sum.inl x) (Sum.inr S) ↔ x.1 ∈ S.1 := by
  constructor
  · rintro (⟨x', S', hx, hS, hmem⟩ | ⟨x', S', hx, hS, _⟩)
    · cases hx; cases hS; exact hmem
    · cases hx
  · intro hmem
    exact Or.inl ⟨x, S, rfl, rfl, hmem⟩

private lemma colorPreserving_iff_equiv {α β : Type*}
    (E₁ : Set α) (ℱ₁ : Set (Set α)) (hℱ₁ : ∀ S ∈ ℱ₁, S ⊆ E₁)
    (E₂ : Set β) (ℱ₂ : Set (Set β)) (hℱ₂ : ∀ T ∈ ℱ₂, T ⊆ E₂) :
    ColorPreservingBipartiteIso E₁ ℱ₁ E₂ ℱ₂ ↔
      ∃ e : E₁ ≃ E₂, ∀ A : Set E₁,
        (Subtype.val '' A ∈ ℱ₁) ↔ (Subtype.val '' (e '' A) ∈ ℱ₂) := by
  constructor
  · rintro ⟨φ, hinl, hinr⟩
    have hinl_inv : ∀ y : E₂, ∃ x : E₁, φ.symm (Sum.inl y) = Sum.inl x := by
      intro y
      cases h : φ.symm (Sum.inl y) with
      | inl x => exact ⟨x, rfl⟩
      | inr S =>
        obtain ⟨T, hT⟩ := hinr S
        have h1 : φ (φ.symm (Sum.inl y)) = Sum.inl y := φ.apply_symm_apply _
        rw [h, hT] at h1
        cases h1
    have hinr_inv : ∀ T : {T : Set β // T ∈ ℱ₂},
        ∃ S : {S : Set α // S ∈ ℱ₁}, φ.symm (Sum.inr T) = Sum.inr S := by
      intro T
      cases h : φ.symm (Sum.inr T) with
      | inr S => exact ⟨S, rfl⟩
      | inl x =>
        obtain ⟨y, hy⟩ := hinl x
        have h1 : φ (φ.symm (Sum.inr T)) = Sum.inr T := φ.apply_symm_apply _
        rw [h, hy] at h1
        cases h1
    let e : E₁ ≃ E₂ :=
      { toFun := fun x => Classical.choose (hinl x)
        invFun := fun y => Classical.choose (hinl_inv y)
        left_inv := fun x => by
          let y := Classical.choose (hinl x)
          have hy : φ (Sum.inl x) = Sum.inl y := Classical.choose_spec (hinl x)
          let x' := Classical.choose (hinl_inv y)
          have hx' : φ.symm (Sum.inl y) = Sum.inl x' := Classical.choose_spec (hinl_inv y)
          have h3 : (Sum.inl x : E₁ ⊕ {S : Set α // S ∈ ℱ₁}) = Sum.inl x' := by
            calc (Sum.inl x : E₁ ⊕ {S : Set α // S ∈ ℱ₁}) = φ.symm (φ (Sum.inl x)) := (φ.symm_apply_apply _).symm
              _ = φ.symm (Sum.inl y) := congrArg φ.symm hy
              _ = Sum.inl x' := hx'
          exact Sum.inl.inj h3.symm
        right_inv := fun y => by
          let x := Classical.choose (hinl_inv y)
          have hx : φ.symm (Sum.inl y) = Sum.inl x := Classical.choose_spec (hinl_inv y)
          let y' := Classical.choose (hinl x)
          have hy' : φ (Sum.inl x) = Sum.inl y' := Classical.choose_spec (hinl x)
          have h3 : (Sum.inl y : E₂ ⊕ {T : Set β // T ∈ ℱ₂}) = Sum.inl y' := by
            calc (Sum.inl y : E₂ ⊕ {T : Set β // T ∈ ℱ₂}) = φ (φ.symm (Sum.inl y)) := (φ.apply_symm_apply _).symm
              _ = φ (Sum.inl x) := congrArg φ hx
              _ = Sum.inl y' := hy'
          exact Sum.inl.inj h3.symm }
    have he_spec : ∀ x : E₁, φ (Sum.inl x) = Sum.inl (e x) :=
      fun x => Classical.choose_spec (hinl x)
    refine ⟨e, fun A => ?_⟩
    constructor
    · intro hA
      let S : {S : Set α // S ∈ ℱ₁} := ⟨Subtype.val '' A, hA⟩
      obtain ⟨T, hT⟩ := hinr S
      have hTeq : T.1 = Subtype.val '' (e '' A) := by
        ext b
        constructor
        · intro hb
          have hbE : b ∈ E₂ := hℱ₂ T.1 T.2 hb
          let y : E₂ := ⟨b, hbE⟩
          have hadj : (bipartiteIncidenceGraph E₂ ℱ₂).Adj (Sum.inl y) (Sum.inr T) :=
            (adj_inl_inr_iff E₂ ℱ₂ y T).mpr hb
          rw [← hT, show Sum.inl y = φ (Sum.inl (e.symm y)) by
            rw [he_spec, e.apply_symm_apply]] at hadj
          have hadj' : (bipartiteIncidenceGraph E₁ ℱ₁).Adj (Sum.inl (e.symm y)) (Sum.inr S) :=
            φ.map_rel_iff.mp hadj
          have hmem : (e.symm y).1 ∈ S.1 := (adj_inl_inr_iff E₁ ℱ₁ (e.symm y) S).mp hadj'
          rcases hmem with ⟨x, hxA, hxval⟩
          have hxe : x = e.symm y := Subtype.ext hxval
          refine ⟨y, ⟨x, hxA, ?_⟩, rfl⟩
          rw [hxe, e.apply_symm_apply]
        · rintro ⟨y, ⟨x, hxA, rfl⟩, rfl⟩
          have hmem : x.1 ∈ S.1 := ⟨x, hxA, rfl⟩
          have hadj : (bipartiteIncidenceGraph E₁ ℱ₁).Adj (Sum.inl x) (Sum.inr S) :=
            (adj_inl_inr_iff E₁ ℱ₁ x S).mpr hmem
          have hadj' := φ.map_rel_iff.mpr hadj
          rw [he_spec, hT] at hadj'
          exact (adj_inl_inr_iff E₂ ℱ₂ (e x) T).mp hadj'
      rw [← hTeq]
      exact T.2
    · intro hA
      let T : {T : Set β // T ∈ ℱ₂} := ⟨Subtype.val '' (e '' A), hA⟩
      obtain ⟨S, hS⟩ := hinr_inv T
      have hSφ : φ (Sum.inr S) = Sum.inr T := by
        rw [← hS, φ.apply_symm_apply]
      have hSeq : S.1 = Subtype.val '' A := by
        ext a
        constructor
        · intro ha
          have haE : a ∈ E₁ := hℱ₁ S.1 S.2 ha
          let x : E₁ := ⟨a, haE⟩
          have hadj : (bipartiteIncidenceGraph E₁ ℱ₁).Adj (Sum.inl x) (Sum.inr S) :=
            (adj_inl_inr_iff E₁ ℱ₁ x S).mpr ha
          have hadj' := φ.map_rel_iff.mpr hadj
          rw [he_spec, hSφ] at hadj'
          have hmem : (e x).1 ∈ T.1 := (adj_inl_inr_iff E₂ ℱ₂ (e x) T).mp hadj'
          rcases hmem with ⟨y, ⟨x', hx'A, hy⟩, hval⟩
          have hx' : x' = x := e.injective (hy.trans (Subtype.ext hval))
          exact ⟨x, hx' ▸ hx'A, rfl⟩
        · rintro ⟨x, hxA, rfl⟩
          have hmem : (e x).1 ∈ T.1 := ⟨e x, ⟨x, hxA, rfl⟩, rfl⟩
          have hadj : (bipartiteIncidenceGraph E₂ ℱ₂).Adj (Sum.inl (e x)) (Sum.inr T) :=
            (adj_inl_inr_iff E₂ ℱ₂ (e x) T).mpr hmem
          rw [← he_spec, ← hSφ] at hadj
          have hadj' := φ.map_rel_iff.mp hadj
          exact (adj_inl_inr_iff E₁ ℱ₁ x S).mp hadj'
      rw [← hSeq]
      exact S.2
  · rintro ⟨e, he⟩
    have himg : ∀ S : {S : Set α // S ∈ ℱ₁},
        Subtype.val '' (e '' (Subtype.val ⁻¹' S.1)) ∈ ℱ₂ := by
      intro S
      have hpre : Subtype.val '' (Subtype.val ⁻¹' S.1 : Set E₁) = S.1 :=
        Subtype.image_preimage_coe E₁ S.1 |>.trans (Set.inter_eq_right.mpr (hℱ₁ S.1 S.2))
      exact (he (Subtype.val ⁻¹' S.1)).mp (hpre.symm ▸ S.2)
    have hpre_inv : ∀ T : {T : Set β // T ∈ ℱ₂},
        Subtype.val '' (e.symm '' (Subtype.val ⁻¹' T.1)) ∈ ℱ₁ := by
      intro T
      have hpre : Subtype.val '' (Subtype.val ⁻¹' T.1 : Set E₂) = T.1 :=
        Subtype.image_preimage_coe E₂ T.1 |>.trans (Set.inter_eq_right.mpr (hℱ₂ T.1 T.2))
      have heimg : e '' (e.symm '' (Subtype.val ⁻¹' T.1)) = Subtype.val ⁻¹' T.1 :=
        Equiv.image_symm_image e _
      exact (he (e.symm '' (Subtype.val ⁻¹' T.1))).mpr (by rw [heimg, hpre]; exact T.2)
    let f : {S : Set α // S ∈ ℱ₁} ≃ {T : Set β // T ∈ ℱ₂} :=
      { toFun := fun S => ⟨Subtype.val '' (e '' (Subtype.val ⁻¹' S.1)), himg S⟩
        invFun := fun T => ⟨Subtype.val '' (e.symm '' (Subtype.val ⁻¹' T.1)), hpre_inv T⟩
        left_inv := fun S => by
          apply Subtype.ext
          change Subtype.val '' (e.symm '' (Subtype.val ⁻¹'
            (Subtype.val '' (e '' (Subtype.val ⁻¹' S.1))))) = S.1
          rw [Set.preimage_image_eq _ Subtype.val_injective, Equiv.symm_image_image,
            Subtype.image_preimage_coe, Set.inter_eq_right.mpr (hℱ₁ S.1 S.2)]
        right_inv := fun T => by
          apply Subtype.ext
          change Subtype.val '' (e '' (Subtype.val ⁻¹'
            (Subtype.val '' (e.symm '' (Subtype.val ⁻¹' T.1))))) = T.1
          rw [Set.preimage_image_eq _ Subtype.val_injective, Equiv.image_symm_image,
            Subtype.image_preimage_coe, Set.inter_eq_right.mpr (hℱ₂ T.1 T.2)] }
    have hmem_iff : ∀ (x : E₁) (S : {S : Set α // S ∈ ℱ₁}),
        (e x).1 ∈ (f S).1 ↔ x.1 ∈ S.1 := by
      intro x S
      constructor
      · rintro ⟨y, ⟨x', hx'S, hy⟩, hval⟩
        have hx' : x' = x := e.injective (hy.trans (Subtype.ext hval))
        exact hx' ▸ hx'S
      · intro hxS
        exact ⟨e x, ⟨x, hxS, rfl⟩, rfl⟩
    let φ : bipartiteIncidenceGraph E₁ ℱ₁ ≃g bipartiteIncidenceGraph E₂ ℱ₂ :=
      { toEquiv := Equiv.sumCongr e f
        map_rel_iff' := by
          intro u v
          cases u with
          | inl x =>
            cases v with
            | inl x' =>
              simp only [Equiv.sumCongr_apply, Sum.map_inl]
              constructor <;>
              · rintro (⟨_, _, _, h2, _⟩ | ⟨_, _, _, h2, _⟩) <;> cases h2
            | inr S =>
              simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, adj_inl_inr_iff]
              exact hmem_iff x S
          | inr S =>
            cases v with
            | inl x =>
              simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr]
              rw [(bipartiteIncidenceGraph E₂ ℱ₂).adj_comm,
                (bipartiteIncidenceGraph E₁ ℱ₁).adj_comm, adj_inl_inr_iff, adj_inl_inr_iff]
              exact hmem_iff x S
            | inr S' =>
              simp only [Equiv.sumCongr_apply, Sum.map_inr]
              constructor <;>
              · rintro (⟨_, _, h1, _, _⟩ | ⟨_, _, h1, _, _⟩) <;> cases h1 }
    exact ⟨φ, fun x => ⟨e x, rfl⟩, fun S => ⟨f S, rfl⟩⟩

private noncomputable def pullMatroid {α : Type*} (M : Matroid α) : Matroid M.E :=
  M.comap Subtype.val

private lemma pullMatroid_ground {α : Type*} (M : Matroid α) :
    (pullMatroid M).E = Set.univ := by
  ext x
  exact ⟨fun _ => trivial, fun _ => x.2⟩

private lemma pullMatroid_indep_iff {α : Type*} (M : Matroid α) (I : Set M.E) :
    (pullMatroid M).Indep I ↔ M.Indep (Subtype.val '' I) := by
  simp [pullMatroid, Matroid.comap_indep_iff, Subtype.val_injective.injOn]

private lemma pullMatroid_isBase_iff {α : Type*} (M : Matroid α) (B : Set M.E) :
    (pullMatroid M).IsBase B ↔ M.IsBase (Subtype.val '' B) := by
  rw [Matroid.isBase_iff_maximal_indep, Matroid.isBase_iff_maximal_indep]
  constructor
  · rintro ⟨hI, hmax⟩
    refine ⟨(pullMatroid_indep_iff M B).mp hI, fun J hJ hBJ => ?_⟩
    have hJE : J ⊆ M.E := hJ.subset_ground
    let J' : Set M.E := Subtype.val ⁻¹' J
    have hJ'img : Subtype.val '' J' = J :=
      Subtype.image_preimage_coe M.E J |>.trans (Set.inter_eq_right.mpr hJE)
    have hJ'ind : (pullMatroid M).Indep J' := (pullMatroid_indep_iff M J').mpr (hJ'img.symm ▸ hJ)
    have hBJ' : B ⊆ J' := fun x hx => hBJ ⟨x, hx, rfl⟩
    have hJB' : J' ⊆ B := hmax hJ'ind hBJ'
    rw [← hJ'img]
    exact Set.image_mono hJB'
  · rintro ⟨hI, hmax⟩
    refine ⟨(pullMatroid_indep_iff M B).mpr hI, fun J hJ hBJ => ?_⟩
    have hsub := hmax ((pullMatroid_indep_iff M J).mp hJ) (Set.image_mono hBJ)
    intro x hxJ
    rcases hsub ⟨x, hxJ, rfl⟩ with ⟨y, hyB, hyx⟩
    exact Subtype.ext hyx ▸ hyB

private lemma pullMatroid_isCircuit_iff {α : Type*} (M : Matroid α) (C : Set M.E) :
    (pullMatroid M).IsCircuit C ↔ M.IsCircuit (Subtype.val '' C) := by
  rw [Matroid.isCircuit_iff_forall_ssubset, Matroid.isCircuit_iff_forall_ssubset]
  constructor
  · rintro ⟨hdep, hmin⟩
    refine ⟨?_, fun I hI => ?_⟩
    · rw [Matroid.dep_iff]
      refine ⟨fun hi => hdep.not_indep ((pullMatroid_indep_iff M C).mpr hi),
        Subtype.coe_image_subset M.E C⟩
    · have hIE : I ⊆ M.E := hI.subset.trans (Subtype.coe_image_subset M.E C)
      let I' : Set M.E := Subtype.val ⁻¹' I
      have hI'img : Subtype.val '' I' = I :=
        Subtype.image_preimage_coe M.E I |>.trans (Set.inter_eq_right.mpr hIE)
      have hI'lt : I' ⊂ C := by
        constructor
        · intro x hx
          rcases hI.subset hx with ⟨y, hyC, hyx⟩
          exact Subtype.ext hyx ▸ hyC
        · intro hCI'
          apply hI.not_subset
          rw [← hI'img]
          exact Set.image_mono hCI'
      rw [← hI'img]
      exact (pullMatroid_indep_iff M I').mp (hmin hI'lt)
  · rintro ⟨hdep, hmin⟩
    refine ⟨?_, fun I hI => ?_⟩
    · rw [Matroid.dep_iff, pullMatroid_ground]
      exact ⟨fun hi => hdep.not_indep ((pullMatroid_indep_iff M C).mp hi), Set.subset_univ C⟩
    · rw [pullMatroid_indep_iff]
      refine hmin ⟨Set.image_mono hI.subset, fun h => hI.not_subset fun x hxC => ?_⟩
      rcases h ⟨x, hxC, rfl⟩ with ⟨y, hyI, hyx⟩
      exact Subtype.ext hyx ▸ hyI

private lemma pullMatroid_isBasis_iff {α : Type*} (M : Matroid α) (I X : Set M.E) :
    (pullMatroid M).IsBasis I X ↔ M.IsBasis (Subtype.val '' I) (Subtype.val '' X) := by
  rw [Matroid.isBasis_iff (by rw [pullMatroid_ground]; exact Set.subset_univ X),
    Matroid.isBasis_iff (Subtype.coe_image_subset M.E X)]
  constructor
  · rintro ⟨hI, hIX, hmax⟩
    refine ⟨(pullMatroid_indep_iff M I).mp hI, Set.image_mono hIX, fun J hJ hIJ hJX => ?_⟩
    have hJE : J ⊆ M.E := hJ.subset_ground
    let J' : Set M.E := Subtype.val ⁻¹' J
    have hJ'img : Subtype.val '' J' = J :=
      Subtype.image_preimage_coe M.E J |>.trans (Set.inter_eq_right.mpr hJE)
    have hJ'X : J' ⊆ X := by
      intro x hx
      rcases hJX hx with ⟨y, hyX, hyx⟩
      exact Subtype.ext hyx ▸ hyX
    have hIJ' : I ⊆ J' := fun x hx => hIJ ⟨x, hx, rfl⟩
    have heq := hmax J' ((pullMatroid_indep_iff M J').mpr (hJ'img.symm ▸ hJ)) hIJ' hJ'X
    rw [heq, hJ'img]
  · rintro ⟨hI, hIX, hmax⟩
    refine ⟨(pullMatroid_indep_iff M I).mpr hI,
      fun x hx => by
        rcases hIX ⟨x, hx, rfl⟩ with ⟨y, hyX, hyx⟩
        exact Subtype.ext hyx ▸ hyX,
      fun J hJ hIJ hJX => by
        have heq := hmax (Subtype.val '' J) ((pullMatroid_indep_iff M J).mp hJ)
          (Set.image_mono hIJ) (Set.image_mono hJX)
        exact Set.image_injective.mpr Subtype.val_injective heq⟩

private lemma pullMatroid_isFlat_iff {α : Type*} (M : Matroid α) (F : Set M.E) :
    (pullMatroid M).IsFlat F ↔ M.IsFlat (Subtype.val '' F) := by
  constructor
  · intro hF
    refine ⟨fun I X hIF hIX => ?_, Subtype.coe_image_subset M.E F⟩
    have hIE : I ⊆ M.E := hIF.indep.subset_ground
    have hXE : X ⊆ M.E := hIX.subset_ground
    let I' : Set M.E := Subtype.val ⁻¹' I
    let X' : Set M.E := Subtype.val ⁻¹' X
    have hI'img : Subtype.val '' I' = I :=
      Subtype.image_preimage_coe M.E I |>.trans (Set.inter_eq_right.mpr hIE)
    have hX'img : Subtype.val '' X' = X :=
      Subtype.image_preimage_coe M.E X |>.trans (Set.inter_eq_right.mpr hXE)
    have h1 : (pullMatroid M).IsBasis I' F :=
      (pullMatroid_isBasis_iff M I' F).mpr (hI'img.symm ▸ hIF)
    have h2 : (pullMatroid M).IsBasis I' X' :=
      (pullMatroid_isBasis_iff M I' X').mpr (hI'img.symm ▸ hX'img.symm ▸ hIX)
    rw [← hX'img]
    exact Set.image_mono (hF.subset_of_isBasis_of_isBasis h1 h2)
  · intro hF
    refine ⟨fun I X hIF hIX => ?_, by rw [pullMatroid_ground]; exact Set.subset_univ F⟩
    have hsub := hF.subset_of_isBasis_of_isBasis
      ((pullMatroid_isBasis_iff M I F).mp hIF)
      ((pullMatroid_isBasis_iff M I X).mp hIX)
    intro x hxX
    rcases hsub ⟨x, hxX, rfl⟩ with ⟨y, hyF, hyx⟩
    exact Subtype.ext hyx ▸ hyF

private lemma pullMatroid_isHyperplane_iff {α : Type*} (M : Matroid α) (H : Set M.E) :
    IsHyperplane (pullMatroid M) H ↔ IsHyperplane M (Subtype.val '' H) := by
  constructor
  · rintro ⟨hflat, hne, hmax⟩
    refine ⟨(pullMatroid_isFlat_iff M H).mp hflat, ?_, fun F hF hHF => ?_⟩
    · intro heq
      apply hne
      rw [pullMatroid_ground]
      ext x
      simp only [Set.mem_univ, iff_true]
      have hx : x.1 ∈ Subtype.val '' H := heq.symm ▸ x.2
      rcases hx with ⟨y, hyH, hyx⟩
      exact Subtype.ext hyx ▸ hyH
    · let F' : Set M.E := Subtype.val ⁻¹' F
      have hF'img : Subtype.val '' F' = F :=
        Subtype.image_preimage_coe M.E F |>.trans (Set.inter_eq_right.mpr hF.subset_ground)
      have hF'flat : (pullMatroid M).IsFlat F' :=
        (pullMatroid_isFlat_iff M F').mpr (hF'img.symm ▸ hF)
      have hHF' : H ⊂ F' := by
        constructor
        · intro x hxH; exact hHF.subset ⟨x, hxH, rfl⟩
        · intro hF'H
          apply hHF.not_subset
          rw [← hF'img]
          exact Set.image_mono hF'H
      have hF'univ : F' = Set.univ := (hmax F' hF'flat hHF').trans (pullMatroid_ground M)
      rw [← hF'img, hF'univ, Set.image_univ, Subtype.range_coe]
  · rintro ⟨hflat, hne, hmax⟩
    refine ⟨(pullMatroid_isFlat_iff M H).mpr hflat, ?_, fun F hF hHF => ?_⟩
    · intro heq
      apply hne
      rw [heq, pullMatroid_ground, Set.image_univ, Subtype.range_coe]
    · have hFimg := hmax (Subtype.val '' F) ((pullMatroid_isFlat_iff M F).mp hF)
        ⟨Set.image_mono hHF.subset, fun h => hHF.not_subset fun x hxF => by
          rcases h ⟨x, hxF, rfl⟩ with ⟨y, hyH, hyx⟩
          exact Subtype.ext hyx ▸ hyH⟩
      rw [pullMatroid_ground]
      ext x
      simp only [Set.mem_univ, iff_true]
      have hx : x.1 ∈ Subtype.val '' F := hFimg.symm ▸ x.2
      rcases hx with ⟨y, hyF, hyx⟩
      exact Subtype.ext hyx ▸ hyF

private lemma pullMatroid_finite {α : Type*} (M : Matroid α) [M.Finite] :
    (pullMatroid M).Finite := by
  refine ⟨?_⟩
  rw [pullMatroid_ground]
  exact Set.finite_univ_iff.mpr M.ground_finite.to_subtype

private lemma mapEquiv_isCircuit_iff {α β : Type*} (M : Matroid α) (e : α ≃ β) (C : Set β) :
    (M.mapEquiv e).IsCircuit C ↔ M.IsCircuit (e.symm '' C) := by
  rw [Matroid.isCircuit_iff_forall_ssubset, Matroid.isCircuit_iff_forall_ssubset]
  constructor
  · rintro ⟨hdep, hmin⟩
    refine ⟨?_, fun I hI => ?_⟩
    · rw [Matroid.dep_iff]
      refine ⟨fun hi => hdep.not_indep (Matroid.mapEquiv_indep_iff.mpr hi), ?_⟩
      intro x hx
      rcases hx with ⟨y, hyC, rfl⟩
      have hyE : y ∈ (M.mapEquiv e).E := hdep.subset_ground hyC
      rw [Matroid.mapEquiv_ground_eq] at hyE
      rcases hyE with ⟨z, hzE, rfl⟩
      simpa using hzE
    · have hIlt : e '' I ⊂ C := by
        constructor
        · rintro _ ⟨x, hxI, rfl⟩
          rcases hI.subset hxI with ⟨y, hyC, hyx⟩
          have : e x = y := by rw [← hyx, e.apply_symm_apply]
          rwa [this]
        · intro hC
          apply hI.not_subset
          rintro _ ⟨y, hyC, rfl⟩
          rcases hC hyC with ⟨x, hxI, hxy⟩
          have : e.symm y = x := by rw [← hxy, e.symm_apply_apply]
          rwa [this]
      have hind := Matroid.mapEquiv_indep_iff.mp (hmin hIlt)
      rwa [Equiv.symm_image_image] at hind
  · rintro ⟨hdep, hmin⟩
    refine ⟨?_, fun I hI => ?_⟩
    · rw [Matroid.dep_iff]
      refine ⟨fun hi => hdep.not_indep (Matroid.mapEquiv_indep_iff.mp hi), ?_⟩
      rw [Matroid.mapEquiv_ground_eq]
      intro y hyC
      exact ⟨e.symm y, hdep.subset_ground ⟨y, hyC, rfl⟩, e.apply_symm_apply y⟩
    · rw [Matroid.mapEquiv_indep_iff]
      refine hmin ⟨Set.image_mono hI.subset, fun hC => hI.not_subset fun y hyC => ?_⟩
      rcases hC ⟨y, hyC, rfl⟩ with ⟨z, hzI, hzy⟩
      exact e.symm.injective hzy ▸ hzI

private lemma mapEquiv_isBasis_iff {α β : Type*} (M : Matroid α) (e : α ≃ β) (I X : Set β) :
    (M.mapEquiv e).IsBasis I X ↔ M.IsBasis (e.symm '' I) (e.symm '' X) := by
  have hsubE : X ⊆ (M.mapEquiv e).E ↔ e.symm '' X ⊆ M.E := by
    rw [Matroid.mapEquiv_ground_eq]
    constructor
    · rintro h _ ⟨y, hyX, rfl⟩
      rcases h hyX with ⟨x, hxE, rfl⟩
      simpa using hxE
    · intro h y hyX
      exact ⟨e.symm y, h ⟨y, hyX, rfl⟩, e.apply_symm_apply y⟩
  by_cases hXE : X ⊆ (M.mapEquiv e).E
  · rw [Matroid.isBasis_iff hXE, Matroid.isBasis_iff (hsubE.mp hXE), Matroid.mapEquiv_indep_iff]
    constructor
    · rintro ⟨hI, hIX, hmax⟩
      refine ⟨hI, Set.image_mono hIX, fun J hJ hIJ hJX => ?_⟩
      have hJe : (M.mapEquiv e).Indep (e '' J) := by
        rw [Matroid.mapEquiv_indep_iff, Equiv.symm_image_image]; exact hJ
      have hIeJ : I ⊆ e '' J := by
        intro y hyI
        exact ⟨e.symm y, hIJ ⟨y, hyI, rfl⟩, e.apply_symm_apply y⟩
      have heJX : e '' J ⊆ X := by
        rintro _ ⟨x, hxJ, rfl⟩
        rcases hJX hxJ with ⟨y, hyX, hyx⟩
        have : e x = y := by rw [← hyx, e.apply_symm_apply]
        rwa [this]
      have heq := hmax (e '' J) hJe hIeJ heJX
      have h1 := congrArg (e.symm '' ·) heq
      rwa [Equiv.symm_image_image] at h1
    · rintro ⟨hI, hIX, hmax⟩
      refine ⟨hI, fun y hyI => by
          rcases hIX ⟨y, hyI, rfl⟩ with ⟨z, hzX, hzy⟩
          exact e.symm.injective hzy ▸ hzX,
        fun J hJ hIJ hJX => by
          have heq := hmax (e.symm '' J) (Matroid.mapEquiv_indep_iff.mp hJ)
            (Set.image_mono hIJ) (Set.image_mono hJX)
          exact Set.image_injective.mpr e.symm.injective heq⟩
  · constructor
    · intro h; exact absurd h.subset_ground hXE
    · intro h; exact absurd (hsubE.mpr h.subset_ground) hXE

private lemma mapEquiv_isFlat_iff {α β : Type*} (M : Matroid α) (e : α ≃ β) (F : Set β) :
    (M.mapEquiv e).IsFlat F ↔ M.IsFlat (e.symm '' F) := by
  have hsubE : F ⊆ (M.mapEquiv e).E ↔ e.symm '' F ⊆ M.E := by
    rw [Matroid.mapEquiv_ground_eq]
    constructor
    · rintro h _ ⟨y, hyF, rfl⟩
      rcases h hyF with ⟨x, hxE, rfl⟩
      simpa using hxE
    · intro h y hyF
      exact ⟨e.symm y, h ⟨y, hyF, rfl⟩, e.apply_symm_apply y⟩
  constructor
  · intro hF
    refine ⟨fun I X hIF hIX => ?_, hsubE.mp hF.subset_ground⟩
    have h1 : (M.mapEquiv e).IsBasis (e '' I) F := by
      rw [mapEquiv_isBasis_iff, Equiv.symm_image_image]; exact hIF
    have h2 : (M.mapEquiv e).IsBasis (e '' I) (e '' X) := by
      rw [mapEquiv_isBasis_iff, Equiv.symm_image_image, Equiv.symm_image_image]; exact hIX
    have hsub := hF.subset_of_isBasis_of_isBasis h1 h2
    intro x hxX
    exact ⟨e x, hsub ⟨x, hxX, rfl⟩, e.symm_apply_apply x⟩
  · intro hF
    refine ⟨fun I X hIF hIX => ?_, hsubE.mpr hF.subset_ground⟩
    have hsub := hF.subset_of_isBasis_of_isBasis
      ((mapEquiv_isBasis_iff M e I F).mp hIF)
      ((mapEquiv_isBasis_iff M e I X).mp hIX)
    intro y hyX
    rcases hsub ⟨y, hyX, rfl⟩ with ⟨z, hzF, hzy⟩
    exact e.symm.injective hzy ▸ hzF

private lemma mapEquiv_isHyperplane_iff {α β : Type} (M : Matroid α) (e : α ≃ β) (H : Set β) :
    IsHyperplane (M.mapEquiv e) H ↔ IsHyperplane M (e.symm '' H) := by
  rw [part1, part1]
  have hsub : H ⊆ (M.mapEquiv e).E ↔ e.symm '' H ⊆ M.E := by
    rw [Matroid.mapEquiv_ground_eq]
    constructor
    · rintro h _ ⟨y, hyH, rfl⟩
      rcases h hyH with ⟨x, hxE, rfl⟩
      simpa using hxE
    · intro h y hyH
      exact ⟨e.symm y, h ⟨y, hyH, rfl⟩, e.apply_symm_apply y⟩
  have hdual : (M.mapEquiv e)✶ = M✶.mapEquiv e := by
    apply Matroid.ext_isBase
    · simp [Matroid.mapEquiv_ground_eq]
    · intro B hB
      rw [Matroid.dual_ground] at hB
      rw [Matroid.dual_isBase_iff hB, Matroid.mapEquiv_isBase_iff,
        Matroid.mapEquiv_isBase_iff, Matroid.dual_isBase_iff]
      simp only [Matroid.mapEquiv_ground_eq]
      have hdiff : e.symm '' (e '' M.E \ B) = M.E \ e.symm '' B := by
        ext x
        simp only [Set.mem_image, Set.mem_sdiff]
        constructor
        · rintro ⟨y, ⟨⟨z, hzE, rfl⟩, hzB⟩, hxy⟩
          have hzx : z = x := by rw [← hxy, e.symm_apply_apply]
          subst hzx
          exact ⟨hzE, fun ⟨w, hwB, hwx⟩ => hzB (by
            have : w = e z := by rw [← hwx, e.apply_symm_apply]
            exact this ▸ hwB)⟩
        · rintro ⟨hxE, hxB⟩
          refine ⟨e x, ⟨⟨x, hxE, rfl⟩, fun hexB => hxB ⟨e x, hexB, e.symm_apply_apply x⟩⟩,
            e.symm_apply_apply x⟩
      rw [hdiff]
  have hdiff2 : e.symm '' ((M.mapEquiv e).E \ H) = M.E \ e.symm '' H := by
    rw [Matroid.mapEquiv_ground_eq]
    ext x
    simp only [Set.mem_image, Set.mem_sdiff]
    constructor
    · rintro ⟨y, ⟨⟨z, hzE, rfl⟩, hzH⟩, hxy⟩
      have hzx : z = x := by rw [← hxy, e.symm_apply_apply]
      subst hzx
      exact ⟨hzE, fun ⟨w, hwH, hwx⟩ => hzH (by
        have : w = e z := by rw [← hwx, e.apply_symm_apply]
        exact this ▸ hwH)⟩
    · rintro ⟨hxE, hxH⟩
      refine ⟨e x, ⟨⟨x, hxE, rfl⟩, fun hexH => hxH ⟨e x, hexH, e.symm_apply_apply x⟩⟩,
        e.symm_apply_apply x⟩
  rw [hsub, hdual, mapEquiv_isCircuit_iff, hdiff2]

private lemma isMatroidIso_iff_pull_mapEquiv {α β : Type} (M₁ : Matroid α) (M₂ : Matroid β) :
    IsMatroidIso M₁ M₂ ↔ ∃ e : M₁.E ≃ M₂.E, (pullMatroid M₁).mapEquiv e = pullMatroid M₂ := by
  constructor
  · rintro ⟨e, he⟩
    refine ⟨e, ?_⟩
    apply Matroid.ext_isBase
    · simp [Matroid.mapEquiv_ground_eq, pullMatroid_ground]
    · intro B _
      rw [Matroid.mapEquiv_isBase_iff, pullMatroid_isBase_iff, pullMatroid_isBase_iff,
        he (e.symm '' B), Equiv.image_symm_image]
  · rintro ⟨e, he⟩
    refine ⟨e, fun B => ?_⟩
    rw [← pullMatroid_isBase_iff, ← pullMatroid_isBase_iff, ← he,
      Matroid.mapEquiv_isBase_iff, Equiv.symm_image_image]

private theorem part2 {α β : Type} (M₁ : Matroid α) (M₂ : Matroid β) [M₁.Finite] [M₂.Finite] :
    (IsMatroidIso M₁ M₂ ↔
      ColorPreservingBipartiteIso M₁.E {H | IsHyperplane M₁ H} M₂.E {H | IsHyperplane M₂ H}) ∧
    (IsMatroidIso M₁ M₂ ↔
      ColorPreservingBipartiteIso M₁.E {B | M₁.IsBase B} M₂.E {B | M₂.IsBase B}) ∧
    (IsMatroidIso M₁ M₂ ↔
      ColorPreservingBipartiteIso M₁.E {C | M₁.IsCircuit C} M₂.E {C | M₂.IsCircuit C}) ∧
    (IsMatroidIso M₁ M₂ ↔
      ColorPreservingBipartiteIso M₁.E {F | M₁.IsFlat F} M₂.E {F | M₂.IsFlat F}) := by
  have _ : (pullMatroid M₁).Finite := pullMatroid_finite M₁
  have _ : (pullMatroid M₂).Finite := pullMatroid_finite M₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isMatroidIso_iff_pull_mapEquiv,
      colorPreserving_iff_equiv M₁.E _ (fun _ h => h.1.subset_ground)
        M₂.E _ (fun _ h => h.1.subset_ground)]
    constructor
    · rintro ⟨e, he⟩
      refine ⟨e, fun A => ?_⟩
      change IsHyperplane M₁ (Subtype.val '' A) ↔ IsHyperplane M₂ (Subtype.val '' (e '' A))
      rw [← pullMatroid_isHyperplane_iff, ← pullMatroid_isHyperplane_iff, ← he,
        mapEquiv_isHyperplane_iff, Equiv.symm_image_image]
    · rintro ⟨e, he⟩
      refine ⟨e, ?_⟩
      have _ : ((pullMatroid M₁).mapEquiv e).Finite := by
        refine ⟨?_⟩
        rw [Matroid.mapEquiv_ground_eq, pullMatroid_ground]
        exact (Set.finite_univ_iff.mpr M₁.ground_finite.to_subtype).image e
      have hdual_eq : ((pullMatroid M₁).mapEquiv e)✶ = (pullMatroid M₂)✶ := by
        apply Matroid.ext_isCircuit
        · simp [Matroid.mapEquiv_ground_eq, pullMatroid_ground]
        · intro C _
          have h1 := (part1 ((pullMatroid M₁).mapEquiv e) (Set.univ \ C)).symm
          have h2 := (part1 (pullMatroid M₂) (Set.univ \ C)).symm
          have hE1 : ((pullMatroid M₁).mapEquiv e).E = Set.univ := by
            simp [Matroid.mapEquiv_ground_eq, pullMatroid_ground]
          have hE2 : (pullMatroid M₂).E = Set.univ := pullMatroid_ground M₂
          rw [hE1, Set.sdiff_sdiff_cancel_left (Set.subset_univ C)] at h1
          rw [hE2, Set.sdiff_sdiff_cancel_left (Set.subset_univ C)] at h2
          have hhyp : IsHyperplane ((pullMatroid M₁).mapEquiv e) (Set.univ \ C) ↔
              IsHyperplane (pullMatroid M₂) (Set.univ \ C) := by
            rw [mapEquiv_isHyperplane_iff, pullMatroid_isHyperplane_iff,
              pullMatroid_isHyperplane_iff]
            have := he (e.symm '' (Set.univ \ C))
            simpa only [Set.mem_ofPred_eq, Equiv.image_symm_image] using this
          simpa [Set.subset_univ] using h1.trans (hhyp.trans h2.symm)
      have := congrArg Matroid.dual hdual_eq
      simpa using this
  · rw [colorPreserving_iff_equiv M₁.E _ (fun _ h => h.subset_ground)
      M₂.E _ (fun _ h => h.subset_ground)]
    rfl
  · rw [isMatroidIso_iff_pull_mapEquiv,
      colorPreserving_iff_equiv M₁.E _ (fun _ h => h.subset_ground)
        M₂.E _ (fun _ h => h.subset_ground)]
    constructor
    · rintro ⟨e, he⟩
      refine ⟨e, fun A => ?_⟩
      change M₁.IsCircuit (Subtype.val '' A) ↔ M₂.IsCircuit (Subtype.val '' (e '' A))
      rw [← pullMatroid_isCircuit_iff, ← pullMatroid_isCircuit_iff, ← he,
        mapEquiv_isCircuit_iff, Equiv.symm_image_image]
    · rintro ⟨e, he⟩
      refine ⟨e, ?_⟩
      have _ : ((pullMatroid M₁).mapEquiv e).Finite := by
        refine ⟨?_⟩
        rw [Matroid.mapEquiv_ground_eq, pullMatroid_ground]
        exact (Set.finite_univ_iff.mpr M₁.ground_finite.to_subtype).image e
      apply Matroid.ext_isCircuit
      · simp [Matroid.mapEquiv_ground_eq, pullMatroid_ground]
      · intro C _
        rw [mapEquiv_isCircuit_iff, pullMatroid_isCircuit_iff, pullMatroid_isCircuit_iff]
        have := he (e.symm '' C)
        simpa only [Set.mem_ofPred_eq, Equiv.image_symm_image] using this
  · rw [isMatroidIso_iff_pull_mapEquiv,
      colorPreserving_iff_equiv M₁.E _ (fun _ h => h.subset_ground)
        M₂.E _ (fun _ h => h.subset_ground)]
    constructor
    · rintro ⟨e, he⟩
      refine ⟨e, fun A => ?_⟩
      change M₁.IsFlat (Subtype.val '' A) ↔ M₂.IsFlat (Subtype.val '' (e '' A))
      rw [← pullMatroid_isFlat_iff, ← pullMatroid_isFlat_iff, ← he,
        mapEquiv_isFlat_iff, Equiv.symm_image_image]
    · rintro ⟨e, he⟩
      refine ⟨e, ?_⟩
      apply Matroid.ext_closure
      intro X
      rw [Matroid.closure_def, Matroid.closure_def]
      congr 1
      ext F
      have hE1 : ((pullMatroid M₁).mapEquiv e).E = Set.univ := by
        simp [Matroid.mapEquiv_ground_eq, pullMatroid_ground]
      rw [hE1, pullMatroid_ground, Set.inter_univ]
      change (((pullMatroid M₁).mapEquiv e).IsFlat F ∧ X ⊆ F) ↔
        ((pullMatroid M₂).IsFlat F ∧ X ⊆ F)
      rw [mapEquiv_isFlat_iff, pullMatroid_isFlat_iff, pullMatroid_isFlat_iff]
      have := he (e.symm '' F)
      simp only [Set.mem_ofPred_eq, Equiv.image_symm_image] at this
      rw [this]

/-! ### Part 3: Size-Separation Witness `U_{2,5}` and `U_{3,5}` on `Fin 5` -/

private noncomputable def u25Indep : IndepMatroid (Fin 5) where
  E := Set.univ
  Indep I := I.ncard ≤ 2
  indep_empty := by simp
  indep_subset I J hJ hIJ := (Set.ncard_le_ncard hIJ (Set.toFinite J)).trans hJ
  indep_aug I B hI hInmax hBmax := by
    have hIlt : I.ncard < 2 := by
      by_contra hge
      have hIeq : I.ncard = 2 := le_antisymm hI (not_lt.mp hge)
      apply hInmax
      refine ⟨hI, fun J hJ hIJ => ?_⟩
      exact (Set.eq_of_subset_of_ncard_le hIJ (hIeq ▸ hJ) (Set.toFinite J)).symm.subset
    have hBge : 2 ≤ B.ncard := by
      by_contra hBlt
      have hne : (Set.univ \ B).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
        have hBuniv : B = Set.univ := Set.eq_univ_of_univ_subset hemp
        rw [hBuniv, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hBlt
        omega
      rcases hne with ⟨x, _, hxB⟩
      have hins : (insert x B).ncard ≤ 2 := by
        rw [Set.ncard_insert_of_notMem hxB (Set.toFinite B)]
        omega
      exact hxB (hBmax.2 hins (Set.subset_insert x B) (Set.mem_insert x B))
    have hlt : I.ncard < B.ncard := lt_of_lt_of_le hIlt hBge
    obtain ⟨x, hxB, hxI⟩ :=
      Set.exists_mem_notMem_of_ncard_lt_ncard hlt (Set.toFinite I)
    refine ⟨x, ⟨hxB, hxI⟩, ?_⟩
    rw [Set.ncard_insert_of_notMem hxI (Set.toFinite I)]
    omega
  indep_maximal X _ I hI hIX := by
    by_cases h2 : I.ncard = 2
    · refine ⟨I, le_rfl, ⟨hI, hIX⟩, fun J ⟨hJ, _⟩ hIJ => ?_⟩
      exact (Set.eq_of_subset_of_ncard_le hIJ (h2 ▸ hJ) (Set.toFinite J)).symm.subset
    · by_cases he1 : (X \ I).Nonempty
      · rcases he1 with ⟨x₁, hx₁X, hx₁I⟩
        let I₁ := insert x₁ I
        have hI₁card : I₁.ncard = I.ncard + 1 := Set.ncard_insert_of_notMem hx₁I (Set.toFinite I)
        have hI₁X : I₁ ⊆ X := Set.insert_subset hx₁X hIX
        by_cases h12 : I₁.ncard = 2
        · refine ⟨I₁, Set.subset_insert x₁ I, ⟨le_of_eq h12, hI₁X⟩, fun J ⟨hJ, _⟩ hIJ => ?_⟩
          exact (Set.eq_of_subset_of_ncard_le hIJ (h12 ▸ hJ) (Set.toFinite J)).symm.subset
        · by_cases he2 : (X \ I₁).Nonempty
          · rcases he2 with ⟨x₂, hx₂X, hx₂I₁⟩
            let I₂ := insert x₂ I₁
            have hI₂card : I₂.ncard = 2 := by
              rw [Set.ncard_insert_of_notMem hx₂I₁ (Set.toFinite I₁)]
              omega
            refine ⟨I₂, (Set.subset_insert x₁ I).trans (Set.subset_insert x₂ I₁),
              ⟨le_of_eq hI₂card, Set.insert_subset hx₂X hI₁X⟩, fun J ⟨hJ, _⟩ hIJ => ?_⟩
            exact (Set.eq_of_subset_of_ncard_le hIJ (hI₂card ▸ hJ) (Set.toFinite J)).symm.subset
          · rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at he2
            exact ⟨I₁, Set.subset_insert x₁ I, ⟨by omega, hI₁X⟩, fun J ⟨_, hJX⟩ _ => hJX.trans he2⟩
      · rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at he1
        exact ⟨I, le_rfl, ⟨hI, hIX⟩, fun J ⟨_, hJX⟩ _ => hJX.trans he1⟩
  subset_ground _ _ := Set.subset_univ _

private noncomputable def U25 : Matroid (Fin 5) := u25Indep.matroid

private lemma U25_ground : U25.E = Set.univ := rfl

private lemma U25_indep_iff (I : Set (Fin 5)) : U25.Indep I ↔ I.ncard ≤ 2 := Iff.rfl

private lemma U25_isBase_iff (B : Set (Fin 5)) : U25.IsBase B ↔ B.ncard = 2 := by
  rw [Matroid.isBase_iff_maximal_indep]
  constructor
  · rintro ⟨hB, hmax⟩
    apply le_antisymm hB
    by_contra hlt
    have hne : (Set.univ \ B).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
      have hBuniv : B = Set.univ := Set.eq_univ_of_univ_subset hemp
      rw [hBuniv, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hlt
      omega
    rcases hne with ⟨x, _, hxB⟩
    have hins : U25.Indep (insert x B) := by
      rw [U25_indep_iff, Set.ncard_insert_of_notMem hxB (Set.toFinite B)]
      omega
    exact hxB (hmax hins (Set.subset_insert x B) (Set.mem_insert x B))
  · intro hB
    refine ⟨le_of_eq hB, fun J hJ hBJ => ?_⟩
    exact (Set.eq_of_subset_of_ncard_le hBJ (hB ▸ hJ) (Set.toFinite J)).symm.subset

private lemma U25_isCircuit_iff (C : Set (Fin 5)) : U25.IsCircuit C ↔ C.ncard = 3 := by
  rw [Matroid.isCircuit_iff_forall_ssubset]
  constructor
  · rintro ⟨hdep, hmin⟩
    have hgt : 2 < C.ncard := by
      by_contra hle
      exact hdep.not_indep (not_lt.mp hle)
    have hle3 : C.ncard ≤ 3 := by
      by_contra hgt3
      have hne : C.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
      rcases hne with ⟨x, hxC⟩
      have hss : C \ {x} ⊂ C := ⟨Set.sdiff_subset, fun h => (h hxC).2 rfl⟩
      have hind := hmin hss
      rw [U25_indep_iff, Set.ncard_sdiff_singleton_of_mem hxC] at hind
      omega
    omega
  · intro hC
    refine ⟨?_, fun I hI => ?_⟩
    · rw [Matroid.dep_iff]
      exact ⟨fun hi => by rw [U25_indep_iff] at hi; omega, Set.subset_univ C⟩
    · rw [U25_indep_iff]
      have hlt := Set.ncard_lt_ncard hI (Set.toFinite C)
      omega

private lemma U25_isHyperplane_iff (H : Set (Fin 5)) : IsHyperplane U25 H ↔ H.ncard = 1 := by
  rw [part1, U25_ground, and_iff_right (Set.subset_univ H), Matroid.isCircuit_iff_forall_ssubset]
  have hdual_indep : ∀ I : Set (Fin 5), U25✶.Indep I ↔ I.ncard ≤ 3 := by
    intro I
    rw [Matroid.dual_indep_iff_exists', U25_ground, and_iff_right (Set.subset_univ I)]
    constructor
    · rintro ⟨B, hB, hdisj⟩
      rw [U25_isBase_iff] at hB
      have hsub : I ⊆ Bᶜ := hdisj.subset_compl_right
      have hcomp : Bᶜ.ncard = 3 := by
        have hsum := Set.ncard_add_ncard_compl B
        rw [hB, Nat.card_eq_fintype_card, Fintype.card_fin] at hsum
        omega
      exact (Set.ncard_le_ncard hsub (Set.toFinite Bᶜ)).trans (le_of_eq hcomp)
    · intro hI
      have hcomp : 2 ≤ Iᶜ.ncard := by
        have hsum := Set.ncard_add_ncard_compl I
        rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hsum
        omega
      obtain ⟨B, hBIc, hBcard⟩ := Set.exists_subset_card_eq hcomp
      refine ⟨B, (U25_isBase_iff B).mpr hBcard, Set.disjoint_left.mpr fun x hxI hxB => hBIc hxB hxI⟩
  have hcompl_card : (Set.univ \ H).ncard + H.ncard = 5 := by
    rw [Set.sdiff_eq_compl_inter, Set.inter_univ, add_comm]
    simpa [Nat.card_eq_fintype_card] using Set.ncard_add_ncard_compl H
  constructor
  · rintro ⟨hdep, hmin⟩
    have hgt : 3 < (Set.univ \ H).ncard := by
      by_contra hle
      exact hdep.not_indep ((hdual_indep _).mpr (not_lt.mp hle))
    have hle4 : (Set.univ \ H).ncard ≤ 4 := by
      by_contra hgt4
      have hne : (Set.univ \ H).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
      rcases hne with ⟨x, hx⟩
      have hss : (Set.univ \ H) \ {x} ⊂ Set.univ \ H := ⟨Set.sdiff_subset, fun h => (h hx).2 rfl⟩
      have hind := (hdual_indep _).mp (hmin hss)
      rw [Set.ncard_sdiff_singleton_of_mem hx] at hind
      omega
    omega
  · intro hH
    have hC : (Set.univ \ H).ncard = 4 := by omega
    refine ⟨?_, fun I hI => ?_⟩
    · rw [Matroid.dep_iff]
      exact ⟨fun hi => by have := (hdual_indep _).mp hi; omega, Set.subset_univ _⟩
    · rw [hdual_indep]
      have hlt := Set.ncard_lt_ncard hI (Set.toFinite _)
      omega

private lemma card_sets_of_ncard_eq (k : ℕ) :
    {S : Set (Fin 5) | S.ncard = k}.ncard = Nat.choose 5 k := by
  have heq : {S : Set (Fin 5) | S.ncard = k} =
      (fun s : Finset (Fin 5) => (s : Set (Fin 5))) '' {s : Finset (Fin 5) | s.card = k} := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro hS
      refine ⟨(Set.toFinite S).toFinset, ?_, ?_⟩
      · rw [← Set.ncard_eq_toFinset_card S (Set.toFinite S)]; exact hS
      · exact Set.Finite.coe_toFinset (Set.toFinite S)
    · rintro ⟨s, hs, rfl⟩
      rw [Set.ncard_coe_finset]; exact hs
  rw [heq, Set.ncard_image_of_injective _ Finset.coe_injective]
  have hfin : {s : Finset (Fin 5) | s.card = k} =
      ((Finset.powersetCard k (Finset.univ : Finset (Fin 5))) : Set (Finset (Fin 5))) := by
    ext s
    simp [Finset.mem_powersetCard]
  rw [hfin, Set.ncard_coe_finset, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private theorem part3 :
    ∃ M₁ M₂ : Matroid (Fin 5),
      M₁.E = Set.univ ∧ M₂.E = Set.univ ∧ M₂ = M₁✶ ∧
      {H | IsHyperplane M₁ H}.ncard < {B | M₁.IsBase B}.ncard ∧
      {H | IsHyperplane M₁ H}.ncard < {C | M₁.IsCircuit C}.ncard ∧
      {C | M₂.IsCircuit C}.ncard < {B | M₂.IsBase B}.ncard ∧
      {C | M₂.IsCircuit C}.ncard < {H | IsHyperplane M₂ H}.ncard := by
  refine ⟨U25, U25✶, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · have hH : {H | IsHyperplane U25 H}.ncard = 5 := by
      simp_rw [U25_isHyperplane_iff]; exact card_sets_of_ncard_eq 1
    have hB : {B | U25.IsBase B}.ncard = 10 := by
      simp_rw [U25_isBase_iff]; exact card_sets_of_ncard_eq 2
    omega
  · have hH : {H | IsHyperplane U25 H}.ncard = 5 := by
      simp_rw [U25_isHyperplane_iff]; exact card_sets_of_ncard_eq 1
    have hC : {C | U25.IsCircuit C}.ncard = 10 := by
      simp_rw [U25_isCircuit_iff]; exact card_sets_of_ncard_eq 3
    omega
  · have hC2 : {C | U25✶.IsCircuit C} = compl '' {H | IsHyperplane U25 H} := by
      ext C
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · intro hC
        refine ⟨Cᶜ, ?_, compl_compl C⟩
        rw [part1, U25_ground, and_iff_right (Set.subset_univ _)]
        have : Set.univ \ Cᶜ = C := by ext x; simp
        rwa [this]
      · rintro ⟨H, hH, rfl⟩
        have h1 := ((part1 U25 H).mp hH).2
        have : Set.univ \ H = Hᶜ := by ext x; simp
        rwa [U25_ground, this] at h1
    have hB2 : {B | U25✶.IsBase B} = compl '' {B | U25.IsBase B} := by
      ext B
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · intro hB
        refine ⟨Bᶜ, ?_, compl_compl B⟩
        rw [Matroid.dual_isBase_iff (Set.subset_univ B)] at hB
        have : Set.univ \ B = Bᶜ := by ext x; simp
        rwa [U25_ground, this] at hB
      · rintro ⟨B₀, hB₀, rfl⟩
        rw [Matroid.dual_isBase_iff (Set.subset_univ B₀ᶜ)]
        have : Set.univ \ B₀ᶜ = B₀ := by ext x; simp
        rwa [U25_ground, this]
    rw [hC2, hB2, Set.ncard_image_of_injective _ compl_injective,
      Set.ncard_image_of_injective _ compl_injective]
    have hH : {H | IsHyperplane U25 H}.ncard = 5 := by
      simp_rw [U25_isHyperplane_iff]; exact card_sets_of_ncard_eq 1
    have hB : {B | U25.IsBase B}.ncard = 10 := by
      simp_rw [U25_isBase_iff]; exact card_sets_of_ncard_eq 2
    omega
  · have hC2 : {C | U25✶.IsCircuit C} = compl '' {H | IsHyperplane U25 H} := by
      ext C
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · intro hC
        refine ⟨Cᶜ, ?_, compl_compl C⟩
        rw [part1, U25_ground, and_iff_right (Set.subset_univ _)]
        have : Set.univ \ Cᶜ = C := by ext x; simp
        rwa [this]
      · rintro ⟨H, hH, rfl⟩
        have h1 := ((part1 U25 H).mp hH).2
        have : Set.univ \ H = Hᶜ := by ext x; simp
        rwa [U25_ground, this] at h1
    have hH2 : {H | IsHyperplane U25✶ H} = compl '' {C | U25.IsCircuit C} := by
      ext H
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · intro hH
        refine ⟨Hᶜ, ?_, compl_compl H⟩
        have h1 := ((part1 U25✶ H).mp hH).2
        have : Set.univ \ H = Hᶜ := by ext x; simp
        rwa [Matroid.dual_dual, Matroid.dual_ground, U25_ground, this] at h1
      · rintro ⟨C, hC, rfl⟩
        rw [part1, Matroid.dual_ground, U25_ground, and_iff_right (Set.subset_univ _),
          Matroid.dual_dual]
        have : Set.univ \ Cᶜ = C := by ext x; simp
        rwa [this]
    rw [hC2, hH2, Set.ncard_image_of_injective _ compl_injective,
      Set.ncard_image_of_injective _ compl_injective]
    have hH : {H | IsHyperplane U25 H}.ncard = 5 := by
      simp_rw [U25_isHyperplane_iff]; exact card_sets_of_ncard_eq 1
    have hC : {C | U25.IsCircuit C}.ncard = 10 := by
      simp_rw [U25_isCircuit_iff]; exact card_sets_of_ncard_eq 3
    omega

end OMA.P_mo_366685

theorem OMA.solution : type_of% @OMA.S_mo_366685.main :=
  ⟨fun M H => OMA.P_mo_366685.part1 M H,
   fun M₁ M₂ => OMA.P_mo_366685.part2 M₁ M₂,
   OMA.P_mo_366685.part3⟩
