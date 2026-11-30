import OMAStatements.S_mo_428193

-- Proof for MathOverflow 428193: a representation `ρ` of `G` on `V` is the same as a module over
-- the group algebra `ℂ[G]` (`ρ.asModule`), and invariant subspaces of `V` correspond to
-- `ℂ[G]`-submodules (`ρ.mapSubmodule`). DEF 2 is then the complementedness of the submodule
-- lattice (semisimplicity) and DEF 1 is its atomistic form; Mathlib proves their equivalence
-- (by Zorn's lemma) in `IsSemisimpleModule`.

namespace OMA.P428193

open Representation OMA.S_mo_428193

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)

lemma inv_iff (W : Submodule ℂ V) : IsInvariant ρ W ↔ W ∈ ρ.invtSubmodule := by
  rw [Representation.mem_invtSubmodule]
  simp only [Module.End.mem_invtSubmodule, OMA.S_mo_428193.IsInvariant, SetLike.le_def,
    Submodule.mem_comap]

lemma inv_iSup {ι : Sort*} (W : ι → Submodule ℂ V) (h : ∀ i, IsInvariant ρ (W i)) :
    IsInvariant ρ (⨆ i, W i) := by
  rw [inv_iff, Representation.mem_invtSubmodule]
  intro g
  rw [Module.End.mem_invtSubmodule]
  refine iSup_le fun i => ?_
  have hi := ((inv_iff ρ _).1 (h i))
  rw [Representation.mem_invtSubmodule] at hi
  have := (Module.End.mem_invtSubmodule _).1 (hi g)
  exact this.trans (Submodule.comap_mono (le_iSup W i))

/-- The invariant subspace underlying a `ℂ[G]`-submodule. -/
noncomputable def Φ (N : Submodule (MonoidAlgebra ℂ G) ρ.asModule) : Submodule ℂ V :=
  (ρ.mapSubmodule.symm N : Submodule ℂ V)

lemma Φ_inv (N : Submodule (MonoidAlgebra ℂ G) ρ.asModule) : IsInvariant ρ (Φ ρ N) :=
  (inv_iff ρ _).2 (ρ.mapSubmodule.symm N).2

lemma Φ_le_iff (N N' : Submodule (MonoidAlgebra ℂ G) ρ.asModule) :
    Φ ρ N ≤ Φ ρ N' ↔ N ≤ N' := by
  show (ρ.mapSubmodule.symm N : Submodule ℂ V) ≤ ρ.mapSubmodule.symm N' ↔ _
  rw [Subtype.coe_le_coe, OrderIso.le_iff_le]

lemma Φ_inj {N N' : Submodule (MonoidAlgebra ℂ G) ρ.asModule} (h : Φ ρ N = Φ ρ N') : N = N' :=
  le_antisymm ((Φ_le_iff ρ _ _).1 h.le) ((Φ_le_iff ρ _ _).1 h.ge)

lemma Φ_surj (W : Submodule ℂ V) (hW : IsInvariant ρ W) :
    Φ ρ (ρ.mapSubmodule ⟨W, (inv_iff ρ W).1 hW⟩) = W := by
  simp [Φ]

lemma Φ_iSup {ι : Sort*} (N : ι → Submodule (MonoidAlgebra ℂ G) ρ.asModule) :
    Φ ρ (⨆ i, N i) = ⨆ i, Φ ρ (N i) := by
  apply le_antisymm
  · have hinv := inv_iSup ρ (fun i => Φ ρ (N i)) (fun i => Φ_inv ρ _)
    rw [← Φ_surj ρ _ hinv, Φ_le_iff]
    refine iSup_le fun i => ?_
    rw [← Φ_le_iff, Φ_surj ρ _ hinv]
    exact le_iSup (fun i => Φ ρ (N i)) i
  · exact iSup_le fun i => (Φ_le_iff ρ _ _).2 (le_iSup N i)

lemma Φ_bot : Φ ρ ⊥ = ⊥ := by
  have h : IsInvariant ρ (⊥ : Submodule ℂ V) := (inv_iff ρ _).2 (invtSubmodule.bot_mem ρ)
  refine le_antisymm ?_ bot_le
  rw [← Φ_surj ρ _ h, Φ_le_iff]
  exact bot_le

lemma Φ_top : Φ ρ ⊤ = ⊤ := by
  have h : IsInvariant ρ (⊤ : Submodule ℂ V) := (inv_iff ρ _).2 (invtSubmodule.top_mem ρ)
  refine le_antisymm le_top ?_
  rw [← Φ_surj ρ _ h, Φ_le_iff]
  exact le_top

lemma inv_inf (W W' : Submodule ℂ V) (h : IsInvariant ρ W) (h' : IsInvariant ρ W') :
    IsInvariant ρ (W ⊓ W') := fun g w hw => ⟨h g w hw.1, h' g w hw.2⟩

lemma Φ_inf (N N' : Submodule (MonoidAlgebra ℂ G) ρ.asModule) :
    Φ ρ (N ⊓ N') = Φ ρ N ⊓ Φ ρ N' := by
  apply le_antisymm
  · exact le_inf ((Φ_le_iff ρ _ _).2 inf_le_left) ((Φ_le_iff ρ _ _).2 inf_le_right)
  · have hinv := inv_inf ρ _ _ (Φ_inv ρ N) (Φ_inv ρ N')
    rw [← Φ_surj ρ _ hinv, Φ_le_iff]
    refine le_inf ?_ ?_
    · rw [← Φ_le_iff, Φ_surj ρ _ hinv]; exact inf_le_left
    · rw [← Φ_le_iff, Φ_surj ρ _ hinv]; exact inf_le_right

lemma Φ_disjoint_iff (N N' : Submodule (MonoidAlgebra ℂ G) ρ.asModule) :
    Disjoint (Φ ρ N) (Φ ρ N') ↔ Disjoint N N' := by
  rw [disjoint_iff, disjoint_iff, ← Φ_inf, ← Φ_bot ρ]
  exact ⟨Φ_inj ρ, fun h => h ▸ rfl⟩

lemma def2_iff : Def2 ρ ↔ IsSemisimpleModule (MonoidAlgebra ℂ G) ρ.asModule := by
  rw [isSemisimpleModule_iff]
  constructor
  · intro h
    refine ⟨fun N => ?_⟩
    obtain ⟨U', hU', hc⟩ := h (Φ ρ N) (Φ_inv ρ N)
    set N' := ρ.mapSubmodule ⟨U', (inv_iff ρ U').1 hU'⟩
    have hN' : Φ ρ N' = U' := Φ_surj ρ U' hU'
    refine ⟨N', ?_, ?_⟩
    · rw [← Φ_disjoint_iff, hN']; exact hc.1
    · rw [codisjoint_iff]
      apply Φ_inj ρ
      have := Φ_iSup ρ (fun b : Bool => if b then N else N')
      rw [iSup_bool_eq, iSup_bool_eq] at this
      simp only [if_true, Bool.false_eq_true, if_false] at this
      rw [this, hN', Φ_top]
      exact codisjoint_iff.1 hc.2
  · intro h U hU
    obtain ⟨N', hc⟩ := exists_isCompl (ρ.mapSubmodule ⟨U, (inv_iff ρ U).1 hU⟩)
    refine ⟨Φ ρ N', Φ_inv ρ N', ?_, ?_⟩
    · rw [← Φ_surj ρ U hU, Φ_disjoint_iff]; exact hc.1
    · rw [codisjoint_iff, ← Φ_surj ρ U hU]
      have := Φ_iSup ρ (fun b : Bool => if b then ρ.mapSubmodule ⟨U, (inv_iff ρ U).1 hU⟩ else N')
      rw [iSup_bool_eq, iSup_bool_eq] at this
      simp only [if_true, Bool.false_eq_true, if_false] at this
      rw [← this, codisjoint_iff.1 hc.2, Φ_top]

lemma irred_iff (N : Submodule (MonoidAlgebra ℂ G) ρ.asModule) :
    IsIrreducibleSub ρ (Φ ρ N) ↔ IsAtom N := by
  constructor
  · rintro ⟨-, hne, hmin⟩
    refine ⟨fun h => hne (h ▸ Φ_bot ρ), fun M hM => ?_⟩
    rcases hmin (Φ ρ M) (Φ_inv ρ M) ((Φ_le_iff ρ _ _).2 hM.le) with h | h
    · exact Φ_inj ρ (h.trans (Φ_bot ρ).symm)
    · exact absurd (Φ_inj ρ h) hM.ne
  · intro hA
    refine ⟨Φ_inv ρ N, fun h => hA.1 (Φ_inj ρ (h.trans (Φ_bot ρ).symm)), fun U hU hle => ?_⟩
    rw [← Φ_surj ρ U hU] at hle ⊢
    rw [Φ_le_iff] at hle
    rcases hle.lt_or_eq with h | h
    · left; rw [hA.2 _ h, Φ_bot]
    · right; rw [h]

end OMA.P428193

open OMA.P428193 OMA.S_mo_428193 in
theorem OMA.solution : type_of% @OMA.S_mo_428193.main := by
  intro G V _ _ _ ρ
  rw [def2_iff]
  constructor
  · rintro ⟨ι, _, W, hW, hint⟩
    have hinv : ∀ i, IsInvariant ρ (W i) := fun i => (hW i).1
    let N : ι → Submodule (MonoidAlgebra ℂ G) ρ.asModule :=
      fun i => ρ.mapSubmodule ⟨W i, (inv_iff ρ _).1 (hinv i)⟩
    have hN : ∀ i, Φ ρ (N i) = W i := fun i => Φ_surj ρ _ (hinv i)
    have hsimple : ∀ i, IsSimpleModule (MonoidAlgebra ℂ G) (N i) := fun i => by
      rw [isSimpleModule_iff_isAtom, ← irred_iff ρ, hN]; exact hW i
    have htop : ⨆ i ∈ (Set.univ : Set ι), N i = ⊤ := by
      apply Φ_inj ρ
      rw [Φ_top]
      simp only [Set.mem_univ, iSup_pos]
      rw [Φ_iSup]
      simp only [hN]
      exact ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top W).1 hint).2
    exact isSemisimpleModule_of_isSemisimpleModule_submodule
      (fun i _ => by have := hsimple i; infer_instance) htop
  · intro hss
    obtain ⟨s, hind, htop, hsim⟩ :=
      IsSemisimpleModule.exists_sSupIndep_sSup_simples_eq_top (MonoidAlgebra ℂ G) ρ.asModule
    classical
    refine ⟨s, inferInstance, fun i => Φ ρ i.1, fun i => (irred_iff ρ _).2
      (isSimpleModule_iff_isAtom.1 (hsim i.1 i.2)), ?_⟩
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    have hind' : iSupIndep (fun i : s => i.1) := (sSupIndep_iff s).1 hind
    refine ⟨?_, ?_⟩
    · rw [iSupIndep_def] at hind' ⊢
      intro i
      have h1 : Φ ρ (⨆ j : s, ⨆ (_ : j ≠ i), j.1) = ⨆ j : s, ⨆ (_ : j ≠ i), Φ ρ j.1 := by
        rw [Φ_iSup]; exact iSup_congr fun j => Φ_iSup ρ _
      rw [← h1, Φ_disjoint_iff]
      exact hind' i
    · rw [← Φ_iSup, ← sSup_eq_iSup', htop, Φ_top]
