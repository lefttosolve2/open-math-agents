import OMAStatements.S_mo_428193
import Mathlib

namespace OMA.P_mo_428193

open OMA.S_mo_428193

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)

lemma inv_iff (W : Submodule ℂ V) : IsInvariant ρ W ↔ W ∈ ρ.invtSubmodule := by
  rw [Representation.mem_invtSubmodule]
  rfl

lemma def2_iff_compl : Def2 ρ ↔ ComplementedLattice ρ.invtSubmodule := by
  constructor
  · intro h
    refine ⟨fun a => ?_⟩
    obtain ⟨U', hU', hc⟩ := h a.1 ((inv_iff ρ a.1).2 a.2)
    refine ⟨⟨U', (inv_iff ρ U').1 hU'⟩, ?_⟩
    rw [isCompl_iff, disjoint_iff, codisjoint_iff] at hc ⊢
    refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
    · simpa using hc.1
    · simpa using hc.2
  · intro h U hU
    obtain ⟨b, hb⟩ := h.exists_isCompl ⟨U, (inv_iff ρ U).1 hU⟩
    refine ⟨b.1, (inv_iff ρ b.1).2 b.2, ?_⟩
    rw [isCompl_iff, disjoint_iff, codisjoint_iff] at hb ⊢
    have h1 := congrArg Subtype.val hb.1
    have h2 := congrArg Subtype.val hb.2
    exact ⟨by simpa using h1, by simpa using h2⟩

lemma irr_iff_isAtom (a : ρ.invtSubmodule) : IsIrreducibleSub ρ a.1 ↔ IsAtom a := by
  constructor
  · rintro ⟨_, hne, h⟩
    refine ⟨fun h0 => hne (by rw [h0]; rfl), fun b hb => ?_⟩
    rcases h b.1 ((inv_iff ρ b.1).2 b.2) hb.le with h1 | h1
    · exact Subtype.ext h1
    · exact absurd (Subtype.ext h1) hb.ne
  · rintro ⟨hne, h⟩
    refine ⟨(inv_iff ρ a.1).2 a.2, fun h0 => hne (Subtype.ext h0), fun U hU hle => ?_⟩
    by_cases hUa : U = a.1
    · exact Or.inr hUa
    · left
      have := h ⟨U, (inv_iff ρ U).1 hU⟩
        (lt_of_le_of_ne hle (fun e => hUa (congrArg Subtype.val e)))
      exact congrArg Subtype.val this

lemma def2_iff_semisimple :
    Def2 ρ ↔ IsSemisimpleModule (MonoidAlgebra ℂ G) ρ.asModule := by
  rw [def2_iff_compl, isSemisimpleModule_iff]
  exact OrderIso.complementedLattice_iff ρ.mapSubmodule

lemma semisimple_of_def1 (h : Def1 ρ) :
    IsSemisimpleModule (MonoidAlgebra ℂ G) ρ.asModule := by
  obtain ⟨ι, _, W, hW, hint⟩ := h
  have htop := hint.submodule_iSup_eq_top
  let a : ι → ρ.invtSubmodule := fun i => ⟨W i, (inv_iff ρ (W i)).1 (hW i).1⟩
  apply IsSemisimpleModule.of_sSup_simples_eq_top
  have hsimple : ∀ i, IsSimpleModule (MonoidAlgebra ℂ G) (ρ.mapSubmodule (a i)) := fun i => by
    rw [isSimpleModule_iff_isAtom, OrderIso.isAtom_iff]
    exact (irr_iff_isAtom ρ (a i)).1 (hW i)
  generalize hS : sSup {m : Submodule (MonoidAlgebra ℂ G) ρ.asModule |
      IsSimpleModule (MonoidAlgebra ℂ G) m} = S
  have h1 : ∀ i, a i ≤ ρ.mapSubmodule.symm S := fun i => by
    rw [OrderIso.le_symm_apply, ← hS]
    exact le_sSup (hsimple i)
  have h2 : (⊤ : Submodule ℂ V) ≤ (ρ.mapSubmodule.symm S).1 := by
    rw [← htop]
    exact iSup_le fun i => h1 i
  have h3 : ρ.mapSubmodule.symm S = ⊤ := Subtype.ext (top_le_iff.1 h2)
  have h4 : S = ρ.mapSubmodule ⊤ := by rw [← h3]; simp
  rw [h4, OrderIso.map_top]

/-- The underlying complex subspace of a submodule over the group algebra. -/
noncomputable def Psi (q : Submodule (MonoidAlgebra ℂ G) ρ.asModule) : Submodule ℂ V :=
  (ρ.mapSubmodule.symm q).1

lemma Psi_eq (q : Submodule (MonoidAlgebra ℂ G) ρ.asModule) :
    Psi ρ q = (Submodule.orderIsoMapComap ρ.asModuleEquiv.symm).symm (q.restrictScalars ℂ) :=
  rfl

lemma Psi_iSup {ι : Sort*} (q : ι → Submodule (MonoidAlgebra ℂ G) ρ.asModule) :
    Psi ρ (⨆ i, q i) = ⨆ i, Psi ρ (q i) := by
  simp only [Psi_eq, Submodule.restrictScalars_iSup, OrderIso.map_iSup]

lemma Psi_inf (p q : Submodule (MonoidAlgebra ℂ G) ρ.asModule) :
    Psi ρ (p ⊓ q) = Psi ρ p ⊓ Psi ρ q := by
  simp only [Psi_eq, Submodule.restrictScalars_inf, OrderIso.map_inf]

lemma Psi_bot : Psi ρ ⊥ = ⊥ := by
  simp only [Psi_eq, Submodule.restrictScalars_bot, OrderIso.map_bot]

lemma Psi_top : Psi ρ ⊤ = ⊤ := by
  simp only [Psi_eq, Submodule.restrictScalars_top, OrderIso.map_top]

lemma def1_of_semisimple (h : IsSemisimpleModule (MonoidAlgebra ℂ G) ρ.asModule) : Def1 ρ := by
  obtain ⟨s, hind, hsup, hsimple⟩ :=
    IsSemisimpleModule.exists_sSupIndep_sSup_simples_eq_top (MonoidAlgebra ℂ G) ρ.asModule
  refine ⟨s, inferInstance, fun i => Psi ρ i.1, fun i => ?_, ?_⟩
  · have : IsIrreducibleSub ρ (ρ.mapSubmodule.symm i.1).1 := by
      rw [irr_iff_isAtom, ← OrderIso.isAtom_iff ρ.mapSubmodule, OrderIso.apply_symm_apply,
        ← isSimpleModule_iff_isAtom]
      exact hsimple i.1 i.2
    exact this
  · rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    constructor
    · intro i
      rw [sSupIndep_iff] at hind
      have hi := hind i
      rw [disjoint_iff] at hi ⊢
      simp only [← Psi_iSup, ← Psi_inf]
      rw [hi, Psi_bot]
    · rw [← Psi_iSup, ← sSup_eq_iSup', hsup, Psi_top]

lemma def1_iff_semisimple :
    Def1 ρ ↔ IsSemisimpleModule (MonoidAlgebra ℂ G) ρ.asModule :=
  ⟨semisimple_of_def1 ρ, def1_of_semisimple ρ⟩

end OMA.P_mo_428193

theorem OMA.solution : type_of% @OMA.S_mo_428193.main := by
  intro G V _ _ _ ρ
  exact (OMA.P_mo_428193.def1_iff_semisimple ρ).trans (OMA.P_mo_428193.def2_iff_semisimple ρ).symm
