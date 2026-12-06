import OMAStatements.S_mo_428193
import Mathlib

namespace P428193
open OMA.S_mo_428193

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)

theorem inv_iff (W : Submodule ℂ V) : IsInvariant ρ W ↔ W ∈ ρ.invtSubmodule := by
  rw [Representation.mem_invtSubmodule]
  simp only [Module.End.mem_invtSubmodule]
  constructor
  · intro h g w hw
    exact h g w hw
  · intro h g w hw
    exact h g hw

noncomputable def ψ (q : Submodule (MonoidAlgebra ℂ G) ρ.asModule) : Submodule ℂ V :=
  ((ρ.mapSubmodule.symm q : ρ.invtSubmodule) : Submodule ℂ V)

theorem ψ_inv (q : Submodule (MonoidAlgebra ℂ G) ρ.asModule) : IsInvariant ρ (ψ ρ q) :=
  (inv_iff ρ _).2 (ρ.mapSubmodule.symm q).2

theorem ψ_le (q q' : Submodule (MonoidAlgebra ℂ G) ρ.asModule) : ψ ρ q ≤ ψ ρ q' ↔ q ≤ q' := by
  unfold ψ
  rw [Subtype.coe_le_coe, OrderIso.le_iff_le]

theorem ψ_inj : Function.Injective (ψ ρ) := fun q q' h =>
  le_antisymm ((ψ_le ρ q q').1 h.le) ((ψ_le ρ q' q).1 h.ge)

theorem ψ_Φ (W : Submodule ℂ V) (hW : IsInvariant ρ W) :
    ψ ρ (ρ.mapSubmodule ⟨W, (inv_iff ρ W).1 hW⟩) = W := by
  unfold ψ
  rw [OrderIso.symm_apply_apply]

theorem ψ_bot : ψ ρ ⊥ = ⊥ := by
  unfold ψ
  rw [map_bot]
  rfl

theorem ψ_top : ψ ρ ⊤ = ⊤ := by
  unfold ψ
  rw [map_top]
  rfl

theorem ψ_inf (q q' : Submodule (MonoidAlgebra ℂ G) ρ.asModule) :
    ψ ρ (q ⊓ q') = ψ ρ q ⊓ ψ ρ q' := by
  unfold ψ
  rw [OrderIso.map_inf, Sublattice.coe_inf]

theorem ψ_sup (q q' : Submodule (MonoidAlgebra ℂ G) ρ.asModule) :
    ψ ρ (q ⊔ q') = ψ ρ q ⊔ ψ ρ q' := by
  unfold ψ
  rw [OrderIso.map_sup, Sublattice.coe_sup]

theorem iSup_inv {ι : Sort*} (W : ι → Submodule ℂ V) (hW : ∀ i, IsInvariant ρ (W i)) :
    IsInvariant ρ (⨆ i, W i) := by
  intro g w hw
  refine Submodule.iSup_induction W (motive := fun w => ρ g w ∈ ⨆ i, W i) hw ?_ ?_ ?_
  · intro i x hx
    exact Submodule.mem_iSup_of_mem i (hW i g x hx)
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro x y hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy

theorem ψ_iSup {ι : Sort*} (q : ι → Submodule (MonoidAlgebra ℂ G) ρ.asModule) :
    ψ ρ (⨆ i, q i) = ⨆ i, ψ ρ (q i) := by
  apply le_antisymm
  · have hW := iSup_inv ρ (fun i => ψ ρ (q i)) (fun i => ψ_inv ρ (q i))
    have h1 : ⨆ i, q i ≤ ρ.mapSubmodule ⟨⨆ i, ψ ρ (q i), (inv_iff ρ _).1 hW⟩ := by
      refine iSup_le fun i => ?_
      rw [← ψ_le, ψ_Φ ρ _ hW]
      exact le_iSup (fun i => ψ ρ (q i)) i
    calc ψ ρ (⨆ i, q i) ≤ ψ ρ (ρ.mapSubmodule ⟨⨆ i, ψ ρ (q i), (inv_iff ρ _).1 hW⟩) :=
          (ψ_le ρ _ _).2 h1
      _ = ⨆ i, ψ ρ (q i) := ψ_Φ ρ _ hW
  · exact iSup_le fun i => (ψ_le ρ _ _).2 (le_iSup q i)

theorem ψ_compl (q q' : Submodule (MonoidAlgebra ℂ G) ρ.asModule) :
    IsCompl (ψ ρ q) (ψ ρ q') ↔ IsCompl q q' := by
  rw [isCompl_iff, isCompl_iff, disjoint_iff, disjoint_iff, codisjoint_iff, codisjoint_iff,
    ← ψ_inf, ← ψ_sup, ← ψ_bot ρ, ← ψ_top ρ, (ψ_inj ρ).eq_iff, (ψ_inj ρ).eq_iff]

theorem key2 : Def2 ρ ↔ ComplementedLattice (Submodule (MonoidAlgebra ℂ G) ρ.asModule) := by
  constructor
  · intro h
    refine ⟨fun q => ?_⟩
    obtain ⟨U', hU', hc⟩ := h (ψ ρ q) (ψ_inv ρ q)
    refine ⟨ρ.mapSubmodule ⟨U', (inv_iff ρ U').1 hU'⟩, ?_⟩
    rw [← ψ_compl, ψ_Φ ρ U' hU']
    exact hc
  · intro h U hU
    obtain ⟨q', hq'⟩ := exists_isCompl (ρ.mapSubmodule ⟨U, (inv_iff ρ U).1 hU⟩)
    refine ⟨ψ ρ q', ψ_inv ρ q', ?_⟩
    rw [← ψ_compl, ψ_Φ ρ U hU] at hq'
    exact hq'

theorem key1 : Def1 ρ ↔ IsSemisimpleModule (MonoidAlgebra ℂ G) ρ.asModule := by
  constructor
  · rintro ⟨ι, _, W, hW, hint⟩
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hint
    obtain ⟨-, htop⟩ := hint
    rw [← sSup_simples_eq_top_iff_isSemisimpleModule]
    apply eq_top_iff.2
    let q : ι → Submodule (MonoidAlgebra ℂ G) ρ.asModule :=
      fun i => ρ.mapSubmodule ⟨W i, (inv_iff ρ _).1 (hW i).1⟩
    have hqW : ∀ i, ψ ρ (q i) = W i := fun i => ψ_Φ ρ (W i) (hW i).1
    have hq : ⨆ i, q i = ⊤ := by
      apply ψ_inj ρ
      rw [ψ_iSup, ψ_top]
      simp only [hqW]
      exact htop
    rw [← hq]
    refine iSup_le fun i => le_sSup ?_
    show IsSimpleModule (MonoidAlgebra ℂ G) (q i)
    rw [isSimpleModule_iff_isAtom]
    refine ⟨?_, fun b hb => ?_⟩
    · intro h0
      apply (hW i).2.1
      have := congrArg (ψ ρ) h0
      rwa [hqW, ψ_bot] at this
    · have hb' : ψ ρ b < ψ ρ (q i) :=
        lt_of_le_not_ge ((ψ_le ρ _ _).2 hb.le) (fun h => hb.not_ge ((ψ_le ρ _ _).1 h))
      rw [hqW] at hb'
      rcases (hW i).2.2 (ψ ρ b) (ψ_inv ρ b) hb'.le with h | h
      · exact ψ_inj ρ (h.trans (ψ_bot ρ).symm)
      · exact absurd h hb'.ne
  · intro h
    obtain ⟨s, hind, htop, hsimple⟩ :=
      IsSemisimpleModule.exists_sSupIndep_sSup_simples_eq_top (MonoidAlgebra ℂ G) ρ.asModule
    classical
    refine ⟨s, inferInstance, fun i => ψ ρ i, fun i => ?_, ?_⟩
    · have hat : IsAtom (i : Submodule (MonoidAlgebra ℂ G) ρ.asModule) :=
        isSimpleModule_iff_isAtom.1 (hsimple i i.2)
      refine ⟨ψ_inv ρ _, ?_, ?_⟩
      · intro h0
        apply hat.1
        exact ψ_inj ρ (h0.trans (ψ_bot ρ).symm)
      · intro U hU hle
        have hle' : ρ.mapSubmodule ⟨U, (inv_iff ρ U).1 hU⟩ ≤ i := by
          rw [← ψ_le, ψ_Φ ρ U hU]
          exact hle
        rcases hat.le_iff.1 hle' with h | h
        · left
          have := congrArg (ψ ρ) h
          rwa [ψ_Φ ρ U hU, ψ_bot] at this
        · right
          have := congrArg (ψ ρ) h
          rwa [ψ_Φ ρ U hU] at this
    · rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
      constructor
      · rw [iSupIndep_def]
        intro i
        have hi := (iSupIndep_def.1 ((sSupIndep_iff s).1 hind)) i
        have e : (⨆ (j : s), ⨆ (_ : j ≠ i), ψ ρ (j : Submodule (MonoidAlgebra ℂ G) ρ.asModule)) =
            ψ ρ (⨆ (j : s), ⨆ (_ : j ≠ i), (j : Submodule (MonoidAlgebra ℂ G) ρ.asModule)) := by
          simp only [ψ_iSup]
        beta_reduce
        rw [e, disjoint_iff, ← ψ_inf, ← ψ_bot ρ, (ψ_inj ρ).eq_iff, ← disjoint_iff]
        exact hi
      · rw [← ψ_iSup, ← sSup_eq_iSup', htop, ψ_top]

end P428193

open OMA.S_mo_428193 P428193 in
theorem OMA.solution : type_of% @OMA.S_mo_428193.main := by
  intro G V _ _ _ ρ
  rw [key1, key2, isSemisimpleModule_iff]
