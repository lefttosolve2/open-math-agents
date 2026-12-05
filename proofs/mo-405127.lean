import OMAStatements.S_mo_405127

open OMA.S_mo_405127
open scoped MonoidAlgebra

namespace OMA.P_mo_405127

variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
  (ρ : Representation k G V)

noncomputable def F (N : Submodule k[G] ρ.asModule) : Submodule k V :=
  (Subrepresentation.ofSubmodule' N).toSubmodule

theorem mem_F (N : Submodule k[G] ρ.asModule) (v : V) : v ∈ F ρ N ↔ v ∈ N := Iff.rfl

theorem F_subrep (N : Submodule k[G] ρ.asModule) : IsSubrep ρ (F ρ N) :=
  fun g _ hv => (Subrepresentation.ofSubmodule' N).apply_mem_toSubmodule g hv

noncomputable def Gm (W : Submodule k V) (h : IsSubrep ρ W) : Submodule k[G] ρ.asModule :=
  Subrepresentation.asSubmodule (⟨W, fun g v hv => h g v hv⟩ : Subrepresentation ρ)

theorem F_Gm (W : Submodule k V) (h : IsSubrep ρ W) : F ρ (Gm ρ W h) = W := by
  ext v; exact Iff.rfl

theorem F_le_iff {N M : Submodule k[G] ρ.asModule} : F ρ N ≤ F ρ M ↔ N ≤ M :=
  ⟨fun h _ hx => h hx, fun h _ hx => h hx⟩

theorem F_injective : Function.Injective (F ρ) := fun _ _ h =>
  le_antisymm ((F_le_iff ρ).1 h.le) ((F_le_iff ρ).1 h.ge)

theorem F_bot : F ρ ⊥ = ⊥ := by
  ext v
  exact (Submodule.mem_bot (R := k[G]) (x := (show ρ.asModule from v))).trans
    (Submodule.mem_bot (R := k)).symm

theorem F_top : F ρ ⊤ = ⊤ := by
  ext v
  exact ⟨fun _ => Submodule.mem_top, fun _ => Submodule.mem_top⟩

theorem F_inf (N M : Submodule k[G] ρ.asModule) : F ρ (N ⊓ M) = F ρ N ⊓ F ρ M := by
  ext v
  exact Iff.rfl

theorem subrep_iSup {ι : Sort*} (W : ι → Submodule k V) (h : ∀ i, IsSubrep ρ (W i)) :
    IsSubrep ρ (⨆ i, W i) := by
  intro g v hv
  have : (⨆ i, W i) ≤ (⨆ i, W i).comap (ρ g) :=
    iSup_le fun i x hx => Submodule.mem_comap.2 (le_iSup W i (h i g x hx))
  exact this hv

theorem F_iSup {ι : Sort*} (N : ι → Submodule k[G] ρ.asModule) :
    F ρ (⨆ i, N i) = ⨆ i, F ρ (N i) := by
  apply le_antisymm
  · have hs := subrep_iSup ρ (fun i => F ρ (N i)) (fun i => F_subrep ρ (N i))
    rw [← F_Gm ρ _ hs, F_le_iff]
    apply iSup_le
    intro i
    rw [← F_le_iff ρ, F_Gm]
    exact le_iSup (fun i => F ρ (N i)) i
  · exact iSup_le fun i => (F_le_iff ρ).2 (le_iSup N i)

theorem F_sup (N M : Submodule k[G] ρ.asModule) : F ρ (N ⊔ M) = F ρ N ⊔ F ρ M := by
  rw [sup_eq_iSup, sup_eq_iSup, F_iSup]
  exact iSup_congr fun b => by cases b <;> rfl

theorem F_disjoint {N M : Submodule k[G] ρ.asModule} :
    Disjoint (F ρ N) (F ρ M) ↔ Disjoint N M := by
  rw [disjoint_iff, disjoint_iff, ← F_inf, ← F_bot ρ, (F_injective ρ).eq_iff]

theorem isCompl_F_iff {N M : Submodule k[G] ρ.asModule} :
    IsCompl (F ρ N) (F ρ M) ↔ IsCompl N M := by
  rw [isCompl_iff, isCompl_iff, F_disjoint, codisjoint_iff, codisjoint_iff, ← F_sup,
    ← F_top ρ, (F_injective ρ).eq_iff]

theorem iSupIndep_F {ι : Type} (N : ι → Submodule k[G] ρ.asModule) :
    iSupIndep (fun i => F ρ (N i)) ↔ iSupIndep N := by
  simp only [iSupIndep_def]
  refine forall_congr' fun i => ?_
  rw [← F_disjoint ρ (N := N i)]
  simp only [F_iSup]

theorem isAtom_iff (N : Submodule k[G] ρ.asModule) :
    IsAtom N ↔ IsIrreducibleSubrep ρ (F ρ N) := by
  constructor
  · intro hN
    refine ⟨F_subrep ρ N, ?_, ?_⟩
    · rw [← F_bot ρ]
      exact fun h => hN.1 (F_injective ρ h)
    · intro U hU hle
      obtain ⟨M, rfl⟩ : ∃ M, F ρ M = U := ⟨_, F_Gm ρ U hU⟩
      rw [F_le_iff] at hle
      rcases hle.lt_or_eq with hlt | heq
      · left
        rw [hN.2 _ hlt, F_bot]
      · right
        rw [heq]
  · rintro ⟨-, hne, hmin⟩
    refine ⟨fun h => hne (by rw [h, F_bot]), fun b hb => ?_⟩
    rcases hmin (F ρ b) (F_subrep ρ b) ((F_le_iff ρ).2 hb.le) with h | h
    · rw [← F_bot ρ] at h
      exact F_injective ρ h
    · exact absurd (F_injective ρ h) hb.ne

end OMA.P_mo_405127

open OMA.P_mo_405127

theorem OMA.solution : type_of% @OMA.S_mo_405127.main := by
  intro k G V _ _ _ _ ρ
  constructor
  · rintro ⟨ι, W, hirr, -, htop⟩
    have hN : ∀ i, F ρ (Gm ρ (W i) (hirr i).1) = W i := fun i => F_Gm ρ _ _
    have hatom : ∀ i, IsAtom (Gm ρ (W i) (hirr i).1) := fun i =>
      (isAtom_iff ρ _).2 (by rw [hN i]; exact hirr i)
    have htop' : sSup {a : Submodule k[G] ρ.asModule | IsAtom a} = ⊤ := by
      apply eq_top_iff.2
      have h1 : (⨆ i, Gm ρ (W i) (hirr i).1) = ⊤ := by
        apply F_injective ρ
        rw [F_iSup, F_top]
        simp only [hN]
        exact htop
      rw [← h1]
      exact iSup_le fun i => le_sSup (hatom i)
    have := complementedLattice_of_sSup_atoms_eq_top htop'
    intro U hU
    obtain ⟨N', hN'⟩ := exists_isCompl (Gm ρ U hU)
    refine ⟨F ρ N', F_subrep ρ N', ?_⟩
    rw [← F_Gm ρ U hU]
    exact (isCompl_F_iff ρ).2 hN'
  · intro h
    have hc : ComplementedLattice (Submodule k[G] ρ.asModule) := by
      constructor
      intro N
      obtain ⟨W', hW', hcompl⟩ := h (F ρ N) (F_subrep ρ N)
      refine ⟨Gm ρ W' hW', ?_⟩
      rw [← isCompl_F_iff ρ, F_Gm]
      exact hcompl
    have hatoms : sSup {a : Submodule k[G] ρ.asModule | IsAtom a} = ⊤ := by
      have := isAtomistic_of_complementedLattice (α := Submodule k[G] ρ.asModule)
      exact sSup_atoms_eq_top
    obtain ⟨s, hind, hsup, hat⟩ := exists_sSupIndep_of_sSup_atoms_eq_top hatoms
    refine ⟨s, fun i => F ρ i.1, fun i => (isAtom_iff ρ _).1 (hat i.2), ?_, ?_⟩
    · exact (iSupIndep_F ρ (fun i : s => i.1)).2 ((sSupIndep_iff s).1 hind)
    · rw [← F_iSup, ← sSup_eq_iSup', hsup, F_top]
