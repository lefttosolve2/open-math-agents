import OMAStatements.S_mo_387399

namespace OMA.P_mo_387399

open Set LieAlgebra LieModule RootPairing
open OMA.S_mo_387399

noncomputable section

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  [LieAlgebra.IsKilling ℂ L] (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]

private lemma root_weight (i : H.root) :
    (((integralRoot (cartanRootSystem H) i : rootLattice (cartanRootSystem H)) : Module.Dual ℂ H) : H → ℂ) =
      ((i : Weight ℂ H L) : H → ℂ) := rfl

private lemma lattice_weight_injective :
    Function.Injective (fun x : rootLattice (cartanRootSystem H) => ((x : Module.Dual ℂ H) : H → ℂ)) :=
  DFunLike.coe_injective.comp Subtype.val_injective

private lemma weight_index (χ : H → ℂ) (hn : rootSpace H χ ≠ ⊥) :
    (∃ i : H.root, ((i : Weight ℂ H L) : H → ℂ) = χ) ∨ χ = 0 := by
  by_cases hz : χ = 0
  · exact Or.inr hz
  · left
    classical
    let w : Weight ℂ H L := ⟨χ, hn⟩
    let i : H.root := ⟨w, by
      suffices w.IsNonZero by simpa using this
      exact hz⟩
    exact ⟨i, rfl⟩

private lemma individual_independent : iSupIndep (latticeSpace H) := by
  have h := iSupIndep_genWeightSpace ℂ H L
  rw [← LieSubmodule.iSupIndep_toSubmodule] at h
  exact h.comp (lattice_weight_injective H)

private lemma individual_span : (⨆ x, latticeSpace H x) = ⊤ := by
  apply top_unique
  rw [← LieSubmodule.iSup_toSubmodule_eq_top.mpr (iSup_genWeightSpace_eq_top ℂ H L)]
  apply iSup_le
  intro χ
  by_cases hn : rootSpace H χ = ⊥
  · change (rootSpace H χ).toSubmodule ≤ _
    rw [hn, LieSubmodule.bot_toSubmodule]
    exact bot_le
  · rcases weight_index H χ hn with ⟨i, hi⟩ | rfl
    · apply le_iSup_of_le (integralRoot (cartanRootSystem H) i)
      change (rootSpace H χ).toSubmodule ≤
        (rootSpace H (((integralRoot (cartanRootSystem H) i : rootLattice (cartanRootSystem H)) : Module.Dual ℂ H) : H → ℂ)).toSubmodule
      rw [root_weight H i, hi]
    · apply le_iSup_of_le (0 : rootLattice (cartanRootSystem H))
      change (rootSpace H (0 : H → ℂ)).toSubmodule ≤ (rootSpace H (0 : H → ℂ)).toSubmodule
      exact le_rfl

private lemma in_piece (E : Set H.root) (x : rootLattice (cartanRootSystem H)) :
    latticeSpace H x ≤ gradedPiece H E (degree (cartanRootSystem H) E x) :=
  le_iSup (fun y : {y : rootLattice (cartanRootSystem H) // degree (cartanRootSystem H) E y = degree (cartanRootSystem H) E x} =>
    latticeSpace H y) ⟨x, rfl⟩

private lemma pieces_independent (E : Set H.root) : iSupIndep (gradedPiece H E) := by
  rw [iSupIndep_def]
  intro a
  have hd : Disjoint {x : rootLattice (cartanRootSystem H) | degree (cartanRootSystem H) E x = a}
      {x : rootLattice (cartanRootSystem H) | degree (cartanRootSystem H) E x ≠ a} := by
    rw [Set.disjoint_left]
    exact fun _ h₁ h₂ => h₂ h₁
  have h := (individual_independent H).disjoint_biSup_biSup hd
  apply h.mono
  · change (⨆ x : {x : rootLattice (cartanRootSystem H) // degree (cartanRootSystem H) E x = a}, latticeSpace H x) ≤ _
    rw [iSup_subtype]
    exact le_of_eq rfl
  · apply iSup_le
    intro c
    apply iSup_le
    intro hca
    apply iSup_le
    intro x
    have hxa : degree (cartanRootSystem H) E x.1 ≠ a := by rw [x.property]; exact hca
    exact le_iSup_of_le x.1 (le_iSup_of_le hxa le_rfl)

private lemma graded_bracket (E : Set H.root) (a c : Degree (cartanRootSystem H) E)
    (x y : L) (hx : x ∈ gradedPiece H E a) (hy : y ∈ gradedPiece H E c) :
    ⁅x, y⁆ ∈ gradedPiece H E (a + c) := by
  let out := gradedPiece H E (a + c)
  change ⁅x, y⁆ ∈ out
  refine Submodule.iSup_induction _ (motive := fun v => ⁅v, y⁆ ∈ out) hx ?_ (by simp [out]) ?_
  · intro u v hv
    refine Submodule.iSup_induction _ (motive := fun z => ⁅v, z⁆ ∈ out) hy ?_ (by simp [out]) ?_
    · intro w z hz
      have hw : degree (cartanRootSystem H) E (u.1 + w.1) = a + c := by
        rw [map_add, u.property, w.property]
      have hlie := lie_mem_genWeightSpace_of_mem_genWeightSpace
        (H := H) (χ₁ := (u.1 : Module.Dual ℂ H)) (χ₂ := (w.1 : Module.Dual ℂ H))
        (x := v) (m := z) hv hz
      have hmem : ⁅v, z⁆ ∈ latticeSpace H (u.1 + w.1) := hlie
      have hp := in_piece H E (u.1 + w.1)
      rw [hw] at hp
      exact hp hmem
    · intro z₁ z₂ hz₁ hz₂
      rw [lie_add]
      exact out.add_mem hz₁ hz₂
  · intro v₁ v₂ hv₁ hv₂
    rw [add_lie]
    exact out.add_mem hv₁ hv₂

private lemma degree_support (E : Set H.root) (a : Degree (cartanRootSystem H) E) (ha : a ≠ 0) :
    gradedPiece H E a ≠ ⊥ ↔ ∃ i, degree (cartanRootSystem H) E (integralRoot (cartanRootSystem H) i) = a := by
  constructor
  · intro h
    have hn : ∃ x : {x : rootLattice (cartanRootSystem H) // degree (cartanRootSystem H) E x = a}, latticeSpace H x ≠ ⊥ := by
      by_contra! hn
      exact h (iSup_eq_bot.mpr hn)
    obtain ⟨x, hx⟩ := hn
    have hspace : rootSpace H (x.1 : Module.Dual ℂ H) ≠ ⊥ := by
      intro hbot
      apply hx
      simp [latticeSpace, hbot, LieSubmodule.bot_toSubmodule]
    rcases weight_index H ((x.1 : Module.Dual ℂ H) : H → ℂ) hspace with ⟨i, hi⟩ | hzero
    · have heq : integralRoot (cartanRootSystem H) i = x.1 := lattice_weight_injective H ((root_weight H i).trans hi)
      exact ⟨i, by rw [heq]; exact x.property⟩
    · have heq : x.1 = 0 := lattice_weight_injective H hzero
      exact (ha (by simpa [heq] using x.property.symm)).elim
  · rintro ⟨i, hi⟩ hbot
    have hnon : rootSpace H ((i : Weight ℂ H L) : H → ℂ) ≠ ⊥ :=
      (i : Weight ℂ H L).genWeightSpace_ne_bot
    have hle := in_piece H E (integralRoot (cartanRootSystem H) i)
    rw [hi, hbot] at hle
    apply hnon
    rw [← LieSubmodule.toSubmodule_inj, LieSubmodule.bot_toSubmodule]
    have hp : latticeSpace H (integralRoot (cartanRootSystem H) i) = ⊥ := eq_bot_iff.mpr hle
    change (rootSpace H (((integralRoot (cartanRootSystem H) i : rootLattice (cartanRootSystem H)) : Module.Dual ℂ H) : H → ℂ)).toSubmodule = ⊥ at hp
    rw [root_weight H i] at hp
    exact hp

end

end OMA.P_mo_387399

open OMA.S_mo_387399 OMA.P_mo_387399 in
theorem OMA.solution : type_of% @OMA.S_mo_387399.main := by
  classical
  intro L _ _ _ _ H _ E
  refine ⟨?_, ?_, graded_bracket H E, ?_, degree_support H E⟩
  · rintro i ⟨j, _, hj⟩
    exact (cartanRootSystem H).ne_zero j (hj.trans (sub_self _))
  · refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (pieces_independent H E) (top_unique ?_)
    rw [← individual_span H]
    apply iSup_le
    intro x
    exact (in_piece H E x).trans (le_iSup (gradedPiece H E) (degree (cartanRootSystem H) E x))
  · intro i j
    exact Submodule.Quotient.eq (exceptionalLattice (cartanRootSystem H) E)
