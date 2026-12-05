import OMAStatements.S_mo_336313
open OMA.S_mo_336313
namespace OMAAux_S_mo_336313
open Cardinal
theorem main_aux : ∀ (p : ℕ) [Fact p.Prime],
    ∃ ρ : Representation ℂ (Matrix.SpecialLinearGroup (Fin 2) (Padic p)) (Fin 2 → ℂ),
      ρ.IsIrreducible  := by
  intro p _
  classical
  have hup : #(ℚ_[p]) ≤ 𝔠 := by
    have hs : Function.Surjective (Quotient.mk' : CauSeq ℚ (padicNorm p) → ℚ_[p]) := Quotient.mk'_surjective
    have h1 : #(ℚ_[p]) ≤ #(CauSeq ℚ (padicNorm p)) := Cardinal.mk_le_of_surjective hs
    have h2 : #(CauSeq ℚ (padicNorm p)) ≤ #(ℕ → ℚ) :=
      Cardinal.mk_le_of_injective (f := fun s => (s : ℕ → ℚ)) Subtype.val_injective
    refine h1.trans (h2.trans ?_)
    rw [← Cardinal.power_def, Cardinal.mk_eq_aleph0 ℚ, Cardinal.mk_nat, Cardinal.aleph0_power_aleph0]
  have hlow : 𝔠 ≤ #(ℚ_[p]) := by
    have hperf : Perfect (Set.univ : Set ℚ_[p]) :=
      ⟨isClosed_univ, PerfectSpace.univ_preperfect⟩
    obtain ⟨f, -, -, hf⟩ := hperf.exists_nat_bool_injection Set.univ_nonempty
    have := Cardinal.mk_le_of_injective hf
    rwa [← Cardinal.power_def, Cardinal.mk_bool, Cardinal.mk_nat, Cardinal.two_power_aleph0] at this
  have hQ : #(ℚ_[p]) = 𝔠 := le_antisymm hup hlow
  have hK : #(AlgebraicClosure ℚ_[p]) = 𝔠 := by
    apply le_antisymm
    · have := Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] (AlgebraicClosure ℚ_[p])
      rw [hQ, max_eq_left Cardinal.aleph0_le_continuum] at this
      exact this
    · rw [← hQ]
      exact Cardinal.mk_le_of_injective (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).injective
  have : CharZero (AlgebraicClosure ℚ_[p]) :=
    charZero_of_injective_algebraMap (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).injective
  have : CharP (AlgebraicClosure ℚ_[p]) 0 := CharP.ofCharZero _
  obtain ⟨e⟩ : Nonempty (AlgebraicClosure ℚ_[p] ≃+* ℂ) :=
    IsAlgClosed.ringEquiv_of_equiv_of_char_eq 0 (by rw [hK]; exact Cardinal.aleph0_lt_continuum)
      (Cardinal.eq.mp (by rw [hK, Cardinal.mk_complex]))
  let φ : ℚ_[p] →+* ℂ := e.toRingHom.comp (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]))
  let m : Matrix.SpecialLinearGroup (Fin 2) ℚ_[p] →* Matrix (Fin 2) (Fin 2) ℂ :=
    (φ.mapMatrix.toMonoidHom).comp
      { toFun := fun g => (g : Matrix (Fin 2) (Fin 2) ℚ_[p])
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
  let ρ : Representation ℂ (Matrix.SpecialLinearGroup (Fin 2) (Padic p)) (Fin 2 → ℂ) :=
    (Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) ℂ ≃ₐ[ℂ] _).toRingEquiv.toRingHom.toMonoidHom.comp m
  have hρ : ∀ g v, ρ g v = (φ.mapMatrix (g : Matrix (Fin 2) (Fin 2) ℚ_[p])).mulVec v := fun g v => rfl
  refine ⟨ρ, ?_⟩
  let up : Matrix.SpecialLinearGroup (Fin 2) ℚ_[p] := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
  let lo : Matrix.SpecialLinearGroup (Fin 2) ℚ_[p] := ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩
  have hup' : ∀ v : Fin 2 → ℂ, ρ up v - v = v 1 • Pi.single 0 1 := by
    intro v
    rw [hρ]
    ext i
    fin_cases i <;> simp [up, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hlo' : ∀ v : Fin 2 → ℂ, ρ lo v - v = v 0 • Pi.single 1 1 := by
    intro v
    rw [hρ]
    ext i
    fin_cases i <;> simp [lo, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hnt : Nontrivial (Subrepresentation ρ) := by
    refine ⟨⟨⊥, ⊤, fun h => ?_⟩⟩
    have : (Pi.single 0 1 : Fin 2 → ℂ) ∈ (⊤ : Subrepresentation ρ).toSubmodule := Submodule.mem_top
    rw [← h] at this
    have h2 : (Pi.single 0 1 : Fin 2 → ℂ) = 0 := (Submodule.mem_bot ℂ).mp this
    have := congrFun h2 0
    simp at this
  refine { eq_bot_or_eq_top := fun W => ?_ }
  by_cases hW : W.toSubmodule = ⊥
  · left
    apply Subrepresentation.toSubmodule_injective
    rw [hW]
    rfl
  · right
    apply Subrepresentation.toSubmodule_injective
    show W.toSubmodule = ⊤
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hW
    have hsub : ∀ g, ∀ w ∈ W.toSubmodule, ρ g w - w ∈ W.toSubmodule := fun g w hw =>
      W.toSubmodule.sub_mem (W.apply_mem_toSubmodule g hw) hw
    have hscal : ∀ (c : ℂ) (w : Fin 2 → ℂ), c ≠ 0 → c • w ∈ W.toSubmodule → w ∈ W.toSubmodule := by
      intro c w hc h
      have := W.toSubmodule.smul_mem c⁻¹ h
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
    have hboth : (Pi.single 0 1 : Fin 2 → ℂ) ∈ W.toSubmodule ∧ (Pi.single 1 1 : Fin 2 → ℂ) ∈ W.toSubmodule := by
      by_cases h1 : v 1 = 0
      · have h0 : v 0 ≠ 0 := by
          intro h0
          apply hv0
          ext i
          fin_cases i <;> assumption
        have e1 : (Pi.single 1 1 : Fin 2 → ℂ) ∈ W.toSubmodule := by
          apply hscal (v 0) _ h0
          rw [← hlo']
          exact hsub _ _ hv
        refine ⟨?_, e1⟩
        have := hsub up _ e1
        rw [hup'] at this
        simpa using this
      · have e0 : (Pi.single 0 1 : Fin 2 → ℂ) ∈ W.toSubmodule := by
          apply hscal (v 1) _ h1
          rw [← hup']
          exact hsub _ _ hv
        refine ⟨e0, ?_⟩
        have := hsub lo _ e0
        rw [hlo'] at this
        simpa using this
    rw [eq_top_iff]
    intro w _
    have : w = w 0 • (Pi.single 0 1 : Fin 2 → ℂ) + w 1 • Pi.single 1 1 := by
      ext i
      fin_cases i <;> simp
    rw [this]
    exact add_mem (W.toSubmodule.smul_mem _ hboth.1) (W.toSubmodule.smul_mem _ hboth.2)
end OMAAux_S_mo_336313

theorem OMA.solution : type_of% @OMA.S_mo_336313.main := by exact @OMAAux_S_mo_336313.main_aux
