import OMAStatements.S_mo_336313
import Mathlib

namespace OMA.X_mo_336313

open Cardinal

theorem card_le (p : ℕ) [Fact p.Prime] : #(ℚ_[p]) ≤ 𝔠 := by
  have hs : Function.Surjective
      (CauSeq.Completion.mk : CauSeq ℚ (padicNorm p) → CauSeq.Completion.Cauchy (padicNorm p)) :=
    fun x => Quotient.inductionOn x (fun f => ⟨f, rfl⟩)
  have h1 : #(CauSeq.Completion.Cauchy (padicNorm p)) ≤ #(CauSeq ℚ (padicNorm p)) :=
    Cardinal.mk_le_of_surjective hs
  have h2 : #(CauSeq ℚ (padicNorm p)) ≤ #(ℕ → ℚ) := Cardinal.mk_subtype_le _
  have h3 : #(ℕ → ℚ) = 𝔠 := by
    rw [← Cardinal.power_def, Cardinal.mk_nat, Cardinal.mkRat, Cardinal.aleph0_power_aleph0]
  exact h1.trans (h2.trans h3.le)

theorem card_eq (p : ℕ) [Fact p.Prime] : #(ℚ_[p]) = 𝔠 :=
  le_antisymm (card_le p) (continuum_le_cardinal_of_nontriviallyNormedField _)

theorem exists_emb (p : ℕ) [Fact p.Prime] : Nonempty (ℚ_[p] →+* ℂ) := by
  have h1 : #(AlgebraicClosure ℚ_[p]) = 𝔠 := by
    apply le_antisymm
    · calc #(AlgebraicClosure ℚ_[p]) ≤ max #(ℚ_[p]) ℵ₀ :=
            Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] (AlgebraicClosure ℚ_[p])
        _ = 𝔠 := by rw [card_eq]; exact max_eq_left aleph0_le_continuum
    · calc 𝔠 = #(ℚ_[p]) := (card_eq p).symm
        _ ≤ #(AlgebraicClosure ℚ_[p]) :=
            Cardinal.mk_le_of_injective (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).injective
  have hK : ℵ₀ < #(AlgebraicClosure ℚ_[p]) := h1 ▸ aleph0_lt_continuum
  have hKL : Nonempty (AlgebraicClosure ℚ_[p] ≃ ℂ) :=
    Cardinal.eq.1 (h1.trans Cardinal.mk_complex.symm)
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero hK hKL
  exact ⟨e.toRingHom.comp (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]))⟩

noncomputable def σ (p : ℕ) [Fact p.Prime] : ℚ_[p] →+* ℂ := (exists_emb p).some

noncomputable def ρ (p : ℕ) [Fact p.Prime] :
    Representation ℂ (Matrix.SpecialLinearGroup (Fin 2) ℚ_[p]) (Fin 2 → ℂ) where
  toFun g := Matrix.mulVecLin ((g : Matrix (Fin 2) (Fin 2) ℚ_[p]).map (σ p))
  map_one' := by simp; rfl
  map_mul' a b := by simp [Matrix.map_mul, Matrix.mulVecLin_mul]; rfl

noncomputable def uM (p : ℕ) [Fact p.Prime] : Matrix.SpecialLinearGroup (Fin 2) ℚ_[p] :=
  ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩

noncomputable def lM (p : ℕ) [Fact p.Prime] : Matrix.SpecialLinearGroup (Fin 2) ℚ_[p] :=
  ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩

theorem ρu (p : ℕ) [Fact p.Prime] (v : Fin 2 → ℂ) : ρ p (uM p) v = ![v 0 + v 1, v 1] := by
  ext i; fin_cases i <;> simp [ρ, uM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem ρl (p : ℕ) [Fact p.Prime] (v : Fin 2 → ℂ) : ρ p (lM p) v = ![v 0, v 0 + v 1] := by
  ext i; fin_cases i <;> simp [ρ, lM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem memU (p : ℕ) [Fact p.Prime] (S : Subrepresentation (ρ p)) (w : Fin 2 → ℂ)
    (hw : w ∈ S.toSubmodule) : (![w 1, 0] : Fin 2 → ℂ) ∈ S.toSubmodule := by
  have h := S.toSubmodule.sub_mem (S.apply_mem_toSubmodule (uM p) hw) hw
  have e : (![w 1, 0] : Fin 2 → ℂ) = ρ p (uM p) w - w := by
    rw [ρu]; ext i; fin_cases i <;> simp
  rw [e]; exact h

theorem memL (p : ℕ) [Fact p.Prime] (S : Subrepresentation (ρ p)) (w : Fin 2 → ℂ)
    (hw : w ∈ S.toSubmodule) : (![0, w 0] : Fin 2 → ℂ) ∈ S.toSubmodule := by
  have h := S.toSubmodule.sub_mem (S.apply_mem_toSubmodule (lM p) hw) hw
  have e : (![0, w 0] : Fin 2 → ℂ) = ρ p (lM p) w - w := by
    rw [ρl]; ext i; fin_cases i <;> simp
  rw [e]; exact h

theorem irr (p : ℕ) [Fact p.Prime] : (ρ p).IsIrreducible := by
  refine { exists_pair_ne := ⟨⊥, ⊤, ?_⟩, eq_bot_or_eq_top := ?_ }
  · intro h
    have h2 := congrArg Subrepresentation.toSubmodule h
    exact bot_ne_top h2
  · intro S
    by_cases h : ∀ v ∈ S.toSubmodule, v = 0
    · left
      apply Subrepresentation.ext
      exact (Submodule.eq_bot_iff _).2 h
    · right
      push_neg at h
      obtain ⟨v, hv, hv0⟩ := h
      have e0e1 : (![1, 0] : Fin 2 → ℂ) ∈ S.toSubmodule ∧ (![0, 1] : Fin 2 → ℂ) ∈ S.toSubmodule := by
        by_cases h1 : v 1 = 0
        · have h0 : v 0 ≠ 0 := by
            intro h0; apply hv0; ext i; fin_cases i <;> simp [h0, h1]
          have a := S.toSubmodule.smul_mem (v 0)⁻¹ (memL p S v hv)
          have b : (![0, 1] : Fin 2 → ℂ) ∈ S.toSubmodule := by
            have e : (v 0)⁻¹ • (![0, v 0] : Fin 2 → ℂ) = ![0, 1] := by
              ext i; fin_cases i <;> simp [h0]
            rw [e] at a; exact a
          refine ⟨?_, b⟩
          have c := memU p S _ b
          simpa using c
        · have a := S.toSubmodule.smul_mem (v 1)⁻¹ (memU p S v hv)
          have b : (![1, 0] : Fin 2 → ℂ) ∈ S.toSubmodule := by
            have e : (v 1)⁻¹ • (![v 1, 0] : Fin 2 → ℂ) = ![1, 0] := by
              ext i; fin_cases i <;> simp [h1]
            rw [e] at a; exact a
          refine ⟨b, ?_⟩
          have c := memL p S _ b
          simpa using c
      apply Subrepresentation.ext
      show S.toSubmodule = ⊤
      rw [eq_top_iff]
      intro w _
      have e : w = w 0 • (![1, 0] : Fin 2 → ℂ) + w 1 • (![0, 1] : Fin 2 → ℂ) := by
        ext i; fin_cases i <;> simp
      rw [e]
      exact S.toSubmodule.add_mem (S.toSubmodule.smul_mem _ e0e1.1) (S.toSubmodule.smul_mem _ e0e1.2)

end OMA.X_mo_336313

theorem OMA.solution : type_of% @OMA.S_mo_336313.main := by
  intro p _
  exact ⟨OMA.X_mo_336313.ρ p, OMA.X_mo_336313.irr p⟩
