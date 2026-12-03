import OMAStatements.S_mo_260997

/-! Independent Reynolds-average construction.
Source question: anonononon, MO260997; target: @marcusbuffett PR140273.
Generic matrix ingredients: Mathlib; Kronecker product authors Filippo A. E. Nuccio
and Eric Wieser; trace authors Johannes Hölzl, Patrick Massot, Casper Putz, Anne Baanen.
-/

open scoped BigOperators Kronecker Matrix

namespace D8Average

variable {G N : Type*} [Group G] [Fintype G] [Fintype N] [DecidableEq N]

noncomputable def avg (R : G →* Matrix N N ℂ) : Matrix N N ℂ :=
  (Fintype.card G : ℂ)⁻¹ • ∑ g, R g

lemma card_ne_zero : (Fintype.card G : ℂ) ≠ 0 := by
  exact_mod_cast Fintype.card_ne_zero

lemma left_avg (R : G →* Matrix N N ℂ) (g : G) : R g * avg R = avg R := by
  classical
  unfold avg
  rw [Matrix.mul_smul, Finset.mul_sum]
  congr 1
  simp_rw [← map_mul]
  exact Equiv.sum_comp (Equiv.mulLeft g) (fun t => R t)

lemma avg_fixed (R : G →* Matrix N N ℂ) (v : N → ℂ)
    (hv : ∀ g, R g *ᵥ v = v) : avg R *ᵥ v = v := by
  classical
  rw [avg, Matrix.smul_mulVec, Matrix.sum_mulVec]
  simp_rw [hv]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul, inv_mul_cancel₀ (card_ne_zero (G := G)), one_smul]

lemma range_avg (R : G →* Matrix N N ℂ) (v : N → ℂ) :
    (∃ w, avg R *ᵥ w = v) ↔ ∀ g, R g *ᵥ v = v := by
  constructor
  · rintro ⟨w, rfl⟩ g
    rw [Matrix.mulVec_mulVec, left_avg]
  · intro hv
    exact ⟨v, avg_fixed R v hv⟩

lemma avg_idempotent (R : G →* Matrix N N ℂ) : avg R * avg R = avg R := by
  classical
  change ((Fintype.card G : ℂ)⁻¹ • ∑ g, R g) * avg R = avg R
  rw [Matrix.smul_mul, Finset.sum_mul]
  simp_rw [left_avg]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul, inv_mul_cancel₀ (card_ne_zero (G := G)), one_smul]

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

noncomputable def tensor (ρ : G →* Matrix I I ℂ) (τ : G →* Matrix J J ℂ)
    (υ : G →* Matrix K K ℂ) : G →* Matrix ((I × J) × K) ((I × J) × K) ℂ where
  toFun g := (ρ g ⊗ₖ τ g) ⊗ₖ υ g
  map_one' := by simp only [map_one, Matrix.one_kronecker_one]
  map_mul' g h := by simp only [map_mul, Matrix.mul_kronecker_mul]

lemma trace_avg (ρ : G →* Matrix I I ℂ) (τ : G →* Matrix J J ℂ)
    (υ : G →* Matrix K K ℂ) (h k : G) :
    (Fintype.card G : ℂ)⁻¹ *
      (∑ g, (ρ g).trace * (τ (g * h)).trace * (υ (g * k)).trace) =
      (avg (tensor ρ τ υ) * ((1 ⊗ₖ τ h) ⊗ₖ υ k)).trace := by
  classical
  rw [avg, Matrix.smul_mul, Finset.sum_mul, Matrix.trace_smul, Matrix.trace_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  change _ = (((ρ g ⊗ₖ τ g) ⊗ₖ υ g) * ((1 ⊗ₖ τ h) ⊗ₖ υ k)).trace
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [mul_one, ← map_mul, Matrix.trace_kronecker]

end D8Average

theorem OMA.solution : type_of% @OMA.S_mo_260997.main := by
  intro G I J K _ _ _ _ _ _ _ _ ρ τ υ
  refine ⟨D8Average.avg (D8Average.tensor ρ τ υ), ?_, D8Average.avg_idempotent _, ?_⟩
  · intro v
    exact D8Average.range_avg _ v
  · exact D8Average.trace_avg ρ τ υ
