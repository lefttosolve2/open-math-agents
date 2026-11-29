import OMAStatements.S_mo_417498

open Matrix OMA.S_mo_417498
open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_417498.main := by
  intro 𝕂 inst n A U V s _ hU hV _
  dsimp only
  intro hA
  let D := diagonal (fun i => (s i : 𝕂))
  let R := firstRow U * D
  let Q := fromRows (U * D) R
  let B := fromRows A (firstRow A)
  let G := Dᴴ * D + Rᴴ * R
  change (∀ σ x, (Bᴴ * B) *ᵥ (V *ᵥ x) = _ ↔ G *ᵥ x = _) ∧
    (∀ σ x y, (_ ∧ _) ↔ (_ ∧ _))
  have hB : B = Q * Vᴴ := by
    change fromRows A (firstRow A) = fromRows (U * D) (firstRow U * D) * Vᴴ
    rw [fromRows_mul, hA]
    rfl
  have hBV : B * V = Q := by rw [hB, Matrix.mul_assoc, hV, Matrix.mul_one]
  have hAdj : Bᴴ = V * Qᴴ := by rw [hB, conjTranspose_mul, conjTranspose_conjTranspose]
  have gram : Qᴴ * Q = G := by
    dsimp only [Q, G]
    rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows,
      conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]
  have hGramV : (Bᴴ * B) * V = V * G := by
    rw [Matrix.mul_assoc, hBV, hAdj, Matrix.mul_assoc, gram]
  have inj : Function.Injective V.mulVec := by
    intro x y h
    have hh := congrArg (fun z => Vᴴ *ᵥ z) h
    simpa only [mulVec_mulVec, hV, one_mulVec] using hh
  constructor
  · intro σ x
    rw [mulVec_mulVec, hGramV, ← mulVec_mulVec, ← mulVec_smul]
    exact inj.eq_iff
  · intro σ x y
    change (B *ᵥ (V *ᵥ x) = (σ : 𝕂) • y ∧ Bᴴ *ᵥ y = (σ : 𝕂) • (V *ᵥ x)) ↔
      (Q *ᵥ x = (σ : 𝕂) • y ∧ Qᴴ *ᵥ y = (σ : 𝕂) • x)
    rw [mulVec_mulVec, hBV, hAdj, ← mulVec_mulVec, ← mulVec_smul, inj.eq_iff]
