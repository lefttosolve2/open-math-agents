import OMAStatements.S_mo_260997

open Matrix Finset
open scoped Kronecker Matrix

theorem OMA.solution : type_of% @OMA.S_mo_260997.main := by
  intro G I J K _ _ _ _ _ _ _ _ ρ τ υ
  let T := (I × J) × K
  let R (g : G) : Matrix T T ℂ := (ρ g ⊗ₖ τ g) ⊗ₖ υ g
  let c : ℂ := Fintype.card G
  let P : Matrix T T ℂ := c⁻¹ • ∑ g, R g
  have hc : c ≠ 0 := by
    dsimp only [c]
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card G ≠ 0)
  have havg {E : Type} [AddCommMonoid E] [Module ℂ E] (w : E) :
      c⁻¹ • (∑ _ : G, w) = w := by
    rw [sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    change (c⁻¹*c) • w = w
    rw [inv_mul_cancel₀ hc, one_smul]
  have hmul (g h : G) : R (g*h) = R g * R h := by
    dsimp only [R]
    simp only [map_mul, mul_kronecker_mul]
  have hinv (h : G) : R h * P = P := by
    dsimp only [P]
    rw [mul_smul_comm, mul_sum]
    simp_rw [← hmul]
    exact congrArg (fun x : Matrix T T ℂ => c⁻¹ • x) (Equiv.sum_comp (Equiv.mulLeft h) R)
  refine ⟨P, ?_, ?_, ?_⟩
  · intro v
    constructor
    · rintro ⟨w,rfl⟩ g
      rw [mulVec_mulVec, hinv]
    · intro hv
      refine ⟨v, ?_⟩
      dsimp only [P]
      rw [smul_mulVec, sum_mulVec]
      change c⁻¹ • (∑ g, R g *ᵥ v) = v
      rw [sum_congr rfl (fun g _ => (show R g *ᵥ v = v from hv g))]
      exact havg v
  · change (c⁻¹ • ∑ g, R g) * P = P
    rw [smul_mul_assoc, sum_mul, sum_congr rfl (fun g _ => hinv g)]
    exact havg P
  · intro h k
    let A : Matrix T T ℂ := ((1 : Matrix I I ℂ) ⊗ₖ τ h) ⊗ₖ υ k
    have htrace (g : G) : (R g * A).trace =
        (ρ g).trace * (τ (g*h)).trace * (υ (g*k)).trace := by
      have hm : R g * A = ((ρ g ⊗ₖ τ (g*h)) ⊗ₖ υ (g*k)) := by
        dsimp only [R, A]
        rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, ← map_mul, ← map_mul]
      rw [hm, Matrix.trace_kronecker, Matrix.trace_kronecker]
    change c⁻¹ * (∑ g, _) = (P*A).trace
    rw [show P = c⁻¹ • ∑ g, R g from rfl, smul_mul_assoc, sum_mul, trace_smul, trace_sum]
    simp only [smul_eq_mul, htrace]
