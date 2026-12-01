import OMAStatements.S_mo_312841


noncomputable section
namespace D8Mean
open Matrix
open scoped MatrixOrder ComplexOrder

lemma sqrt_pos {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosDef) :
    (CFC.sqrt A).PosDef := (IsStrictlyPositive.sqrt A hA.isStrictlyPositive).posDef

lemma congr_pos {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosDef) (hB : B.PosDef) :
    (A*B*A).PosDef := by
  have h := (hA.isUnit.posDef_star_left_conjugate_iff (x := B)).mpr hB
  simpa only [star_eq_conjTranspose,hA.isHermitian.eq] using h

lemma linv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosDef) : A⁻¹*A=1 :=
  Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)
lemma rinv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosDef) : A*A⁻¹=1 :=
  Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)

def mean {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :=
  CFC.sqrt A * CFC.sqrt ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) * CFC.sqrt A

lemma full (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosDef) (hB : B.PosDef) :
    (mean A B).PosDef ∧ mean A B*A⁻¹*mean A B=B ∧
    (∀ X : Matrix (Fin n) (Fin n) ℂ, X.PosDef → X*A⁻¹*X=B → X=mean A B) ∧
    (∀ X : Matrix (Fin n) (Fin n) ℂ, X.PosDef →
      (X*A⁻¹*X=B ↔ X⁻¹*A*X⁻¹*B=1)) := by
  let S := CFC.sqrt A
  let H := S⁻¹*B*S⁻¹
  let T := CFC.sqrt H
  have hS : S.PosDef := sqrt_pos A hA
  have hSi : S⁻¹.PosDef := hS.inv
  have hH : H.PosDef := congr_pos S⁻¹ B hSi hB
  have hT : T.PosDef := sqrt_pos H hH
  have hSS : S*S=A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hTT : T*T=H := CFC.sqrt_mul_sqrt_self H hH.posSemidef.nonneg
  have hIS : S⁻¹*S=1 := linv S hS
  have hSI : S*S⁻¹=1 := rinv S hS
  have hAiA : A⁻¹*A=1 := linv A hA
  have hAAi : A*A⁻¹=1 := rinv A hA
  have hcIS (X : Matrix (Fin n) (Fin n) ℂ) : S⁻¹*(S*X)=X := by
    rw [← mul_assoc,hIS,one_mul]
  have hcSI (X : Matrix (Fin n) (Fin n) ℂ) : S*(S⁻¹*X)=X := by
    rw [← mul_assoc,hSI,one_mul]
  have hAi : A⁻¹=S⁻¹*S⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [← hSS]
    simp only [mul_assoc,hcIS,hIS]
  have hSAS : S*A⁻¹*S=1 := by
    rw [hAi]
    simp only [mul_assoc,hIS,mul_one,hSI]
  have hG : mean A B=S*T*S := rfl
  refine ⟨hG ▸ congr_pos S T hS hT,?_,?_,?_⟩
  · rw [hG]
    calc
      (S*T*S)*A⁻¹*(S*T*S)=S*T*(S*A⁻¹*S)*T*S := by noncomm_ring
      _ = S*(T*T)*S := by rw [hSAS]; noncomm_ring
      _ = S*H*S := by rw [hTT]
      _ = B := by dsimp [H]; simp only [mul_assoc,hcSI,hIS,mul_one]
  · intro X hX heq
    let K := S⁻¹*X*S⁻¹
    have hK : K.PosDef := congr_pos S⁻¹ X hSi hX
    have hKK : K*K=H := by
      calc
        K*K=S⁻¹*(X*(S⁻¹*S⁻¹)*X)*S⁻¹ := by dsimp [K]; noncomm_ring
        _ = S⁻¹*(X*A⁻¹*X)*S⁻¹ := by rw [← hAi]
        _ = H := by rw [heq]
    have hTK : T=K := CFC.sqrt_unique hKK hK.posSemidef.nonneg
    calc
      X = S*K*S := by dsimp [K]; simp only [mul_assoc,hcSI,hIS,mul_one]
      _ = mean A B := by rw [← hTK,hG]
  · intro X hX
    have hIX : X⁻¹*X=1 := linv X hX
    have hXI : X*X⁻¹=1 := rinv X hX
    constructor
    · intro heq
      rw [← heq]
      calc
        X⁻¹*A*X⁻¹*(X*A⁻¹*X)=X⁻¹*A*(X⁻¹*X)*A⁻¹*X := by noncomm_ring
        _ = X⁻¹*(A*A⁻¹)*X := by rw [hIX]; noncomm_ring
        _ = 1 := by rw [hAAi]; simpa using hIX
    · intro heq
      have hc := congrArg (fun Z => (X*A⁻¹*X)*Z) heq
      have hl : (X*A⁻¹*X)*(X⁻¹*A*X⁻¹*B)=B := by
        calc
          _ = X*A⁻¹*(X*X⁻¹)*A*X⁻¹*B := by noncomm_ring
          _ = X*(A⁻¹*A)*X⁻¹*B := by rw [hXI]; noncomm_ring
          _ = B := by rw [hAiA]; simp only [mul_one,one_mul,mul_assoc,hXI]
      rw [hl,mul_one] at hc
      exact hc.symm

end D8Mean

theorem OMA.solution : type_of% @OMA.S_mo_312841.main := by
  exact D8Mean.full
