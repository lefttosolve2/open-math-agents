import OMAStatements.S_mo_403322
import Mathlib

namespace Mo403322

open OMA.S_mo_403322 Polynomial

private theorem proof_main :
    ∀ {K L : Type*} [Field K] [Fintype K] [DecidableEq K] [Field L] [Fintype L] [DecidableEq L] [Algebra K L]
      (_hL : Module.finrank K L = 2) (_hchar : ringChar K ≠ 2) (f : K[X]) (_hm : f.Monic) (_hs : Squarefree f) (_hd : f.natDegree = 5),
      let q : ℚ := Fintype.card K
      let a := traceCount f
      let b := (a^2 - traceCount (f.map (algebraMap K L))) / 2
      let P : ℚ[X] := X^4 - C a * X^3 + C b * X^2 - C (q*a) * X + C (q^2)
      (∃ d : ℚ, d^2 = a^2 - 4*(b-2*q)) →
      ∀ z : P.SplittingField, aeval z P = 0 → ∃ w : P.SplittingField,
        ∀ σ : P.SplittingField ≃ₐ[ℚ] P.SplittingField, σ z = z ∨ σ z = w := by
  intro K L _ _ _ _ _ _ _ _ _ f _ _ _ q a b P hd z hz
  obtain ⟨d, hd⟩ := hd
  let r₁ : ℚ := (a + d) / 2
  let r₂ : ℚ := (a - d) / 2
  let Q₁ : ℚ[X] := X ^ 2 - C r₁ * X + C q
  let Q₂ : ℚ[X] := X ^ 2 - C r₂ * X + C q
  have hfac : P = Q₁ * Q₂ := by
    have hsum : r₁ + r₂ = a := by dsimp [r₁, r₂]; ring
    have hprod : r₁ * r₂ + 2 * q = b := by
      dsimp [r₁, r₂]
      linarith [hd]
    dsimp [P, Q₁, Q₂]
    calc X ^ 4 - C a * X ^ 3 + C b * X ^ 2 - C (q * a) * X + C (q ^ 2)
        = X ^ 4 - C (r₁ + r₂) * X ^ 3 + C (r₁ * r₂ + 2 * q) * X ^ 2 -
            C (q * (r₁ + r₂)) * X + C (q ^ 2) := by rw [hsum, hprod]
      _ = (X ^ 2 - C r₁ * X + C q) * (X ^ 2 - C r₂ * X + C q) := by
          simp only [map_add, map_mul, map_pow, map_ofNat]
          ring
  have hz' : aeval z (Q₁ * Q₂) = 0 := by rw [← hfac]; exact hz
  rw [map_mul, mul_eq_zero] at hz'
  have hquad : ∀ (r : ℚ), aeval z (X ^ 2 - C r * X + C q) = 0 →
      ∃ w : P.SplittingField, ∀ σ : P.SplittingField ≃ₐ[ℚ] P.SplittingField, σ z = z ∨ σ z = w := by
    intro r hr
    refine ⟨algebraMap ℚ P.SplittingField r - z, fun σ => ?_⟩
    have hσ : aeval (σ z) (X ^ 2 - C r * X + C q) = 0 := by
      rw [← AlgEquiv.coe_toAlgHom, aeval_algHom_apply, hr, map_zero]
    simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C] at hr hσ
    have hprod : (σ z - z) * (σ z - (algebraMap ℚ P.SplittingField r - z)) = 0 := by
      linear_combination hσ - hr
    rcases mul_eq_zero.mp hprod with h1 | h2
    · left; exact sub_eq_zero.mp h1
    · right; exact sub_eq_zero.mp h2
  rcases hz' with h1 | h2
  · exact hquad r₁ h1
  · exact hquad r₂ h2

end Mo403322

theorem OMA.solution : type_of% @OMA.S_mo_403322.main := Mo403322.proof_main
