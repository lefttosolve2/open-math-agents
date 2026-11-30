import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R4
import Mathlib

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R4_H1_R1

open NumberField
open scoped Classical
-- Deuring's character for a sextic twist over the Eisenstein integers.
-- Every nonzero principal ideal has six generators; the unit condition makes
-- their weighted values equal. The norm sum uses that multiplicity.
def H1 : Prop := ∀ B : ℤ, B ≠ 0 →
  let E : WeierstrassCurve.Affine ℚ := ⟨0,0,0,0,(B : ℚ)⟩
  ∃ (m : ℕ) (τ : (CyclotomicField 3 ℚ) →+* ℂ)
    (χ : MulChar ((𝓞 (CyclotomicField 3 ℚ)) ⧸ Ideal.span ({(m : 𝓞 (CyclotomicField 3 ℚ))} : Set (𝓞 (CyclotomicField 3 ℚ)))) ℂ), 0 < m ∧ 3 ∣ m ∧
    let q := Ideal.Quotient.mk (Ideal.span ({(m : 𝓞 (CyclotomicField 3 ℚ))} : Set (𝓞 (CyclotomicField 3 ℚ))))
    (∀ u : (𝓞 (CyclotomicField 3 ℚ))ˣ, χ (q u.val) * τ (u.val : CyclotomicField 3 ℚ) = 1) ∧ (∀ k : ℤ, IsUnit (q (k : 𝓞 (CyclotomicField 3 ℚ))) →
      χ (q (k : 𝓞 (CyclotomicField 3 ℚ))) = if k % 3 = 1 then 1 else -1) ∧
    let b := fun n : ℕ ↦ (∑' z : 𝓞 (CyclotomicField 3 ℚ),
      if Algebra.norm ℚ (z : CyclotomicField 3 ℚ) = (n : ℚ) then
        χ (q z) * τ (z : CyclotomicField 3 ℚ) else 0) / 6
    b 1 = 1 ∧ (∀ m n : ℕ, m.Coprime n → b (m*n) = b m * b n) ∧
    ∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k → b (p^k) = (E.LFunction (p^k) : ℂ)

-- Hecke's weight-two theta theorem for infinity type one. The rational
-- restriction cancels the quadratic character of discriminant minus three.
def H2 : Prop := ∀ (m : ℕ) (τ : (CyclotomicField 3 ℚ) →+* ℂ)
    (χ : MulChar ((𝓞 (CyclotomicField 3 ℚ)) ⧸ Ideal.span ({(m : 𝓞 (CyclotomicField 3 ℚ))} : Set (𝓞 (CyclotomicField 3 ℚ)))) ℂ), 0 < m → 3 ∣ m →
    let q := Ideal.Quotient.mk (Ideal.span ({(m : 𝓞 (CyclotomicField 3 ℚ))} : Set (𝓞 (CyclotomicField 3 ℚ))))
    (∀ u : (𝓞 (CyclotomicField 3 ℚ))ˣ, χ (q u.val) * τ (u.val : CyclotomicField 3 ℚ) = 1) → (∀ k : ℤ, IsUnit (q (k : 𝓞 (CyclotomicField 3 ℚ))) →
      χ (q (k : 𝓞 (CyclotomicField 3 ℚ))) = if k % 3 = 1 then 1 else -1) →
    let b := fun n : ℕ ↦ (∑' z : 𝓞 (CyclotomicField 3 ℚ),
      if Algebra.norm ℚ (z : CyclotomicField 3 ℚ) = (n : ℚ) then
        χ (q z) * τ (z : CyclotomicField 3 ℚ) else 0) / 6
    ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
      ∀ n : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff n = b n

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R4.H1 := by
  intro hc ht B hB
  obtain ⟨m, τ, χ, hm, hd, hu, hn, h1, hmul, hpow⟩ := hc B hB
  obtain ⟨N,hN,f,hf⟩ := ht m τ χ hm hd hu hn
  refine ⟨N, hN, f, (hf 1).trans h1, ?_, ?_⟩
  · intro a b hab
    rw [hf, hf, hf]
    exact hmul a b hab
  · intro p hp k hk
    exact (hf _).trans (hpow p hp k hk)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R4_H1_R1
