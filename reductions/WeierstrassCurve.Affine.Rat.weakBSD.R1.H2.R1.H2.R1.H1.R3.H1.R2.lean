import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R3
import Mathlib


namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R3_H1_R2

-- exact-bsd:Lemma 2.6; Friedberg–Hoffstein and derivative nonvanishing for quadratic character twists
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    (meromorphicOrderAt L 1 = 0 ∨ meromorphicOrderAt L 1 = 1) →
    ∃ d : ℤ, d < 0 ∧ Squarefree d.natAbs ∧ d % 8 = 1 ∧ (∀ p : ℕ, p.Prime →
        p ∣ 2 * E.Δ.num.natAbs * E.a₁.den * E.a₂.den * E.a₃.den * E.a₄.den * E.a₆.den →
        ¬ (p : ℤ) ∣ d ∧ ∃ x : ℤ, (p : ℤ) ^ 3 ∣ x ^ 2 - d) ∧ ∃ T : ℂ → ℂ, (∀ z : ℂ, MeromorphicAt T z) ∧ (∀ z : ℂ, 3/2 < z.re → T z = LSeries (fun n : ℕ ↦ (jacobiSym (n : ℤ) d.natAbs : ℂ) * (E.LFunction n : ℂ)) z) ∧ meromorphicOrderAt L 1 + meromorphicOrderAt T 1 = 1

-- standard: quadratic twisting of Euler factors at good and bad primes
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (d : ℤ), d < 0 → Squarefree d.natAbs → d % 8 = 1 → (∀ p : ℕ, p.Prime →
        p ∣ 2 * E.Δ.num.natAbs * E.a₁.den * E.a₂.den * E.a₃.den * E.a₄.den * E.a₆.den →
        ¬ (p : ℤ) ∣ d ∧ ∃ x : ℤ, (p : ℤ) ^ 3 ∣ x ^ 2 - d) → ∀ z : ℂ, 3/2 < z.re → ((⟨0, d * E.b₂ / 4, 0, d ^ 2 * E.b₄ / 2, d ^ 3 * E.b₆ / 4⟩ : WeierstrassCurve ℚ)).LSeries z = LSeries (fun n : ℕ ↦ (jacobiSym (n : ℤ) d.natAbs : ℂ) * (E.LFunction n : ℂ)) z

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R3.H1 := by
  intro han htw E _ L hL ho
  obtain ⟨d,hd,hs,h8,hp,T,hT,he,hr⟩ := han E L hL ho
  exact ⟨d,hd,hp,T,⟨hT, fun z hz ↦ (he z hz).trans (htw E d hd hs h8 hp z hz).symm⟩,hr⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R3_H1_R2
