import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2
import Mathlib

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H2_R1

-- Quadratic-twist nonvanishing with prescribed local square classes.
-- exact-bsd:Lemma 2.6, via its congruence-class construction and the odd root number of E.
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 1 →
    ∃ d : ℤ, d < 0 ∧
      (∀ p : ℕ, p.Prime →
        p ∣ 2 * E.Δ.num.natAbs * E.a₁.den * E.a₂.den * E.a₃.den * E.a₄.den * E.a₆.den →
        (p : ℤ) ^ 3 ∣ 1 - d) ∧ ∃ L₁ : ℂ → ℂ,
      HasseWeil.HasAnalyticContinuation
        (⟨0, d * E.b₂ / 4, 0, d ^ 2 * E.b₄ / 2, d ^ 3 * E.b₆ / 4⟩ : WeierstrassCurve ℚ) L₁ ∧
      L₁ 1 ≠ 0

-- A holomorphic continuation nonzero at the central point has order zero there.
def H2 : Prop := ∀ (f : ℂ → ℂ), AnalyticAt ℂ f 1 → f 1 ≠ 0 → meromorphicOrderAt f 1 = 0

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2.H2 := by
  intro ht hz E _ L hL h1
  obtain ⟨d, hd, hc, f, hf, hn⟩ := ht E L hL h1
  refine ⟨d, hd, ?_, f, hf.hasMeromorphicContinuation, hz f (hf.1 1) hn⟩
  intro p hp hpB
  have h := hc p hp hpB
  refine ⟨?_, 1, by simpa using h⟩
  intro hpd
  have ha : (p : ℤ) ∣ 1 - d := (dvd_pow_self (p : ℤ) (by decide : 3 ≠ 0)).trans h
  have hb : (p : ℤ) ∣ 1 := by simpa using dvd_add ha hpd
  exact hp.not_dvd_one (by exact_mod_cast hb)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H2_R1
