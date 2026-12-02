import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R1.H2.R1.H1.R2 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R1.H2.R1.H1
-- Credit: @LiJiaHua1024

/-!
Transports meromorphic continuation of the L-series over any degree-one number field `K`
to elliptic curves over `ℚ` via the canonical ring equivalence `ℚ ≃+* K` and invariance of
`LFunction` under field isomorphisms, then splits curves over `ℚ` by integrality of the
`j`-invariant:
- `H1`: integral `j`-invariant (`E.«j».den = 1`, potentially good reduction everywhere).
- `H2`: non-integral `j`-invariant (`E.«j».den ≠ 1`, potentially multiplicative reduction
  at some prime).
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1_H1_R2

/-- Meromorphic continuation for elliptic curves over `ℚ` with integral `j`-invariant
(potentially good reduction everywhere). -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den = 1 →
    ∃ L : ℂ → ℂ, Meromorphic L ∧
      ∃ σ : ℝ, ∀ x : ℝ, σ < x → L x = WeierstrassCurve.LSeries E x

/-- Meromorphic continuation for elliptic curves over `ℚ` with non-integral `j`-invariant
(potentially multiplicative reduction at some prime). -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den ≠ 1 →
    ∃ L : ℂ → ℂ, Meromorphic L ∧
      ∃ σ : ℝ, ∀ x : ℝ, σ < x → L x = WeierstrassCurve.LSeries E x

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1.H1 := by
  intro h1 h2 K _ _ _ E hE hK
  have hsurj : Function.Surjective (algebraMap ℚ K) := by
    intro x
    have hx : x ∈ (⊥ : Subalgebra ℚ K) := by
      rw [Subalgebra.bot_eq_top_of_finrank_eq_one hK]; exact Algebra.mem_top
    exact Algebra.mem_bot.«mp» hx
  let e : ℚ ≃+* K := RingEquiv.ofBijective (algebraMap ℚ K) ⟨(algebraMap ℚ K).injective, hsurj⟩
  let E' : WeierstrassCurve.Affine ℚ := E.«map» e.symm.toRingHom
  have hE' : E'.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.map_Δ]
    exact (E.isElliptic_iff.«mp» hE).«map» e.symm.toRingHom
  have hLF : E.LFunction = E'.LFunction :=
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3.LFunction_eq_of_ringEquiv e.symm E
  have key : ∃ L : ℂ → ℂ, Meromorphic L ∧
      ∃ σ : ℝ, ∀ x : ℝ, σ < x → L x = WeierstrassCurve.LSeries E' x := by
    by_cases hj : E'.«j».den = 1
    · exact @h1 E' hE' hj
    · exact @h2 E' hE' hj
  obtain ⟨L, hL, σ, hσ⟩ := key
  refine ⟨L, hL, σ, fun x hx => ?_⟩
  rw [hσ x hx]
  unfold WeierstrassCurve.LSeries
  rw [hLF]

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1_H1_R2
