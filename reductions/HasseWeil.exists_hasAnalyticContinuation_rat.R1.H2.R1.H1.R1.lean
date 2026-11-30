import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1
import Mathlib.NumberTheory.ModularForms.LFunction
import Mathlib.NumberTheory.ModularForms.Cusps

/-!
Reduction of the completed L-function leaf into its arithmetic and analytic parts.

`H1` is modularity of rational elliptic curves in q-expansion form.  `H2` is the Hecke
Mellin-transform identity for a weight-two cusp form: its completed `Λ`-function is entire and,
on the convergence ray, is the gamma normalization of the Dirichlet series of its Fourier
coefficients.  Combining the two gives the completed L-function required by the parent step.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1

open UpperHalfPlane
open scoped MatrixGroups

/-- Modularity of elliptic curves over `ℚ`, in q-expansion form. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2,
        ∀ n : ℕ, 0 < n →
          (qExpansion 1 f).coeff n = (E.LFunction n : ℂ)

/-- The Hecke Mellin-transform identity for weight-two cusp forms on `Γ₀(N)`. -/
def H2 : Prop :=
  ∀ (N : ℕ) [NeZero N],
    ∀ f : CuspForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2,
      ∀ x : ℝ, 2 < x →
        ModularForm.Λ (k := 2) two_pos f (x : ℂ) =
          ((2 * Real.pi : ℝ) : ℂ) ^ (-(x : ℂ)) * Complex.Gamma (x : ℂ) *
            LSeries (fun n ↦ (qExpansion 1 f).coeff n) (x : ℂ)

theorem main : H1 → H2 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1.H1 := by
  intro hmod hhecke E hE
  obtain ⟨N, hNpos, f, hcoeff⟩ := hmod E
  letI : NeZero N := ⟨Nat.ne_of_gt hNpos⟩
  refine ⟨ModularForm.Λ (k := 2) two_pos f, CuspForm.differentiable_Λ two_pos f, ?_⟩
  intro x hx
  have hh := hhecke N f x hx
  have hcongr :
      LSeries (fun n ↦ (qExpansion 1 f).coeff n) (x : ℂ) = E.LSeries (x : ℂ) := by
    change LSeries (fun n ↦ (qExpansion 1 f).coeff n) (x : ℂ) =
      LSeries ((↑) ∘ E.LFunction) (x : ℂ)
    apply LSeries_congr
    intro n hn
    simpa using hcoeff n (Nat.pos_of_ne_zero hn)
  rwa [hcongr] at hh

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1
