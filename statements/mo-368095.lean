import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Real.Basic

/-!
# Two-sided estimates for a multinomial sum with divisible counts

Source: https://mathoverflow.net/questions/368095
Credit: Zun Li (question), @siddsg7 (power sum bounds).
Fedor Petrov gives a roots-of-unity filter in the comments. Here the
goal is an explicit error estimate for diffuse weights at finite size.

Write xᵢ = pᵢ^B, T = ∑ xᵢ. For any upper bound a on the xᵢ, the sum
in the question lies between C ∏_{j=0}^{m-1} max(0,T-j a) and C T^m,
where C = (B m)! / (m! (B!)^m). No strict positivity is needed.
For uniform weights and K ≥ m the lower/upper ratio is exactly
∏_{j=0}^{m-1} (1-j/K). Hence for fixed B,m the sum is asymptotic to
C K^(-(B-1)m) as K grows. More generally the estimates match whenever
m² a/T tends to zero. The theorem below gives the finite inequalities.
-/
namespace OMA.S_mo_368095
open Finset
noncomputable section

def S {K : ℕ} (B m : ℕ) (p : Fin K → ℝ) : ℝ :=
  ∑ k ∈ piAntidiag univ m, (Nat.multinomial univ (fun i => B * k i) : ℝ) *
    ∏ i, p i ^ (B * k i)

def Claim : Prop :=
  ∀ (K B m : ℕ) (p : Fin K → ℝ), 0 < B → 0 < m → (∀ i, 0 ≤ p i) →
  ∑ i, p i = 1 → ∀ a : ℝ, (∀ i, p i ^ B ≤ a) →
  let T := ∑ i, p i ^ B
  let C := (Nat.factorial (B*m) : ℝ) / (Nat.factorial m * (Nat.factorial B : ℝ)^m)
  C * (∏ j ∈ range m, max 0 (T - j * a)) ≤ S B m p ∧ S B m p ≤ C * T^m
end

theorem main : Claim := by
  sorry
end OMA.S_mo_368095
