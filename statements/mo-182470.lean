import Mathlib

/-!
# Question about a generalized Skorokhod topology

Source: https://mathoverflow.net/questions/182470

Let `D = D([0, 1], ℝ)` be the space of càdlàg functions on `[0, 1]`, and let `Λ` be the collection
of continuous strictly increasing bijections `λ : [0, 1] → [0, 1]` with `λ(0) = 0` and `λ(1) = 1`.
Define the Skorokhod distance
`ρ(f, g) = inf_{λ ∈ Λ} max(‖f ∘ λ - g‖_∞, ‖λ - id‖_∞)`,
and two modified distances using `Λ' = {λ ∈ Λ | λ(1/2) = 1/2}`:
* `ρ₁(f, g) = ρ(f, g) + |f(1/2) - g(1/2)|`,
* `ρ₂(f, g) = inf_{λ ∈ Λ'} max(‖f ∘ λ - g‖_∞, ‖λ - id‖_∞)`.

Question: Do there exist constants `0 < c < C` such that
`c * ρ₂(f, g) ≤ ρ₁(f, g) ≤ C * ρ₂(f, g)` for all `f, g ∈ D`?
-/

namespace OMA.S_mo_182470

/-- A function `f : ℝ → ℝ` is càdlàg on `[0, 1]`: right-continuous on `[0, 1)` with finite left
limits on `(0, 1]`. -/
def IsCadlag (f : ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Ico (0 : ℝ) 1, ContinuousWithinAt f (Set.Ici t) t) ∧
  (∀ t ∈ Set.Ioc (0 : ℝ) 1, ∃ L : ℝ, Filter.Tendsto f (nhdsWithin t (Set.Iio t)) (nhds L))

/-- Strictly increasing continuous time changes of `[0, 1]` fixing endpoints `0` and `1`. -/
def IsTimeChange (lam : ℝ → ℝ) : Prop :=
  ContinuousOn lam (Set.Icc (0 : ℝ) 1) ∧
  StrictMonoOn lam (Set.Icc (0 : ℝ) 1) ∧
  lam 0 = 0 ∧ lam 1 = 1

/-- Uniform norm of a real function on `[0, 1]`. -/
noncomputable def supNorm (h : ℝ → ℝ) : ℝ :=
  sSup ((fun t => |h t|) '' Set.Icc (0 : ℝ) 1)

/-- The Skorokhod distance `ρ(f, g)`. -/
noncomputable def rho (f g : ℝ → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ lam : ℝ → ℝ, IsTimeChange lam ∧
    r = max (supNorm (fun t => f (lam t) - g t)) (supNorm (fun t => lam t - t))}

/-- The first modified distance `ρ₁(f, g) = ρ(f, g) + |f(1/2) - g(1/2)|`. -/
noncomputable def rho1 (f g : ℝ → ℝ) : ℝ :=
  rho f g + |f (1 / 2) - g (1 / 2)|

/-- The second modified distance `ρ₂(f, g)` restricting time changes to satisfy `λ(1/2) = 1/2`. -/
noncomputable def rho2 (f g : ℝ → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ lam : ℝ → ℝ, IsTimeChange lam ∧ lam (1 / 2) = 1 / 2 ∧
    r = max (supNorm (fun t => f (lam t) - g t)) (supNorm (fun t => lam t - t))}

/-- MathOverflow 182470: Are `ρ₁` and `ρ₂` bi-Lipschitz equivalent on `D([0, 1], ℝ)`? -/
theorem main :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧
      ∀ f g : ℝ → ℝ, IsCadlag f → IsCadlag g →
        c * rho2 f g ≤ rho1 f g ∧ rho1 f g ≤ C * rho2 f g := by
  sorry

end OMA.S_mo_182470
