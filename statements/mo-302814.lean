import Mathlib

/-!
# Which endpoint does observation of the backward heat equation control?

Source: https://mathoverflow.net/questions/302814
Credit: @treybeathard-jpg

Take the interval Ω = (0,π) and the interior observation set ω = (0,π/2).
The smooth real solutions below have zero Dirichlet data. Integrate in
space first, equivalently by Fubini. The first three proposed estimates
all fail literally, even on single modes with signed amplitudes. The
third needs two different frequencies, because on a single frequency
its signed integrals are proportional.

With squares inserted, terminal observability still fails. Any constant
on frequency n would exceed 4n². The squared local middle integral is
bounded by the full local integral for every nonnegative integrand.
Time reversal sends the original initial energy to the final energy of
the reversed trajectory. Taking instead a GLOBAL middle energy gives
the two implications below, the converse using observation over the
last quarter. Here E denotes total energy and F observed energy density.
For normalized Dirichlet sine coefficients a, the last clause proves
the energy properties and full-domain observation for all ℓ² data.

The usual initial-energy observability on a proper open subset is the
classical null-controllability theorem and is not reproved here
(https://math-golive.com/docu/golive_lecture_notes.pdf, Theorems 2.2.4
and 2.5.1). The cross-post https://math.stackexchange.com/questions/2819761
already notes the missing squares and distinguishes null and exact control.
The displayed inequalities need the direction ≤ above, and dissipation
uses global energy, so it cannot by itself turn local inclusion into
initial-energy observability.
-/

namespace OMA.S_mo_302814

open Real MeasureTheory

noncomputable def mode (T : ℝ) (n : ℕ) (A t x : ℝ) : ℝ :=
  (A * Real.exp ((n : ℝ)^2 * (t - T))) * Real.sin (n * x)

noncomputable def energy (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in (0:ℝ)..Real.pi, u t x ^ 2

noncomputable def signedObs (u : ℝ → ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ t in a..b, ∫ x in (0:ℝ)..Real.pi/2, u t x

noncomputable def obs (u : ℝ → ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ t in a..b, ∫ x in (0:ℝ)..Real.pi/2, u t x ^ 2

theorem main : ∀ T : ℝ, 0 < T →
    (∀ (n : ℕ) (A t x : ℝ),
      mode T n A t 0 = 0 ∧ mode T n A t Real.pi = 0 ∧
      HasDerivAt (fun s => mode T n A s x) ((n : ℝ)^2 * mode T n A t x) t ∧
      HasDerivAt (mode T n A t)
        (A * exp ((n : ℝ)^2 * (t - T)) * cos (n * x) * n) x ∧
      HasDerivAt (deriv (mode T n A t)) (-((n : ℝ)^2) * mode T n A t x) x) ∧
    (¬ ∃ c : ℝ, ∀ n : ℕ, 0 < n → ∀ A : ℝ,
      energy (mode T n A) 0 ≤ c * signedObs (mode T n A) 0 T) ∧
    (¬ ∃ c : ℝ, ∀ n : ℕ, 0 < n → ∀ A : ℝ,
      energy (mode T n A) T ≤ c * signedObs (mode T n A) 0 T) ∧
    (¬ ∃ c : ℝ, ∀ n : ℕ, 0 < n → ∀ A : ℝ,
      signedObs (mode T n A) (T/4) (3*T/4) ≤ c * signedObs (mode T n A) 0 T) ∧
    (∀ n : ℕ, 0 < n → ∀ c : ℝ,
      energy (mode T n 1) T ≤ c * obs (mode T n 1) 0 T → 4 * (n:ℝ)^2 < c) ∧
    (¬ ∃ c : ℝ, ∀ n : ℕ, 0 < n → ∀ A : ℝ,
      energy (mode T n A) T ≤ c * obs (mode T n A) 0 T) ∧
    (∀ F : ℝ → ℝ, (∀ t, 0 ≤ F t) → IntervalIntegrable F volume 0 T →
      (∫ t in T/4..3*T/4, F t) ≤ ∫ t in (0:ℝ)..T, F t) ∧
    (∀ (E F : ℝ → ℝ) (c : ℝ),
      (E 0 ≤ c * ∫ t in (0:ℝ)..T, F t) ↔
        ((fun s => E (T - s)) T ≤ c * ∫ s in (0:ℝ)..T, F (T - s))) ∧
    (∀ E F : ℝ → ℝ, MonotoneOn E (Set.Icc 0 T) → ContinuousOn E (Set.Icc 0 T) →
      (∀ t, 0 ≤ F t) → IntervalIntegrable F volume 0 T → ∀ C : ℝ, 0 ≤ C →
      ((∫ t in T/4..3*T/4, E t) ≤ C * (∫ t in (0:ℝ)..T, F t) →
        E 0 ≤ 2/T * C * (∫ t in (0:ℝ)..T, F t)) ∧
      (E (3*T/4) ≤ C * (∫ t in 3*T/4..T, F t) →
        (∫ t in T/4..3*T/4, E t) ≤ T/2 * C * (∫ t in (0:ℝ)..T, F t))) ∧
    (∀ a : ℕ → ℝ, Summable (fun n => a n ^ 2) →
      let E := fun t : ℝ => ∑' n : ℕ, (a n * exp (((n : ℝ) + 1) ^ 2 * (t - T))) ^ 2
      MonotoneOn E (Set.Icc 0 T) ∧ ContinuousOn E (Set.Icc 0 T) ∧
        T * E 0 ≤ ∫ t in (0 : ℝ)..T, E t) := by
  sorry

end OMA.S_mo_302814
