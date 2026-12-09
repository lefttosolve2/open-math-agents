import Mathlib

/-!
# From a stochastic optimal policy to a deterministic optimal policy (finite discounted MDP)
Source: https://mathoverflow.net/questions/233773
The asker wants an easy way to convert a randomized optimal policy of a finite MDP into a
deterministic optimal policy, avoiding the enumeration of all |A|^|S| deterministic policies.
Claim: in a finite discounted MDP, if a stochastic policy `pi` is optimal, then EVERY
deterministic policy `d` with `pi s (d s) > 0` for all `s` (pick any action in the support at
each state, an O(|S||A|) operation) is optimal, and such a `d` exists.
Value of a policy is the limit of the finite-horizon expected discounted returns
`V_0 = 0`, `V_{n+1} = T_pi V_n`; optimal means pointwise at least the value of every stochastic policy.
-/

namespace OMA.S_mo_233773

/-- One step of the Bellman operator of the policy `pi`. -/
def step {S A : Type} [Fintype S] [Fintype A] (P : S → A → S → ℝ) (r : S → A → ℝ) (γ : ℝ)
    (pi : S → A → ℝ) (w : S → ℝ) : S → ℝ :=
  fun s => ∑ a, pi s a * (r s a + γ * ∑ s', P s a s' * w s')

/-- Expected discounted return of `pi`: limit of the finite-horizon returns. -/
noncomputable def Val {S A : Type} [Fintype S] [Fintype A] (P : S → A → S → ℝ) (r : S → A → ℝ)
    (γ : ℝ) (pi : S → A → ℝ) (s : S) : ℝ :=
  Filter.limUnder Filter.atTop (fun n : ℕ => (step P r γ pi)^[n] (fun _ => (0 : ℝ)) s)

/-- A (randomized, stationary) policy. -/
def IsPol {S A : Type} [Fintype A] (pi : S → A → ℝ) : Prop :=
  ∀ s, (∀ a, 0 ≤ pi s a) ∧ ∑ a, pi s a = 1

/-- Optimal among all randomized policies. -/
def IsOpt {S A : Type} [Fintype S] [Fintype A] (P : S → A → S → ℝ) (r : S → A → ℝ) (γ : ℝ)
    (pi : S → A → ℝ) : Prop :=
  IsPol pi ∧ ∀ σ : S → A → ℝ, IsPol σ → ∀ s, Val P r γ σ s ≤ Val P r γ pi s

/-- The deterministic policy `d`, as a point mass at each state. -/
def det {S A : Type} [DecidableEq A] (d : S → A) : S → A → ℝ :=
  fun s a => if a = d s then 1 else 0

theorem main : ∀ (S A : Type) [Fintype S] [Fintype A] [DecidableEq A]
    (P : S → A → S → ℝ) (r : S → A → ℝ) (γ : ℝ),
    (∀ s a s', 0 ≤ P s a s') → (∀ s a, ∑ s', P s a s' = 1) → 0 ≤ γ → γ < 1 →
    ∀ pi : S → A → ℝ, IsOpt P r γ pi →
      (∃ d : S → A, ∀ s, 0 < pi s (d s)) ∧
      ∀ d : S → A, (∀ s, 0 < pi s (d s)) → IsOpt P r γ (det d) := by
  sorry

end OMA.S_mo_233773
