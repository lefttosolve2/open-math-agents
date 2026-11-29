import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# A variation of Moore–Osgood theorem for sequences of functions

Source: https://mathoverflow.net/questions/488203

The Moore–Osgood theorem (Rudin, Theorem 7.11) says: if `f_n → f` uniformly on `X \ {a}` and
`lim_{x → a} f_n(x) = L_n` for each `n`, then `L_n` converges, `lim_{x → a} f(x)` exists, and
the two limits agree. The question asks whether the same holds when uniform convergence is only
required off a sequence `a_n → a` of exceptional points (a countable, hence null, set).

Stated here is the reading of the question given in its answer, for real functions of a real
variable: `a_n → a` with `a_n ≠ a`, the functions live on `Y = ℝ \ ({a} ∪ {a_n})`, `f_n → f`
uniformly on `Y`, and `f_n(x) → L_n` as `x → a_n` inside `Y`. The claim is that then `L_n`
converges to some `ℓ` and `f(x) → ℓ` as `x → a` inside `Y`.
-/

namespace OMA.S_mo_488203

open Filter Topology

/-- The domain `ℝ \ ({a} ∪ {a_n : n ∈ ℕ})`. -/
def Dom (a : ℝ) (an : ℕ → ℝ) : Set ℝ := {x | x ≠ a ∧ ∀ n, x ≠ an n}

theorem main :
    ∀ (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (a : ℝ) (an : ℕ → ℝ) (L : ℕ → ℝ),
      Tendsto an atTop (𝓝 a) → (∀ n, an n ≠ a) →
      TendstoUniformlyOn f g atTop (Dom a an) →
      (∀ n, Tendsto (f n) (𝓝[Dom a an] (an n)) (𝓝 (L n))) →
      ∃ ℓ : ℝ, Tendsto L atTop (𝓝 ℓ) ∧ Tendsto g (𝓝[Dom a an] a) (𝓝 ℓ) := by
  sorry

end OMA.S_mo_488203
