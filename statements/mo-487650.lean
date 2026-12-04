import Mathlib

/-!
# Series of the form $\sum_{a \in A} c_a e^{iax}$ vanishing on an interval with $A$ sparse

Source: https://mathoverflow.net/questions/487650
Credit: @bufoproover

Let $A \subseteq \mathbb R$ be discrete, in the sense that its intersection with
every bounded interval is finite. Suppose that
$\limsup_{r \to \infty} |A \cap [-r,r]|/(2r) = 0$, where the numerator is the
finite cardinality and $r$ tends to infinity through positive real values.

Let $(c_a)_{a \in A}$ be a family of complex coefficients indexed by the
points of $A$, with $\sum_{a \in A} |c_a|^2 < \infty$. Interpret
$S(x) = \sum_{a \in A} c_a e^{iax}$ pointwise as the limit of the finite sums
over $A \cap [-r,r]$ as $r \to \infty$. If these sums converge to zero at
every $x$ in some interval $I$ of positive length, must $c_a = 0$ for every
$a \in A$? Here positive length means that $I$ contains two distinct points.
No convergence is required outside $I$. The statement asserts the affirmative.
-/

namespace OMA.S_mo_487650

noncomputable def symmetricSum {A : Set ℝ} (c : A → ℂ) (r x : ℝ)
    (h : (A ∩ Set.Icc (-r) r).Finite) : ℂ :=
  Finset.sum h.toFinset.attach fun a =>
    c ⟨a.val, ((Set.Finite.mem_toFinset h).mp a.property).1⟩ *
      Complex.exp (Complex.I * Complex.ofReal (a.val * x))

theorem main :
    ∀ (A : Set ℝ) (hfin : ∀ r : ℝ, (A ∩ Set.Icc (-r) r).Finite),
      Filter.limsup
          (fun r : ℝ => (↑(((A ∩ Set.Icc (-r) r).ncard : ℝ) / (2 * r)) : EReal))
          Filter.atTop = 0 →
      ∀ c : A → ℂ, Summable (fun a : A => ‖c a‖ ^ (2 : ℕ)) →
        (∃ I : Set ℝ, I.OrdConnected ∧ I.Nontrivial ∧
          ∀ x ∈ I, Filter.Tendsto (fun r : ℝ => symmetricSum c r x (hfin r))
            Filter.atTop (nhds (0 : ℂ))) →
        ∀ a : A, c a = 0 := by
  sorry

end OMA.S_mo_487650
