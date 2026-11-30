import OMAStatements.S_mo_211000
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic

-- Problem: a finite group is perfect iff it has no nontrivial 1-dimensional complex
-- representation (MathOverflow 211000)
-- Credit: @yhay81
-- A character kills commutators. Conversely, if [G,G] ≠ G, the abelianization is a nontrivial
-- finite abelian group, and characters to ℂˣ separate its points.

theorem OMA.solution : type_of% @OMA.S_mo_211000.main := by
  intro G _ _
  constructor
  · intro h χ
    ext g
    have hg : g ∈ χ.ker := by
      apply Abelianization.commutator_subset_ker χ
      rw [h]; exact Subgroup.mem_top g
    simpa using hg
  · intro h
    by_contra hne
    obtain ⟨g, hg⟩ : ∃ g, g ∉ commutator G := by
      by_contra hc
      push Not at hc
      exact hne (eq_top_iff.2 fun g _ => hc g)
    have hof : Abelianization.of g ≠ 1 := by
      intro h1
      apply hg
      rw [← Abelianization.ker_of]
      exact h1
    have : Finite (Abelianization G) := inferInstanceAs (Finite (G ⧸ commutator G))
    have : NeZero ((Monoid.exponent (Abelianization G) : ℕ) : ℂ) :=
      ⟨Nat.cast_ne_zero.2 (Monoid.exponent_ne_zero_of_finite)⟩
    obtain ⟨ψ, hψ⟩ :=
      CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (Abelianization G) ℂ hof
    have := h (ψ.comp Abelianization.of)
    apply hψ
    have e := congrArg (fun f : G →* ℂˣ => f g) this
    simpa using e
