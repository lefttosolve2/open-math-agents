import FormalConjectures.Millennium.PvsNP

-- Reduction ComplexityTheory.NP_ne_coNP.R2 of NP ≠ coNP
-- Credit: @Sy-Zhang
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# NP ≠ coNP in Cook–Reckhow form: an open step of the target's own strength

Cook and Reckhow (1979, The relative efficiency of propositional proof systems): a language has a
polynomially bounded proof system iff it is in NP. Hence NP ≠ coNP iff some coNP language has no
polynomially bounded proof system.

* `H1` is the verifier-to-generator compilation step. It has the same statement as step
  `ComplexityTheory.NP_ne_coNP.R1.H1`, which is proved on main.
* `H2` says that some inhabited coNP language has no polynomially bounded proof system.
* `main` is the forward half of Cook–Reckhow.
* `target_strength` is the converse half, under two explicit polynomial-time closure facts (the
  constant-false relation and the test `F v = x`). So `H2` asks for nothing beyond the target.

This is not progress on the target itself: it restates the target as a proof-length lower bound.

Why a second reduction. The open step of R1 asks for a coNP language with no length-optimal proof
system. Krajíček and Pudlák (1989) showed that NE = coNE gives TAUT an optimal proof system, and
optimal proof systems pass down along polynomial-time many-one reductions, so that step would also
give NE ≠ coNE. It is not known to follow from NP ≠ coNP. R1 therefore routes the target through a
conjecture that is at least as strong and is believed to be stronger. `H2` has exactly the
target's strength, and lower bounds for restricted classes of proof systems attach to it directly.
-/

namespace OMA.R_ComplexityTheory_NP_ne_coNP_R2

open ComplexityTheory BitstringEncoding

/-- Test both the verifier and its witness bound before returning the claimed word.
Same statement as step `ComplexityTheory.NP_ne_coNP.R1.H1`. -/
def H1 : Prop :=
  ∀ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool) (a : List Bool),
    IsPolyTime R → IsPolyTime (fun z : List Bool =>
      match undelimit z with
      | none => a
      | some (x, w) => if w.length ≤ p.eval x.length ∧ R (x, w) then x else a)

/-- Some inhabited coNP language has no polynomially bounded proof system: every polynomial-time
map onto the language needs, for each polynomial, a proof longer than that polynomial in the
length of the proved word. -/
def H2 : Prop :=
  ∃ L : DecisionProblem, L ∈ coNP ∧ (∃ a, L a = true) ∧
    ∀ F : List Bool → List Bool, IsPolyTime F → (∀ x, L x = true ↔ ∃ v, F v = x) →
      ∀ p : Polynomial ℕ, ∃ x, L x = true ∧ ∀ v, F v = x → p.eval x.length < v.length

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/ComplexityTheory.NP_ne_coNP.R1.lean
-- (`short_proof_system`, by @davegoldblatt; copied here because a reduction of the root problem
-- may import only the problem file)
/-- The forward construction of Cook and Reckhow for an inhabited NP language.
The delimited statement followed by the original witness is a short preimage. -/
theorem short_proof_system (compile : H1) {L : DecisionProblem} (hL : L ∈ NP)
    {a : List Bool} (ha : L a = true) : ∃ F : List Bool → List Bool, IsPolyTime F ∧
    (∀ v, L (F v) = true) ∧
    ∃ p : Polynomial ℕ, ∀ x, L x = true → ∃ v, F v = x ∧ v.length ≤ p.eval x.length := by
  obtain ⟨p, R, hR, spec⟩ := hL
  let F := fun z : List Bool => match undelimit z with
    | none => a
    | some (x, w) => if w.length ≤ p.eval x.length ∧ R (x, w) then x else a
  refine ⟨F, compile p R a hR, ?_, 2 * Polynomial.X + 1 + p, ?_⟩
  · intro z
    unfold F
    cases undelimit z with
    | none => exact ha
    | some pair =>
      obtain ⟨x, w⟩ := pair
      change L (if w.length ≤ p.eval x.length ∧ R (x, w) then x else a) = true
      split
      · rename_i h; exact (spec x).2 ⟨w, h⟩
      · exact ha
  · intro x hx
    obtain ⟨w, hw, hR'⟩ := (spec x).1 hx
    refine ⟨delimit x ++ w, ?_, ?_⟩
    · simp [F, hw, hR']
    · simpa only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat] using Nat.add_le_add_left hw _

theorem main : H1 → H2 → type_of% @ComplexityTheory.NP_ne_coNP := by
  rintro compile ⟨L, hco, ⟨a, ha⟩, hard⟩ eq
  obtain ⟨F, hF, sound, p, short⟩ := short_proof_system compile (eq ▸ hco) ha
  obtain ⟨x, hx, far⟩ := hard F hF
    (fun x => ⟨fun hx => (short x hx).imp fun _ hv => hv.1, fun ⟨v, hv⟩ => hv ▸ sound v⟩) p
  obtain ⟨v, hv, hlen⟩ := short x hx
  exact absurd (far v hv) (not_lt.mpr hlen)

/-- The converse half of Cook–Reckhow: the target gives `H2`, once the constant-false relation
and the test of a polynomial-time map against a claimed output are polynomial time.
So `H2` is a step of exactly the target's strength. -/
theorem target_strength
    (never : IsPolyTime (fun _ : List Bool × List Bool => false))
    (test : ∀ F : List Bool → List Bool, IsPolyTime F →
      IsPolyTime (fun z : List Bool × List Bool => decide (F z.2 = z.1)))
    (sep : NP ≠ coNP) : H2 := by
  obtain ⟨L, hco, hnp⟩ : ∃ L : DecisionProblem, L ∈ coNP ∧ L ∉ NP := by
    by_contra h
    push Not at h
    refine sep (Set.ext fun L => ⟨fun hL => ?_, h L⟩)
    have hc : Lᶜ ∈ coNP := by
      change Lᶜᶜ ∈ NP
      rwa [compl_compl]
    exact h _ hc
  have hne : ∃ a, L a = true := by
    by_contra h
    push Not at h
    refine hnp ⟨0, fun _ => false, never, fun x => ?_⟩
    simp [h x]
  refine ⟨L, hco, hne, fun F hF range p => ?_⟩
  by_contra h
  push Not at h
  refine hnp ⟨p, fun z => decide (F z.2 = z.1), test F hF, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · obtain ⟨v, hv, hlen⟩ := h x hx
    exact ⟨v, hlen, by simp [hv]⟩
  · rintro ⟨w, _, hw⟩
    exact (range x).2 ⟨w, by simpa using hw⟩

end OMA.R_ComplexityTheory_NP_ne_coNP_R2
