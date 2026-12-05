import OMAStatements.S_mo_371362

-- Reduction mo-371362.R1 of Can we make cryptography signature algorithm based on hardness of isomorphism?
-- Credit: @tempico
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The statement is a conjunction of the two crisp claims of Bauland and
-- Hemaspaandra (Theory of Computing Systems 44 (2009), 117-139, p. 1) quoted
-- by the source (mathoverflow.net/questions/371362) for formula isomorphism:
-- membership in Σ₂ᵖ and NP-hardness. The two halves have very different
-- costs, so the reduction splits along the conjunction.
--
-- H1 (Σ₂ᵖ membership) is self-contained: the Σ₂ᵖ machine reads the instance
-- encoding and a permutation description of the occurring variables, and the
-- universal string ranges over assignments; the enclosing-variable-set
-- convention of the statement keeps the witness polynomially bounded
-- (at most n variables, each image of at most quadratic length).
--
-- H2 (NP-hardness under polynomial-time many-one reductions) quantifies
-- over every language in NP, so it needs a generic verifier-to-instance
-- construction (Cook-Levin-class: encode an accepting computation tableau of
-- an arbitrary NP verifier into a formula-isomorphism instance). This is the
-- heavier half; the reduction file itself only assembles the two halves.

namespace OMA.R_mo_371362_R1

open OMA.S_mo_371362

def H1 : Prop := InSigma2P formulaIsoLang

def H2 : Prop := NPHard formulaIsoLang

theorem main : H1 → H2 → type_of% @OMA.S_mo_371362.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_371362_R1
