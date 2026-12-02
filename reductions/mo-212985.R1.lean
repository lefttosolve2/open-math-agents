import OMAStatements.S_mo_212985

-- Reduction mo-212985.R1: the intersection of the three families of partial sums.
-- Credit: @RicoMinovo
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_212985_R1

/-- Nothing but 28 lies in all three families (the open core). -/
def H1 : Prop :=
  ∀ s : ℤ,
    s ∈ _root_.OMA.S_mo_212985.integerSums ∩ _root_.OMA.S_mo_212985.nonprimeSums ∩
      _root_.OMA.S_mo_212985.primeSums → s = 28

/-- 28 does lie in all three: it is 1 + ... + 7, the sum of the nonprimes up to the nonprime 9,
and the sum of the primes up to the prime 11 (a finite check). -/
def H2 : Prop :=
  (28 : ℤ) ∈ _root_.OMA.S_mo_212985.integerSums ∩ _root_.OMA.S_mo_212985.nonprimeSums ∩
    _root_.OMA.S_mo_212985.primeSums

set_option maxRecDepth 100000 in
lemma h2_true : H2 := by
  refine ⟨⟨⟨7, by decide +kernel⟩, ⟨9, by decide, by decide +kernel⟩⟩,
    ⟨11, by decide, by decide +kernel⟩⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_212985.main := by
  intro h1 h2
  ext s
  simp only [Set.mem_singleton_iff]
  constructor
  · exact h1 s
  · intro h
    rw [h]
    exact h2

end OMA.R_mo_212985_R1
