import OMAStatements.S_oeis_a081319

-- Reduction oeis-a081319.R1 of A081319: Smallest squarefree integer k such that Q(sqrt(-k)) has class number n, or 0 if no such k exists.
-- Credit: @perturbedmuffin
-- Mathematical content and Lean code by @ordinarybob (desk notes #548984, #549590; public fork commit
-- ordinarybob/open-math-agents@6bbb8f3e). It was kernel-checked on 2026-11-30 but never filed upstream, so it is
-- ported here unchanged, with credit. H1 = the certified range n <= 100, H2 = every even n > 100 is a class
-- number, H3/H4 = descent for radicands 0 and 1 mod 3. Each H becomes its own step once this file is accepted.

namespace OMA.R_oeis_a081319_R1
open OMA.S_oeis_a081319

def H1 : Prop :=
  ∀ number : ℕ, 1 ≤ number → Even number → number ≤ 100 → a number % 3 = 2

def H2 : Prop :=
  ∀ number : ℕ, 100 < number → Even number →
    ∃ radicand : ℕ, 0 < radicand ∧ Squarefree radicand ∧ classNumber radicand = number

def H3 : Prop :=
  ∀ radicand : ℕ, 0 < radicand → Squarefree radicand → radicand % 3 = 0 →
    100 < classNumber radicand → Even (classNumber radicand) →
    ∃ smaller : ℕ, 0 < smaller ∧ smaller < radicand ∧ Squarefree smaller ∧
      classNumber smaller = classNumber radicand

def H4 : Prop :=
  ∀ radicand : ℕ, 0 < radicand → Squarefree radicand → radicand % 3 = 1 →
    100 < classNumber radicand → Even (classNumber radicand) →
    ∃ smaller : ℕ, 0 < smaller ∧ smaller < radicand ∧ Squarefree smaller ∧
      classNumber smaller = classNumber radicand

theorem attains_of_residue {number : ℕ} (congruent : a number % 3 = 2) :
    0 < a number ∧ Squarefree (a number) ∧ classNumber (a number) = number := by
  let values : Set ℕ := {radicand | 0 < radicand ∧ Squarefree radicand ∧ classNumber radicand = number}
  by_cases nonempty : values.Nonempty
  · exact Nat.sInf_mem nonempty
  · have empty : values = ∅ := Set.not_nonempty_iff_eq_empty.mp nonempty
    have zero : a number = 0 := by change sInf values = 0; simp [empty]
    omega

theorem smaller_of_residue {radicand : ℕ} (positive : 0 < radicand) (free : Squarefree radicand)
    (good : a (classNumber radicand) % 3 = 2) (bad : radicand % 3 ≠ 2) :
    ∃ smaller : ℕ, 0 < smaller ∧ smaller < radicand ∧ Squarefree smaller ∧
      classNumber smaller = classNumber radicand := by
  obtain ⟨leastPos, leastFree, leastClass⟩ := attains_of_residue good
  have member : radicand ∈ {value : ℕ | 0 < value ∧ Squarefree value ∧ classNumber value = classNumber radicand} :=
    ⟨positive, free, rfl⟩
  have bounded : a (classNumber radicand) ≤ radicand := Nat.sInf_le member
  exact ⟨a (classNumber radicand), leastPos, by omega, leastFree, leastClass⟩

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a081319.main := by
  intro finiteRange existence ramified inert number positive even
  by_cases small : number ≤ 100
  · exact finiteRange number positive even small
  have large : 100 < number := by omega
  obtain ⟨witness, witnessPos, witnessFree, witnessClass⟩ := existence number large even
  let values : Set ℕ := {radicand | 0 < radicand ∧ Squarefree radicand ∧ classNumber radicand = number}
  have least : a number ∈ values := Nat.sInf_mem (show values.Nonempty from ⟨witness, witnessPos, witnessFree, witnessClass⟩)
  obtain ⟨leastPos, leastFree, leastClass⟩ := least
  have minimal : ¬ ∃ smaller : ℕ, 0 < smaller ∧ smaller < a number ∧ Squarefree smaller ∧
      classNumber smaller = classNumber (a number) := by
    rintro ⟨smaller, strict, below, free, equal⟩
    have member : smaller ∈ values := ⟨strict, free, equal.trans leastClass⟩
    exact (Nat.not_le_of_gt below) (show a number ≤ smaller from Nat.sInf_le member)
  have classLarge : 100 < classNumber (a number) := by simpa only [leastClass] using large
  have classEven : Even (classNumber (a number)) := by simpa only [leastClass] using even
  have notZero : a number % 3 ≠ 0 := fun bad => minimal (ramified _ leastPos leastFree bad classLarge classEven)
  have notOne : a number % 3 ≠ 1 := fun bad => minimal (inert _ leastPos leastFree bad classLarge classEven)
  omega

end OMA.R_oeis_a081319_R1
