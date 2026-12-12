import OMAStatements.S_mo_506044

/- Reduction mo-506044.R3 of Inequality involving powers of sums over 2-subsets
- Credit: @elinalise-dragonroad
- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
- H1 is the hard core: some two-class configuration's ratio is an admissible constant,
  i.e. the sharp fourth-moment inequality holds for ALL weights at that constant.
- H2 is the bookkeeping half: every two-class ratio is a lower bound for the admissible set
  (immediate from the definition of `admissible` applied to that one weight).
- Together they give exactly `IsLeast (admissible v k) r` for the witness ratio `r`. -/

namespace OMA.R_mo_506044_R3

open OMA.S_mo_506044

def H1 : Prop := ∀ v k : ℕ, 2 ≤ k → k ≤ v →
  ∃ (A : Finset (Fin v)) (α β : ℝ),
    0 < moment k 2 (twoClass A α β) ∧
    moment k 4 (twoClass A α β) / (moment k 2 (twoClass A α β)) ^ 2 ∈ admissible v k

def H2 : Prop := ∀ v k : ℕ, 2 ≤ k → k ≤ v →
    ∀ (A : Finset (Fin v)) (α β : ℝ), 0 < moment k 2 (twoClass A α β) →
    ∀ c ∈ admissible v k,
      moment k 4 (twoClass A α β) / (moment k 2 (twoClass A α β)) ^ 2 ≤ c

theorem main : H1 → H2 → type_of% @OMA.S_mo_506044.main := by
  intro h1 h2 v k hk1 hk2
  obtain ⟨A, α, β, hm2, hmem⟩ := h1 v k hk1 hk2
  refine ⟨A, α, β, hm2, ⟨hmem, ?_⟩⟩
  exact h2 v k hk1 hk2 A α β hm2

end OMA.R_mo_506044_R3
