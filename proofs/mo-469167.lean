import OMAStatements.S_mo_469167

/-!
A finite check over the `2⁹ = 512` subsets of `𝔽₃²`, done by kernel evaluation.
-/

open OMA.S_mo_469167 in
theorem OMA.solution : type_of% @OMA.S_mo_469167.main := by
  constructor
  · have h : ∀ S ∈ (Finset.univ : Finset (Finset (ZMod 3 × ZMod 3))).filter (fun S => IsCap S),
        S.card ≤ 4 := by decide +kernel
    intro S hS
    exact h S (Finset.mem_filter.2 ⟨Finset.mem_univ _, hS⟩)
  · decide +kernel
