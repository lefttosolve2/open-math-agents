import OMAReductions.R_mo_462321_R1

-- Step mo-462321.R1.H1
/-! A sequence of pairwise distinct naturals is injective, and an injective map `ℕ → ℕ` tends to
infinity along the cofinite filter, which on `ℕ` is `atTop`. -/

theorem OMA.solution : OMA.R_mo_462321_R1.H1 := by
  intro h
  have hinj : Function.Injective (fun k : ℕ => OMA.S_mo_462321.f^[k] 7) := by
    intro i j hij
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hl | hl
    · exact h i j hl hij
    · exact h j i hl hij.symm
  have := hinj.tendsto_cofinite
  rwa [Nat.cofinite_eq_atTop] at this
