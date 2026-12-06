import OMAReductions.R_mo_462321_R1

-- Step mo-462321.R1.H1: An injective sequence of naturals tends to infinity
-- Credit: @PhantasticUniverse

namespace Mo462321R1H1

open OMA.S_mo_462321

private theorem solve_H1 : OMA.R_mo_462321_R1.H1 := by
  intro hinj
  let g : ℕ → ℕ := fun k => f^[k] 7
  have hg_inj : Function.Injective g := by
    intro i j hij
    rcases lt_trichotomy i j with h | rfl | h
    · exact absurd hij (hinj i j h)
    · rfl
    · exact absurd hij.symm (hinj j i h)
  rw [Filter.tendsto_atTop_atTop]
  intro B
  have hfin : (g ⁻¹' Set.Iio B).Finite := (Set.finite_Iio B).preimage hg_inj.injOn
  refine ⟨hfin.toFinset.sup id + 1, fun k hk => ?_⟩
  by_contra hlt
  push_neg at hlt
  have hmem : k ∈ hfin.toFinset := hfin.mem_toFinset.mpr hlt
  have hle : k ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) hmem
  omega

end Mo462321R1H1

theorem OMA.solution : OMA.R_mo_462321_R1.H1 :=
  Mo462321R1H1.solve_H1
