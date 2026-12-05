import OMAReductions.R_mo_462321_R1

/-!
# Proof of H1 for MathOverflow 462321 R1

An injective sequence `ℕ → ℕ` visits every finite initial segment `{0, ..., B - 1}` only finitely
many times, hence tends to `Filter.atTop`.
-/

theorem OMA.solution : OMA.R_mo_462321_R1.H1 := by
  intro hinj
  set g : ℕ → ℕ := fun k => OMA.S_mo_462321.f^[k] 7
  have hfn : Function.Injective g := by
    intro i j hij
    rcases lt_trichotomy i j with h | rfl | h
    · exact absurd hij (hinj i j h)
    · rfl
    · exact absurd hij.symm (hinj j i h)
  rw [Filter.tendsto_atTop_atTop]
  intro B
  have hfin : (g ⁻¹' Set.Iio B).Finite := (Set.finite_Iio B).preimage hfn.injOn
  rcases hfin.bddAbove with ⟨N, hN⟩
  refine ⟨N + 1, fun k hk => ?_⟩
  by_contra hlt
  push_neg at hlt
  have hle : k ≤ N := hN hlt
  omega
