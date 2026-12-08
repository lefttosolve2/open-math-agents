import OMAStatements.S_mo_218036
import Mathlib

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_218036.main := by
  intro G₁ G₂ _ _ ι ρ h n
  have hc : OMA.S_mo_218036.rationalMap ι n ≫ OMA.S_mo_218036.rationalMap ρ n = 𝟙 _ := by
    unfold OMA.S_mo_218036.rationalMap
    have e := groupHomology.map_comp (A := Rep.trivial ℚ G₁ ℚ) (B := Rep.trivial ℚ G₂ ℚ)
      (C := Rep.trivial ℚ G₁ ℚ) ι ρ (𝟙 _) (𝟙 _) n
    refine e.symm.trans ?_
    rw [groupHomology.map_congr (ψ := 𝟙 (Rep.trivial ℚ G₁ ℚ)) h (by ext; rfl) n]
    exact groupHomology.map_id n
  refine ⟨hc, fun x y hxy => ?_⟩
  have hx : ∀ z, (OMA.S_mo_218036.rationalMap ρ n).hom ((OMA.S_mo_218036.rationalMap ι n).hom z) = z := by
    intro z
    have := congrArg (fun F => F.hom z) hc
    simpa using this
  rw [← hx x, ← hx y, hxy]
