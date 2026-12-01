import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1_H2_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R4.H1.R7.H2.R1.H2.R1.H1
-- Credit: @weed1231

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1_H2_R1.H1 := by
  classical
  intro k N
  let A : Set ℕ := {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N)
    (_ : (S : Set ℕ).IsAPOfLengthFree k)}
  have g : (∅ : Set ℕ).IsAPOfLengthFree k := by
    intro T hT hAP
    have c : T = ∅ := Set.subset_empty_iff.mp hT
    obtain ⟨a, d, a, hterms⟩ := hAP
    have e : (k : ℕ∞) = 0 := by simpa [c] using a.symm
    rw [e]
    exact zero_le
  have f : A.Nonempty := ⟨0, ∅, Finset.empty_subset _, by simpa using g, rfl⟩
  have b : A.Finite := (Set.finite_Iic N).subset (by
    rintro x ⟨S, hS, hfree, rfl⟩
    have a := Finset.card_le_card hS
    simpa using a)
  obtain ⟨S, hS, hfree, hcard⟩ := f.csSup_mem b
  exact ⟨S, hS, hfree, hcard⟩
