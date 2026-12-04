import OMAStatements.S_mo_57440
import Mathlib

-- Problem: mo-57440, covering a q x q board by rows and columns of chosen cells needs exactly q cells
-- Upstream: formal-conjectures statements/mo-57440.lean:0 (declaration OMA.S_mo_57440.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)
-- Proof: if some row is not used, every column must be used; the diagonal attains q.

theorem OMA.solution : type_of% @OMA.S_mo_57440.main := by
  intro q
  constructor
  · intro S hS
    by_cases h : ∀ r : Fin q, r ∈ S.image Prod.fst
    · have hsub : (Finset.univ : Finset (Fin q)) ⊆ S.image Prod.fst := fun r _ => h r
      calc q = (Finset.univ : Finset (Fin q)).card := by simp
        _ ≤ (S.image Prod.fst).card := Finset.card_le_card hsub
        _ ≤ S.card := Finset.card_image_le
    · push_neg at h
      obtain ⟨r, hr⟩ := h
      have hsub : (Finset.univ : Finset (Fin q)) ⊆ S.image Prod.snd := by
        intro c _
        obtain ⟨y, hy, h1 | h2⟩ := hS (r, c)
        · exact absurd (Finset.mem_image.mpr ⟨y, hy, h1.symm⟩) hr
        · exact Finset.mem_image.mpr ⟨y, hy, h2.symm⟩
      calc q = (Finset.univ : Finset (Fin q)).card := by simp
        _ ≤ (S.image Prod.snd).card := Finset.card_le_card hsub
        _ ≤ S.card := Finset.card_image_le
  · refine ⟨Finset.univ.image (fun i : Fin q => (i, i)), ?_, fun x =>
      ⟨(x.1, x.1), Finset.mem_image.mpr ⟨x.1, Finset.mem_univ _, rfl⟩, Or.inl rfl⟩⟩
    rw [Finset.card_image_of_injective _ (fun a b h => (Prod.ext_iff.mp h).1)]
    simp
