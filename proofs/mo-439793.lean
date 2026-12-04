import OMAStatements.S_mo_439793
import Mathlib

-- Problem: mo-439793, no 2 x 4 matrix over F_2 has pairwise linearly independent columns
-- Upstream: formal-conjectures statements/mo-439793.lean:0 (declaration OMA.S_mo_439793.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)
-- Proof: the four columns would be distinct nonzero vectors of F_2^2, which has only three.

theorem OMA.solution : type_of% @OMA.S_mo_439793.main := by
  rintro ⟨A, hA⟩
  have hne : ∀ i : Fin 4, A.col i ≠ 0 := by
    intro i
    obtain ⟨j, hj⟩ := exists_ne i
    have h := (hA i j (Ne.symm hj)).ne_zero 0
    simpa using h
  have hinj : Function.Injective
      (fun i : Fin 4 => (⟨A.col i, hne i⟩ : {v : Fin 2 → ZMod 2 // v ≠ 0})) := by
    intro i j hij
    by_contra hne'
    have h := (hA i j hne').injective
    have h2 : (![A.col i, A.col j] : Fin 2 → Fin 2 → ZMod 2) 0 = ![A.col i, A.col j] 1 := by
      simpa using congrArg Subtype.val hij
    exact absurd (h h2) (by decide)
  have h3 := Fintype.card_le_of_injective _ hinj
  have hc : Fintype.card {v : Fin 2 → ZMod 2 // v ≠ 0} = 3 := by decide
  rw [hc, Fintype.card_fin] at h3
  omega
