import OMAStatements.S_mo_187525
import Mathlib

/-!
The claim already fails for `T = 1`. Whatever `c` and `d` are, `T ^ d = 1`, so the host `A` for
`m = 1` is covered by a single monochromatic rectangle and is constant. But both `1 × 1` matrices
`[true]` and `[false]` have a partition into one rectangle, so both would have to occur in `A`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_187525.main := by
  intro h
  obtain ⟨c, d, _, _, hm⟩ := h 1 one_pos
  obtain ⟨A, k, hk, ⟨rows, cols, color, _, hcover, hcol⟩, hB⟩ := hm 1 one_pos
  have hk1 : k = 1 := by
    have h1 : (k : ℝ) = 1 := by
      rw [hk]
      simp
    exact_mod_cast h1
  subst hk1
  have hpart : ∀ b : Bool, OMA.S_mo_187525.HasMonochromaticPartition
      (fun _ _ => b : Matrix (Fin 1) (Fin 1) Bool) 1 := by
    intro b
    refine ⟨fun _ => {0}, fun _ => {0}, fun _ => b,
      fun _ => ⟨Finset.singleton_nonempty 0, Finset.singleton_nonempty 0⟩,
      fun i j => ⟨0, ⟨?_, ?_⟩, fun r _ => Subsingleton.elim r 0⟩, fun _ _ _ _ _ => rfl⟩
    · exact Finset.mem_singleton.mpr (Subsingleton.elim i 0)
    · exact Finset.mem_singleton.mpr (Subsingleton.elim j 0)
  obtain ⟨r1, c1, _, _, h1⟩ := hB _ (hpart true)
  obtain ⟨r2, c2, _, _, h2⟩ := hB _ (hpart false)
  have key : ∀ i j, A i j = color 0 := by
    intro i j
    obtain ⟨r, ⟨hi, hj⟩, _⟩ := hcover i j
    rw [hcol r i j hi hj, Subsingleton.elim r 0]
  have e1 : A (r1 0) (c1 0) = true := h1 0 0
  have e2 : A (r2 0) (c2 0) = false := h2 0 0
  rw [key] at e1 e2
  exact absurd (e1.symm.trans e2) (by decide)
