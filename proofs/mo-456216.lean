import OMAStatements.S_mo_456216
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_456216.main := by
  intro X _ f g h
  have key : ∀ (a b : X → X) (x : X) (n : ℕ),
      edist (a^[n] x) (b^[n] x) ≤ OMA.S_mo_456216.iterateDist a b := by
    intro a b x n
    unfold OMA.S_mo_456216.iterateDist
    exact le_iSup_of_le x (le_iSup (fun n : ℕ => edist (a^[n] x) (b^[n] x)) n)
  have self_zero : ∀ a : X → X, OMA.S_mo_456216.iterateDist a a = 0 := by
    intro a
    unfold OMA.S_mo_456216.iterateDist
    refine le_antisymm ?_ (by simp)
    exact iSup_le fun x => iSup_le fun n => by simp
  refine ⟨self_zero f, ?_, ?_, ?_⟩
  · unfold OMA.S_mo_456216.iterateDist
    exact iSup_congr fun x => iSup_congr fun n => edist_comm _ _
  · show OMA.S_mo_456216.iterateDist f h ≤ _
    have hub : ∀ (x : X) (n : ℕ), edist (f^[n] x) (h^[n] x) ≤
        OMA.S_mo_456216.iterateDist f g + OMA.S_mo_456216.iterateDist g h := by
      intro x n
      calc edist (f^[n] x) (h^[n] x)
          ≤ edist (f^[n] x) (g^[n] x) + edist (g^[n] x) (h^[n] x) := edist_triangle _ _ _
        _ ≤ _ := add_le_add (key f g x n) (key g h x n)
    unfold OMA.S_mo_456216.iterateDist at hub ⊢
    exact iSup_le fun x => iSup_le fun n => hub x n
  · constructor
    · intro h0
      funext x
      have h1 := key f g x 1
      rw [h0] at h1
      have h2 : edist (f x) (g x) = 0 := by
        simpa [Function.iterate_one] using h1
      exact edist_eq_zero.mp h2
    · rintro rfl
      exact self_zero f
