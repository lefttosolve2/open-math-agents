import OMAStatements.S_mo_160506
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_160506.main := by
  intro p _ n χ _ hne w
  constructor
  · intro h
    ext k
    by_contra hk
    have hk' : w k ≠ k := by
      intro e
      apply hk
      rw [e]
      rfl
    obtain ⟨x, hx⟩ := hne k (w k) (Ne.symm hk')
    have h0 := h (Pi.mulSingle (w k) x)
    have h1 : ∏ i, χ i (Pi.mulSingle (M := fun _ => ℚ_[p]ˣ) (w k) x (w i)) = χ k x := by
      rw [Finset.prod_eq_single k]
      · simp
      · intro b _ hb
        rw [Pi.mulSingle_eq_of_ne (w.injective.ne hb)]
        simp
      · simp
    have h2 : ∏ i, χ i (Pi.mulSingle (M := fun _ => ℚ_[p]ˣ) (w k) x i) = χ (w k) x := by
      rw [Finset.prod_eq_single (w k)]
      · simp
      · intro b _ hb
        rw [Pi.mulSingle_eq_of_ne hb]
        simp
      · simp
    rw [h1, h2] at h0
    apply hx
    rw [h0]
    simp
  · rintro rfl
    intro t
    simp
