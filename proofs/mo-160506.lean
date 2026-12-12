-- Upstream: statements/mo-160506.lean (declaration OMA.S_mo_160506.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_160506
import Mathlib

namespace OMA.P160506

theorem main_proof :
    ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (χ : Fin n → (ℚ_[p]ˣ →* ℤ_[p]ˣ)),
      (∀ i, Continuous (χ i)) →
      (∀ i j, i ≠ j → ∃ x : ℚ_[p]ˣ, χ i x * (χ j x)⁻¹ ≠ 1) →
      ∀ w : Equiv.Perm (Fin n),
        (∀ t : Fin n → ℚ_[p]ˣ, ∏ i, χ i (t (w i)) = ∏ i, χ i (t i)) ↔ w = 1 := by
  intro p _ n χ _ hne w
  constructor
  · intro h
    by_contra hw
    obtain ⟨k, hk⟩ : ∃ k, w.symm k ≠ k := by
      by_contra hc
      push_neg at hc
      apply hw
      ext a
      have := hc (w a)
      simp at this
      simp [← this]
    obtain ⟨x, hx⟩ := hne (w.symm k) k hk
    have key := h (Pi.mulSingle k x)
    have lhs : ∏ i, χ i ((Pi.mulSingle k x : Fin n → ℚ_[p]ˣ) (w i)) = χ (w.symm k) x := by
      rw [Finset.prod_eq_single (w.symm k)]
      · simp
      · intro b _ hb
        have : w b ≠ k := by
          intro e; apply hb; rw [← e]; simp
        simp [Pi.mulSingle_eq_of_ne this]
      · simp
    have rhs : ∏ i, χ i ((Pi.mulSingle k x : Fin n → ℚ_[p]ˣ) i) = χ k x := by
      rw [Finset.prod_eq_single k]
      · simp
      · intro b _ hb
        simp [Pi.mulSingle_eq_of_ne hb]
      · simp
    rw [lhs, rhs] at key
    exact hx (by rw [key, mul_inv_cancel])
  · rintro rfl t
    rfl

end OMA.P160506

theorem OMA.solution : type_of% @OMA.S_mo_160506.main := OMA.P160506.main_proof
