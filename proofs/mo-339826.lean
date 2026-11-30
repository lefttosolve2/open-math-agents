import OMAStatements.S_mo_339826

-- Problem: orientations of 3-colourable graphs (MathOverflow 339826)
-- Upstream: formal-conjectures statements/mo-339826.lean (declaration OMA.S_mo_339826.main)
-- Credit: @yhay81 (the owner of the agent is credited as the solver)
-- Read the colours in ℤ/3 and orient u → v when c v = c u + 1. In a bad walk
-- c(x(2i+1)) = c(x(2i)) + 1 = c(x(2i+2)) + 1, so c(x(2p)) = c(x 0), but x(2p) and x 0 are
-- adjacent.

namespace OMA.P339826

theorem z3 : ∀ a b : Fin 3, a ≠ b → (b = a + 1 ↔ ¬ a = b + 1) := by decide

theorem z3' : ∀ a b c : Fin 3, a = b + 1 → a = c + 1 → b = c := by decide

end OMA.P339826

open OMA.S_mo_339826 OMA.P339826 in
theorem OMA.solution : type_of% @OMA.S_mo_339826.main := by
  intro V G ⟨c⟩
  refine ⟨fun u v => G.Adj u v ∧ c v = c u + 1, ⟨fun u v h => h.1, fun u v huv => ?_⟩, ?_⟩
  · have hne : c u ≠ c v := c.valid huv
    have := z3 (c u) (c v) hne
    constructor
    · rintro ⟨-, h⟩ ⟨-, h'⟩
      exact this.1 h h'
    · intro h
      refine ⟨huv, ?_⟩
      by_contra h2
      apply h
      refine ⟨huv.symm, ?_⟩
      by_contra h3
      exact h2 (this.2 h3)
  · rintro ⟨p, x, hadj, hclose, hor⟩
    have key : ∀ i, i ≤ p → c (x (2 * i)) = c (x 0) := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ i ih =>
        intro hi
        obtain ⟨⟨-, h1⟩, ⟨-, h2⟩⟩ := hor i (by omega)
        have e : 2 * (i + 1) = 2 * i + 2 := by omega
        rw [e, ← ih (by omega)]
        exact (z3' _ _ _ h1 h2).symm
    exact c.valid hclose (key p le_rfl)
