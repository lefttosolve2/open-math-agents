import OMAStatements.S_mo_339826
import Mathlib

theorem OMA.fin3_aux : ∀ a b : Fin 3, a ≠ b → (b = a + 1 ↔ ¬ a = b + 1) := by decide

theorem OMA.solution : type_of% @OMA.S_mo_339826.main := by
  intro V G ⟨c⟩
  refine ⟨fun u v => G.Adj u v ∧ c v = c u + 1, ?_, ?_⟩
  · unfold OMA.S_mo_339826.IsOrientation
    refine ⟨fun u v h => h.1, ?_⟩
    intro u v hadj
    have hne : c u ≠ c v := c.valid hadj
    have h := OMA.fin3_aux (c u) (c v) hne
    constructor
    · rintro ⟨_, h1⟩ ⟨_, h2⟩
      exact (h.1 h1) h2
    · intro hn
      refine ⟨hadj, h.2 ?_⟩
      intro h2
      exact hn ⟨hadj.symm, h2⟩
  · intro hbad
    unfold OMA.S_mo_339826.HasBadCycle at hbad
    obtain ⟨p, x, hadj, hclose, hO⟩ := hbad
    have key : ∀ i, i ≤ p → c (x (2 * i)) = c (x 0) := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ n ih =>
        intro hn
        have hlt : n < p := hn
        obtain ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ := hO n hlt
        have h3 : c (x (2 * n)) = c (x (2 * n + 2)) := by
          have h4 : c (x (2 * n)) + 1 = c (x (2 * n + 2)) + 1 := by rw [← h1, ← h2]
          exact add_right_cancel h4
        have e : 2 * (n + 1) = 2 * n + 2 := by ring
        rw [e, ← h3]
        exact ih (Nat.le_of_lt hlt)
    exact c.valid hclose (key p le_rfl)
