import OMAStatements.S_mo_402282
import Mathlib

-- Problem: Algebraic curve with an elementary argument for finiteness of $\mathbb{Q}$-points
-- Upstream: formal-conjectures statements/mo-402282.lean:0 (declaration OMA.S_mo_402282.main)
-- Credit: @rongou (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_402282.main := by
  intro n hn h4 x y
  have hflt : FermatLastTheoremWith ℚ 4 := fermatLastTheoremFor_iff_rat.1 fermatLastTheoremFour
  have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.1 hn
  have heven : Even n := by
    obtain ⟨k, rfl⟩ := h4
    exact ⟨2 * k, by ring⟩
  have key : ∀ z : ℚ, z ^ n = 1 → z = 1 ∨ z = -1 := by
    intro z hz
    rcases pow_eq_one_iff_cases.1 hz with h | h | h
    · exact absurd h hn0
    · exact Or.inl h
    · exact Or.inr h.1
  constructor
  · intro h
    by_cases hx : x = 0
    · left
      refine ⟨hx, key y ?_⟩
      rw [hx, zero_pow hn0, zero_add] at h
      exact h
    · by_cases hy : y = 0
      · right
        refine ⟨hy, key x ?_⟩
        rw [hy, zero_pow hn0, add_zero] at h
        exact h
      · exfalso
        obtain ⟨k, rfl⟩ := h4
        apply hflt (x ^ k) (y ^ k) 1 (pow_ne_zero _ hx) (pow_ne_zero _ hy) one_ne_zero
        rw [← pow_mul, ← pow_mul, mul_comm k 4, one_pow]
        exact h
  · rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩)
    · simp [hn0]
    · simp [hn0, heven.neg_one_pow]
    · simp [hn0]
    · simp [hn0, heven.neg_one_pow]
