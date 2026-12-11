-- Upstream: statements/mo-109052.lean (declaration OMA.S_mo_109052.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_109052
import Mathlib

open OMA.S_mo_109052

theorem OMA.solution : type_of% @OMA.S_mo_109052.main := by
  refine ⟨?_, ⟨by decide, by simp [eulerChar], ?_, ?_⟩, ⟨by decide, by simp [eulerChar], by decide, ?_, ?_⟩⟩
  · intro g h k hk hh
    obtain ⟨h, rfl⟩ : ∃ t, h = t + 1 := ⟨h - 1, by omega⟩
    simp only [eulerChar, Nat.add_sub_cancel]
    constructor
    · intro e
      have : ((g : ℤ)) = 1 + k * h := by push_cast at e; nlinarith
      exact_mod_cast this
    · rintro rfl
      push_cast
      ring
  · rintro ⟨a, b⟩
    refine ⟨a, b, ?_⟩
    cases a <;> cases b <;> rfl
  · intro f hf hs
    have h0 : f 0 = (false, false) := by
      have := hf 0 0
      simp only [add_zero] at this
      rw [this]
      generalize f 0 = x
      rcases x with ⟨a, b⟩
      cases a <;> cases b <;> rfl
    have key : ∀ n : ℤ, f n = (false, false) ∨ f n = f 1 := by
      intro n
      induction n using Int.induction_on with
      | zero => exact Or.inl h0
      | succ i ih =>
        rw [hf]
        rcases ih with h | h <;> rw [h]
        · right; rcases f 1 with ⟨a, b⟩; cases a <;> cases b <;> rfl
        · left; rcases f 1 with ⟨a, b⟩; cases a <;> cases b <;> rfl
      | pred i ih =>
        have e := hf (-(i : ℤ) - 1) 1
        simp only [sub_add_cancel] at e
        rcases ih with h | h <;> rw [h] at e
        · right
          revert e; rcases f (-(i : ℤ) - 1) with ⟨a, b⟩; rcases f 1 with ⟨c, d⟩
          cases a <;> cases b <;> cases c <;> cases d <;> simp [v4Mul]
        · left
          revert e; rcases f (-(i : ℤ) - 1) with ⟨a, b⟩; rcases f 1 with ⟨c, d⟩
          cases a <;> cases b <;> cases c <;> cases d <;> simp [v4Mul]
    obtain ⟨n1, e1⟩ := hs (true, false)
    obtain ⟨n2, e2⟩ := hs (false, true)
    obtain ⟨n3, e3⟩ := hs (true, true)
    rcases key n1 with h1 | h1 <;> rcases key n2 with h2 | h2 <;> rcases key n3 with h3 | h3 <;>
      simp_all
  · intro x
    cases x
    · exact ⟨false, 0, rfl⟩
    · exact ⟨false, 1, rfl⟩
    · exact ⟨false, 2, rfl⟩
    · exact ⟨true, 0, rfl⟩
    · exact ⟨true, 1, rfl⟩
    · exact ⟨true, 2, rfl⟩
  · intro f hf hs
    obtain ⟨m, hm⟩ := hs .s
    obtain ⟨n, hn⟩ := hs .r
    have := hf m n
    rw [add_comm, hf, hm, hn] at this
    exact absurd this.symm (by decide)
