import OMAStatements.S_mo_109052
import Mathlib

/-!
The genus law is linear arithmetic over the integers. The finite group facts are
checked by case analysis. A homomorphism from the integers to the Klein group takes
at most the two values e and f 1; a homomorphism from the integers has commuting
values, while s and r do not commute in S3.
-/

open OMA.S_mo_109052 in
theorem OMA.solution : type_of% @OMA.S_mo_109052.main := by
  refine ⟨?_, ⟨by decide, by decide, ?_, ?_⟩, ⟨by decide, by decide, by decide, ?_, ?_⟩⟩
  · intro g h k _ hh
    obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
    simp only [eulerChar]
    rw [Nat.add_sub_cancel]
    push_cast
    constructor
    · intro h1
      have h2 : (g : Int) = 1 + (k : Int) * (h' : Int) := by linarith
      exact_mod_cast h2
    · intro h1
      have h2 : (g : Int) = 1 + (k : Int) * (h' : Int) := by exact_mod_cast h1
      rw [h2]
      ring
  · rintro ⟨a, b⟩
    exact ⟨a, b, by cases a <;> cases b <;> rfl⟩
  · intro f hf hsurj
    have hxx : ∀ x : Bool × Bool, v4Mul x x = (false, false) := by
      rintro ⟨a, b⟩
      cases a <;> cases b <;> rfl
    have he : ∀ x : Bool × Bool, v4Mul (false, false) x = x := by
      rintro ⟨a, b⟩
      cases a <;> cases b <;> rfl
    have heven : ∀ m : Int, f (m + m) = (false, false) := fun m => by rw [hf, hxx]
    have hval : ∀ n : Int, f n = (false, false) ∨ f n = f 1 := by
      intro n
      rcases Int.even_or_odd' n with ⟨m, rfl | rfl⟩
      · left
        rw [two_mul]
        exact heven m
      · right
        rw [hf, two_mul, heven, he]
    obtain ⟨n1, h1⟩ := hsurj (true, false)
    obtain ⟨n2, h2⟩ := hsurj (false, true)
    rcases hval n1 with h | h
    · rw [h] at h1
      exact absurd h1 (by decide)
    · rcases hval n2 with h' | h'
      · rw [h'] at h2
        exact absurd h2 (by decide)
      · rw [h] at h1
        rw [h', h1] at h2
        exact absurd h2 (by decide)
  · intro x
    cases x
    · exact ⟨false, ⟨0, by decide⟩, rfl⟩
    · exact ⟨false, ⟨1, by decide⟩, rfl⟩
    · exact ⟨false, ⟨2, by decide⟩, rfl⟩
    · exact ⟨true, ⟨0, by decide⟩, rfl⟩
    · exact ⟨true, ⟨1, by decide⟩, rfl⟩
    · exact ⟨true, ⟨2, by decide⟩, rfl⟩
  · intro f hf hsurj
    obtain ⟨a, ha⟩ := hsurj S3.s
    obtain ⟨b, hb⟩ := hsurj S3.r
    have h1 := hf a b
    have h2 := hf b a
    rw [add_comm b a, h1, ha, hb] at h2
    exact absurd h2 (by decide)
