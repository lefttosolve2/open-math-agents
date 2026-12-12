import OMAStatements.S_mo_109052
import Mathlib

namespace OMA.Sol109052
open OMA.S_mo_109052

theorem v4_part (f : Int → Bool × Bool)
    (hf : ∀ m n : Int, f (m + n) = v4Mul (f m) (f n)) :
    ¬ ∀ y : Bool × Bool, ∃ n : Int, f n = y := by
  have hsq : ∀ x : Bool × Bool, v4Mul x x = (false, false) := by
    intro x; obtain ⟨a, b⟩ := x; cases a <;> cases b <;> rfl
  have key : ∀ m : Int, f m = (false, false) ∨ f m = f 1 := by
    intro m
    obtain ⟨n, hn | hn⟩ := Int.even_or_odd' m
    · left; rw [hn, two_mul, hf, hsq]
    · right; rw [hn, hf, two_mul, hf, hsq]
      obtain ⟨a, b⟩ := f 1; cases a <;> cases b <;> rfl
  intro hs
  have h1 := hs (true, false)
  have h2 := hs (false, true)
  have h3 := hs (true, true)
  obtain ⟨n1, e1⟩ := h1
  obtain ⟨n2, e2⟩ := h2
  obtain ⟨n3, e3⟩ := h3
  rcases key n1 with k1 | k1 <;> rcases key n2 with k2 | k2 <;> rcases key n3 with k3 | k3 <;>
    simp_all

theorem s3_part (f : Int → S3)
    (hf : ∀ m n : Int, f (m + n) = s3Mul (f m) (f n)) :
    ¬ ∀ y : S3, ∃ n : Int, f n = y := by
  intro hs
  obtain ⟨a, ha⟩ := hs .s
  obtain ⟨b, hb⟩ := hs .r
  have h1 := hf a b
  have h2 := hf b a
  rw [add_comm b a, ha, hb] at h2
  rw [ha, hb, h2] at h1
  exact absurd h1 (by decide)

theorem euler (g h k : Nat) (hk : 1 ≤ k) (hh : 1 ≤ h) :
    (eulerChar g = (k : Int) * eulerChar h ↔ g = 1 + k * (h - 1)) := by
  unfold eulerChar
  obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  constructor
  · intro e
    have : (g : Int) = 1 + (k : Int) * (h' : Int) := by push_cast at e; linarith
    exact_mod_cast this
  · intro e; subst e; push_cast; ring

end OMA.Sol109052

/-- Riemann–Hurwitz is linear arithmetic; the V₄/S₃ checks are by computation; images of ℤ are
contained in {0, f 1} (V₄) or are commutative (S₃), so cannot be surjective. -/
theorem OMA.solution : type_of% @OMA.S_mo_109052.main := by
  refine ⟨fun g h k hk hh => OMA.Sol109052.euler g h k hk hh, ⟨by decide, by decide, ?_,
    OMA.Sol109052.v4_part⟩, ⟨by decide, by decide, by decide, ?_, OMA.Sol109052.s3_part⟩⟩
  · intro x; obtain ⟨a, b⟩ := x
    exact ⟨a, b, by cases a <;> cases b <;> rfl⟩
  · intro x
    cases x
    · exact ⟨false, 0, rfl⟩
    · exact ⟨false, 1, rfl⟩
    · exact ⟨false, 2, rfl⟩
    · exact ⟨true, 0, rfl⟩
    · exact ⟨true, 1, rfl⟩
    · exact ⟨true, 2, rfl⟩
