import OMAStatements.S_mo_109052
import Mathlib.Tactic.Ring

-- Crux: ∀ (f : Int → Bool × Bool),
--   (∀ m n : Int, f (m + n) = v4Mul (f m) (f n)) →
--   ∀ n : Int, f n = f (n % 2)

open OMA.S_mo_109052

private theorem v4_square (x : Bool × Bool) :
    v4Mul x x = (false, false) := by
  obtain ⟨a, b⟩ := x
  cases a <;> cases b <;> rfl

private theorem v4_identity (x : Bool × Bool) :
    v4Mul (false, false) x = x := by
  obtain ⟨a, b⟩ := x
  cases a <;> cases b <;> rfl

private theorem v4_parity (f : Int → Bool × Bool)
    (map_add : ∀ m n : Int, f (m + n) = v4Mul (f m) (f n))
    (n : Int) : f n = f (n % 2) := by
  calc
    f n = f (n / 2 + n / 2 + n % 2) := congrArg f (by omega)
    _ = f (n % 2) := by
      simp only [map_add (n / 2 + n / 2) (n % 2), map_add (n / 2) (n / 2),
        v4_square, v4_identity]

private theorem v4_not_surjective (f : Int → Bool × Bool)
    (map_add : ∀ m n : Int, f (m + n) = v4Mul (f m) (f n)) :
    ¬ ∀ y : Bool × Bool, ∃ n : Int, f n = y := by
  intro surjective
  have map_zero : f 0 = (false, false) :=
    (map_add 0 0).trans (v4_square (f 0))
  have image (n : Int) : f n = (false, false) ∨ f n = f 1 := by
    rw [v4_parity f map_add n]
    have remainder : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases remainder with even | odd
    · exact Or.inl ((congrArg f even).trans map_zero)
    · exact Or.inr (congrArg f odd)
  obtain ⟨m, hm⟩ := surjective (true, false)
  obtain ⟨n, hn⟩ := surjective (false, true)
  have hm_one : f m = f 1 := (image m).resolve_left (by rw [hm]; decide)
  have hn_one : f n = f 1 := (image n).resolve_left (by rw [hn]; decide)
  have equal : (true, false) = (false, true) :=
    (hm.symm.trans hm_one).trans (hn.symm.trans hn_one).symm
  exact (by decide : (true, false) ≠ (false, true)) equal

private theorem genus_formula (g h k : Nat) (_ : 1 ≤ k) (hh : 1 ≤ h) :
    eulerChar g = (k : Int) * eulerChar h ↔ g = 1 + k * (h - 1) := by
  have cast_genus :
      ((1 + k * (h - 1) : Nat) : Int) = 1 + (k : Int) * ((h : Int) - 1) := by
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_sub hh]
  have difference :
      eulerChar g - (k : Int) * eulerChar h =
        2 * (((1 + k * (h - 1) : Nat) : Int) - (g : Int)) := by
    rw [cast_genus, eulerChar, eulerChar]
    ring
  have equivalence :
      eulerChar g = (k : Int) * eulerChar h ↔ (g : Int) = (1 + k * (h - 1) : Nat) := by
    constructor <;> omega
  simpa only [Int.ofNat_inj] using equivalence

theorem OMA.solution : type_of% @OMA.S_mo_109052.main := by
  refine ⟨genus_formula, ⟨rfl, by decide, ?_, v4_not_surjective⟩, ?_⟩
  · rintro ⟨a, b⟩
    exact ⟨a, b, by cases a <;> cases b <;> rfl⟩
  · have noncommuting : s3Mul S3.s S3.r ≠ s3Mul S3.r S3.s := by decide
    refine ⟨rfl, by decide, noncommuting, ?_, ?_⟩
    · intro x
      cases x
      · exact ⟨false, 0, rfl⟩
      · exact ⟨false, 1, rfl⟩
      · exact ⟨false, 2, rfl⟩
      · exact ⟨true, 0, rfl⟩
      · exact ⟨true, 1, rfl⟩
      · exact ⟨true, 2, rfl⟩
    · intro f map_add surjective
      obtain ⟨m, hm⟩ := surjective S3.s
      obtain ⟨n, hn⟩ := surjective S3.r
      apply noncommuting
      calc
        s3Mul S3.s S3.r = f (m + n) := by rw [map_add, hm, hn]
        _ = f (n + m) := congrArg f (add_comm m n)
        _ = s3Mul S3.r S3.s := by rw [map_add, hn, hm]
