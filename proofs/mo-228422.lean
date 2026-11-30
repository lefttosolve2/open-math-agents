import OMAStatements.S_mo_228422
import Mathlib

namespace MO228422

private theorem untwist (u : ℤˣ) (z : Circle) : (z ^ (u : ℤ)) ^ (u : ℤ) = z := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private theorem law (u v : ℤˣ) (x y : Circle) :
    (x ^ (v : ℤ) * y ^ (u : ℤ)) ^ ((u * v : ℤˣ) : ℤ) =
      x ^ (u : ℤ) * y ^ (v : ℤ) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    rcases Int.units_eq_one_or v with rfl | rfl <;> simp [mul_comm]

private theorem converseLaw (u v : ℤˣ) (x y : Circle) :
    (x * y) ^ ((u * v : ℤˣ) : ℤ) =
      (x ^ (u : ℤ)) ^ (v : ℤ) * (y ^ (v : ℤ)) ^ (u : ℤ) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    rcases Int.units_eq_one_or v with rfl | rfl <;> simp [mul_comm]

end MO228422

theorem OMA.solution : type_of% @OMA.S_mo_228422.main := by
  intro G _ _ α χ
  constructor
  · rintro ⟨hn, _, hm⟩
    let ρ : G →* Circle :=
      { toFun := fun g => χ g ^ (α g : ℤ)
        map_one' := by simp [hn]
        map_mul' := by
          intro g h
          rw [hm, map_mul]
          exact MO228422.law _ _ _ _ }
    refine ⟨ρ, fun g => (MO228422.untwist (α g) (χ g)).symm, ?_⟩
    intro σ hs
    apply MonoidHom.ext
    intro g
    change σ g = χ g ^ (α g : ℤ)
    rw [hs g, MO228422.untwist]
  · rintro ⟨ρ, hp, _⟩
    refine ⟨by simp [hp], ?_, ?_⟩
    · intro g h
      simp only [hp, map_mul, mul_comm]
    · intro g h
      simp only [hp, map_mul]
      exact MO228422.converseLaw _ _ _ _
