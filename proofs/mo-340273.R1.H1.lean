import OMAReductions.R_mo_340273_R1

/-!
Cubes mod 9 force the same sign on all three residues mod 3.
Expand one digit further to fix the trace mod 9. For 148,
the option of two even summands is ruled out mod 8.
-/

namespace GuyD5

private theorem ternary (u : ℤ) :
    (u%3 = 0 ∧ u^3 % 9 = 0) ∨
    (u%3 = 1 ∧ u^3 % 9 = 1 ∧ u^3 % 27 = (3*u-2)%27) ∨
    (u%3 = 2 ∧ u^3 % 9 = 8 ∧ u^3 % 27 = (3*u+2)%27) := by
  rcases (show u%3 = 0 ∨ u%3 = 1 ∨ u%3 = 2 by omega) with h|h|h
  · left
    refine ⟨h,?_⟩
    obtain ⟨t,ht⟩ : ∃ t : ℤ, u=3*t := ⟨u/3,by omega⟩
    have p : u^3 = 27*t^3 := by rw [ht];ring
    omega
  · right; left
    obtain ⟨t,ht⟩ : ∃ t : ℤ, u=3*t+1 := ⟨u/3,by omega⟩
    have p : u^3 = 3*u-2+27*(t^3+t^2) := by rw [ht];ring
    omega
  · right; right
    obtain ⟨t,ht⟩ : ∃ t : ℤ, u=3*t-1 := ⟨u/3+1,by omega⟩
    have p : u^3 = 3*u+2+27*(t^3-t^2) := by rw [ht];ring
    omega

private theorem binary (u : ℤ) :
    (u%2=0 ∧ u^3 % 8 = 0) ∨ (u%2=1 ∧ u^3 % 8 = u%8) := by
  have m : u^3 % 8 = (u%8)^3 % 8 :=
    (show Int.ModEq 8 u (u%8) from (Int.mod_modEq _ _).symm).pow 3
  rw [show u%2=(u%8)%2 by omega,m]
  have l : 0 ≤ u%8 := by omega
  have r : u%8 ≤ 7 := by omega
  interval_cases u%8 <;> decide

end GuyD5

open GuyD5

theorem OMA.solution : OMA.R_mo_340273_R1.H1 := by
  intro k x y z hk h
  have tx := ternary x
  have ty := ternary y
  have tz := ternary z
  have bx := binary x
  have by' := binary y
  have bz := binary z
  rcases hk with rfl|rfl
  · have t : x%3=1 ∧ y%3=1 ∧ (x+y+2*z)%9=7 := by
      clear bx by' bz
      omega
    have b : (x+y+2*z)%4=0 := by clear tx ty tz; omega
    norm_num;omega
  · have t : x%3=2 ∧ y%3=2 ∧ (x+y+2*z)%9=5 := by
      clear bx by' bz
      omega
    have b : (x+y)%2=1 := by clear tx ty tz; omega
    norm_num;omega
