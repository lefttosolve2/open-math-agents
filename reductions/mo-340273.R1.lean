import OMAStatements.S_mo_340273

/-!
# Guy D5: a one-parameter divisor search for each remaining value

Use A = x+y+2z, D = x+y, s = x-y. The cubic is linear in s²:
  4k - A³ = 3D (s² - A (A-D)).
H1 restricts A, D and s by the original cubic. For each allowed A,
H2 and H3 ask for a signed divisor 3D of a nonzero number and a
square test. The derivation below also proves necessity.
-/

namespace OMA.R_mo_340273_R1

def H1 : Prop :=
  ∀ k x y z : ℤ, (k = 148 ∨ k = 671) → x^3+y^3+2*z^3 = k →
    (x+y+2*z) % (if k = 148 then 36 else 18) = (if k = 148 then 16 else 5) ∧
    (x+y) % 6 = (if k = 148 then 2 else 1) ∧
    (x-y) % 6 = (if k = 148 then 0 else 3)

def H2 : Prop :=
  ∃ A D s : ℤ, A % 36 = 16 ∧ D % 6 = 2 ∧ s % 6 = 0 ∧
    4*148 - A^3 ≠ 0 ∧ 3*D ∣ 4*148 - A^3 ∧
    s^2 = A*(A-D) + (4*148 - A^3)/(3*D)

def H3 : Prop :=
  ∃ A D s : ℤ, A % 18 = 5 ∧ D % 6 = 1 ∧ s % 6 = 3 ∧
    4*671 - A^3 ≠ 0 ∧ 3*D ∣ 4*671 - A^3 ∧
    s^2 = A*(A-D) + (4*671 - A^3)/(3*D)

private theorem transform (x y z : ℤ) :
    4*(x^3+y^3+2*z^3) - (x+y+2*z)^3 =
      3*(x+y)*((x-y)^2 - (x+y+2*z)*((x+y+2*z)-(x+y))) := by ring

private theorem fromTest (k A D s : ℤ) (ha : A%2 = D%2) (hs : D%2 = s%2)
    (hd : 3*D ∣ 4*k - A^3) (he : s^2 = A*(A-D) + (4*k - A^3)/(3*D)) :
    ∃ x y z : ℤ, x^3+y^3+2*z^3 = k := by
  let x := (D+s)/2
  let y := (D-s)/2
  let z := (A-D)/2
  refine ⟨x,y,z,?_⟩
  have h := transform x y z
  rw [show x+y+2*z=A by omega, show x+y=D by omega,show x-y=s by omega,he,
    add_sub_cancel_left,Int.mul_ediv_cancel' hd] at h
  linarith

theorem equivalence (loc : H1) : (type_of% @OMA.S_mo_340273.main) ↔ H2 ∧ H3 := by
  constructor
  · rintro ⟨⟨x,y,z,h⟩,⟨u,v,w,g⟩⟩
    have necessary (k a b c : ℤ) (hk : k = 148 ∨ k = 671) (he : a^3+b^3+2*c^3 = k) :
        let A := a+b+2*c
        let D := a+b
        4*k-A^3 ≠ 0 ∧ 3*D ∣ 4*k-A^3 ∧ (a-b)^2 = A*(A-D)+(4*k-A^3)/(3*D) := by
      have id := transform a b c
      rw [he] at id
      have hm := loc k a b c hk he
      have nz : 3*(a+b) ≠ 0 := by rcases hk with rfl|rfl <;> norm_num at hm <;> omega
      refine ⟨?_, ⟨_,id⟩, ?_⟩
      · have cube (t : ℤ) : t^3 % 9 = 0 ∨ t^3 % 9 = 1 ∨ t^3 % 9 = 8 := by
          have e : t = 3*(t/3)+t%3 := by omega
          have heq : t^3 % 9 = (t%3)^3 % 9 := by
            have h : t^3 = (t%3)^3 + (3*(t/3)^3 + 3*(t/3)^2*(t%3)+(t/3)*(t%3)^2)*9 := by
              conv => lhs; rw [e]
              ring
            rw [h, Int.add_mul_emod_self_right]
          rw [heq]
          have l : 0 ≤ t%3 := by omega
          have u : t%3 ≤ 2 := by omega
          interval_cases t%3 <;> decide
        have := cube (a+b+2*c)
        rcases hk with rfl|rfl <;> dsimp <;> omega
      · rw [id, Int.mul_ediv_cancel_left _ nz]
        ring
    constructor
    · have hh := loc 148 x y z (Or.inl rfl) h
      exact ⟨_,_,_,hh.1,hh.2.1,hh.2.2,necessary _ _ _ _ (Or.inl rfl) h⟩
    · have hh := loc 671 u v w (Or.inr rfl) g
      exact ⟨_,_,_,hh.1,hh.2.1,hh.2.2,necessary _ _ _ _ (Or.inr rfl) g⟩
  · rintro ⟨⟨A,D,s,h,j,l,_,hd,he⟩,⟨B,E,t,h',j',l',_,hd',he'⟩⟩
    exact ⟨fromTest 148 A D s (by omega) (by omega) hd he,
      fromTest 671 B E t (by omega) (by omega) hd' he'⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_340273.main := by
  intro loc a b
  exact (equivalence loc).mpr ⟨a,b⟩

end OMA.R_mo_340273_R1
