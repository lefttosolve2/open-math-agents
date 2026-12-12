import OMAReductions.R_oeis_a002383_R1

-- Reduction oeis-a002383.R1.H2.R2 of step oeis-a002383.R1.H2
-- Credit: @rdrd111

namespace OMA.R_oeis_a002383_R1_H2_R2

/-!
For q = 2r - 1 the two equations force c > b². Write t = c - b²
and g = r - 1. Two inequalities for powers give g*t ≥ b+2 and,
for b ≥ 3, the opposite strict bound. A direct comparison handles b=2.
Neither the exclusion nor the estimates on the bases require primality.
-/

theorem upper (w t n : Nat) :
    (w+t)^(n+2) + t^2*(w+t)^n ≤ w^(n+2) + (n+2)*t*(w+t)^(n+1) := by
  induction n with
  | zero =>
    simp only [Nat.zero_add, Nat.pow_zero, Nat.pow_one]
    grind
  | succ n ih =>
    have hh := Nat.mul_le_mul_right (w+t) ih
    have ht := Nat.mul_le_mul_right t (Nat.pow_le_pow_left (Nat.le_add_right w t) (n+2))
    simp only [Nat.pow_succ] at hh ht ⊢
    calc
      _ = ((w+t)^n*(w+t)*(w+t) + t^2*(w+t)^n)*(w+t) := by grind
      _ ≤ _ := hh
      _ = w^n*w*w*t + (w^n*w*w*w + (n+2)*t*((w+t)^n*(w+t))*(w+t)) := by grind
      _ ≤ _ := Nat.add_le_add_right ht _
      _ = _ := by grind

theorem lower (w t n : Nat) :
    (8*w^2+8*((n+4)*t)*w+3*((n+4)*t)^2)*w^(n+2) ≤ 8*(w+t)^(n+4) := by
  induction n with
  | zero =>
    simp only [Nat.zero_add]
    have h : 8*(w+t)^4 =
        (8*w^2+8*(4*t)*w+3*(4*t)^2)*w^2 + (32*w*t^3+8*t^4) := by grind
    omega
  | succ n ih =>
    have hh := Nat.mul_le_mul_right (w+t) ih
    rw [show n.succ+2 = (n+2)+1 from rfl, show n.succ+4 = (n+4)+1 from rfl]
    rw [Nat.pow_succ w (n+2), Nat.pow_succ (w+t) (n+4)]
    calc
      _ ≤ _ := Nat.le_add_right _ (t^2*((2*n+5)*w+3*(n+4)^2*t)*w^(n+2))
      _ = (8*w^2+8*((n+4)*t)*w+3*((n+4)*t)^2)*w^(n+2)*(w+t) := by grind
      _ ≤ _ := hh
      _ = _ := by grind

theorem first_gap (v y t n u : Nat) (vy : v=y+1) (hu : u=v^2+(t+1))
    (hv : 2 ≤ v)
    (he : u*y*u^(n+4) + (u+v) = (u*y+(u+v))*(v^2)^(n+4)) :
    v+2 ≤ (n+4)*(t+1) := by
  let C := u*y
  let D := u+v
  let X := u^(n+2)
  have hc : C+D = v*(u+1) := by unfold C D; rw [vy]; grind
  have hh : u^(n+4) + (t+1)^2*X ≤ (v^2)^(n+4) + (n+4)*(t+1)*(X*u) := by
    have H := upper (v^2) (t+1) (n+2)
    rw [← hu] at H
    rw [Nat.pow_succ u (n+2)] at H
    exact H
  have pow : u^(n+4) = X*u^2 := Nat.pow_add u (n+2) 2
  have hX : 1 < X := by
    have uu : 1 < u := by have := Nat.pow_le_pow_left hv 2; omega
    exact Nat.lt_of_lt_of_le uu (by
      simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by omega : 0 < u) (by omega : 1 ≤ n+2))
  have gap : D*u^2+(C+D)*(t+1)^2 =
      (C+D)*(v+1)*u + D + (u*(u+1)*t + v*(u+1)*(t^2+2*t)) := by
    rw [hc]
    unfold D
    rw [hu]
    grind
  apply Classical.byContradiction
  intro h
  have small : (n+4)*(t+1) ≤ v+1 := by omega
  have upperBound : (C+D)*(u^(n+4)+(t+1)^2*X) ≤
      C*u^(n+4)+D+(C+D)*((v+1)*(X*u)) := by
    have hh' := Nat.mul_le_mul_left (C+D) (Nat.le_trans hh
      (Nat.add_le_add_left (Nat.mul_le_mul_right (X*u) small) _))
    rw [Nat.mul_add (C+D) ((v^2)^(n+4)), ← show C*u^(n+4)+D =
        (C+D)*(v^2)^(n+4) from he] at hh'
    exact hh'
  have large : (C+D)*(u^(n+4)+(t+1)^2*X) =
      C*u^(n+4)+(C+D)*((v+1)*(X*u))+D*X+(u*(u+1)*t + v*(u+1)*(t^2+2*t))*X := by
    rw [pow]
    calc
      _ = C*(X*u^2) + (D*u^2+(C+D)*(t+1)^2)*X := by grind
      _ = _ := by rw [gap]; grind
  have final : D*1 < D*X := Nat.mul_lt_mul_of_pos_left hX (by unfold D; omega)
  rw [Nat.mul_one] at final
  omega

theorem second_gap (v y t n u : Nat) (vy : v=y+1) (hu : u=v^2+(t+1))
    (hv : 3 ≤ v)
    (he : u*y*u^(n+4) + (u+v) = (u*y+(u+v))*(v^2)^(n+4))
    (hgt : v+2 ≤ (n+4)*(t+1)) : False := by
  let C := u*y
  let D := u+v
  let w := v^2
  let m := (n+4)*(t+1)
  have gap : 8*(C+D)*w^2 ≤ C*(8*w^2+8*(v+2)*w+3*(v+2)^2) := by
    unfold C D w
    obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hv
    have hy : y=2+z := by omega
    rw [hu,hz,hy]
    calc
      _ ≤ _ := Nat.le_add_right _ ((3+z)^2*(3*z^3+20*z^2+39*z+6)+
        (t+1)*(11*z^3+92*z^2+255*z+222))
      _ = _ := by grind
  have inc : 8*w^2+8*(v+2)*w+3*(v+2)^2 ≤ 8*w^2+8*m*w+3*m^2 :=
    Nat.add_le_add (Nat.add_le_add_left
      (Nat.mul_le_mul_right w (Nat.mul_le_mul_left 8 hgt)) _)
      (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hgt 2))
  have base : (8*w^2+8*m*w+3*m^2)*w^(n+2) ≤ 8*u^(n+4) := by
    rw [hu]
    exact lower (v^2) (t+1) n
  have h : 8*(C+D)*w^(n+4) ≤ 8*(C*u^(n+4)) := by
    calc
      _ = 8*(C+D)*w^2*w^(n+2) := by rw [Nat.pow_add w (n+2) 2]; grind
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_trans gap (Nat.mul_le_mul_left C inc))
      _ = C*((8*w^2+8*m*w+3*m^2)*w^(n+2)) := by grind
      _ ≤ _ := Nat.mul_le_mul_left C base
      _ = _ := by grind
  have he' : C*u^(n+4)+D = (C+D)*w^(n+4) := he
  rw [Nat.mul_assoc, ← he'] at h
  have : 0 < D := by unfold D; omega
  omega

set_option maxRecDepth 4096 in
theorem noDoubleDegree (g v u : Nat) (hg : 4 ≤ g) (hv : 2 ≤ v) (hu : 2 ≤ u) :
    (u^(g+1)+1)*(v-1) ≠ (v^(2*g+1)-1)*(u+1) := by
  intro h
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hg
  rw [Nat.add_comm] at hn
  subst g
  let y := v-1
  have vy : v=y+1 := by unfold y; omega
  have hvp : 0 < v^(2*(n+4)+1) := Nat.pow_pos (by omega)
  have he : u*y*u^(n+4)+(u+v) = (u*y+(u+v))*(v^2)^(n+4) := by
    have H := congrArg (fun z : Nat => z + 1*(u+1)) h
    change (u^(n+4+1)+1)*y + 1*(u+1) = _ at H
    rw [← Nat.add_mul, Nat.sub_add_cancel hvp, Nat.pow_succ u, Nat.pow_succ v, Nat.pow_mul] at H
    rw [vy] at H ⊢
    grind
  have hw : 1 < (v^2)^(n+4) := by
    have ht := Nat.pow_lt_pow_left (by omega : 1 < v) (by decide : 2 ≠ 0)
    rw [Nat.one_pow] at ht
    simpa only [Nat.one_pow] using Nat.pow_lt_pow_left ht (by omega : n+4 ≠ 0)
  have hu' : v^2 < u := by
    apply Classical.byContradiction
    intro hn
    have h1 := Nat.mul_le_mul_left (u*y) (Nat.pow_le_pow_left (by omega : u ≤ v^2) (n+4))
    have h2 := Nat.mul_lt_mul_of_pos_left hw (by omega : 0 < u+v)
    rw [Nat.mul_one] at h2
    rw [Nat.add_mul] at he
    omega
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hu'
  have ht' : u = v^2+(t+1) := by omega
  by_cases hv3 : 3 ≤ v
  · exact second_gap v y t n u vy ht' hv3 he (first_gap v y t n u vy ht' hv he)
  · have v2 : v=2 := by omega
    have y1 : y=1 := by omega
    rw [v2, y1, Nat.mul_one] at he
    have u5 : 5 ≤ u := by rw [v2] at hu'; omega
    have hsmall : (u+(u+2))*(2^2)^(n+4) ≤ u*u^(n+4) := by
      have h4 : (u+(u+2))*(2^2)^4 ≤ u*u^4 := by
        have h5 := Nat.mul_le_mul_left u (Nat.pow_le_pow_left u5 4)
        exact Nat.le_trans (show (u+(u+2))*256 ≤ u*625 by omega) h5
      rw [Nat.pow_add, Nat.pow_add u, Nat.mul_comm ((2^2)^n), Nat.mul_comm (u^n),
          ← Nat.mul_assoc, ← Nat.mul_assoc u]
      exact Nat.mul_le_mul h4 (Nat.pow_le_pow_left (by omega : 2^2 ≤ u) n)
    omega

/-- Input the two cleared geometric sums, in the notation of R1.H2. -/
theorem h2_double {p b c q r : Nat} (hb : 2 ≤ b) (hc : 2 ≤ c) (hr : 5 ≤ r)
    (hq : q+1 = 2*r) (hpos : p*(b-1)+1 = b^q) (hneg : p*(c+1) = c^r+1) : False := by
  apply noDoubleDegree (r-1) b c (by omega) hb hc
  rw [Nat.sub_add_cancel (by omega : 1 ≤ r), show 2*(r-1)+1 = q by omega,
      ← hneg, ← hpos, Nat.add_sub_cancel]
  grind


/-- The power comparison confines the smaller-exponent base to one
of two disjoint intervals, with the transition removed above. -/
theorem region {p b c q r : Nat} (hb : 2 ≤ b) (hc : 2 ≤ c) (hr : 5 ≤ r)
    (hlt : r < q) (oddq : ∃ j : Nat, q = 2*j+1)
    (hpos : p*(b-1)+1 = b^q) (hneg : p*(c+1) = c^r+1) :
    b^(q-1) < p ∧ p < c^(r-1) ∧ c^(r-1) < 3*b^(q-1) ∧
    ((q+3 ≤ 2*r ∧ b < c ∧ c < b^2) ∨ (2*r+1 ≤ q ∧ b^2 < c)) := by
  let L := b^(q-1)
  let Z := c^(r-1)
  have L1 : 1 < L := by
    simpa only [Nat.one_pow] using Nat.pow_lt_pow_left (by omega : 1 < b) (by omega : q-1 ≠ 0)
  have bp : p*(b-1)+1 = L*(b-1)+L := by
    rw [hpos]
    unfold L
    calc
      _ = b^(q-1)*b := by rw [← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ q)]
      _ = _ := by rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ b)]
  have lp : L < p := Nat.lt_of_mul_lt_mul_right (show L*(b-1)<p*(b-1) by omega)
  have pl : p < 2*L := by
    have := Nat.mul_le_mul_left L (show 1 ≤ b-1 by omega)
    rw [Nat.mul_one] at this
    refine Nat.lt_of_mul_lt_mul_right (show p*(b-1) < 2*L*(b-1) from ?_)
    rw [Nat.mul_assoc]
    omega
  have cz : p*c+p = Z*c+1 := by
    rw [← Nat.mul_succ,hneg]
    unfold Z
    rw [← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ r)]
  have pz : p < Z := Nat.lt_of_mul_lt_mul_right (show p*c<Z*c by omega)
  have zl : Z < 3*L := by
    have := Nat.mul_le_mul_left (Z-p) hc
    rw [Nat.sub_mul, Nat.sub_mul] at this
    have := Nat.mul_le_mul_right 2 pz
    omega
  refine ⟨lp,pz,zl,?_⟩
  have hne : q+1 ≠ 2*r := fun eq => h2_double hb hc hr eq hpos hneg
  obtain ⟨j,hj⟩ := oddq
  have bpos : 0 < b := by omega
  have lz : b^(q-1) < c^(r-1) := Nat.lt_trans lp pz
  by_cases side : q+1 < 2*r
  · have hs : q+3 ≤ 2*r := by omega
    have bc : b < c := (Nat.pow_lt_pow_iff_left (by omega : r-1 ≠ 0)).mp
      (Nat.lt_of_le_of_lt (Nat.pow_le_pow_right bpos (by omega : r-1 ≤ q-1)) lz)
    have hbig : 3*L ≤ (b^2)^(r-1) := by
      calc
        3*L ≤ b^2*L := Nat.mul_le_mul_right _ (by have := Nat.pow_le_pow_left hb 2; omega)
        _ = b^(2+(q-1)) := (Nat.pow_add b 2 (q-1)).symm
        _ ≤ b^(2*(r-1)) := Nat.pow_le_pow_right bpos (by omega)
        _ = _ := Nat.pow_mul b 2 (r-1)
    exact Or.inl ⟨hs,bc,(Nat.pow_lt_pow_iff_left (by omega : r-1 ≠ 0)).mp
      (Nat.lt_of_lt_of_le zl hbig)⟩
  · have hsmall : (b^2)^(r-1) ≤ b^(q-1) := by
      rw [← Nat.pow_mul]
      exact Nat.pow_le_pow_right bpos (by omega)
    exact Or.inr ⟨by omega,(Nat.pow_lt_pow_iff_left (by omega : r-1 ≠ 0)).mp
      (Nat.lt_of_le_of_lt hsmall lz)⟩

/-- Below the transition, the second base is strictly between b and b². -/
def H1 : Prop :=
  ∀ p b c q r : ℕ, Nat.Prime p → 2 ≤ b → b < c → c < b^2 →
    Nat.Prime q → Nat.Prime r → 5 ≤ r → r < q → q+3 ≤ 2*r →
    b^(q-1) < p → p < c^(r-1) → c^(r-1) < 3*b^(q-1) →
    p*(b-1)+1 = b^q → p*(c+1) = c^r+1 → ∃ k : ℕ, p = k^2+k+1

/-- Above the transition, the second base is strictly greater than b². -/
def H2 : Prop :=
  ∀ p b c q r : ℕ, Nat.Prime p → 2 ≤ b → b^2 < c →
    Nat.Prime q → Nat.Prime r → 5 ≤ r → 2*r+1 ≤ q →
    b^(q-1) < p → p < c^(r-1) → c^(r-1) < 3*b^(q-1) →
    p*(b-1)+1 = b^q → p*(c+1) = c^r+1 → ∃ k : ℕ, p = k^2+k+1

theorem main : H1 → H2 → OMA.R_oeis_a002383_R1.H2 := by
  intro small large p b c q r hp hb hc hq hr _ hr5 hlt hsum hneg
  have hpos : p*(b-1)+1 = b^q := by
    have H := geom_sum_mul_add (b-1) q
    simp only [Nat.sub_add_cancel (by omega : 1 ≤ b)] at H
    rw [← hsum]
    exact H
  obtain ⟨j,hj⟩ := Nat.Prime.odd_of_ne_two hq (by omega)
  obtain ⟨lp,pz,zl,sides⟩ := region hb hc hr5 hlt ⟨j,by omega⟩ hpos hneg
  rcases sides with ⟨hlo,hbc,hcb⟩ | ⟨hhi,hcb⟩
  · exact small p b c q r hp hb hbc hcb hq hr hr5 hlt hlo lp pz zl hpos hneg
  · exact large p b c q r hp hb hcb hq hr hr5 hhi lp pz zl hpos hneg

end OMA.R_oeis_a002383_R1_H2_R2
