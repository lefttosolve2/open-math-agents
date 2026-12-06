import OMAReductions.R_oeis_a087665_R2_H2_R1

-- Credit: @rongou

/-!
The numerator over denominator four evolves by a product and an integer
division. To follow k steps, only k+1 base-four digits are needed. The
certificate tests a progression using its common low digits and splits it
into four progressions when those digits do not yet force a hit. A singleton
can be evaluated at the full precision needed for forty steps.

The two verified ranges are all numerators from 8 through 100000000 and
the progression 45 modulo 144 through 1000000000.
-/

namespace QuarterCertificate

abbrev quarterStep (a : ℕ) := a * (a / 4)

/-- Inspect at most fuel transitions, retaining only the base-four digits
needed by the remaining divisions. -/
def hits : ℕ → ℕ → Bool
  | 0, a => a % 4 == 0
  | k+1, a => a % 4 == 0 || hits k (quarterStep a % 4^(k+1))

theorem step_congr (m : ℕ) {x y : ℕ} (h : x ≡ y [MOD 4*m]) :
    quarterStep x ≡ quarterStep y [MOD m] := by
  apply (h.of_dvd (dvd_mul_left _ _)).mul
  change x / 4 % m = y / 4 % m
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self]
  exact congrArg (· / 4) h

theorem hits_sound (k a n : ℕ) (hm : n ≡ a [MOD 4^(k+1)]) (h : hits k a = true) :
    ∃ j ≤ k, 4 ∣ quarterStep^[j] n := by
  have hr : n % 4 = a % 4 := hm.of_dvd (dvd_pow_self 4 (by omega))
  induction k generalizing n a with
  | zero =>
    simp only [hits, beq_iff_eq] at h
    exact ⟨0, le_rfl, Nat.dvd_of_mod_eq_zero (hr.trans h)⟩
  | succ k ih =>
    simp only [hits, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with z | more
    · exact ⟨0, Nat.zero_le _, Nat.dvd_of_mod_eq_zero (hr.trans z)⟩
    · have hs : quarterStep n ≡ quarterStep a [MOD 4^(k+1)] :=
        step_congr _ (by simpa only [pow_succ' 4 (k+1)] using hm)
      have hs' : quarterStep n ≡ quarterStep a % 4^(k+1) [MOD 4^(k+1)] :=
        hs.trans (Nat.mod_modEq _ _).symm
      obtain ⟨j, hj, he⟩ := ih _ _ hs' more (hs'.of_dvd (dvd_pow_self 4 (by omega)))
      exact ⟨j + 1, by omega, by simpa only [Function.iterate_succ_apply] using he⟩

/-- An entire progression is discharged when its shared low digits force a
hit. Split the progression in four only when these digits are insufficient.
A singleton is checked with extra precision. -/
def cover (limit coeff : ℕ) : (fuel d a : ℕ) → Bool
  | 0, d, a =>
      if limit < a then true else if limit < a + coeff*4^(d+1) then hits 40 a else false
  | fuel+1, d, a =>
      if limit < a then true else if hits d a then true
      else if limit < a + coeff*4^(d+1) then hits 40 a
      else
        let s := coeff*4^(d+1)
        cover limit coeff fuel (d+1) a && cover limit coeff fuel (d+1) (a+s) &&
          cover limit coeff fuel (d+1) (a+2*s) && cover limit coeff fuel (d+1) (a+3*s)

private theorem singleton_hit {limit coeff d a t : ℕ} (bound : a+coeff*4^(d+1)*t ≤ limit)
    (last : limit < a+coeff*4^(d+1)) (hit : hits 40 a = true) :
    ∃ j ≤ 40, 4 ∣ quarterStep^[j] (a+coeff*4^(d+1)*t) := by
  have zero : t = 0 := by
    by_contra! hp
    have := Nat.mul_le_mul_left (coeff*4^(d+1)) (show 1 ≤ t by omega)
    omega
  subst t
  obtain ⟨j, hjle, hj⟩ := hits_sound 40 a a (Nat.ModEq.refl _) hit
  exact ⟨j, hjle, by simpa using hj⟩

theorem cover_sound (limit coeff fuel d a t : ℕ) (bound : a + coeff*4^(d+1)*t ≤ limit)
    (depth : d+fuel ≤ 40) (h : cover limit coeff fuel d a = true) :
    ∃ j ≤ 40, 4 ∣ quarterStep^[j] (a + coeff*4^(d+1)*t) := by
  induction fuel generalizing d a t with
  | zero =>
    simp only [cover, if_neg (show ¬ limit < a by omega)] at h
    split at h
    · exact singleton_hit bound (by assumption) h
    · contradiction
  | succ fuel ih =>
    let s := coeff*4^(d+1)
    simp only [cover, if_neg (show ¬ limit < a by omega)] at h
    split at h
    · rename_i hit
      have hm : a + coeff*4^(d+1)*t ≡ a [MOD 4^(d+1)] := by
        change (a+coeff*4^(d+1)*t) % 4^(d+1) = a % 4^(d+1)
        rw [show a+coeff*4^(d+1)*t = a+(coeff*t)*4^(d+1) by ring, Nat.add_mul_mod_self_right]
      obtain ⟨j, hjle, hj⟩ := hits_sound d a _ hm hit
      exact ⟨j, by omega, hj⟩
    · split at h
      · exact singleton_hit bound (by assumption) h
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨⟨h0,h1⟩, h2⟩, h3⟩ := h
        have child (r : ℕ) (hr : t % 4 = r)
            (ok : cover limit coeff fuel (d+1) (a+r*s) = true) :
            ∃ j ≤ 40, 4 ∣ quarterStep^[j] (a + coeff*4^(d+1)*t) := by
          have eqn : a+r*s+coeff*4^(d+1+1)*(t/4) = a+s*t := by
            have hd := Nat.div_add_mod t 4
            rw [hr] at hd
            change a+r*s+coeff*4^((d+1)+1)*(t/4) = a+s*t
            rw [pow_succ]
            dsimp [s]
            conv_rhs => rw [← hd]
            ring
          have goal := ih (d+1) (a+r*s) (t/4) (eqn ▸ bound) (by omega) ok
          rwa [eqn] at goal
        have small := Nat.mod_lt t (by decide : 0 < 4)
        rcases (show t%4=0 ∨ t%4=1 ∨ t%4=2 ∨ t%4=3 by omega) with r|r|r|r
        · exact child 0 r (by simpa using h0)
        · exact child 1 r (by simpa [s] using h1)
        · exact child 2 r h2
        · exact child 3 r h3
theorem cover_join {limit coeff fuel d a : ℕ}
    (more : a+coeff*4^(d+1) ≤ limit)
    (h0 : cover limit coeff fuel (d+1) a = true)
    (h1 : cover limit coeff fuel (d+1) (a+coeff*4^(d+1)) = true)
    (h2 : cover limit coeff fuel (d+1) (a+2*(coeff*4^(d+1))) = true)
    (h3 : cover limit coeff fuel (d+1) (a+3*(coeff*4^(d+1))) = true) :
    cover limit coeff (fuel+1) d a = true := by
  simp only [cover, if_neg (show ¬ limit < a by omega), if_neg (by omega : ¬limit < a+coeff*4^(d+1)),
    h0, h1, h2, h3, Bool.and_self, ite_self]

private def allStarts_5_473 : cover 100000000 1 10 5 473 = true := by decide +kernel

private def allStarts_6_2521 : cover 100000000 1 9 6 2521 = true := by decide +kernel

private def allStarts_8_6617 : cover 100000000 1 7 8 6617 = true := by decide +kernel

private def allStarts_8_72153 : cover 100000000 1 7 8 72153 = true := by decide +kernel

private def allStarts_8_137689 : cover 100000000 1 7 8 137689 = true := by decide +kernel

private def allStarts_8_203225 : cover 100000000 1 7 8 203225 = true := by decide +kernel

private def allStarts_7_6617 : cover 100000000 1 8 7 6617 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 7) (d := 7) (a := 6617)
    (by decide) allStarts_8_6617 allStarts_8_72153 allStarts_8_137689 allStarts_8_203225

private def allStarts_7_23001 : cover 100000000 1 8 7 23001 = true := by decide +kernel

private def allStarts_8_39385 : cover 100000000 1 7 8 39385 = true := by decide +kernel

private def allStarts_8_104921 : cover 100000000 1 7 8 104921 = true := by decide +kernel

private def allStarts_8_170457 : cover 100000000 1 7 8 170457 = true := by decide +kernel

private def allStarts_8_235993 : cover 100000000 1 7 8 235993 = true := by decide +kernel

private def allStarts_7_39385 : cover 100000000 1 8 7 39385 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 7) (d := 7) (a := 39385)
    (by decide) allStarts_8_39385 allStarts_8_104921 allStarts_8_170457 allStarts_8_235993

private def allStarts_7_55769 : cover 100000000 1 8 7 55769 = true := by decide +kernel

private def allStarts_6_6617 : cover 100000000 1 9 6 6617 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 8) (d := 6) (a := 6617)
    (by decide) allStarts_7_6617 allStarts_7_23001 allStarts_7_39385 allStarts_7_55769

private def allStarts_6_10713 : cover 100000000 1 9 6 10713 = true := by decide +kernel

private def allStarts_6_14809 : cover 100000000 1 9 6 14809 = true := by decide +kernel

private def allStarts_5_2521 : cover 100000000 1 10 5 2521 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 2521)
    (by decide) allStarts_6_2521 allStarts_6_6617 allStarts_6_10713 allStarts_6_14809

private def allStarts_4_473 : cover 100000000 1 11 4 473 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 10) (d := 4) (a := 473)
    (by decide) allStarts_5_473 (by decide +kernel) allStarts_5_2521 (by decide +kernel)

private def allStarts_3_217 : cover 100000000 1 12 3 217 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 11) (d := 3) (a := 217)
    (by decide) (by decide +kernel) allStarts_4_473 (by decide +kernel) (by decide +kernel)

private def allStarts_2_25 : cover 100000000 1 13 2 25 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 12) (d := 2) (a := 25)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) allStarts_3_217

private def allStarts_1_9 : cover 100000000 1 14 1 9 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 13) (d := 1) (a := 9)
    (by decide) (by decide +kernel) allStarts_2_25 (by decide +kernel) (by decide +kernel)

private def allStarts_4_13 : cover 100000000 1 11 4 13 = true := by decide +kernel

private def allStarts_6_269 : cover 100000000 1 9 6 269 = true := by decide +kernel

private def allStarts_6_4365 : cover 100000000 1 9 6 4365 = true := by decide +kernel

private def allStarts_6_8461 : cover 100000000 1 9 6 8461 = true := by decide +kernel

private def allStarts_5_269 : cover 100000000 1 10 5 269 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 269)
    (by decide) allStarts_6_269 allStarts_6_4365 allStarts_6_8461 (by decide +kernel)

private def allStarts_5_1293 : cover 100000000 1 10 5 1293 = true := by decide +kernel

private def allStarts_6_2317 : cover 100000000 1 9 6 2317 = true := by decide +kernel

private def allStarts_6_10509 : cover 100000000 1 9 6 10509 = true := by decide +kernel

private def allStarts_6_14605 : cover 100000000 1 9 6 14605 = true := by decide +kernel

private def allStarts_5_2317 : cover 100000000 1 10 5 2317 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 2317)
    (by decide) allStarts_6_2317 (by decide +kernel) allStarts_6_10509 allStarts_6_14605

private def allStarts_4_269 : cover 100000000 1 11 4 269 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 10) (d := 4) (a := 269)
    (by decide) allStarts_5_269 allStarts_5_1293 allStarts_5_2317 (by decide +kernel)

private def allStarts_5_781 : cover 100000000 1 10 5 781 = true := by decide +kernel

private def allStarts_6_1805 : cover 100000000 1 9 6 1805 = true := by decide +kernel

private def allStarts_6_5901 : cover 100000000 1 9 6 5901 = true := by decide +kernel

private def allStarts_6_9997 : cover 100000000 1 9 6 9997 = true := by decide +kernel

private def allStarts_5_1805 : cover 100000000 1 10 5 1805 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 1805)
    (by decide) allStarts_6_1805 allStarts_6_5901 allStarts_6_9997 (by decide +kernel)

private def allStarts_6_3853 : cover 100000000 1 9 6 3853 = true := by decide +kernel

private def allStarts_6_7949 : cover 100000000 1 9 6 7949 = true := by decide +kernel

private def allStarts_6_16141 : cover 100000000 1 9 6 16141 = true := by decide +kernel

private def allStarts_5_3853 : cover 100000000 1 10 5 3853 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 3853)
    (by decide) allStarts_6_3853 allStarts_6_7949 (by decide +kernel) allStarts_6_16141

private def allStarts_4_781 : cover 100000000 1 11 4 781 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 10) (d := 4) (a := 781)
    (by decide) allStarts_5_781 allStarts_5_1805 (by decide +kernel) allStarts_5_3853

private def allStarts_3_13 : cover 100000000 1 12 3 13 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 11) (d := 3) (a := 13)
    (by decide) allStarts_4_13 allStarts_4_269 (by decide +kernel) allStarts_4_781

private def allStarts_8_29261 : cover 100000000 1 7 8 29261 = true := by decide +kernel

private def allStarts_8_94797 : cover 100000000 1 7 8 94797 = true := by decide +kernel

private def allStarts_8_160333 : cover 100000000 1 7 8 160333 = true := by decide +kernel

private def allStarts_8_225869 : cover 100000000 1 7 8 225869 = true := by decide +kernel

private def allStarts_7_29261 : cover 100000000 1 8 7 29261 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 7) (d := 7) (a := 29261)
    (by decide) allStarts_8_29261 allStarts_8_94797 allStarts_8_160333 allStarts_8_225869

private def allStarts_7_62029 : cover 100000000 1 8 7 62029 = true := by decide +kernel

private def allStarts_6_12877 : cover 100000000 1 9 6 12877 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 8) (d := 6) (a := 12877)
    (by decide) (by decide +kernel) allStarts_7_29261 (by decide +kernel) allStarts_7_62029

private def allStarts_5_589 : cover 100000000 1 10 5 589 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 589)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) allStarts_6_12877

private def allStarts_4_589 : cover 100000000 1 11 4 589 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 10) (d := 4) (a := 589)
    (by decide) allStarts_5_589 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def allStarts_3_77 : cover 100000000 1 12 3 77 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 11) (d := 3) (a := 77)
    (by decide) (by decide +kernel) (by decide +kernel) allStarts_4_589 (by decide +kernel)

private def allStarts_4_141 : cover 100000000 1 11 4 141 = true := by decide +kernel

private def allStarts_5_397 : cover 100000000 1 10 5 397 = true := by decide +kernel

private def allStarts_6_1421 : cover 100000000 1 9 6 1421 = true := by decide +kernel

private def allStarts_6_5517 : cover 100000000 1 9 6 5517 = true := by decide +kernel

private def allStarts_6_13709 : cover 100000000 1 9 6 13709 = true := by decide +kernel

private def allStarts_5_1421 : cover 100000000 1 10 5 1421 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 1421)
    (by decide) allStarts_6_1421 allStarts_6_5517 (by decide +kernel) allStarts_6_13709

private def allStarts_6_3469 : cover 100000000 1 9 6 3469 = true := by decide +kernel

private def allStarts_6_7565 : cover 100000000 1 9 6 7565 = true := by decide +kernel

private def allStarts_6_11661 : cover 100000000 1 9 6 11661 = true := by decide +kernel

private def allStarts_5_3469 : cover 100000000 1 10 5 3469 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 3469)
    (by decide) allStarts_6_3469 allStarts_6_7565 allStarts_6_11661 (by decide +kernel)

private def allStarts_4_397 : cover 100000000 1 11 4 397 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 10) (d := 4) (a := 397)
    (by decide) allStarts_5_397 allStarts_5_1421 (by decide +kernel) allStarts_5_3469

private def allStarts_6_909 : cover 100000000 1 9 6 909 = true := by decide +kernel

private def allStarts_6_9101 : cover 100000000 1 9 6 9101 = true := by decide +kernel

private def allStarts_6_13197 : cover 100000000 1 9 6 13197 = true := by decide +kernel

private def allStarts_5_909 : cover 100000000 1 10 5 909 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 909)
    (by decide) allStarts_6_909 (by decide +kernel) allStarts_6_9101 allStarts_6_13197

private def allStarts_5_1933 : cover 100000000 1 10 5 1933 = true := by decide +kernel

private def allStarts_6_2957 : cover 100000000 1 9 6 2957 = true := by decide +kernel

private def allStarts_6_11149 : cover 100000000 1 9 6 11149 = true := by decide +kernel

private def allStarts_6_15245 : cover 100000000 1 9 6 15245 = true := by decide +kernel

private def allStarts_5_2957 : cover 100000000 1 10 5 2957 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 2957)
    (by decide) allStarts_6_2957 (by decide +kernel) allStarts_6_11149 allStarts_6_15245

private def allStarts_4_909 : cover 100000000 1 11 4 909 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 10) (d := 4) (a := 909)
    (by decide) allStarts_5_909 allStarts_5_1933 allStarts_5_2957 (by decide +kernel)

private def allStarts_3_141 : cover 100000000 1 12 3 141 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 11) (d := 3) (a := 141)
    (by decide) allStarts_4_141 allStarts_4_397 (by decide +kernel) allStarts_4_909

private def allStarts_2_13 : cover 100000000 1 13 2 13 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 12) (d := 2) (a := 13)
    (by decide) allStarts_3_13 allStarts_3_77 allStarts_3_141 (by decide +kernel)

private def allStarts_6_4637 : cover 100000000 1 9 6 4637 = true := by decide +kernel

private def allStarts_8_12829 : cover 100000000 1 7 8 12829 = true := by decide +kernel

private def allStarts_8_78365 : cover 100000000 1 7 8 78365 = true := by decide +kernel

private def allStarts_8_143901 : cover 100000000 1 7 8 143901 = true := by decide +kernel

private def allStarts_8_209437 : cover 100000000 1 7 8 209437 = true := by decide +kernel

private def allStarts_7_12829 : cover 100000000 1 8 7 12829 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 7) (d := 7) (a := 12829)
    (by decide) allStarts_8_12829 allStarts_8_78365 allStarts_8_143901 allStarts_8_209437

private def allStarts_7_29213 : cover 100000000 1 8 7 29213 = true := by decide +kernel

private def allStarts_7_45597 : cover 100000000 1 8 7 45597 = true := by decide +kernel

private def allStarts_7_61981 : cover 100000000 1 8 7 61981 = true := by decide +kernel

private def allStarts_6_12829 : cover 100000000 1 9 6 12829 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 8) (d := 6) (a := 12829)
    (by decide) allStarts_7_12829 allStarts_7_29213 allStarts_7_45597 allStarts_7_61981

private def allStarts_5_541 : cover 100000000 1 10 5 541 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 541)
    (by decide) (by decide +kernel) allStarts_6_4637 (by decide +kernel) allStarts_6_12829

private def allStarts_4_541 : cover 100000000 1 11 4 541 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 10) (d := 4) (a := 541)
    (by decide) allStarts_5_541 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def allStarts_3_29 : cover 100000000 1 12 3 29 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 11) (d := 3) (a := 29)
    (by decide) (by decide +kernel) (by decide +kernel) allStarts_4_541 (by decide +kernel)

private def allStarts_2_29 : cover 100000000 1 13 2 29 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 12) (d := 2) (a := 29)
    (by decide) allStarts_3_29 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def allStarts_4_45 : cover 100000000 1 11 4 45 = true := by decide +kernel

private def allStarts_6_301 : cover 100000000 1 9 6 301 = true := by decide +kernel

private def allStarts_6_8493 : cover 100000000 1 9 6 8493 = true := by decide +kernel

private def allStarts_6_12589 : cover 100000000 1 9 6 12589 = true := by decide +kernel

private def allStarts_5_301 : cover 100000000 1 10 5 301 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 301)
    (by decide) allStarts_6_301 (by decide +kernel) allStarts_6_8493 allStarts_6_12589

private def allStarts_6_2349 : cover 100000000 1 9 6 2349 = true := by decide +kernel

private def allStarts_6_6445 : cover 100000000 1 9 6 6445 = true := by decide +kernel

private def allStarts_6_14637 : cover 100000000 1 9 6 14637 = true := by decide +kernel

private def allStarts_5_2349 : cover 100000000 1 10 5 2349 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 2349)
    (by decide) allStarts_6_2349 allStarts_6_6445 (by decide +kernel) allStarts_6_14637

private def allStarts_5_3373 : cover 100000000 1 10 5 3373 = true := by decide +kernel

private def allStarts_4_301 : cover 100000000 1 11 4 301 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 10) (d := 4) (a := 301)
    (by decide) allStarts_5_301 (by decide +kernel) allStarts_5_2349 allStarts_5_3373

private def allStarts_5_813 : cover 100000000 1 10 5 813 = true := by decide +kernel

private def allStarts_6_1837 : cover 100000000 1 9 6 1837 = true := by decide +kernel

private def allStarts_6_5933 : cover 100000000 1 9 6 5933 = true := by decide +kernel

private def allStarts_6_10029 : cover 100000000 1 9 6 10029 = true := by decide +kernel

private def allStarts_5_1837 : cover 100000000 1 10 5 1837 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 1837)
    (by decide) allStarts_6_1837 allStarts_6_5933 allStarts_6_10029 (by decide +kernel)

private def allStarts_6_3885 : cover 100000000 1 9 6 3885 = true := by decide +kernel

private def allStarts_6_7981 : cover 100000000 1 9 6 7981 = true := by decide +kernel

private def allStarts_6_16173 : cover 100000000 1 9 6 16173 = true := by decide +kernel

private def allStarts_5_3885 : cover 100000000 1 10 5 3885 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 3885)
    (by decide) allStarts_6_3885 allStarts_6_7981 (by decide +kernel) allStarts_6_16173

private def allStarts_4_813 : cover 100000000 1 11 4 813 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 10) (d := 4) (a := 813)
    (by decide) allStarts_5_813 allStarts_5_1837 (by decide +kernel) allStarts_5_3885

private def allStarts_3_45 : cover 100000000 1 12 3 45 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 11) (d := 3) (a := 45)
    (by decide) allStarts_4_45 allStarts_4_301 (by decide +kernel) allStarts_4_813

private def allStarts_5_173 : cover 100000000 1 10 5 173 = true := by decide +kernel

private def allStarts_6_1197 : cover 100000000 1 9 6 1197 = true := by decide +kernel

private def allStarts_6_9389 : cover 100000000 1 9 6 9389 = true := by decide +kernel

private def allStarts_6_13485 : cover 100000000 1 9 6 13485 = true := by decide +kernel

private def allStarts_5_1197 : cover 100000000 1 10 5 1197 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 1197)
    (by decide) allStarts_6_1197 (by decide +kernel) allStarts_6_9389 allStarts_6_13485

private def allStarts_6_7341 : cover 100000000 1 9 6 7341 = true := by decide +kernel

private def allStarts_6_11437 : cover 100000000 1 9 6 11437 = true := by decide +kernel

private def allStarts_6_15533 : cover 100000000 1 9 6 15533 = true := by decide +kernel

private def allStarts_5_3245 : cover 100000000 1 10 5 3245 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 3245)
    (by decide) (by decide +kernel) allStarts_6_7341 allStarts_6_11437 allStarts_6_15533

private def allStarts_4_173 : cover 100000000 1 11 4 173 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 10) (d := 4) (a := 173)
    (by decide) allStarts_5_173 allStarts_5_1197 (by decide +kernel) allStarts_5_3245

private def allStarts_4_429 : cover 100000000 1 11 4 429 = true := by decide +kernel

private def allStarts_5_685 : cover 100000000 1 10 5 685 = true := by decide +kernel

private def allStarts_6_1709 : cover 100000000 1 9 6 1709 = true := by decide +kernel

private def allStarts_6_5805 : cover 100000000 1 9 6 5805 = true := by decide +kernel

private def allStarts_6_9901 : cover 100000000 1 9 6 9901 = true := by decide +kernel

private def allStarts_5_1709 : cover 100000000 1 10 5 1709 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 1709)
    (by decide) allStarts_6_1709 allStarts_6_5805 allStarts_6_9901 (by decide +kernel)

private def allStarts_6_7853 : cover 100000000 1 9 6 7853 = true := by decide +kernel

private def allStarts_6_11949 : cover 100000000 1 9 6 11949 = true := by decide +kernel

private def allStarts_6_16045 : cover 100000000 1 9 6 16045 = true := by decide +kernel

private def allStarts_5_3757 : cover 100000000 1 10 5 3757 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 3757)
    (by decide) (by decide +kernel) allStarts_6_7853 allStarts_6_11949 allStarts_6_16045

private def allStarts_4_685 : cover 100000000 1 11 4 685 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 10) (d := 4) (a := 685)
    (by decide) allStarts_5_685 allStarts_5_1709 (by decide +kernel) allStarts_5_3757

private def allStarts_3_173 : cover 100000000 1 12 3 173 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 11) (d := 3) (a := 173)
    (by decide) allStarts_4_173 allStarts_4_429 allStarts_4_685 (by decide +kernel)

private def allStarts_7_18157 : cover 100000000 1 8 7 18157 = true := by decide +kernel

private def allStarts_8_50925 : cover 100000000 1 7 8 50925 = true := by decide +kernel

private def allStarts_8_116461 : cover 100000000 1 7 8 116461 = true := by decide +kernel

private def allStarts_8_181997 : cover 100000000 1 7 8 181997 = true := by decide +kernel

private def allStarts_8_247533 : cover 100000000 1 7 8 247533 = true := by decide +kernel

private def allStarts_7_50925 : cover 100000000 1 8 7 50925 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 7) (d := 7) (a := 50925)
    (by decide) allStarts_8_50925 allStarts_8_116461 allStarts_8_181997 allStarts_8_247533

private def allStarts_6_1773 : cover 100000000 1 9 6 1773 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 8) (d := 6) (a := 1773)
    (by decide) (by decide +kernel) allStarts_7_18157 (by decide +kernel) allStarts_7_50925

private def allStarts_5_1773 : cover 100000000 1 10 5 1773 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 1773)
    (by decide) allStarts_6_1773 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def allStarts_4_749 : cover 100000000 1 11 4 749 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 10) (d := 4) (a := 749)
    (by decide) (by decide +kernel) allStarts_5_1773 (by decide +kernel) (by decide +kernel)

private def allStarts_3_237 : cover 100000000 1 12 3 237 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 11) (d := 3) (a := 237)
    (by decide) (by decide +kernel) (by decide +kernel) allStarts_4_749 (by decide +kernel)

private def allStarts_2_45 : cover 100000000 1 13 2 45 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 12) (d := 2) (a := 45)
    (by decide) allStarts_3_45 (by decide +kernel) allStarts_3_173 allStarts_3_237

private def allStarts_1_13 : cover 100000000 1 14 1 13 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 13) (d := 1) (a := 13)
    (by decide) allStarts_2_13 allStarts_2_29 allStarts_2_45 (by decide +kernel)

private def allStarts_7_8149 : cover 100000000 1 8 7 8149 = true := by decide +kernel

private def allStarts_8_24533 : cover 100000000 1 7 8 24533 = true := by decide +kernel

private def allStarts_8_90069 : cover 100000000 1 7 8 90069 = true := by decide +kernel

private def allStarts_8_155605 : cover 100000000 1 7 8 155605 = true := by decide +kernel

private def allStarts_8_221141 : cover 100000000 1 7 8 221141 = true := by decide +kernel

private def allStarts_7_24533 : cover 100000000 1 8 7 24533 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 7) (d := 7) (a := 24533)
    (by decide) allStarts_8_24533 allStarts_8_90069 allStarts_8_155605 allStarts_8_221141

private def allStarts_7_40917 : cover 100000000 1 8 7 40917 = true := by decide +kernel

private def allStarts_7_57301 : cover 100000000 1 8 7 57301 = true := by decide +kernel

private def allStarts_6_8149 : cover 100000000 1 9 6 8149 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 8) (d := 6) (a := 8149)
    (by decide) allStarts_7_8149 allStarts_7_24533 allStarts_7_40917 allStarts_7_57301

private def allStarts_6_16341 : cover 100000000 1 9 6 16341 = true := by decide +kernel

private def allStarts_5_4053 : cover 100000000 1 10 5 4053 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 4053)
    (by decide) (by decide +kernel) allStarts_6_8149 (by decide +kernel) allStarts_6_16341

private def allStarts_4_981 : cover 100000000 1 11 4 981 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 10) (d := 4) (a := 981)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) allStarts_5_4053

private def allStarts_3_213 : cover 100000000 1 12 3 213 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 11) (d := 3) (a := 213)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) allStarts_4_981

private def allStarts_2_21 : cover 100000000 1 13 2 21 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 12) (d := 2) (a := 21)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) allStarts_3_213

private def allStarts_4_37 : cover 100000000 1 11 4 37 = true := by decide +kernel

private def allStarts_6_293 : cover 100000000 1 9 6 293 = true := by decide +kernel

private def allStarts_6_4389 : cover 100000000 1 9 6 4389 = true := by decide +kernel

private def allStarts_6_8485 : cover 100000000 1 9 6 8485 = true := by decide +kernel

private def allStarts_5_293 : cover 100000000 1 10 5 293 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 293)
    (by decide) allStarts_6_293 allStarts_6_4389 allStarts_6_8485 (by decide +kernel)

private def allStarts_5_1317 : cover 100000000 1 10 5 1317 = true := by decide +kernel

private def allStarts_6_2341 : cover 100000000 1 9 6 2341 = true := by decide +kernel

private def allStarts_6_10533 : cover 100000000 1 9 6 10533 = true := by decide +kernel

private def allStarts_6_14629 : cover 100000000 1 9 6 14629 = true := by decide +kernel

private def allStarts_5_2341 : cover 100000000 1 10 5 2341 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 2341)
    (by decide) allStarts_6_2341 (by decide +kernel) allStarts_6_10533 allStarts_6_14629

private def allStarts_4_293 : cover 100000000 1 11 4 293 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 10) (d := 4) (a := 293)
    (by decide) allStarts_5_293 allStarts_5_1317 allStarts_5_2341 (by decide +kernel)

private def allStarts_5_805 : cover 100000000 1 10 5 805 = true := by decide +kernel

private def allStarts_6_1829 : cover 100000000 1 9 6 1829 = true := by decide +kernel

private def allStarts_6_5925 : cover 100000000 1 9 6 5925 = true := by decide +kernel

private def allStarts_6_10021 : cover 100000000 1 9 6 10021 = true := by decide +kernel

private def allStarts_5_1829 : cover 100000000 1 10 5 1829 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 1829)
    (by decide) allStarts_6_1829 allStarts_6_5925 allStarts_6_10021 (by decide +kernel)

private def allStarts_6_3877 : cover 100000000 1 9 6 3877 = true := by decide +kernel

private def allStarts_6_7973 : cover 100000000 1 9 6 7973 = true := by decide +kernel

private def allStarts_6_16165 : cover 100000000 1 9 6 16165 = true := by decide +kernel

private def allStarts_5_3877 : cover 100000000 1 10 5 3877 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 3877)
    (by decide) allStarts_6_3877 allStarts_6_7973 (by decide +kernel) allStarts_6_16165

private def allStarts_4_805 : cover 100000000 1 11 4 805 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 10) (d := 4) (a := 805)
    (by decide) allStarts_5_805 allStarts_5_1829 (by decide +kernel) allStarts_5_3877

private def allStarts_3_37 : cover 100000000 1 12 3 37 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 11) (d := 3) (a := 37)
    (by decide) allStarts_4_37 allStarts_4_293 (by decide +kernel) allStarts_4_805

private def allStarts_8_6501 : cover 100000000 1 7 8 6501 = true := by decide +kernel

private def allStarts_8_72037 : cover 100000000 1 7 8 72037 = true := by decide +kernel

private def allStarts_8_137573 : cover 100000000 1 7 8 137573 = true := by decide +kernel

private def allStarts_8_203109 : cover 100000000 1 7 8 203109 = true := by decide +kernel

private def allStarts_7_6501 : cover 100000000 1 8 7 6501 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 7) (d := 7) (a := 6501)
    (by decide) allStarts_8_6501 allStarts_8_72037 allStarts_8_137573 allStarts_8_203109

private def allStarts_7_39269 : cover 100000000 1 8 7 39269 = true := by decide +kernel

private def allStarts_6_6501 : cover 100000000 1 9 6 6501 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 8) (d := 6) (a := 6501)
    (by decide) allStarts_7_6501 (by decide +kernel) allStarts_7_39269 (by decide +kernel)

private def allStarts_5_2405 : cover 100000000 1 10 5 2405 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 2405)
    (by decide) (by decide +kernel) allStarts_6_6501 (by decide +kernel) (by decide +kernel)

private def allStarts_4_357 : cover 100000000 1 11 4 357 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 10) (d := 4) (a := 357)
    (by decide) (by decide +kernel) (by decide +kernel) allStarts_5_2405 (by decide +kernel)

private def allStarts_3_101 : cover 100000000 1 12 3 101 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 11) (d := 3) (a := 101)
    (by decide) (by decide +kernel) allStarts_4_357 (by decide +kernel) (by decide +kernel)

private def allStarts_6_421 : cover 100000000 1 9 6 421 = true := by decide +kernel

private def allStarts_6_4517 : cover 100000000 1 9 6 4517 = true := by decide +kernel

private def allStarts_6_8613 : cover 100000000 1 9 6 8613 = true := by decide +kernel

private def allStarts_5_421 : cover 100000000 1 10 5 421 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 421)
    (by decide) allStarts_6_421 allStarts_6_4517 allStarts_6_8613 (by decide +kernel)

private def allStarts_5_1445 : cover 100000000 1 10 5 1445 = true := by decide +kernel

private def allStarts_6_2469 : cover 100000000 1 9 6 2469 = true := by decide +kernel

private def allStarts_6_6565 : cover 100000000 1 9 6 6565 = true := by decide +kernel

private def allStarts_6_10661 : cover 100000000 1 9 6 10661 = true := by decide +kernel

private def allStarts_5_2469 : cover 100000000 1 10 5 2469 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 2469)
    (by decide) allStarts_6_2469 allStarts_6_6565 allStarts_6_10661 (by decide +kernel)

private def allStarts_4_421 : cover 100000000 1 11 4 421 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 10) (d := 4) (a := 421)
    (by decide) allStarts_5_421 allStarts_5_1445 allStarts_5_2469 (by decide +kernel)

private def allStarts_4_677 : cover 100000000 1 11 4 677 = true := by decide +kernel

private def allStarts_6_933 : cover 100000000 1 9 6 933 = true := by decide +kernel

private def allStarts_6_9125 : cover 100000000 1 9 6 9125 = true := by decide +kernel

private def allStarts_6_13221 : cover 100000000 1 9 6 13221 = true := by decide +kernel

private def allStarts_5_933 : cover 100000000 1 10 5 933 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 933)
    (by decide) allStarts_6_933 (by decide +kernel) allStarts_6_9125 allStarts_6_13221

private def allStarts_6_2981 : cover 100000000 1 9 6 2981 = true := by decide +kernel

private def allStarts_6_7077 : cover 100000000 1 9 6 7077 = true := by decide +kernel

private def allStarts_6_15269 : cover 100000000 1 9 6 15269 = true := by decide +kernel

private def allStarts_5_2981 : cover 100000000 1 10 5 2981 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 2981)
    (by decide) allStarts_6_2981 allStarts_6_7077 (by decide +kernel) allStarts_6_15269

private def allStarts_5_4005 : cover 100000000 1 10 5 4005 = true := by decide +kernel

private def allStarts_4_933 : cover 100000000 1 11 4 933 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 10) (d := 4) (a := 933)
    (by decide) allStarts_5_933 (by decide +kernel) allStarts_5_2981 allStarts_5_4005

private def allStarts_3_165 : cover 100000000 1 12 3 165 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 11) (d := 3) (a := 165)
    (by decide) (by decide +kernel) allStarts_4_421 allStarts_4_677 allStarts_4_933

private def allStarts_2_37 : cover 100000000 1 13 2 37 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 12) (d := 2) (a := 37)
    (by decide) allStarts_3_37 allStarts_3_101 allStarts_3_165 (by decide +kernel)

private def allStarts_7_17733 : cover 100000000 1 8 7 17733 = true := by decide +kernel

private def allStarts_8_50501 : cover 100000000 1 7 8 50501 = true := by decide +kernel

private def allStarts_8_116037 : cover 100000000 1 7 8 116037 = true := by decide +kernel

private def allStarts_8_181573 : cover 100000000 1 7 8 181573 = true := by decide +kernel

private def allStarts_8_247109 : cover 100000000 1 7 8 247109 = true := by decide +kernel

private def allStarts_7_50501 : cover 100000000 1 8 7 50501 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 7) (d := 7) (a := 50501)
    (by decide) allStarts_8_50501 allStarts_8_116037 allStarts_8_181573 allStarts_8_247109

private def allStarts_6_1349 : cover 100000000 1 9 6 1349 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 8) (d := 6) (a := 1349)
    (by decide) (by decide +kernel) allStarts_7_17733 (by decide +kernel) allStarts_7_50501

private def allStarts_5_1349 : cover 100000000 1 10 5 1349 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 1349)
    (by decide) allStarts_6_1349 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def allStarts_4_325 : cover 100000000 1 11 4 325 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 10) (d := 4) (a := 325)
    (by decide) (by decide +kernel) allStarts_5_1349 (by decide +kernel) (by decide +kernel)

private def allStarts_3_69 : cover 100000000 1 12 3 69 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 11) (d := 3) (a := 69)
    (by decide) (by decide +kernel) allStarts_4_325 (by decide +kernel) (by decide +kernel)

private def allStarts_6_133 : cover 100000000 1 9 6 133 = true := by decide +kernel

private def allStarts_6_4229 : cover 100000000 1 9 6 4229 = true := by decide +kernel

private def allStarts_6_8325 : cover 100000000 1 9 6 8325 = true := by decide +kernel

private def allStarts_5_133 : cover 100000000 1 10 5 133 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 133)
    (by decide) allStarts_6_133 allStarts_6_4229 allStarts_6_8325 (by decide +kernel)

private def allStarts_6_2181 : cover 100000000 1 9 6 2181 = true := by decide +kernel

private def allStarts_6_6277 : cover 100000000 1 9 6 6277 = true := by decide +kernel

private def allStarts_6_14469 : cover 100000000 1 9 6 14469 = true := by decide +kernel

private def allStarts_5_2181 : cover 100000000 1 10 5 2181 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 2181)
    (by decide) allStarts_6_2181 allStarts_6_6277 (by decide +kernel) allStarts_6_14469

private def allStarts_5_3205 : cover 100000000 1 10 5 3205 = true := by decide +kernel

private def allStarts_4_133 : cover 100000000 1 11 4 133 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 10) (d := 4) (a := 133)
    (by decide) allStarts_5_133 (by decide +kernel) allStarts_5_2181 allStarts_5_3205

private def allStarts_4_389 : cover 100000000 1 11 4 389 = true := by decide +kernel

private def allStarts_6_645 : cover 100000000 1 9 6 645 = true := by decide +kernel

private def allStarts_6_4741 : cover 100000000 1 9 6 4741 = true := by decide +kernel

private def allStarts_6_12933 : cover 100000000 1 9 6 12933 = true := by decide +kernel

private def allStarts_5_645 : cover 100000000 1 10 5 645 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 645)
    (by decide) allStarts_6_645 allStarts_6_4741 (by decide +kernel) allStarts_6_12933

private def allStarts_5_1669 : cover 100000000 1 10 5 1669 = true := by decide +kernel

private def allStarts_6_6789 : cover 100000000 1 9 6 6789 = true := by decide +kernel

private def allStarts_6_10885 : cover 100000000 1 9 6 10885 = true := by decide +kernel

private def allStarts_6_14981 : cover 100000000 1 9 6 14981 = true := by decide +kernel

private def allStarts_5_2693 : cover 100000000 1 10 5 2693 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 2693)
    (by decide) (by decide +kernel) allStarts_6_6789 allStarts_6_10885 allStarts_6_14981

private def allStarts_4_645 : cover 100000000 1 11 4 645 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 10) (d := 4) (a := 645)
    (by decide) allStarts_5_645 allStarts_5_1669 allStarts_5_2693 (by decide +kernel)

private def allStarts_3_133 : cover 100000000 1 12 3 133 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 11) (d := 3) (a := 133)
    (by decide) allStarts_4_133 allStarts_4_389 allStarts_4_645 (by decide +kernel)

private def allStarts_4_261 : cover 100000000 1 11 4 261 = true := by decide +kernel

private def allStarts_6_4613 : cover 100000000 1 9 6 4613 = true := by decide +kernel

private def allStarts_6_8709 : cover 100000000 1 9 6 8709 = true := by decide +kernel

private def allStarts_6_12805 : cover 100000000 1 9 6 12805 = true := by decide +kernel

private def allStarts_5_517 : cover 100000000 1 10 5 517 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 517)
    (by decide) (by decide +kernel) allStarts_6_4613 allStarts_6_8709 allStarts_6_12805

private def allStarts_5_1541 : cover 100000000 1 10 5 1541 = true := by decide +kernel

private def allStarts_6_2565 : cover 100000000 1 9 6 2565 = true := by decide +kernel

private def allStarts_6_6661 : cover 100000000 1 9 6 6661 = true := by decide +kernel

private def allStarts_6_14853 : cover 100000000 1 9 6 14853 = true := by decide +kernel

private def allStarts_5_2565 : cover 100000000 1 10 5 2565 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 2565)
    (by decide) allStarts_6_2565 allStarts_6_6661 (by decide +kernel) allStarts_6_14853

private def allStarts_4_517 : cover 100000000 1 11 4 517 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 10) (d := 4) (a := 517)
    (by decide) allStarts_5_517 allStarts_5_1541 allStarts_5_2565 (by decide +kernel)

private def allStarts_5_1029 : cover 100000000 1 10 5 1029 = true := by decide +kernel

private def allStarts_6_2053 : cover 100000000 1 9 6 2053 = true := by decide +kernel

private def allStarts_6_6149 : cover 100000000 1 9 6 6149 = true := by decide +kernel

private def allStarts_6_10245 : cover 100000000 1 9 6 10245 = true := by decide +kernel

private def allStarts_5_2053 : cover 100000000 1 10 5 2053 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 2053)
    (by decide) allStarts_6_2053 allStarts_6_6149 allStarts_6_10245 (by decide +kernel)

private def allStarts_6_4101 : cover 100000000 1 9 6 4101 = true := by decide +kernel

private def allStarts_6_8197 : cover 100000000 1 9 6 8197 = true := by decide +kernel

private def allStarts_6_16389 : cover 100000000 1 9 6 16389 = true := by decide +kernel

private def allStarts_5_4101 : cover 100000000 1 10 5 4101 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 4101)
    (by decide) allStarts_6_4101 allStarts_6_8197 (by decide +kernel) allStarts_6_16389

private def allStarts_4_1029 : cover 100000000 1 11 4 1029 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 10) (d := 4) (a := 1029)
    (by decide) allStarts_5_1029 allStarts_5_2053 (by decide +kernel) allStarts_5_4101

private def allStarts_3_261 : cover 100000000 1 12 3 261 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 11) (d := 3) (a := 261)
    (by decide) allStarts_4_261 allStarts_4_517 (by decide +kernel) allStarts_4_1029

private def allStarts_2_69 : cover 100000000 1 13 2 69 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 12) (d := 2) (a := 69)
    (by decide) allStarts_3_69 allStarts_3_133 (by decide +kernel) allStarts_3_261

private def allStarts_1_21 : cover 100000000 1 14 1 21 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 13) (d := 1) (a := 21)
    (by decide) allStarts_2_21 allStarts_2_37 (by decide +kernel) allStarts_2_69

private def allStarts_0_9 : cover 100000000 1 15 0 9 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 14) (d := 0) (a := 9)
    (by decide) allStarts_1_9 allStarts_1_13 (by decide +kernel) allStarts_1_21

private def allStarts_4_518 : cover 100000000 1 11 4 518 = true := by decide +kernel

private def allStarts_5_1030 : cover 100000000 1 10 5 1030 = true := by decide +kernel

private def allStarts_5_2054 : cover 100000000 1 10 5 2054 = true := by decide +kernel

private def allStarts_5_3078 : cover 100000000 1 10 5 3078 = true := by decide +kernel

private def allStarts_6_4102 : cover 100000000 1 9 6 4102 = true := by decide +kernel

private def allStarts_7_8198 : cover 100000000 1 8 7 8198 = true := by decide +kernel

private def allStarts_7_24582 : cover 100000000 1 8 7 24582 = true := by decide +kernel

private def allStarts_7_40966 : cover 100000000 1 8 7 40966 = true := by decide +kernel

private def allStarts_7_57350 : cover 100000000 1 8 7 57350 = true := by decide +kernel

private def allStarts_6_8198 : cover 100000000 1 9 6 8198 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 8) (d := 6) (a := 8198)
    (by decide) allStarts_7_8198 allStarts_7_24582 allStarts_7_40966 allStarts_7_57350

private def allStarts_6_12294 : cover 100000000 1 9 6 12294 = true := by decide +kernel

private def allStarts_8_16390 : cover 100000000 1 7 8 16390 = true := by decide +kernel

private def allStarts_8_81926 : cover 100000000 1 7 8 81926 = true := by decide +kernel

private def allStarts_8_147462 : cover 100000000 1 7 8 147462 = true := by decide +kernel

private def allStarts_8_212998 : cover 100000000 1 7 8 212998 = true := by decide +kernel

private def allStarts_7_16390 : cover 100000000 1 8 7 16390 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 7) (d := 7) (a := 16390)
    (by decide) allStarts_8_16390 allStarts_8_81926 allStarts_8_147462 allStarts_8_212998

private def allStarts_8_32774 : cover 100000000 1 7 8 32774 = true := by decide +kernel

private def allStarts_8_98310 : cover 100000000 1 7 8 98310 = true := by decide +kernel

private def allStarts_8_163846 : cover 100000000 1 7 8 163846 = true := by decide +kernel

private def allStarts_8_229382 : cover 100000000 1 7 8 229382 = true := by decide +kernel

private def allStarts_7_32774 : cover 100000000 1 8 7 32774 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 7) (d := 7) (a := 32774)
    (by decide) allStarts_8_32774 allStarts_8_98310 allStarts_8_163846 allStarts_8_229382

private def allStarts_8_49158 : cover 100000000 1 7 8 49158 = true := by decide +kernel

private def allStarts_8_114694 : cover 100000000 1 7 8 114694 = true := by decide +kernel

private def allStarts_8_180230 : cover 100000000 1 7 8 180230 = true := by decide +kernel

private def allStarts_8_245766 : cover 100000000 1 7 8 245766 = true := by decide +kernel

private def allStarts_7_49158 : cover 100000000 1 8 7 49158 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 7) (d := 7) (a := 49158)
    (by decide) allStarts_8_49158 allStarts_8_114694 allStarts_8_180230 allStarts_8_245766

private def allStarts_8_65542 : cover 100000000 1 7 8 65542 = true := by decide +kernel

private def allStarts_8_131078 : cover 100000000 1 7 8 131078 = true := by decide +kernel

private def allStarts_8_196614 : cover 100000000 1 7 8 196614 = true := by decide +kernel

private def allStarts_8_262150 : cover 100000000 1 7 8 262150 = true := by decide +kernel

private def allStarts_7_65542 : cover 100000000 1 8 7 65542 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 7) (d := 7) (a := 65542)
    (by decide) allStarts_8_65542 allStarts_8_131078 allStarts_8_196614 allStarts_8_262150

private def allStarts_6_16390 : cover 100000000 1 9 6 16390 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 8) (d := 6) (a := 16390)
    (by decide) allStarts_7_16390 allStarts_7_32774 allStarts_7_49158 allStarts_7_65542

private def allStarts_5_4102 : cover 100000000 1 10 5 4102 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 4102)
    (by decide) allStarts_6_4102 allStarts_6_8198 allStarts_6_12294 allStarts_6_16390

private def allStarts_4_1030 : cover 100000000 1 11 4 1030 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 10) (d := 4) (a := 1030)
    (by decide) allStarts_5_1030 allStarts_5_2054 allStarts_5_3078 allStarts_5_4102

private def allStarts_3_262 : cover 100000000 1 12 3 262 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 11) (d := 3) (a := 262)
    (by decide) (by decide +kernel) allStarts_4_518 (by decide +kernel) allStarts_4_1030

private def allStarts_2_70 : cover 100000000 1 13 2 70 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 12) (d := 2) (a := 70)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) allStarts_3_262

private def allStarts_1_22 : cover 100000000 1 14 1 22 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 13) (d := 1) (a := 22)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) allStarts_2_70

private def allStarts_0_10 : cover 100000000 1 15 0 10 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 14) (d := 0) (a := 10)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) allStarts_1_22

private def allStarts_5_331 : cover 100000000 1 10 5 331 = true := by decide +kernel

private def allStarts_7_2379 : cover 100000000 1 8 7 2379 = true := by decide +kernel

private def allStarts_8_18763 : cover 100000000 1 7 8 18763 = true := by decide +kernel

private def allStarts_8_84299 : cover 100000000 1 7 8 84299 = true := by decide +kernel

private def allStarts_8_149835 : cover 100000000 1 7 8 149835 = true := by decide +kernel

private def allStarts_8_215371 : cover 100000000 1 7 8 215371 = true := by decide +kernel

private def allStarts_7_18763 : cover 100000000 1 8 7 18763 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 7) (d := 7) (a := 18763)
    (by decide) allStarts_8_18763 allStarts_8_84299 allStarts_8_149835 allStarts_8_215371

private def allStarts_7_35147 : cover 100000000 1 8 7 35147 = true := by decide +kernel

private def allStarts_8_51531 : cover 100000000 1 7 8 51531 = true := by decide +kernel

private def allStarts_8_117067 : cover 100000000 1 7 8 117067 = true := by decide +kernel

private def allStarts_8_182603 : cover 100000000 1 7 8 182603 = true := by decide +kernel

private def allStarts_8_248139 : cover 100000000 1 7 8 248139 = true := by decide +kernel

private def allStarts_7_51531 : cover 100000000 1 8 7 51531 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 7) (d := 7) (a := 51531)
    (by decide) allStarts_8_51531 allStarts_8_117067 allStarts_8_182603 allStarts_8_248139

private def allStarts_6_2379 : cover 100000000 1 9 6 2379 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 8) (d := 6) (a := 2379)
    (by decide) allStarts_7_2379 allStarts_7_18763 allStarts_7_35147 allStarts_7_51531

private def allStarts_6_6475 : cover 100000000 1 9 6 6475 = true := by decide +kernel

private def allStarts_6_10571 : cover 100000000 1 9 6 10571 = true := by decide +kernel

private def allStarts_6_14667 : cover 100000000 1 9 6 14667 = true := by decide +kernel

private def allStarts_5_2379 : cover 100000000 1 10 5 2379 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 2379)
    (by decide) allStarts_6_2379 allStarts_6_6475 allStarts_6_10571 allStarts_6_14667

private def allStarts_4_331 : cover 100000000 1 11 4 331 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 10) (d := 4) (a := 331)
    (by decide) allStarts_5_331 (by decide +kernel) allStarts_5_2379 (by decide +kernel)

private def allStarts_3_75 : cover 100000000 1 12 3 75 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 11) (d := 3) (a := 75)
    (by decide) (by decide +kernel) allStarts_4_331 (by decide +kernel) (by decide +kernel)

private def allStarts_2_11 : cover 100000000 1 13 2 11 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 12) (d := 2) (a := 11)
    (by decide) (by decide +kernel) allStarts_3_75 (by decide +kernel) (by decide +kernel)

private def allStarts_1_11 : cover 100000000 1 14 1 11 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 13) (d := 1) (a := 11)
    (by decide) allStarts_2_11 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def allStarts_5_15 : cover 100000000 1 10 5 15 = true := by decide +kernel

private def allStarts_6_5135 : cover 100000000 1 9 6 5135 = true := by decide +kernel

private def allStarts_6_9231 : cover 100000000 1 9 6 9231 = true := by decide +kernel

private def allStarts_6_13327 : cover 100000000 1 9 6 13327 = true := by decide +kernel

private def allStarts_5_1039 : cover 100000000 1 10 5 1039 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 1039)
    (by decide) (by decide +kernel) allStarts_6_5135 allStarts_6_9231 allStarts_6_13327

private def allStarts_6_3087 : cover 100000000 1 9 6 3087 = true := by decide +kernel

private def allStarts_6_7183 : cover 100000000 1 9 6 7183 = true := by decide +kernel

private def allStarts_6_11279 : cover 100000000 1 9 6 11279 = true := by decide +kernel

private def allStarts_5_3087 : cover 100000000 1 10 5 3087 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 3087)
    (by decide) allStarts_6_3087 allStarts_6_7183 allStarts_6_11279 (by decide +kernel)

private def allStarts_4_15 : cover 100000000 1 11 4 15 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 10) (d := 4) (a := 15)
    (by decide) allStarts_5_15 allStarts_5_1039 (by decide +kernel) allStarts_5_3087

private def allStarts_4_271 : cover 100000000 1 11 4 271 = true := by decide +kernel

private def allStarts_5_527 : cover 100000000 1 10 5 527 = true := by decide +kernel

private def allStarts_6_5647 : cover 100000000 1 9 6 5647 = true := by decide +kernel

private def allStarts_6_9743 : cover 100000000 1 9 6 9743 = true := by decide +kernel

private def allStarts_6_13839 : cover 100000000 1 9 6 13839 = true := by decide +kernel

private def allStarts_5_1551 : cover 100000000 1 10 5 1551 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 1551)
    (by decide) (by decide +kernel) allStarts_6_5647 allStarts_6_9743 allStarts_6_13839

private def allStarts_6_3599 : cover 100000000 1 9 6 3599 = true := by decide +kernel

private def allStarts_6_11791 : cover 100000000 1 9 6 11791 = true := by decide +kernel

private def allStarts_6_15887 : cover 100000000 1 9 6 15887 = true := by decide +kernel

private def allStarts_5_3599 : cover 100000000 1 10 5 3599 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 3599)
    (by decide) allStarts_6_3599 (by decide +kernel) allStarts_6_11791 allStarts_6_15887

private def allStarts_4_527 : cover 100000000 1 11 4 527 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 10) (d := 4) (a := 527)
    (by decide) allStarts_5_527 allStarts_5_1551 (by decide +kernel) allStarts_5_3599

private def allStarts_3_15 : cover 100000000 1 12 3 15 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 11) (d := 3) (a := 15)
    (by decide) allStarts_4_15 allStarts_4_271 allStarts_4_527 (by decide +kernel)

private def allStarts_7_9039 : cover 100000000 1 8 7 9039 = true := by decide +kernel

private def allStarts_8_41807 : cover 100000000 1 7 8 41807 = true := by decide +kernel

private def allStarts_8_107343 : cover 100000000 1 7 8 107343 = true := by decide +kernel

private def allStarts_8_172879 : cover 100000000 1 7 8 172879 = true := by decide +kernel

private def allStarts_8_238415 : cover 100000000 1 7 8 238415 = true := by decide +kernel

private def allStarts_7_41807 : cover 100000000 1 8 7 41807 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 7) (d := 7) (a := 41807)
    (by decide) allStarts_8_41807 allStarts_8_107343 allStarts_8_172879 allStarts_8_238415

private def allStarts_6_9039 : cover 100000000 1 9 6 9039 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 8) (d := 6) (a := 9039)
    (by decide) allStarts_7_9039 (by decide +kernel) allStarts_7_41807 (by decide +kernel)

private def allStarts_5_847 : cover 100000000 1 10 5 847 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 847)
    (by decide) (by decide +kernel) (by decide +kernel) allStarts_6_9039 (by decide +kernel)

private def allStarts_4_847 : cover 100000000 1 11 4 847 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 10) (d := 4) (a := 847)
    (by decide) allStarts_5_847 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def allStarts_3_79 : cover 100000000 1 12 3 79 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 11) (d := 3) (a := 79)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) allStarts_4_847

private def allStarts_6_143 : cover 100000000 1 9 6 143 = true := by decide +kernel

private def allStarts_6_8335 : cover 100000000 1 9 6 8335 = true := by decide +kernel

private def allStarts_6_12431 : cover 100000000 1 9 6 12431 = true := by decide +kernel

private def allStarts_5_143 : cover 100000000 1 10 5 143 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 143)
    (by decide) allStarts_6_143 (by decide +kernel) allStarts_6_8335 allStarts_6_12431

private def allStarts_6_6287 : cover 100000000 1 9 6 6287 = true := by decide +kernel

private def allStarts_6_10383 : cover 100000000 1 9 6 10383 = true := by decide +kernel

private def allStarts_6_14479 : cover 100000000 1 9 6 14479 = true := by decide +kernel

private def allStarts_5_2191 : cover 100000000 1 10 5 2191 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 2191)
    (by decide) (by decide +kernel) allStarts_6_6287 allStarts_6_10383 allStarts_6_14479

private def allStarts_5_3215 : cover 100000000 1 10 5 3215 = true := by decide +kernel

private def allStarts_4_143 : cover 100000000 1 11 4 143 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 10) (d := 4) (a := 143)
    (by decide) allStarts_5_143 (by decide +kernel) allStarts_5_2191 allStarts_5_3215

private def allStarts_4_399 : cover 100000000 1 11 4 399 = true := by decide +kernel

private def allStarts_6_655 : cover 100000000 1 9 6 655 = true := by decide +kernel

private def allStarts_6_8847 : cover 100000000 1 9 6 8847 = true := by decide +kernel

private def allStarts_6_12943 : cover 100000000 1 9 6 12943 = true := by decide +kernel

private def allStarts_5_655 : cover 100000000 1 10 5 655 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 655)
    (by decide) allStarts_6_655 (by decide +kernel) allStarts_6_8847 allStarts_6_12943

private def allStarts_5_1679 : cover 100000000 1 10 5 1679 = true := by decide +kernel

private def allStarts_6_2703 : cover 100000000 1 9 6 2703 = true := by decide +kernel

private def allStarts_6_6799 : cover 100000000 1 9 6 6799 = true := by decide +kernel

private def allStarts_6_10895 : cover 100000000 1 9 6 10895 = true := by decide +kernel

private def allStarts_5_2703 : cover 100000000 1 10 5 2703 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 2703)
    (by decide) allStarts_6_2703 allStarts_6_6799 allStarts_6_10895 (by decide +kernel)

private def allStarts_4_655 : cover 100000000 1 11 4 655 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 10) (d := 4) (a := 655)
    (by decide) allStarts_5_655 allStarts_5_1679 allStarts_5_2703 (by decide +kernel)

private def allStarts_3_143 : cover 100000000 1 12 3 143 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 11) (d := 3) (a := 143)
    (by decide) allStarts_4_143 allStarts_4_399 allStarts_4_655 (by decide +kernel)

private def allStarts_2_15 : cover 100000000 1 13 2 15 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 12) (d := 2) (a := 15)
    (by decide) allStarts_3_15 allStarts_3_79 allStarts_3_143 (by decide +kernel)

private def allStarts_6_3103 : cover 100000000 1 9 6 3103 = true := by decide +kernel

private def allStarts_7_11295 : cover 100000000 1 8 7 11295 = true := by decide +kernel

private def allStarts_7_27679 : cover 100000000 1 8 7 27679 = true := by decide +kernel

private def allStarts_7_44063 : cover 100000000 1 8 7 44063 = true := by decide +kernel

private def allStarts_8_60447 : cover 100000000 1 7 8 60447 = true := by decide +kernel

private def allStarts_8_125983 : cover 100000000 1 7 8 125983 = true := by decide +kernel

private def allStarts_8_191519 : cover 100000000 1 7 8 191519 = true := by decide +kernel

private def allStarts_8_257055 : cover 100000000 1 7 8 257055 = true := by decide +kernel

private def allStarts_7_60447 : cover 100000000 1 8 7 60447 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 7) (d := 7) (a := 60447)
    (by decide) allStarts_8_60447 allStarts_8_125983 allStarts_8_191519 allStarts_8_257055

private def allStarts_6_11295 : cover 100000000 1 9 6 11295 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 8) (d := 6) (a := 11295)
    (by decide) allStarts_7_11295 allStarts_7_27679 allStarts_7_44063 allStarts_7_60447

private def allStarts_5_3103 : cover 100000000 1 10 5 3103 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 3103)
    (by decide) allStarts_6_3103 (by decide +kernel) allStarts_6_11295 (by decide +kernel)

private def allStarts_4_31 : cover 100000000 1 11 4 31 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 10) (d := 4) (a := 31)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) allStarts_5_3103

private def allStarts_3_31 : cover 100000000 1 12 3 31 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 11) (d := 3) (a := 31)
    (by decide) allStarts_4_31 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def allStarts_2_31 : cover 100000000 1 13 2 31 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 12) (d := 2) (a := 31)
    (by decide) allStarts_3_31 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def allStarts_6_47 : cover 100000000 1 9 6 47 = true := by decide +kernel

private def allStarts_6_8239 : cover 100000000 1 9 6 8239 = true := by decide +kernel

private def allStarts_6_12335 : cover 100000000 1 9 6 12335 = true := by decide +kernel

private def allStarts_5_47 : cover 100000000 1 10 5 47 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 47)
    (by decide) allStarts_6_47 (by decide +kernel) allStarts_6_8239 allStarts_6_12335

private def allStarts_5_1071 : cover 100000000 1 10 5 1071 = true := by decide +kernel

private def allStarts_6_2095 : cover 100000000 1 9 6 2095 = true := by decide +kernel

private def allStarts_6_6191 : cover 100000000 1 9 6 6191 = true := by decide +kernel

private def allStarts_6_10287 : cover 100000000 1 9 6 10287 = true := by decide +kernel

private def allStarts_5_2095 : cover 100000000 1 10 5 2095 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 2095)
    (by decide) allStarts_6_2095 allStarts_6_6191 allStarts_6_10287 (by decide +kernel)

private def allStarts_4_47 : cover 100000000 1 11 4 47 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 10) (d := 4) (a := 47)
    (by decide) allStarts_5_47 allStarts_5_1071 allStarts_5_2095 (by decide +kernel)

private def allStarts_6_1583 : cover 100000000 1 9 6 1583 = true := by decide +kernel

private def allStarts_6_5679 : cover 100000000 1 9 6 5679 = true := by decide +kernel

private def allStarts_6_9775 : cover 100000000 1 9 6 9775 = true := by decide +kernel

private def allStarts_5_1583 : cover 100000000 1 10 5 1583 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 1583)
    (by decide) allStarts_6_1583 allStarts_6_5679 allStarts_6_9775 (by decide +kernel)

private def allStarts_5_2607 : cover 100000000 1 10 5 2607 = true := by decide +kernel

private def allStarts_6_3631 : cover 100000000 1 9 6 3631 = true := by decide +kernel

private def allStarts_6_7727 : cover 100000000 1 9 6 7727 = true := by decide +kernel

private def allStarts_6_11823 : cover 100000000 1 9 6 11823 = true := by decide +kernel

private def allStarts_5_3631 : cover 100000000 1 10 5 3631 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 3631)
    (by decide) allStarts_6_3631 allStarts_6_7727 allStarts_6_11823 (by decide +kernel)

private def allStarts_4_559 : cover 100000000 1 11 4 559 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 10) (d := 4) (a := 559)
    (by decide) (by decide +kernel) allStarts_5_1583 allStarts_5_2607 allStarts_5_3631

private def allStarts_4_815 : cover 100000000 1 11 4 815 = true := by decide +kernel

private def allStarts_3_47 : cover 100000000 1 12 3 47 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 11) (d := 3) (a := 47)
    (by decide) allStarts_4_47 (by decide +kernel) allStarts_4_559 allStarts_4_815

private def allStarts_4_175 : cover 100000000 1 11 4 175 = true := by decide +kernel

private def allStarts_5_431 : cover 100000000 1 10 5 431 = true := by decide +kernel

private def allStarts_6_1455 : cover 100000000 1 9 6 1455 = true := by decide +kernel

private def allStarts_6_9647 : cover 100000000 1 9 6 9647 = true := by decide +kernel

private def allStarts_6_13743 : cover 100000000 1 9 6 13743 = true := by decide +kernel

private def allStarts_5_1455 : cover 100000000 1 10 5 1455 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 1455)
    (by decide) allStarts_6_1455 (by decide +kernel) allStarts_6_9647 allStarts_6_13743

private def allStarts_6_3503 : cover 100000000 1 9 6 3503 = true := by decide +kernel

private def allStarts_6_7599 : cover 100000000 1 9 6 7599 = true := by decide +kernel

private def allStarts_6_15791 : cover 100000000 1 9 6 15791 = true := by decide +kernel

private def allStarts_5_3503 : cover 100000000 1 10 5 3503 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 3503)
    (by decide) allStarts_6_3503 allStarts_6_7599 (by decide +kernel) allStarts_6_15791

private def allStarts_4_431 : cover 100000000 1 11 4 431 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 10) (d := 4) (a := 431)
    (by decide) allStarts_5_431 allStarts_5_1455 (by decide +kernel) allStarts_5_3503

private def allStarts_6_943 : cover 100000000 1 9 6 943 = true := by decide +kernel

private def allStarts_6_9135 : cover 100000000 1 9 6 9135 = true := by decide +kernel

private def allStarts_6_13231 : cover 100000000 1 9 6 13231 = true := by decide +kernel

private def allStarts_5_943 : cover 100000000 1 10 5 943 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 943)
    (by decide) allStarts_6_943 (by decide +kernel) allStarts_6_9135 allStarts_6_13231

private def allStarts_6_7087 : cover 100000000 1 9 6 7087 = true := by decide +kernel

private def allStarts_6_11183 : cover 100000000 1 9 6 11183 = true := by decide +kernel

private def allStarts_6_15279 : cover 100000000 1 9 6 15279 = true := by decide +kernel

private def allStarts_5_2991 : cover 100000000 1 10 5 2991 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 2991)
    (by decide) (by decide +kernel) allStarts_6_7087 allStarts_6_11183 allStarts_6_15279

private def allStarts_5_4015 : cover 100000000 1 10 5 4015 = true := by decide +kernel

private def allStarts_4_943 : cover 100000000 1 11 4 943 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 10) (d := 4) (a := 943)
    (by decide) allStarts_5_943 (by decide +kernel) allStarts_5_2991 allStarts_5_4015

private def allStarts_3_175 : cover 100000000 1 12 3 175 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 11) (d := 3) (a := 175)
    (by decide) allStarts_4_175 allStarts_4_431 (by decide +kernel) allStarts_4_943

private def allStarts_7_23023 : cover 100000000 1 8 7 23023 = true := by decide +kernel

private def allStarts_8_55791 : cover 100000000 1 7 8 55791 = true := by decide +kernel

private def allStarts_8_121327 : cover 100000000 1 7 8 121327 = true := by decide +kernel

private def allStarts_8_186863 : cover 100000000 1 7 8 186863 = true := by decide +kernel

private def allStarts_8_252399 : cover 100000000 1 7 8 252399 = true := by decide +kernel

private def allStarts_7_55791 : cover 100000000 1 8 7 55791 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 7) (d := 7) (a := 55791)
    (by decide) allStarts_8_55791 allStarts_8_121327 allStarts_8_186863 allStarts_8_252399

private def allStarts_6_6639 : cover 100000000 1 9 6 6639 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 8) (d := 6) (a := 6639)
    (by decide) (by decide +kernel) allStarts_7_23023 (by decide +kernel) allStarts_7_55791

private def allStarts_5_2543 : cover 100000000 1 10 5 2543 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 2543)
    (by decide) (by decide +kernel) allStarts_6_6639 (by decide +kernel) (by decide +kernel)

private def allStarts_4_495 : cover 100000000 1 11 4 495 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 10) (d := 4) (a := 495)
    (by decide) (by decide +kernel) (by decide +kernel) allStarts_5_2543 (by decide +kernel)

private def allStarts_3_239 : cover 100000000 1 12 3 239 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 11) (d := 3) (a := 239)
    (by decide) (by decide +kernel) allStarts_4_495 (by decide +kernel) (by decide +kernel)

private def allStarts_2_47 : cover 100000000 1 13 2 47 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 12) (d := 2) (a := 47)
    (by decide) allStarts_3_47 (by decide +kernel) allStarts_3_175 allStarts_3_239

private def allStarts_1_15 : cover 100000000 1 14 1 15 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 13) (d := 1) (a := 15)
    (by decide) allStarts_2_15 allStarts_2_31 allStarts_2_47 (by decide +kernel)

private def allStarts_8_8487 : cover 100000000 1 7 8 8487 = true := by decide +kernel

private def allStarts_8_74023 : cover 100000000 1 7 8 74023 = true := by decide +kernel

private def allStarts_8_139559 : cover 100000000 1 7 8 139559 = true := by decide +kernel

private def allStarts_8_205095 : cover 100000000 1 7 8 205095 = true := by decide +kernel

private def allStarts_7_8487 : cover 100000000 1 8 7 8487 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 7) (d := 7) (a := 8487)
    (by decide) allStarts_8_8487 allStarts_8_74023 allStarts_8_139559 allStarts_8_205095

private def allStarts_7_41255 : cover 100000000 1 8 7 41255 = true := by decide +kernel

private def allStarts_6_8487 : cover 100000000 1 9 6 8487 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 8) (d := 6) (a := 8487)
    (by decide) allStarts_7_8487 (by decide +kernel) allStarts_7_41255 (by decide +kernel)

private def allStarts_5_295 : cover 100000000 1 10 5 295 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 295)
    (by decide) (by decide +kernel) (by decide +kernel) allStarts_6_8487 (by decide +kernel)

private def allStarts_4_295 : cover 100000000 1 11 4 295 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 10) (d := 4) (a := 295)
    (by decide) allStarts_5_295 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def allStarts_3_39 : cover 100000000 1 12 3 39 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 11) (d := 3) (a := 39)
    (by decide) (by decide +kernel) allStarts_4_295 (by decide +kernel) (by decide +kernel)

private def allStarts_6_4199 : cover 100000000 1 9 6 4199 = true := by decide +kernel

private def allStarts_6_8295 : cover 100000000 1 9 6 8295 = true := by decide +kernel

private def allStarts_6_12391 : cover 100000000 1 9 6 12391 = true := by decide +kernel

private def allStarts_5_103 : cover 100000000 1 10 5 103 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 103)
    (by decide) (by decide +kernel) allStarts_6_4199 allStarts_6_8295 allStarts_6_12391

private def allStarts_5_1127 : cover 100000000 1 10 5 1127 = true := by decide +kernel

private def allStarts_6_2151 : cover 100000000 1 9 6 2151 = true := by decide +kernel

private def allStarts_6_6247 : cover 100000000 1 9 6 6247 = true := by decide +kernel

private def allStarts_6_14439 : cover 100000000 1 9 6 14439 = true := by decide +kernel

private def allStarts_5_2151 : cover 100000000 1 10 5 2151 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 2151)
    (by decide) allStarts_6_2151 allStarts_6_6247 (by decide +kernel) allStarts_6_14439

private def allStarts_4_103 : cover 100000000 1 11 4 103 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 10) (d := 4) (a := 103)
    (by decide) allStarts_5_103 allStarts_5_1127 allStarts_5_2151 (by decide +kernel)

private def allStarts_6_1639 : cover 100000000 1 9 6 1639 = true := by decide +kernel

private def allStarts_6_5735 : cover 100000000 1 9 6 5735 = true := by decide +kernel

private def allStarts_6_9831 : cover 100000000 1 9 6 9831 = true := by decide +kernel

private def allStarts_5_1639 : cover 100000000 1 10 5 1639 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 1639)
    (by decide) allStarts_6_1639 allStarts_6_5735 allStarts_6_9831 (by decide +kernel)

private def allStarts_5_2663 : cover 100000000 1 10 5 2663 = true := by decide +kernel

private def allStarts_6_3687 : cover 100000000 1 9 6 3687 = true := by decide +kernel

private def allStarts_6_7783 : cover 100000000 1 9 6 7783 = true := by decide +kernel

private def allStarts_6_11879 : cover 100000000 1 9 6 11879 = true := by decide +kernel

private def allStarts_5_3687 : cover 100000000 1 10 5 3687 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 3687)
    (by decide) allStarts_6_3687 allStarts_6_7783 allStarts_6_11879 (by decide +kernel)

private def allStarts_4_615 : cover 100000000 1 11 4 615 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 10) (d := 4) (a := 615)
    (by decide) (by decide +kernel) allStarts_5_1639 allStarts_5_2663 allStarts_5_3687

private def allStarts_4_871 : cover 100000000 1 11 4 871 = true := by decide +kernel

private def allStarts_3_103 : cover 100000000 1 12 3 103 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 11) (d := 3) (a := 103)
    (by decide) allStarts_4_103 (by decide +kernel) allStarts_4_615 allStarts_4_871

private def allStarts_6_487 : cover 100000000 1 9 6 487 = true := by decide +kernel

private def allStarts_6_8679 : cover 100000000 1 9 6 8679 = true := by decide +kernel

private def allStarts_6_12775 : cover 100000000 1 9 6 12775 = true := by decide +kernel

private def allStarts_5_487 : cover 100000000 1 10 5 487 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 487)
    (by decide) allStarts_6_487 (by decide +kernel) allStarts_6_8679 allStarts_6_12775

private def allStarts_6_6631 : cover 100000000 1 9 6 6631 = true := by decide +kernel

private def allStarts_6_10727 : cover 100000000 1 9 6 10727 = true := by decide +kernel

private def allStarts_6_14823 : cover 100000000 1 9 6 14823 = true := by decide +kernel

private def allStarts_5_2535 : cover 100000000 1 10 5 2535 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 2535)
    (by decide) (by decide +kernel) allStarts_6_6631 allStarts_6_10727 allStarts_6_14823

private def allStarts_5_3559 : cover 100000000 1 10 5 3559 = true := by decide +kernel

private def allStarts_4_487 : cover 100000000 1 11 4 487 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 10) (d := 4) (a := 487)
    (by decide) allStarts_5_487 (by decide +kernel) allStarts_5_2535 allStarts_5_3559

private def allStarts_4_743 : cover 100000000 1 11 4 743 = true := by decide +kernel

private def allStarts_6_999 : cover 100000000 1 9 6 999 = true := by decide +kernel

private def allStarts_6_9191 : cover 100000000 1 9 6 9191 = true := by decide +kernel

private def allStarts_6_13287 : cover 100000000 1 9 6 13287 = true := by decide +kernel

private def allStarts_5_999 : cover 100000000 1 10 5 999 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 999)
    (by decide) allStarts_6_999 (by decide +kernel) allStarts_6_9191 allStarts_6_13287

private def allStarts_6_3047 : cover 100000000 1 9 6 3047 = true := by decide +kernel

private def allStarts_6_7143 : cover 100000000 1 9 6 7143 = true := by decide +kernel

private def allStarts_6_15335 : cover 100000000 1 9 6 15335 = true := by decide +kernel

private def allStarts_5_3047 : cover 100000000 1 10 5 3047 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 3047)
    (by decide) allStarts_6_3047 allStarts_6_7143 (by decide +kernel) allStarts_6_15335

private def allStarts_5_4071 : cover 100000000 1 10 5 4071 = true := by decide +kernel

private def allStarts_4_999 : cover 100000000 1 11 4 999 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 10) (d := 4) (a := 999)
    (by decide) allStarts_5_999 (by decide +kernel) allStarts_5_3047 allStarts_5_4071

private def allStarts_3_231 : cover 100000000 1 12 3 231 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 11) (d := 3) (a := 231)
    (by decide) (by decide +kernel) allStarts_4_487 allStarts_4_743 allStarts_4_999

private def allStarts_2_39 : cover 100000000 1 13 2 39 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 12) (d := 2) (a := 39)
    (by decide) allStarts_3_39 allStarts_3_103 (by decide +kernel) allStarts_3_231

private def allStarts_7_3639 : cover 100000000 1 8 7 3639 = true := by decide +kernel

private def allStarts_7_20023 : cover 100000000 1 8 7 20023 = true := by decide +kernel

private def allStarts_7_36407 : cover 100000000 1 8 7 36407 = true := by decide +kernel

private def allStarts_8_52791 : cover 100000000 1 7 8 52791 = true := by decide +kernel

private def allStarts_8_118327 : cover 100000000 1 7 8 118327 = true := by decide +kernel

private def allStarts_8_183863 : cover 100000000 1 7 8 183863 = true := by decide +kernel

private def allStarts_8_249399 : cover 100000000 1 7 8 249399 = true := by decide +kernel

private def allStarts_7_52791 : cover 100000000 1 8 7 52791 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 7) (d := 7) (a := 52791)
    (by decide) allStarts_8_52791 allStarts_8_118327 allStarts_8_183863 allStarts_8_249399

private def allStarts_6_3639 : cover 100000000 1 9 6 3639 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 8) (d := 6) (a := 3639)
    (by decide) allStarts_7_3639 allStarts_7_20023 allStarts_7_36407 allStarts_7_52791

private def allStarts_6_11831 : cover 100000000 1 9 6 11831 = true := by decide +kernel

private def allStarts_5_3639 : cover 100000000 1 10 5 3639 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 3639)
    (by decide) allStarts_6_3639 (by decide +kernel) allStarts_6_11831 (by decide +kernel)

private def allStarts_4_567 : cover 100000000 1 11 4 567 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 10) (d := 4) (a := 567)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) allStarts_5_3639

private def allStarts_3_55 : cover 100000000 1 12 3 55 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 11) (d := 3) (a := 55)
    (by decide) (by decide +kernel) (by decide +kernel) allStarts_4_567 (by decide +kernel)

private def allStarts_2_55 : cover 100000000 1 13 2 55 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 12) (d := 2) (a := 55)
    (by decide) allStarts_3_55 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def allStarts_8_12871 : cover 100000000 1 7 8 12871 = true := by decide +kernel

private def allStarts_8_78407 : cover 100000000 1 7 8 78407 = true := by decide +kernel

private def allStarts_8_143943 : cover 100000000 1 7 8 143943 = true := by decide +kernel

private def allStarts_8_209479 : cover 100000000 1 7 8 209479 = true := by decide +kernel

private def allStarts_7_12871 : cover 100000000 1 8 7 12871 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 7) (d := 7) (a := 12871)
    (by decide) allStarts_8_12871 allStarts_8_78407 allStarts_8_143943 allStarts_8_209479

private def allStarts_7_45639 : cover 100000000 1 8 7 45639 = true := by decide +kernel

private def allStarts_6_12871 : cover 100000000 1 9 6 12871 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 8) (d := 6) (a := 12871)
    (by decide) allStarts_7_12871 (by decide +kernel) allStarts_7_45639 (by decide +kernel)

private def allStarts_5_583 : cover 100000000 1 10 5 583 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 583)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) allStarts_6_12871

private def allStarts_4_583 : cover 100000000 1 11 4 583 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 10) (d := 4) (a := 583)
    (by decide) allStarts_5_583 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def allStarts_3_71 : cover 100000000 1 12 3 71 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 11) (d := 3) (a := 71)
    (by decide) (by decide +kernel) (by decide +kernel) allStarts_4_583 (by decide +kernel)

private def allStarts_6_5255 : cover 100000000 1 9 6 5255 = true := by decide +kernel

private def allStarts_6_9351 : cover 100000000 1 9 6 9351 = true := by decide +kernel

private def allStarts_6_13447 : cover 100000000 1 9 6 13447 = true := by decide +kernel

private def allStarts_5_1159 : cover 100000000 1 10 5 1159 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 1159)
    (by decide) (by decide +kernel) allStarts_6_5255 allStarts_6_9351 allStarts_6_13447

private def allStarts_5_2183 : cover 100000000 1 10 5 2183 = true := by decide +kernel

private def allStarts_6_7303 : cover 100000000 1 9 6 7303 = true := by decide +kernel

private def allStarts_6_11399 : cover 100000000 1 9 6 11399 = true := by decide +kernel

private def allStarts_6_15495 : cover 100000000 1 9 6 15495 = true := by decide +kernel

private def allStarts_5_3207 : cover 100000000 1 10 5 3207 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 3207)
    (by decide) (by decide +kernel) allStarts_6_7303 allStarts_6_11399 allStarts_6_15495

private def allStarts_4_135 : cover 100000000 1 11 4 135 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 10) (d := 4) (a := 135)
    (by decide) (by decide +kernel) allStarts_5_1159 allStarts_5_2183 allStarts_5_3207

private def allStarts_4_391 : cover 100000000 1 11 4 391 = true := by decide +kernel

private def allStarts_5_647 : cover 100000000 1 10 5 647 = true := by decide +kernel

private def allStarts_6_1671 : cover 100000000 1 9 6 1671 = true := by decide +kernel

private def allStarts_6_5767 : cover 100000000 1 9 6 5767 = true := by decide +kernel

private def allStarts_6_9863 : cover 100000000 1 9 6 9863 = true := by decide +kernel

private def allStarts_5_1671 : cover 100000000 1 10 5 1671 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 1671)
    (by decide) allStarts_6_1671 allStarts_6_5767 allStarts_6_9863 (by decide +kernel)

private def allStarts_6_7815 : cover 100000000 1 9 6 7815 = true := by decide +kernel

private def allStarts_6_11911 : cover 100000000 1 9 6 11911 = true := by decide +kernel

private def allStarts_6_16007 : cover 100000000 1 9 6 16007 = true := by decide +kernel

private def allStarts_5_3719 : cover 100000000 1 10 5 3719 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 3719)
    (by decide) (by decide +kernel) allStarts_6_7815 allStarts_6_11911 allStarts_6_16007

private def allStarts_4_647 : cover 100000000 1 11 4 647 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 10) (d := 4) (a := 647)
    (by decide) allStarts_5_647 allStarts_5_1671 (by decide +kernel) allStarts_5_3719

private def allStarts_3_135 : cover 100000000 1 12 3 135 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 11) (d := 3) (a := 135)
    (by decide) allStarts_4_135 allStarts_4_391 allStarts_4_647 (by decide +kernel)

private def allStarts_5_519 : cover 100000000 1 10 5 519 = true := by decide +kernel

private def allStarts_6_5639 : cover 100000000 1 9 6 5639 = true := by decide +kernel

private def allStarts_6_9735 : cover 100000000 1 9 6 9735 = true := by decide +kernel

private def allStarts_6_13831 : cover 100000000 1 9 6 13831 = true := by decide +kernel

private def allStarts_5_1543 : cover 100000000 1 10 5 1543 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 1543)
    (by decide) (by decide +kernel) allStarts_6_5639 allStarts_6_9735 allStarts_6_13831

private def allStarts_6_3591 : cover 100000000 1 9 6 3591 = true := by decide +kernel

private def allStarts_6_7687 : cover 100000000 1 9 6 7687 = true := by decide +kernel

private def allStarts_6_11783 : cover 100000000 1 9 6 11783 = true := by decide +kernel

private def allStarts_5_3591 : cover 100000000 1 10 5 3591 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 3591)
    (by decide) allStarts_6_3591 allStarts_6_7687 allStarts_6_11783 (by decide +kernel)

private def allStarts_4_519 : cover 100000000 1 11 4 519 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 10) (d := 4) (a := 519)
    (by decide) allStarts_5_519 allStarts_5_1543 (by decide +kernel) allStarts_5_3591

private def allStarts_4_775 : cover 100000000 1 11 4 775 = true := by decide +kernel

private def allStarts_5_1031 : cover 100000000 1 10 5 1031 = true := by decide +kernel

private def allStarts_6_2055 : cover 100000000 1 9 6 2055 = true := by decide +kernel

private def allStarts_6_6151 : cover 100000000 1 9 6 6151 = true := by decide +kernel

private def allStarts_6_10247 : cover 100000000 1 9 6 10247 = true := by decide +kernel

private def allStarts_5_2055 : cover 100000000 1 10 5 2055 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 2055)
    (by decide) allStarts_6_2055 allStarts_6_6151 allStarts_6_10247 (by decide +kernel)

private def allStarts_6_8199 : cover 100000000 1 9 6 8199 = true := by decide +kernel

private def allStarts_6_12295 : cover 100000000 1 9 6 12295 = true := by decide +kernel

private def allStarts_6_16391 : cover 100000000 1 9 6 16391 = true := by decide +kernel

private def allStarts_5_4103 : cover 100000000 1 10 5 4103 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 9) (d := 5) (a := 4103)
    (by decide) (by decide +kernel) allStarts_6_8199 allStarts_6_12295 allStarts_6_16391

private def allStarts_4_1031 : cover 100000000 1 11 4 1031 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 10) (d := 4) (a := 1031)
    (by decide) allStarts_5_1031 allStarts_5_2055 (by decide +kernel) allStarts_5_4103

private def allStarts_3_263 : cover 100000000 1 12 3 263 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 11) (d := 3) (a := 263)
    (by decide) (by decide +kernel) allStarts_4_519 allStarts_4_775 allStarts_4_1031

private def allStarts_2_71 : cover 100000000 1 13 2 71 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 12) (d := 2) (a := 71)
    (by decide) allStarts_3_71 allStarts_3_135 (by decide +kernel) allStarts_3_263

private def allStarts_1_23 : cover 100000000 1 14 1 23 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 13) (d := 1) (a := 23)
    (by decide) (by decide +kernel) allStarts_2_39 allStarts_2_55 allStarts_2_71

private def allStarts_0_11 : cover 100000000 1 15 0 11 = true := 
  cover_join (limit := 100000000) (coeff := 1) (fuel := 14) (d := 0) (a := 11)
    (by decide) allStarts_1_11 allStarts_1_15 (by decide +kernel) allStarts_1_23

private def switchClass_4_45 : cover 1000000000 9 12 4 45 = true := by decide +kernel

private def switchClass_6_2349 : cover 1000000000 9 10 6 2349 = true := by decide +kernel

private def switchClass_6_39213 : cover 1000000000 9 10 6 39213 = true := by decide +kernel

private def switchClass_6_112941 : cover 1000000000 9 10 6 112941 = true := by decide +kernel

private def switchClass_5_2349 : cover 1000000000 9 11 5 2349 = true := 
  cover_join (limit := 1000000000) (coeff := 9) (fuel := 10) (d := 5) (a := 2349)
    (by decide) switchClass_6_2349 switchClass_6_39213 (by decide +kernel) switchClass_6_112941

private def switchClass_5_11565 : cover 1000000000 9 11 5 11565 = true := by decide +kernel

private def switchClass_6_57645 : cover 1000000000 9 10 6 57645 = true := by decide +kernel

private def switchClass_6_94509 : cover 1000000000 9 10 6 94509 = true := by decide +kernel

private def switchClass_6_131373 : cover 1000000000 9 10 6 131373 = true := by decide +kernel

private def switchClass_5_20781 : cover 1000000000 9 11 5 20781 = true := 
  cover_join (limit := 1000000000) (coeff := 9) (fuel := 10) (d := 5) (a := 20781)
    (by decide) (by decide +kernel) switchClass_6_57645 switchClass_6_94509 switchClass_6_131373

private def switchClass_4_2349 : cover 1000000000 9 12 4 2349 = true := 
  cover_join (limit := 1000000000) (coeff := 9) (fuel := 11) (d := 4) (a := 2349)
    (by decide) switchClass_5_2349 switchClass_5_11565 switchClass_5_20781 (by decide +kernel)

private def switchClass_6_16173 : cover 1000000000 9 10 6 16173 = true := by decide +kernel

private def switchClass_6_53037 : cover 1000000000 9 10 6 53037 = true := by decide +kernel

private def switchClass_6_89901 : cover 1000000000 9 10 6 89901 = true := by decide +kernel

private def switchClass_5_16173 : cover 1000000000 9 11 5 16173 = true := 
  cover_join (limit := 1000000000) (coeff := 9) (fuel := 10) (d := 5) (a := 16173)
    (by decide) switchClass_6_16173 switchClass_6_53037 switchClass_6_89901 (by decide +kernel)

private def switchClass_5_25389 : cover 1000000000 9 11 5 25389 = true := by decide +kernel

private def switchClass_6_34605 : cover 1000000000 9 10 6 34605 = true := by decide +kernel

private def switchClass_6_71469 : cover 1000000000 9 10 6 71469 = true := by decide +kernel

private def switchClass_6_108333 : cover 1000000000 9 10 6 108333 = true := by decide +kernel

private def switchClass_5_34605 : cover 1000000000 9 11 5 34605 = true := 
  cover_join (limit := 1000000000) (coeff := 9) (fuel := 10) (d := 5) (a := 34605)
    (by decide) switchClass_6_34605 switchClass_6_71469 switchClass_6_108333 (by decide +kernel)

private def switchClass_4_6957 : cover 1000000000 9 12 4 6957 = true := 
  cover_join (limit := 1000000000) (coeff := 9) (fuel := 11) (d := 4) (a := 6957)
    (by decide) (by decide +kernel) switchClass_5_16173 switchClass_5_25389 switchClass_5_34605

private def switchClass_3_45 : cover 1000000000 9 13 3 45 = true := 
  cover_join (limit := 1000000000) (coeff := 9) (fuel := 12) (d := 3) (a := 45)
    (by decide) switchClass_4_45 switchClass_4_2349 (by decide +kernel) switchClass_4_6957

private def switchClass_6_1197 : cover 1000000000 9 10 6 1197 = true := by decide +kernel

private def switchClass_6_74925 : cover 1000000000 9 10 6 74925 = true := by decide +kernel

private def switchClass_6_111789 : cover 1000000000 9 10 6 111789 = true := by decide +kernel

private def switchClass_5_1197 : cover 1000000000 9 11 5 1197 = true := 
  cover_join (limit := 1000000000) (coeff := 9) (fuel := 10) (d := 5) (a := 1197)
    (by decide) switchClass_6_1197 (by decide +kernel) switchClass_6_74925 switchClass_6_111789

private def switchClass_6_56493 : cover 1000000000 9 10 6 56493 = true := by decide +kernel

private def switchClass_6_93357 : cover 1000000000 9 10 6 93357 = true := by decide +kernel

private def switchClass_6_130221 : cover 1000000000 9 10 6 130221 = true := by decide +kernel

private def switchClass_5_19629 : cover 1000000000 9 11 5 19629 = true := 
  cover_join (limit := 1000000000) (coeff := 9) (fuel := 10) (d := 5) (a := 19629)
    (by decide) (by decide +kernel) switchClass_6_56493 switchClass_6_93357 switchClass_6_130221

private def switchClass_5_28845 : cover 1000000000 9 11 5 28845 = true := by decide +kernel

private def switchClass_4_1197 : cover 1000000000 9 12 4 1197 = true := 
  cover_join (limit := 1000000000) (coeff := 9) (fuel := 11) (d := 4) (a := 1197)
    (by decide) switchClass_5_1197 (by decide +kernel) switchClass_5_19629 switchClass_5_28845

private def switchClass_4_3501 : cover 1000000000 9 12 4 3501 = true := by decide +kernel

private def switchClass_6_5805 : cover 1000000000 9 10 6 5805 = true := by decide +kernel

private def switchClass_6_42669 : cover 1000000000 9 10 6 42669 = true := by decide +kernel

private def switchClass_6_116397 : cover 1000000000 9 10 6 116397 = true := by decide +kernel

private def switchClass_5_5805 : cover 1000000000 9 11 5 5805 = true := 
  cover_join (limit := 1000000000) (coeff := 9) (fuel := 10) (d := 5) (a := 5805)
    (by decide) switchClass_6_5805 switchClass_6_42669 (by decide +kernel) switchClass_6_116397

private def switchClass_6_24237 : cover 1000000000 9 10 6 24237 = true := by decide +kernel

private def switchClass_6_61101 : cover 1000000000 9 10 6 61101 = true := by decide +kernel

private def switchClass_6_97965 : cover 1000000000 9 10 6 97965 = true := by decide +kernel

private def switchClass_5_24237 : cover 1000000000 9 11 5 24237 = true := 
  cover_join (limit := 1000000000) (coeff := 9) (fuel := 10) (d := 5) (a := 24237)
    (by decide) switchClass_6_24237 switchClass_6_61101 switchClass_6_97965 (by decide +kernel)

private def switchClass_5_33453 : cover 1000000000 9 11 5 33453 = true := by decide +kernel

private def switchClass_4_5805 : cover 1000000000 9 12 4 5805 = true := 
  cover_join (limit := 1000000000) (coeff := 9) (fuel := 11) (d := 4) (a := 5805)
    (by decide) switchClass_5_5805 (by decide +kernel) switchClass_5_24237 switchClass_5_33453

private def switchClass_3_1197 : cover 1000000000 9 13 3 1197 = true := 
  cover_join (limit := 1000000000) (coeff := 9) (fuel := 12) (d := 3) (a := 1197)
    (by decide) switchClass_4_1197 switchClass_4_3501 switchClass_4_5805 (by decide +kernel)

private def switchClass_7_149229 : cover 1000000000 9 9 7 149229 = true := by decide +kernel

private def switchClass_8_444141 : cover 1000000000 9 8 8 444141 = true := by decide +kernel

private def switchClass_8_1033965 : cover 1000000000 9 8 8 1033965 = true := by decide +kernel

private def switchClass_8_1623789 : cover 1000000000 9 8 8 1623789 = true := by decide +kernel

private def switchClass_8_2213613 : cover 1000000000 9 8 8 2213613 = true := by decide +kernel

private def switchClass_7_444141 : cover 1000000000 9 9 7 444141 = true := 
  cover_join (limit := 1000000000) (coeff := 9) (fuel := 8) (d := 7) (a := 444141)
    (by decide) switchClass_8_444141 switchClass_8_1033965 switchClass_8_1623789 switchClass_8_2213613

private def switchClass_6_1773 : cover 1000000000 9 10 6 1773 = true := 
  cover_join (limit := 1000000000) (coeff := 9) (fuel := 9) (d := 6) (a := 1773)
    (by decide) (by decide +kernel) switchClass_7_149229 (by decide +kernel) switchClass_7_444141

private def switchClass_5_1773 : cover 1000000000 9 11 5 1773 = true := 
  cover_join (limit := 1000000000) (coeff := 9) (fuel := 10) (d := 5) (a := 1773)
    (by decide) switchClass_6_1773 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def switchClass_4_1773 : cover 1000000000 9 12 4 1773 = true := 
  cover_join (limit := 1000000000) (coeff := 9) (fuel := 11) (d := 4) (a := 1773)
    (by decide) switchClass_5_1773 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def switchClass_3_1773 : cover 1000000000 9 13 3 1773 = true := 
  cover_join (limit := 1000000000) (coeff := 9) (fuel := 12) (d := 3) (a := 1773)
    (by decide) switchClass_4_1773 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def switchClass_2_45 : cover 1000000000 9 14 2 45 = true := 
  cover_join (limit := 1000000000) (coeff := 9) (fuel := 13) (d := 2) (a := 45)
    (by decide) switchClass_3_45 (by decide +kernel) switchClass_3_1197 switchClass_3_1773

private def switchClass_8_94797 : cover 1000000000 9 8 8 94797 = true := by decide +kernel

private def switchClass_8_684621 : cover 1000000000 9 8 8 684621 = true := by decide +kernel

private def switchClass_8_1274445 : cover 1000000000 9 8 8 1274445 = true := by decide +kernel

private def switchClass_8_1864269 : cover 1000000000 9 8 8 1864269 = true := by decide +kernel

private def switchClass_7_94797 : cover 1000000000 9 9 7 94797 = true := 
  cover_join (limit := 1000000000) (coeff := 9) (fuel := 8) (d := 7) (a := 94797)
    (by decide) switchClass_8_94797 switchClass_8_684621 switchClass_8_1274445 switchClass_8_1864269

private def switchClass_7_389709 : cover 1000000000 9 9 7 389709 = true := by decide +kernel

private def switchClass_6_94797 : cover 1000000000 9 10 6 94797 = true := 
  cover_join (limit := 1000000000) (coeff := 9) (fuel := 9) (d := 6) (a := 94797)
    (by decide) switchClass_7_94797 (by decide +kernel) switchClass_7_389709 (by decide +kernel)

private def switchClass_5_21069 : cover 1000000000 9 11 5 21069 = true := 
  cover_join (limit := 1000000000) (coeff := 9) (fuel := 10) (d := 5) (a := 21069)
    (by decide) (by decide +kernel) (by decide +kernel) switchClass_6_94797 (by decide +kernel)

private def switchClass_4_2637 : cover 1000000000 9 12 4 2637 = true := 
  cover_join (limit := 1000000000) (coeff := 9) (fuel := 11) (d := 4) (a := 2637)
    (by decide) (by decide +kernel) (by decide +kernel) switchClass_5_21069 (by decide +kernel)

private def switchClass_3_333 : cover 1000000000 9 13 3 333 = true := 
  cover_join (limit := 1000000000) (coeff := 9) (fuel := 12) (d := 3) (a := 333)
    (by decide) (by decide +kernel) switchClass_4_2637 (by decide +kernel) (by decide +kernel)

private def switchClass_6_909 : cover 1000000000 9 10 6 909 = true := by decide +kernel

private def switchClass_6_74637 : cover 1000000000 9 10 6 74637 = true := by decide +kernel

private def switchClass_6_111501 : cover 1000000000 9 10 6 111501 = true := by decide +kernel

private def switchClass_5_909 : cover 1000000000 9 11 5 909 = true := 
  cover_join (limit := 1000000000) (coeff := 9) (fuel := 10) (d := 5) (a := 909)
    (by decide) switchClass_6_909 (by decide +kernel) switchClass_6_74637 switchClass_6_111501

private def switchClass_5_10125 : cover 1000000000 9 11 5 10125 = true := by decide +kernel

private def switchClass_6_19341 : cover 1000000000 9 10 6 19341 = true := by decide +kernel

private def switchClass_6_93069 : cover 1000000000 9 10 6 93069 = true := by decide +kernel

private def switchClass_6_129933 : cover 1000000000 9 10 6 129933 = true := by decide +kernel

private def switchClass_5_19341 : cover 1000000000 9 11 5 19341 = true := 
  cover_join (limit := 1000000000) (coeff := 9) (fuel := 10) (d := 5) (a := 19341)
    (by decide) switchClass_6_19341 (by decide +kernel) switchClass_6_93069 switchClass_6_129933

private def switchClass_4_909 : cover 1000000000 9 12 4 909 = true := 
  cover_join (limit := 1000000000) (coeff := 9) (fuel := 11) (d := 4) (a := 909)
    (by decide) switchClass_5_909 switchClass_5_10125 switchClass_5_19341 (by decide +kernel)

private def switchClass_4_3213 : cover 1000000000 9 12 4 3213 = true := by decide +kernel

private def switchClass_6_5517 : cover 1000000000 9 10 6 5517 = true := by decide +kernel

private def switchClass_6_79245 : cover 1000000000 9 10 6 79245 = true := by decide +kernel

private def switchClass_6_116109 : cover 1000000000 9 10 6 116109 = true := by decide +kernel

private def switchClass_5_5517 : cover 1000000000 9 11 5 5517 = true := 
  cover_join (limit := 1000000000) (coeff := 9) (fuel := 10) (d := 5) (a := 5517)
    (by decide) switchClass_6_5517 (by decide +kernel) switchClass_6_79245 switchClass_6_116109

private def switchClass_6_23949 : cover 1000000000 9 10 6 23949 = true := by decide +kernel

private def switchClass_6_60813 : cover 1000000000 9 10 6 60813 = true := by decide +kernel

private def switchClass_6_134541 : cover 1000000000 9 10 6 134541 = true := by decide +kernel

private def switchClass_5_23949 : cover 1000000000 9 11 5 23949 = true := 
  cover_join (limit := 1000000000) (coeff := 9) (fuel := 10) (d := 5) (a := 23949)
    (by decide) switchClass_6_23949 switchClass_6_60813 (by decide +kernel) switchClass_6_134541

private def switchClass_5_33165 : cover 1000000000 9 11 5 33165 = true := by decide +kernel

private def switchClass_4_5517 : cover 1000000000 9 12 4 5517 = true := 
  cover_join (limit := 1000000000) (coeff := 9) (fuel := 11) (d := 4) (a := 5517)
    (by decide) switchClass_5_5517 (by decide +kernel) switchClass_5_23949 switchClass_5_33165

private def switchClass_3_909 : cover 1000000000 9 13 3 909 = true := 
  cover_join (limit := 1000000000) (coeff := 9) (fuel := 12) (d := 3) (a := 909)
    (by decide) switchClass_4_909 switchClass_4_3213 switchClass_4_5517 (by decide +kernel)

private def switchClass_4_2061 : cover 1000000000 9 12 4 2061 = true := by decide +kernel

private def switchClass_6_4365 : cover 1000000000 9 10 6 4365 = true := by decide +kernel

private def switchClass_6_41229 : cover 1000000000 9 10 6 41229 = true := by decide +kernel

private def switchClass_6_114957 : cover 1000000000 9 10 6 114957 = true := by decide +kernel

private def switchClass_5_4365 : cover 1000000000 9 11 5 4365 = true := 
  cover_join (limit := 1000000000) (coeff := 9) (fuel := 10) (d := 5) (a := 4365)
    (by decide) switchClass_6_4365 switchClass_6_41229 (by decide +kernel) switchClass_6_114957

private def switchClass_5_13581 : cover 1000000000 9 11 5 13581 = true := by decide +kernel

private def switchClass_6_59661 : cover 1000000000 9 10 6 59661 = true := by decide +kernel

private def switchClass_6_96525 : cover 1000000000 9 10 6 96525 = true := by decide +kernel

private def switchClass_6_133389 : cover 1000000000 9 10 6 133389 = true := by decide +kernel

private def switchClass_5_22797 : cover 1000000000 9 11 5 22797 = true := 
  cover_join (limit := 1000000000) (coeff := 9) (fuel := 10) (d := 5) (a := 22797)
    (by decide) (by decide +kernel) switchClass_6_59661 switchClass_6_96525 switchClass_6_133389

private def switchClass_4_4365 : cover 1000000000 9 12 4 4365 = true := 
  cover_join (limit := 1000000000) (coeff := 9) (fuel := 11) (d := 4) (a := 4365)
    (by decide) switchClass_5_4365 switchClass_5_13581 switchClass_5_22797 (by decide +kernel)

private def switchClass_5_8973 : cover 1000000000 9 11 5 8973 = true := by decide +kernel

private def switchClass_6_18189 : cover 1000000000 9 10 6 18189 = true := by decide +kernel

private def switchClass_6_55053 : cover 1000000000 9 10 6 55053 = true := by decide +kernel

private def switchClass_6_91917 : cover 1000000000 9 10 6 91917 = true := by decide +kernel

private def switchClass_5_18189 : cover 1000000000 9 11 5 18189 = true := 
  cover_join (limit := 1000000000) (coeff := 9) (fuel := 10) (d := 5) (a := 18189)
    (by decide) switchClass_6_18189 switchClass_6_55053 switchClass_6_91917 (by decide +kernel)

private def switchClass_6_36621 : cover 1000000000 9 10 6 36621 = true := by decide +kernel

private def switchClass_6_73485 : cover 1000000000 9 10 6 73485 = true := by decide +kernel

private def switchClass_6_147213 : cover 1000000000 9 10 6 147213 = true := by decide +kernel

private def switchClass_5_36621 : cover 1000000000 9 11 5 36621 = true := 
  cover_join (limit := 1000000000) (coeff := 9) (fuel := 10) (d := 5) (a := 36621)
    (by decide) switchClass_6_36621 switchClass_6_73485 (by decide +kernel) switchClass_6_147213

private def switchClass_4_8973 : cover 1000000000 9 12 4 8973 = true := 
  cover_join (limit := 1000000000) (coeff := 9) (fuel := 11) (d := 4) (a := 8973)
    (by decide) switchClass_5_8973 switchClass_5_18189 (by decide +kernel) switchClass_5_36621

private def switchClass_3_2061 : cover 1000000000 9 13 3 2061 = true := 
  cover_join (limit := 1000000000) (coeff := 9) (fuel := 12) (d := 3) (a := 2061)
    (by decide) switchClass_4_2061 switchClass_4_4365 (by decide +kernel) switchClass_4_8973

private def switchClass_2_333 : cover 1000000000 9 14 2 333 = true := 
  cover_join (limit := 1000000000) (coeff := 9) (fuel := 13) (d := 2) (a := 333)
    (by decide) switchClass_3_333 switchClass_3_909 (by decide +kernel) switchClass_3_2061

private def switchClass_6_70173 : cover 1000000000 9 10 6 70173 = true := by decide +kernel

private def switchClass_8_143901 : cover 1000000000 9 8 8 143901 = true := by decide +kernel

private def switchClass_8_733725 : cover 1000000000 9 8 8 733725 = true := by decide +kernel

private def switchClass_8_1323549 : cover 1000000000 9 8 8 1323549 = true := by decide +kernel

private def switchClass_8_1913373 : cover 1000000000 9 8 8 1913373 = true := by decide +kernel

private def switchClass_7_143901 : cover 1000000000 9 9 7 143901 = true := 
  cover_join (limit := 1000000000) (coeff := 9) (fuel := 8) (d := 7) (a := 143901)
    (by decide) switchClass_8_143901 switchClass_8_733725 switchClass_8_1323549 switchClass_8_1913373

private def switchClass_7_291357 : cover 1000000000 9 9 7 291357 = true := by decide +kernel

private def switchClass_7_438813 : cover 1000000000 9 9 7 438813 = true := by decide +kernel

private def switchClass_7_586269 : cover 1000000000 9 9 7 586269 = true := by decide +kernel

private def switchClass_6_143901 : cover 1000000000 9 10 6 143901 = true := 
  cover_join (limit := 1000000000) (coeff := 9) (fuel := 9) (d := 6) (a := 143901)
    (by decide) switchClass_7_143901 switchClass_7_291357 switchClass_7_438813 switchClass_7_586269

private def switchClass_5_33309 : cover 1000000000 9 11 5 33309 = true := 
  cover_join (limit := 1000000000) (coeff := 9) (fuel := 10) (d := 5) (a := 33309)
    (by decide) (by decide +kernel) switchClass_6_70173 (by decide +kernel) switchClass_6_143901

private def switchClass_4_5661 : cover 1000000000 9 12 4 5661 = true := 
  cover_join (limit := 1000000000) (coeff := 9) (fuel := 11) (d := 4) (a := 5661)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) switchClass_5_33309

private def switchClass_3_1053 : cover 1000000000 9 13 3 1053 = true := 
  cover_join (limit := 1000000000) (coeff := 9) (fuel := 12) (d := 3) (a := 1053)
    (by decide) (by decide +kernel) (by decide +kernel) switchClass_4_5661 (by decide +kernel)

private def switchClass_2_477 : cover 1000000000 9 14 2 477 = true := 
  cover_join (limit := 1000000000) (coeff := 9) (fuel := 13) (d := 2) (a := 477)
    (by decide) (by decide +kernel) switchClass_3_1053 (by decide +kernel) (by decide +kernel)

private def switchClass_1_45 : cover 1000000000 9 15 1 45 = true := 
  cover_join (limit := 1000000000) (coeff := 9) (fuel := 14) (d := 1) (a := 45)
    (by decide) switchClass_2_45 (by decide +kernel) switchClass_2_333 switchClass_2_477

/-- Every starting value n/4 from n=8 through n=100000000 reaches an
integer after at most forty iterations. -/
theorem initial_segment (n : ℕ) (lo : 8 ≤ n) (hi : n ≤ 100000000) :
    ∃ j ≤ 40, (OMA.S_oeis_a087665.b n j).den = 1 := by
  have root (a : ℕ) (pass : cover 100000000 1 15 0 a = true)
      (eqn : a+4*((n-8)/4) = n) :
      ∃ j ≤ 40, (OMA.S_oeis_a087665.b n j).den = 1 := by
    have bound : a + 1*4^(0+1)*((n-8)/4) ≤ 100000000 := by
      change a+4*((n-8)/4) ≤ 100000000
      rwa [eqn]
    obtain ⟨j, hj, hd⟩ := cover_sound 100000000 1 15 0 a ((n-8)/4) bound (by decide) pass
    change 4 ∣ quarterStep^[j] (a + 4*((n-8)/4)) at hd
    rw [eqn] at hd
    exact ⟨j, hj, OMA.R_oeis_a087665_R2_H2_R1.denominator_of_four_dvd hd⟩
  rcases (show n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 by omega) with h|h|h|h
  · exact root 8 (by decide +kernel) (by omega)
  · exact root 9 allStarts_0_9 (by omega)
  · exact root 10 allStarts_0_10 (by omega)
  · exact root 11 allStarts_0_11 (by omega)

theorem assigned_range : OMA.R_oeis_a087665_R2_H2_R1.H1 := by
  intro n hr hn
  have eqn : 45+144*(n/144) = n := by omega
  have bound : 45+9*4^(1+1)*(n/144) ≤ 1000000000 := by
    change 45+144*(n/144) ≤ 1000000000
    rwa [eqn]
  obtain ⟨j, hj, hd⟩ := cover_sound 1000000000 9 15 1 45 (n/144) bound (by decide) switchClass_1_45
  change 4 ∣ quarterStep^[j] (45 + 144*(n/144)) at hd
  rw [eqn] at hd
  exact ⟨j, hj, hd⟩

end QuarterCertificate

theorem OMA.solution : OMA.R_oeis_a087665_R2_H2_R1.H1 := QuarterCertificate.assigned_range
