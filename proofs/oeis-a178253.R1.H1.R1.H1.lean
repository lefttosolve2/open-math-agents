import OMAReductions.R_oeis_a178253_R1_H1_R1

/-!
OEIS A178253, bases congruent to 9 modulo 16. Following @ayame-aqua
in the preceding reduction, split the exponent plane into chambers
where the terms of a power do not overlap, and exceptional rays.
The chamber boundaries here are the reciprocal Farey fractions of
order five. Off the strips the fifth power always suffices.
-/

namespace WeightFour
open OMA.R_oeis_a178253_R1_H1_R1

def Good (n : ℕ) := ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 (n ^ m)).sum

theorem decompose {y : ℕ} (hmod : y % 16 = 9) (hsum : (Nat.digits 2 y).sum = 4) :
    ∃ b c : ℕ, 4 ≤ b ∧ b < c ∧ y = 9 + 2^b + 2^c := by
  have h9 : (Nat.digits 2 9).sum = 2 := by decide
  have hpos : 0 < y/16 := by
    by_contra!
    have hy : y = 9 := by omega
    rw [hy,h9] at hsum
    omega
  have he : y = 9+2^4*(y/16) := by omega
  rw [he,OMA.R_oeis_a178253_R1.IFam.digits_two_add_pow_of_lt (by decide) hpos,h9] at hsum
  obtain ⟨r,a,ha,hq⟩ := OMA.R_oeis_a178253_R1.decomp_weight_two (y/16) (by omega)
  refine ⟨r+4,r+4+a,by omega,by omega,?_⟩
  rw [he,hq]
  simp only [pow_add]
  ring

def nest (u v : ℕ) : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | (c,i,j)::xs => c + 2^(i*u+j*v)*nest u v xs

def separated (L M : ℕ) (xs : List (ℕ × ℕ × ℕ)) : Bool :=
  xs.all (fun z => z.1 < 65536 && z.1 < 2^(z.2.1*L+z.2.2*M))

def nibble (n : ℕ) := n%2 + n/2%2 + n/4%2 + n/8%2
def small (n : ℕ) := nibble (n%16) + nibble (n/16%16) + nibble (n/256%16) + nibble (n/4096%16)

def count (xs : List (ℕ × ℕ × ℕ)) := (xs.map (fun z => small z.1)).sum

theorem digitCount (u v L M : ℕ) (hu : L ≤ u) (hv : M ≤ v) (xs : List (ℕ × ℕ × ℕ))
    (h : separated L M xs = true) : (Nat.digits 2 (nest u v xs)).sum = count xs := by
  induction xs with
  | nil => simp [nest,count]
  | cons z xs ih =>
    obtain ⟨c,i,j⟩ := z
    simp only [separated,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    have hk : c < 2^(i*u+j*v) := lt_of_lt_of_le h.1.2
      (Nat.pow_le_pow_right (by decide) (by gcongr))
    rw [nest,digits_split_pow (k := i*u+j*v)]
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hk,
      Nat.add_mul_div_left _ _ (by positivity : 0 < 2^(i*u+j*v)),
      Nat.div_eq_of_lt hk,Nat.zero_add,ih h.2]
    rw [show (Nat.digits 2 c).sum = small c from (pop16_eq c h.1.1).symm]
    rfl

def eval (P : List ℕ) (X : ℕ) := P.foldr (fun c acc => c + X*acc) 0


private theorem chamber0 (u v : ℕ) (hu : 6 ≤ u) (hv : 16 ≤ v) :
    Good (9+2^(1*u+4*v)+2^(1*u+5*v)) := by
  refine ⟨5,by decide,?_⟩
  let xs : List (ℕ × ℕ × ℕ) := [(59049,1,4),(32805,0,1),(32805,1,3),(7290,0,1),(14580,0,1),(7290,1,2),(810,0,1),(2430,0,1),(2430,0,1),(810,1,1),(45,0,1),(180,0,1),(270,0,1),(180,0,1),(45,1,0),(1,0,1),(5,0,1),(10,0,1),(10,0,1),(5,0,1),(1,1,1)]
  have he : (9+2^(1*u+4*v)+2^(1*u+5*v))^5 = nest u v xs := by
    simp only [xs,nest,pow_add,pow_mul']
    ring
  rw [he,digitCount u v 6 16 hu hv xs (by decide +kernel)]
  exact Nat.odd_iff.mpr (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem ray0u0 (v : ℕ) (h : 1 ≤ v) : Good (9+2^(1*0+4*v)+2^(1*0+5*v)) := by
  have go (w : ℕ) (hw : 1 ≤ w) : Good (9+2^(0+4*w)+2^(0+5*w)) := by
    have he : 9+2^(0+4*w)+2^(0+5*w) = eval [9,0,0,0,1,1] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,0,0,1,1]) (t := w) (fuel := 46)
      (m := 6) (t0 := 19) (start := 1) (ms := [5,4,2,7,3,4,4,5,4,5,8,5,5,6,5,9,6,6]) hw (by decide +kernel)
  have e := go (v+0) (by omega)
  rwa [show 0+4*(v+0)=(1*0+4*v) by omega,show 0+5*(v+0)=(1*0+5*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray0u1 (v : ℕ) (h : 1 ≤ v) : Good (9+2^(1*1+4*v)+2^(1*1+5*v)) := by
  have go (w : ℕ) (hw : 1 ≤ w) : Good (9+2^(1+4*w)+2^(1+5*w)) := by
    have he : 9+2^(1+4*w)+2^(1+5*w) = eval [9,0,0,0,2,2] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,0,0,2,2]) (t := w) (fuel := 39)
      (m := 5) (t0 := 17) (start := 1) (ms := [5,3,2,4,3,4,4,5,4,6,5,7,7,5,8,5]) hw (by decide +kernel)
  have e := go (v+0) (by omega)
  rwa [show 1+4*(v+0)=(1*1+4*v) by omega,show 1+5*(v+0)=(1*1+5*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray0u2 (v : ℕ) (h : 1 ≤ v) : Good (9+2^(1*2+4*v)+2^(1*2+5*v)) := by
  have go (w : ℕ) (hw : 1 ≤ w) : Good (9+2^(2+4*w)+2^(2+5*w)) := by
    have he : 9+2^(2+4*w)+2^(2+5*w) = eval [9,0,0,0,4,4] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,0,0,4,4]) (t := w) (fuel := 49)
      (m := 5) (t0 := 18) (start := 1) (ms := [2,3,2,12,3,4,4,6,4,7,5,6,9,5,10,5,5]) hw (by decide +kernel)
  have e := go (v+0) (by omega)
  rwa [show 2+4*(v+0)=(1*2+4*v) by omega,show 2+5*(v+0)=(1*2+5*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray0u3 (v : ℕ) (h : 1 ≤ v) : Good (9+2^(1*3+4*v)+2^(1*3+5*v)) := by
  have go (w : ℕ) (hw : 1 ≤ w) : Good (9+2^(3+4*w)+2^(3+5*w)) := by
    have he : 9+2^(3+4*w)+2^(3+5*w) = eval [9,0,0,0,8,8] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,0,0,8,8]) (t := w) (fuel := 47)
      (m := 6) (t0 := 25) (start := 1) (ms := [2,3,2,5,3,4,4,5,4,5,6,5,5,6,5,7,6,6,6,6,6,6,6,6]) hw (by decide +kernel)
  have e := go (v+0) (by omega)
  rwa [show 3+4*(v+0)=(1*3+4*v) by omega,show 3+5*(v+0)=(1*3+5*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray0u4 (v : ℕ) (h : 1 ≤ v) : Good (9+2^(1*4+4*v)+2^(1*4+5*v)) := by
  have go (w : ℕ) (hw : 1 ≤ w) : Good (9+2^(4+4*w)+2^(4+5*w)) := by
    have he : 9+2^(4+4*w)+2^(4+5*w) = eval [9,0,0,0,16,16] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,0,0,16,16]) (t := w) (fuel := 39)
      (m := 5) (t0 := 25) (start := 1) (ms := [2,3,2,5,3,4,4,6,4,6,5,8,6,5,6,5,5,5,5,5,5,5,5,5]) hw (by decide +kernel)
  have e := go (v+0) (by omega)
  rwa [show 4+4*(v+0)=(1*4+4*v) by omega,show 4+5*(v+0)=(1*4+5*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray0u5 (v : ℕ) (h : 1 ≤ v) : Good (9+2^(1*5+4*v)+2^(1*5+5*v)) := by
  have go (w : ℕ) (hw : 2 ≤ w) : Good (9+2^(1+4*w)+2^(0+5*w)) := by
    have he : 9+2^(1+4*w)+2^(0+5*w) = eval [9,0,0,0,2,1] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,0,0,2,1]) (t := w) (fuel := 100)
      (m := 9) (t0 := 30) (start := 2) (ms := [2,3,2,6,3,4,4,5,4,5,6,5,5,7,5,6,8,8,9,7,8,11,10,9,11,9,9,11]) hw (by decide +kernel)
  have e := go (v+1) (by omega)
  rwa [show 1+4*(v+1)=(1*5+4*v) by omega,show 0+5*(v+1)=(1*5+5*v) by omega] at e

private theorem edge0u (u v : ℕ) (h : 4 ≤ (1*u+4*v)) (g : (1*u+4*v) < (1*u+5*v)) (lim : u < 6) :
    Good (9+2^(1*u+4*v)+2^(1*u+5*v)) := by
  interval_cases u
  · exact ray0u0 v (by omega)
  · exact ray0u1 v (by omega)
  · exact ray0u2 v (by omega)
  · exact ray0u3 v (by omega)
  · exact ray0u4 v (by omega)
  · exact ray0u5 v (by omega)

set_option maxRecDepth 8000 in
private theorem ray0v1 (u : ℕ) (h : 0 ≤ u) : Good (9+2^(1*u+4*1)+2^(1*u+5*1)) := by
  have go (w : ℕ) (hw : 4 ≤ w) : Good (9+2^(0+1*w)+2^(1+1*w)) := by
    have he : 9+2^(0+1*w)+2^(1+1*w) = eval [9,3] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,3]) (t := w) (fuel := 3)
      (m := 2) (t0 := 7) (start := 4) (ms := [5,5,2]) hw (by decide +kernel)
  have e := go (u+4) (by omega)
  rwa [show 0+1*(u+4)=(1*u+4*1) by omega,show 1+1*(u+4)=(1*u+5*1) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray0v2 (u : ℕ) (h : 0 ≤ u) : Good (9+2^(1*u+4*2)+2^(1*u+5*2)) := by
  have go (w : ℕ) (hw : 8 ≤ w) : Good (9+2^(0+1*w)+2^(2+1*w)) := by
    have he : 9+2^(0+1*w)+2^(2+1*w) = eval [9,5] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,5]) (t := w) (fuel := 3)
      (m := 3) (t0 := 11) (start := 8) (ms := [4,3,3]) hw (by decide +kernel)
  have e := go (u+8) (by omega)
  rwa [show 0+1*(u+8)=(1*u+4*2) by omega,show 2+1*(u+8)=(1*u+5*2) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray0v3 (u : ℕ) (h : 0 ≤ u) : Good (9+2^(1*u+4*3)+2^(1*u+5*3)) := by
  have go (w : ℕ) (hw : 12 ≤ w) : Good (9+2^(0+1*w)+2^(3+1*w)) := by
    have he : 9+2^(0+1*w)+2^(3+1*w) = eval [9,9] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,9]) (t := w) (fuel := 0)
      (m := 2) (t0 := 12) (start := 12) (ms := []) hw (by decide +kernel)
  have e := go (u+12) (by omega)
  rwa [show 0+1*(u+12)=(1*u+4*3) by omega,show 3+1*(u+12)=(1*u+5*3) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray0v4 (u : ℕ) (h : 0 ≤ u) : Good (9+2^(1*u+4*4)+2^(1*u+5*4)) := by
  have go (w : ℕ) (hw : 16 ≤ w) : Good (9+2^(0+1*w)+2^(4+1*w)) := by
    have he : 9+2^(0+1*w)+2^(4+1*w) = eval [9,17] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,17]) (t := w) (fuel := 27)
      (m := 7) (t0 := 32) (start := 16) (ms := [7,4,12,5,5,6,6,7,6,7,7,10,7,13,7,8]) hw (by decide +kernel)
  have e := go (u+16) (by omega)
  rwa [show 0+1*(u+16)=(1*u+4*4) by omega,show 4+1*(u+16)=(1*u+5*4) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray0v5 (u : ℕ) (h : 0 ≤ u) : Good (9+2^(1*u+4*5)+2^(1*u+5*5)) := by
  have go (w : ℕ) (hw : 20 ≤ w) : Good (9+2^(0+1*w)+2^(5+1*w)) := by
    have he : 9+2^(0+1*w)+2^(5+1*w) = eval [9,33] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,33]) (t := w) (fuel := 0)
      (m := 3) (t0 := 20) (start := 20) (ms := []) hw (by decide +kernel)
  have e := go (u+20) (by omega)
  rwa [show 0+1*(u+20)=(1*u+4*5) by omega,show 5+1*(u+20)=(1*u+5*5) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray0v6 (u : ℕ) (h : 0 ≤ u) : Good (9+2^(1*u+4*6)+2^(1*u+5*6)) := by
  have go (w : ℕ) (hw : 24 ≤ w) : Good (9+2^(0+1*w)+2^(6+1*w)) := by
    have he : 9+2^(0+1*w)+2^(6+1*w) = eval [9,65] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,65]) (t := w) (fuel := 0)
      (m := 4) (t0 := 24) (start := 24) (ms := []) hw (by decide +kernel)
  have e := go (u+24) (by omega)
  rwa [show 0+1*(u+24)=(1*u+4*6) by omega,show 6+1*(u+24)=(1*u+5*6) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray0v7 (u : ℕ) (h : 0 ≤ u) : Good (9+2^(1*u+4*7)+2^(1*u+5*7)) := by
  have go (w : ℕ) (hw : 28 ≤ w) : Good (9+2^(0+1*w)+2^(7+1*w)) := by
    have he : 9+2^(0+1*w)+2^(7+1*w) = eval [9,129] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,129]) (t := w) (fuel := 0)
      (m := 4) (t0 := 28) (start := 28) (ms := []) hw (by decide +kernel)
  have e := go (u+28) (by omega)
  rwa [show 0+1*(u+28)=(1*u+4*7) by omega,show 7+1*(u+28)=(1*u+5*7) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray0v8 (u : ℕ) (h : 0 ≤ u) : Good (9+2^(1*u+4*8)+2^(1*u+5*8)) := by
  have go (w : ℕ) (hw : 32 ≤ w) : Good (9+2^(0+1*w)+2^(8+1*w)) := by
    have he : 9+2^(0+1*w)+2^(8+1*w) = eval [9,257] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,257]) (t := w) (fuel := 27)
      (m := 6) (t0 := 46) (start := 32) (ms := [5,5,6,5,6,5,6,6,6,6,8,6,6,8]) hw (by decide +kernel)
  have e := go (u+32) (by omega)
  rwa [show 0+1*(u+32)=(1*u+4*8) by omega,show 8+1*(u+32)=(1*u+5*8) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray0v9 (u : ℕ) (h : 0 ≤ u) : Good (9+2^(1*u+4*9)+2^(1*u+5*9)) := by
  have go (w : ℕ) (hw : 36 ≤ w) : Good (9+2^(0+1*w)+2^(9+1*w)) := by
    have he : 9+2^(0+1*w)+2^(9+1*w) = eval [9,513] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,513]) (t := w) (fuel := 0)
      (m := 4) (t0 := 36) (start := 36) (ms := []) hw (by decide +kernel)
  have e := go (u+36) (by omega)
  rwa [show 0+1*(u+36)=(1*u+4*9) by omega,show 9+1*(u+36)=(1*u+5*9) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray0v10 (u : ℕ) (h : 0 ≤ u) : Good (9+2^(1*u+4*10)+2^(1*u+5*10)) := by
  have go (w : ℕ) (hw : 40 ≤ w) : Good (9+2^(0+1*w)+2^(10+1*w)) := by
    have he : 9+2^(0+1*w)+2^(10+1*w) = eval [9,1025] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,1025]) (t := w) (fuel := 131)
      (m := 11) (t0 := 107) (start := 40) (ms := [5,6,7,5,6,5,7,11,8,7,7,12,6,11,7,6,11,9,9,10,10,7,9,7,11,7,8,9,10,11,10,11,10,8,10,12,8,14,10,9,9,9,10,12,9,13,9,14,12,10,10,10,12,11,10,11,10,12,11,12,11,11,11,11,11,11,18]) hw (by decide +kernel)
  have e := go (u+40) (by omega)
  rwa [show 0+1*(u+40)=(1*u+4*10) by omega,show 10+1*(u+40)=(1*u+5*10) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray0v11 (u : ℕ) (h : 0 ≤ u) : Good (9+2^(1*u+4*11)+2^(1*u+5*11)) := by
  have go (w : ℕ) (hw : 44 ≤ w) : Good (9+2^(0+1*w)+2^(11+1*w)) := by
    have he : 9+2^(0+1*w)+2^(11+1*w) = eval [9,2049] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,2049]) (t := w) (fuel := 28)
      (m := 5) (t0 := 50) (start := 44) (ms := [8,5,5,6,5,6]) hw (by decide +kernel)
  have e := go (u+44) (by omega)
  rwa [show 0+1*(u+44)=(1*u+4*11) by omega,show 11+1*(u+44)=(1*u+5*11) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray0v12 (u : ℕ) (h : 0 ≤ u) : Good (9+2^(1*u+4*12)+2^(1*u+5*12)) := by
  have go (w : ℕ) (hw : 48 ≤ w) : Good (9+2^(0+1*w)+2^(12+1*w)) := by
    have he : 9+2^(0+1*w)+2^(12+1*w) = eval [9,4097] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,4097]) (t := w) (fuel := 47)
      (m := 6) (t0 := 66) (start := 48) (ms := [5,7,6,5,8,5,6,6,6,6,6,6,6,6,10,6,6,8]) hw (by decide +kernel)
  have e := go (u+48) (by omega)
  rwa [show 0+1*(u+48)=(1*u+4*12) by omega,show 12+1*(u+48)=(1*u+5*12) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray0v13 (u : ℕ) (h : 0 ≤ u) : Good (9+2^(1*u+4*13)+2^(1*u+5*13)) := by
  have go (w : ℕ) (hw : 52 ≤ w) : Good (9+2^(0+1*w)+2^(13+1*w)) := by
    have he : 9+2^(0+1*w)+2^(13+1*w) = eval [9,8193] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,8193]) (t := w) (fuel := 42)
      (m := 6) (t0 := 71) (start := 52) (ms := [5,7,9,5,6,5,6,6,6,6,6,6,6,6,6,7,6,6,8]) hw (by decide +kernel)
  have e := go (u+52) (by omega)
  rwa [show 0+1*(u+52)=(1*u+4*13) by omega,show 13+1*(u+52)=(1*u+5*13) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray0v14 (u : ℕ) (h : 0 ≤ u) : Good (9+2^(1*u+4*14)+2^(1*u+5*14)) := by
  have go (w : ℕ) (hw : 56 ≤ w) : Good (9+2^(0+1*w)+2^(14+1*w)) := by
    have he : 9+2^(0+1*w)+2^(14+1*w) = eval [9,16385] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,16385]) (t := w) (fuel := 33)
      (m := 5) (t0 := 62) (start := 56) (ms := [6,5,5,6,5,7]) hw (by decide +kernel)
  have e := go (u+56) (by omega)
  rwa [show 0+1*(u+56)=(1*u+4*14) by omega,show 14+1*(u+56)=(1*u+5*14) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray0v15 (u : ℕ) (h : 0 ≤ u) : Good (9+2^(1*u+4*15)+2^(1*u+5*15)) := by
  have go (w : ℕ) (hw : 60 ≤ w) : Good (9+2^(0+1*w)+2^(15+1*w)) := by
    have he : 9+2^(0+1*w)+2^(15+1*w) = eval [9,32769] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,32769]) (t := w) (fuel := 52)
      (m := 6) (t0 := 81) (start := 60) (ms := [5,8,10,5,6,5,6,6,6,6,6,6,6,6,6,6,6,9,6,6,7]) hw (by decide +kernel)
  have e := go (u+60) (by omega)
  rwa [show 0+1*(u+60)=(1*u+4*15) by omega,show 15+1*(u+60)=(1*u+5*15) by omega] at e

private theorem edge0v (u v : ℕ) (h : 4 ≤ (1*u+4*v)) (g : (1*u+4*v) < (1*u+5*v)) (lim : v < 16) :
    Good (9+2^(1*u+4*v)+2^(1*u+5*v)) := by
  interval_cases v
  · omega
  · exact ray0v1 u (by omega)
  · exact ray0v2 u (by omega)
  · exact ray0v3 u (by omega)
  · exact ray0v4 u (by omega)
  · exact ray0v5 u (by omega)
  · exact ray0v6 u (by omega)
  · exact ray0v7 u (by omega)
  · exact ray0v8 u (by omega)
  · exact ray0v9 u (by omega)
  · exact ray0v10 u (by omega)
  · exact ray0v11 u (by omega)
  · exact ray0v12 u (by omega)
  · exact ray0v13 u (by omega)
  · exact ray0v14 u (by omega)
  · exact ray0v15 u (by omega)

private theorem cover0 (b c : ℕ) (hb : 4 ≤ b) (hc : b < c)
    (_l : 1*b ≤ 1*c) (_r : 4*c ≤ 5*b) : Good (9+2^b+2^c) := by
  let u := 5*b-4*c
  let v := 1*c-1*b
  have e : b = (1*u+4*v) := by omega
  have f : c = (1*u+5*v) := by omega
  rw [e,f]
  by_cases hu : 6 ≤ u
  · by_cases hv : 16 ≤ v
    · exact chamber0 u v hu hv
    · exact edge0v u v (by omega) (by omega) (by omega)
  · exact edge0u u v (by omega) (by omega) (by omega)

private theorem chamber1 (u v : ℕ) (hu : 10 ≤ u) (hv : 6 ≤ v) :
    Good (9+2^(4*u+3*v)+2^(5*u+4*v)) := by
  refine ⟨5,by decide,?_⟩
  let xs : List (ℕ × ℕ × ℕ) := [(59049,4,3),(32805,1,1),(32805,3,2),(7290,1,1),(14580,1,1),(7290,2,1),(810,1,1),(2430,1,1),(2430,1,1),(810,1,0),(45,1,1),(180,1,1),(270,1,1),(180,1,0),(1,0,1),(45,1,0),(5,1,1),(10,1,1),(10,1,1),(5,1,1),(1,1,1)]
  have he : (9+2^(4*u+3*v)+2^(5*u+4*v))^5 = nest u v xs := by
    simp only [xs,nest,pow_add,pow_mul']
    ring
  rw [he,digitCount u v 10 6 hu hv xs (by decide +kernel)]
  exact Nat.odd_iff.mpr (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem ray1u0 (v : ℕ) (h : 2 ≤ v) : Good (9+2^(4*0+3*v)+2^(5*0+4*v)) := by
  have go (w : ℕ) (hw : 2 ≤ w) : Good (9+2^(0+3*w)+2^(0+4*w)) := by
    have he : 9+2^(0+3*w)+2^(0+4*w) = eval [9,0,0,1,1] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,0,1,1]) (t := w) (fuel := 41)
      (m := 6) (t0 := 19) (start := 2) (ms := [2,2,3,3,4,4,5,4,5,6,5,5,6,5,10,6,6]) hw (by decide +kernel)
  have e := go (v+0) (by omega)
  rwa [show 0+3*(v+0)=(4*0+3*v) by omega,show 0+4*(v+0)=(5*0+4*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray1u1 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(4*1+3*v)+2^(5*1+4*v)) := by
  have go (w : ℕ) (hw : 1 ≤ w) : Good (9+2^(1+3*w)+2^(1+4*w)) := by
    have he : 9+2^(1+3*w)+2^(1+4*w) = eval [9,0,0,2,2] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,0,2,2]) (t := w) (fuel := 27)
      (m := 5) (t0 := 17) (start := 1) (ms := [5,3,2,4,3,4,4,8,4,8,5,6,8,5,7,5]) hw (by decide +kernel)
  have e := go (v+1) (by omega)
  rwa [show 1+3*(v+1)=(4*1+3*v) by omega,show 1+4*(v+1)=(5*1+4*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray1u2 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(4*2+3*v)+2^(5*2+4*v)) := by
  have go (w : ℕ) (hw : 2 ≤ w) : Good (9+2^(2+3*w)+2^(2+4*w)) := by
    have he : 9+2^(2+3*w)+2^(2+4*w) = eval [9,0,0,4,4] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,0,4,4]) (t := w) (fuel := 15)
      (m := 4) (t0 := 14) (start := 2) (ms := [4,2,12,3,7,5,4,6,4,4,4,4]) hw (by decide +kernel)
  have e := go (v+2) (by omega)
  rwa [show 2+3*(v+2)=(4*2+3*v) by omega,show 2+4*(v+2)=(5*2+4*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray1u3 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(4*3+3*v)+2^(5*3+4*v)) := by
  have go (w : ℕ) (hw : 3 ≤ w) : Good (9+2^(3+3*w)+2^(3+4*w)) := by
    have he : 9+2^(3+3*w)+2^(3+4*w) = eval [9,0,0,8,8] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,0,8,8]) (t := w) (fuel := 55)
      (m := 6) (t0 := 25) (start := 3) (ms := [2,5,3,4,4,5,4,5,6,5,5,6,5,13,6,6,6,6,6,6,6,6]) hw (by decide +kernel)
  have e := go (v+3) (by omega)
  rwa [show 3+3*(v+3)=(4*3+3*v) by omega,show 3+4*(v+3)=(5*3+4*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray1u4 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(4*4+3*v)+2^(5*4+4*v)) := by
  have go (w : ℕ) (hw : 5 ≤ w) : Good (9+2^(1+3*w)+2^(0+4*w)) := by
    have he : 9+2^(1+3*w)+2^(0+4*w) = eval [9,0,0,2,1] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,0,2,1]) (t := w) (fuel := 30)
      (m := 6) (t0 := 20) (start := 5) (ms := [7,3,4,4,7,4,5,8,5,5,6,5,7,6,6]) hw (by decide +kernel)
  have e := go (v+5) (by omega)
  rwa [show 1+3*(v+5)=(4*4+3*v) by omega,show 0+4*(v+5)=(5*4+4*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray1u5 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(4*5+3*v)+2^(5*5+4*v)) := by
  have go (w : ℕ) (hw : 6 ≤ w) : Good (9+2^(2+3*w)+2^(1+4*w)) := by
    have he : 9+2^(2+3*w)+2^(1+4*w) = eval [9,0,0,4,2] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,0,4,2]) (t := w) (fuel := 26)
      (m := 4) (t0 := 14) (start := 6) (ms := [3,5,5,4,10,4,4,4]) hw (by decide +kernel)
  have e := go (v+6) (by omega)
  rwa [show 2+3*(v+6)=(4*5+3*v) by omega,show 1+4*(v+6)=(5*5+4*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray1u6 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(4*6+3*v)+2^(5*6+4*v)) := by
  have go (w : ℕ) (hw : 7 ≤ w) : Good (9+2^(3+3*w)+2^(2+4*w)) := by
    have he : 9+2^(3+3*w)+2^(2+4*w) = eval [9,0,0,8,4] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,0,8,4]) (t := w) (fuel := 38)
      (m := 5) (t0 := 20) (start := 7) (ms := [4,4,8,4,6,5,6,9,5,9,5,5,5]) hw (by decide +kernel)
  have e := go (v+7) (by omega)
  rwa [show 3+3*(v+7)=(4*6+3*v) by omega,show 2+4*(v+7)=(5*6+4*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray1u7 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(4*7+3*v)+2^(5*7+4*v)) := by
  have go (w : ℕ) (hw : 8 ≤ w) : Good (9+2^(4+3*w)+2^(3+4*w)) := by
    have he : 9+2^(4+3*w)+2^(3+4*w) = eval [9,0,0,16,8] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,0,16,8]) (t := w) (fuel := 42)
      (m := 6) (t0 := 28) (start := 8) (ms := [4,6,4,5,6,5,5,6,5,7,6,6,6,6,6,6,6,6,6,6]) hw (by decide +kernel)
  have e := go (v+8) (by omega)
  rwa [show 4+3*(v+8)=(4*7+3*v) by omega,show 3+4*(v+8)=(5*7+4*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray1u8 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(4*8+3*v)+2^(5*8+4*v)) := by
  have go (w : ℕ) (hw : 10 ≤ w) : Good (9+2^(2+3*w)+2^(0+4*w)) := by
    have he : 9+2^(2+3*w)+2^(0+4*w) = eval [9,0,0,4,1] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,0,4,1]) (t := w) (fuel := 36)
      (m := 5) (t0 := 18) (start := 10) (ms := [5,4,6,5,10,6,5,7]) hw (by decide +kernel)
  have e := go (v+10) (by omega)
  rwa [show 2+3*(v+10)=(4*8+3*v) by omega,show 0+4*(v+10)=(5*8+4*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray1u9 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(4*9+3*v)+2^(5*9+4*v)) := by
  have go (w : ℕ) (hw : 11 ≤ w) : Good (9+2^(3+3*w)+2^(1+4*w)) := by
    have he : 9+2^(3+3*w)+2^(1+4*w) = eval [9,0,0,8,2] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,0,8,2]) (t := w) (fuel := 99)
      (m := 10) (t0 := 40) (start := 11) (ms := [4,5,6,5,5,10,5,6,7,8,8,7,9,8,9,14,9,13,9,9,10,10,10,10,10,10,10,10,10]) hw (by decide +kernel)
  have e := go (v+11) (by omega)
  rwa [show 3+3*(v+11)=(4*9+3*v) by omega,show 1+4*(v+11)=(5*9+4*v) by omega] at e

private theorem edge1u (u v : ℕ) (h : 4 ≤ (4*u+3*v)) (g : (4*u+3*v) < (5*u+4*v)) (lim : u < 10) :
    Good (9+2^(4*u+3*v)+2^(5*u+4*v)) := by
  interval_cases u
  · exact ray1u0 v (by omega)
  · exact ray1u1 v (by omega)
  · exact ray1u2 v (by omega)
  · exact ray1u3 v (by omega)
  · exact ray1u4 v (by omega)
  · exact ray1u5 v (by omega)
  · exact ray1u6 v (by omega)
  · exact ray1u7 v (by omega)
  · exact ray1u8 v (by omega)
  · exact ray1u9 v (by omega)

set_option maxRecDepth 8000 in
private theorem ray1v0 (u : ℕ) (h : 1 ≤ u) : Good (9+2^(4*u+3*0)+2^(5*u+4*0)) := by
  have go (w : ℕ) (hw : 1 ≤ w) : Good (9+2^(0+4*w)+2^(0+5*w)) := by
    have he : 9+2^(0+4*w)+2^(0+5*w) = eval [9,0,0,0,1,1] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,0,0,1,1]) (t := w) (fuel := 46)
      (m := 6) (t0 := 19) (start := 1) (ms := [5,4,2,7,3,4,4,5,4,5,8,5,5,6,5,9,6,6]) hw (by decide +kernel)
  have e := go (u+0) (by omega)
  rwa [show 0+4*(u+0)=(4*u+3*0) by omega,show 0+5*(u+0)=(5*u+4*0) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray1v1 (u : ℕ) (h : 1 ≤ u) : Good (9+2^(4*u+3*1)+2^(5*u+4*1)) := by
  have go (w : ℕ) (hw : 1 ≤ w) : Good (9+2^(3+4*w)+2^(4+5*w)) := by
    have he : 9+2^(3+4*w)+2^(4+5*w) = eval [9,0,0,0,8,16] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,0,0,8,16]) (t := w) (fuel := 36)
      (m := 5) (t0 := 23) (start := 1) (ms := [3,2,5,3,5,4,6,4,5,5,6,6,5,6,5,5,5,5,5,5,5,5]) hw (by decide +kernel)
  have e := go (u+0) (by omega)
  rwa [show 3+4*(u+0)=(4*u+3*1) by omega,show 4+5*(u+0)=(5*u+4*1) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray1v2 (u : ℕ) (h : 0 ≤ u) : Good (9+2^(4*u+3*2)+2^(5*u+4*2)) := by
  have go (w : ℕ) (hw : 1 ≤ w) : Good (9+2^(2+4*w)+2^(3+5*w)) := by
    have he : 9+2^(2+4*w)+2^(3+5*w) = eval [9,0,0,0,4,8] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,0,0,4,8]) (t := w) (fuel := 48)
      (m := 5) (t0 := 20) (start := 1) (ms := [2,2,12,3,4,5,8,4,6,6,13,8,5,6,5,5,5,5,5]) hw (by decide +kernel)
  have e := go (u+1) (by omega)
  rwa [show 2+4*(u+1)=(4*u+3*2) by omega,show 3+5*(u+1)=(5*u+4*2) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray1v3 (u : ℕ) (h : 0 ≤ u) : Good (9+2^(4*u+3*3)+2^(5*u+4*3)) := by
  have go (w : ℕ) (hw : 2 ≤ w) : Good (9+2^(1+4*w)+2^(2+5*w)) := by
    have he : 9+2^(1+4*w)+2^(2+5*w) = eval [9,0,0,0,2,4] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,0,0,2,4]) (t := w) (fuel := 32)
      (m := 5) (t0 := 17) (start := 2) (ms := [2,4,3,4,4,4,4,5,5,5,6,5,7,5,5]) hw (by decide +kernel)
  have e := go (u+2) (by omega)
  rwa [show 1+4*(u+2)=(4*u+3*3) by omega,show 2+5*(u+2)=(5*u+4*3) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray1v4 (u : ℕ) (h : 0 ≤ u) : Good (9+2^(4*u+3*4)+2^(5*u+4*4)) := by
  have go (w : ℕ) (hw : 3 ≤ w) : Good (9+2^(0+4*w)+2^(1+5*w)) := by
    have he : 9+2^(0+4*w)+2^(1+5*w) = eval [9,0,0,0,1,2] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,0,0,1,2]) (t := w) (fuel := 36)
      (m := 5) (t0 := 16) (start := 3) (ms := [3,3,7,4,7,10,6,6,10,5,5,6,5]) hw (by decide +kernel)
  have e := go (u+3) (by omega)
  rwa [show 0+4*(u+3)=(4*u+3*4) by omega,show 1+5*(u+3)=(5*u+4*4) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray1v5 (u : ℕ) (h : 0 ≤ u) : Good (9+2^(4*u+3*5)+2^(5*u+4*5)) := by
  have go (w : ℕ) (hw : 3 ≤ w) : Good (9+2^(3+4*w)+2^(5+5*w)) := by
    have he : 9+2^(3+4*w)+2^(5+5*w) = eval [9,0,0,0,8,32] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,0,0,8,32]) (t := w) (fuel := 41)
      (m := 5) (t0 := 26) (start := 3) (ms := [3,4,5,5,4,4,5,5,6,10,6,5,5,5,5,5,5,5,5,5,5,5,5]) hw (by decide +kernel)
  have e := go (u+3) (by omega)
  rwa [show 3+4*(u+3)=(4*u+3*5) by omega,show 5+5*(u+3)=(5*u+4*5) by omega] at e

private theorem edge1v (u v : ℕ) (h : 4 ≤ (4*u+3*v)) (g : (4*u+3*v) < (5*u+4*v)) (lim : v < 6) :
    Good (9+2^(4*u+3*v)+2^(5*u+4*v)) := by
  interval_cases v
  · exact ray1v0 u (by omega)
  · exact ray1v1 u (by omega)
  · exact ray1v2 u (by omega)
  · exact ray1v3 u (by omega)
  · exact ray1v4 u (by omega)
  · exact ray1v5 u (by omega)

private theorem cover1 (b c : ℕ) (hb : 4 ≤ b) (hc : b < c)
    (_l : 5*b ≤ 4*c) (_r : 3*c ≤ 4*b) : Good (9+2^b+2^c) := by
  let u := 4*b-3*c
  let v := 4*c-5*b
  have e : b = (4*u+3*v) := by omega
  have f : c = (5*u+4*v) := by omega
  rw [e,f]
  by_cases hu : 10 ≤ u
  · by_cases hv : 6 ≤ v
    · exact chamber1 u v hu hv
    · exact edge1v u v (by omega) (by omega) (by omega)
  · exact edge1u u v (by omega) (by omega) (by omega)

private theorem chamber2 (u v : ℕ) (hu : 13 ≤ u) (hv : 6 ≤ v) :
    Good (9+2^(3*u+2*v)+2^(4*u+3*v)) := by
  refine ⟨5,by decide,?_⟩
  let xs : List (ℕ × ℕ × ℕ) := [(59049,3,2),(32805,1,1),(32805,2,1),(7290,1,1),(14580,1,1),(7290,1,0),(810,1,1),(2430,1,1),(2430,1,0),(45,0,1),(810,1,0),(180,1,1),(270,1,0),(1,0,1),(180,1,0),(5,0,1),(45,1,0),(10,1,1),(10,1,1),(5,1,1),(1,1,1)]
  have he : (9+2^(3*u+2*v)+2^(4*u+3*v))^5 = nest u v xs := by
    simp only [xs,nest,pow_add,pow_mul']
    ring
  rw [he,digitCount u v 13 6 hu hv xs (by decide +kernel)]
  exact Nat.odd_iff.mpr (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem ray2u0 (v : ℕ) (h : 2 ≤ v) : Good (9+2^(3*0+2*v)+2^(4*0+3*v)) := by
  have go (w : ℕ) (hw : 2 ≤ w) : Good (9+2^(0+2*w)+2^(0+3*w)) := by
    have he : 9+2^(0+2*w)+2^(0+3*w) = eval [9,0,1,1] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,1,1]) (t := w) (fuel := 26)
      (m := 6) (t0 := 19) (start := 2) (ms := [2,2,2,4,4,6,5,6,5,6,6,5,5,5,7,8,6]) hw (by decide +kernel)
  have e := go (v+0) (by omega)
  rwa [show 0+2*(v+0)=(3*0+2*v) by omega,show 0+3*(v+0)=(4*0+3*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray2u1 (v : ℕ) (h : 1 ≤ v) : Good (9+2^(3*1+2*v)+2^(4*1+3*v)) := by
  have go (w : ℕ) (hw : 2 ≤ w) : Good (9+2^(1+2*w)+2^(1+3*w)) := by
    have he : 9+2^(1+2*w)+2^(1+3*w) = eval [9,0,2,2] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,2,2]) (t := w) (fuel := 5)
      (m := 3) (t0 := 9) (start := 2) (ms := [2,7,4,3,3,3,3]) hw (by decide +kernel)
  have e := go (v+1) (by omega)
  rwa [show 1+2*(v+1)=(3*1+2*v) by omega,show 1+3*(v+1)=(4*1+3*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray2u2 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(3*2+2*v)+2^(4*2+3*v)) := by
  have go (w : ℕ) (hw : 2 ≤ w) : Good (9+2^(2+2*w)+2^(2+3*w)) := by
    have he : 9+2^(2+2*w)+2^(2+3*w) = eval [9,0,4,4] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,4,4]) (t := w) (fuel := 35)
      (m := 7) (t0 := 26) (start := 2) (ms := [2,2,3,4,4,5,7,4,5,6,6,5,7,5,6,9,8,8,9,7,7,7,7,7]) hw (by decide +kernel)
  have e := go (v+2) (by omega)
  rwa [show 2+2*(v+2)=(3*2+2*v) by omega,show 2+3*(v+2)=(4*2+3*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray2u3 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(3*3+2*v)+2^(4*3+3*v)) := by
  have go (w : ℕ) (hw : 4 ≤ w) : Good (9+2^(1+2*w)+2^(0+3*w)) := by
    have he : 9+2^(1+2*w)+2^(0+3*w) = eval [9,0,2,1] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,2,1]) (t := w) (fuel := 19)
      (m := 5) (t0 := 17) (start := 4) (ms := [2,3,3,5,4,6,4,5,5,6,6,5,6]) hw (by decide +kernel)
  have e := go (v+4) (by omega)
  rwa [show 1+2*(v+4)=(3*3+2*v) by omega,show 0+3*(v+4)=(4*3+3*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray2u4 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(3*4+2*v)+2^(4*4+3*v)) := by
  have go (w : ℕ) (hw : 5 ≤ w) : Good (9+2^(2+2*w)+2^(1+3*w)) := by
    have he : 9+2^(2+2*w)+2^(1+3*w) = eval [9,0,4,2] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,4,2]) (t := w) (fuel := 6)
      (m := 3) (t0 := 10) (start := 5) (ms := [3,4,3,3,3]) hw (by decide +kernel)
  have e := go (v+5) (by omega)
  rwa [show 2+2*(v+5)=(3*4+2*v) by omega,show 1+3*(v+5)=(4*4+3*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray2u5 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(3*5+2*v)+2^(4*5+3*v)) := by
  have go (w : ℕ) (hw : 6 ≤ w) : Good (9+2^(3+2*w)+2^(2+3*w)) := by
    have he : 9+2^(3+2*w)+2^(2+3*w) = eval [9,0,8,4] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,8,4]) (t := w) (fuel := 25)
      (m := 5) (t0 := 20) (start := 6) (ms := [3,4,4,5,4,5,7,6,9,5,6,5,5,5]) hw (by decide +kernel)
  have e := go (v+6) (by omega)
  rwa [show 3+2*(v+6)=(3*5+2*v) by omega,show 2+3*(v+6)=(4*5+3*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray2u6 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(3*6+2*v)+2^(4*6+3*v)) := by
  have go (w : ℕ) (hw : 8 ≤ w) : Good (9+2^(2+2*w)+2^(0+3*w)) := by
    have he : 9+2^(2+2*w)+2^(0+3*w) = eval [9,0,4,1] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,4,1]) (t := w) (fuel := 32)
      (m := 5) (t0 := 18) (start := 8) (ms := [4,4,5,4,5,5,6,6,5,10]) hw (by decide +kernel)
  have e := go (v+8) (by omega)
  rwa [show 2+2*(v+8)=(3*6+2*v) by omega,show 0+3*(v+8)=(4*6+3*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray2u7 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(3*7+2*v)+2^(4*7+3*v)) := by
  have go (w : ℕ) (hw : 9 ≤ w) : Good (9+2^(3+2*w)+2^(1+3*w)) := by
    have he : 9+2^(3+2*w)+2^(1+3*w) = eval [9,0,8,2] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,8,2]) (t := w) (fuel := 26)
      (m := 6) (t0 := 23) (start := 9) (ms := [4,5,4,5,5,5,5,8,5,7,6,6,6,6]) hw (by decide +kernel)
  have e := go (v+9) (by omega)
  rwa [show 3+2*(v+9)=(3*7+2*v) by omega,show 1+3*(v+9)=(4*7+3*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray2u8 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(3*8+2*v)+2^(4*8+3*v)) := by
  have go (w : ℕ) (hw : 10 ≤ w) : Good (9+2^(4+2*w)+2^(2+3*w)) := by
    have he : 9+2^(4+2*w)+2^(2+3*w) = eval [9,0,16,4] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,16,4]) (t := w) (fuel := 30)
      (m := 5) (t0 := 22) (start := 10) (ms := [5,4,5,6,5,6,5,9,5,5,5,5]) hw (by decide +kernel)
  have e := go (v+10) (by omega)
  rwa [show 4+2*(v+10)=(3*8+2*v) by omega,show 2+3*(v+10)=(4*8+3*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray2u9 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(3*9+2*v)+2^(4*9+3*v)) := by
  have go (w : ℕ) (hw : 12 ≤ w) : Good (9+2^(3+2*w)+2^(0+3*w)) := by
    have he : 9+2^(3+2*w)+2^(0+3*w) = eval [9,0,8,1] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,8,1]) (t := w) (fuel := 27)
      (m := 6) (t0 := 23) (start := 12) (ms := [4,5,6,6,6,6,5,6,7,6,6]) hw (by decide +kernel)
  have e := go (v+12) (by omega)
  rwa [show 3+2*(v+12)=(3*9+2*v) by omega,show 0+3*(v+12)=(4*9+3*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray2u10 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(3*10+2*v)+2^(4*10+3*v)) := by
  have go (w : ℕ) (hw : 13 ≤ w) : Good (9+2^(4+2*w)+2^(1+3*w)) := by
    have he : 9+2^(4+2*w)+2^(1+3*w) = eval [9,0,16,2] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,16,2]) (t := w) (fuel := 57)
      (m := 8) (t0 := 36) (start := 13) (ms := [5,5,7,5,5,5,6,6,6,7,7,8,7,9,11,10,8,8,8,8,8,8,8]) hw (by decide +kernel)
  have e := go (v+13) (by omega)
  rwa [show 4+2*(v+13)=(3*10+2*v) by omega,show 1+3*(v+13)=(4*10+3*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray2u11 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(3*11+2*v)+2^(4*11+3*v)) := by
  have go (w : ℕ) (hw : 14 ≤ w) : Good (9+2^(5+2*w)+2^(2+3*w)) := by
    have he : 9+2^(5+2*w)+2^(2+3*w) = eval [9,0,32,4] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,32,4]) (t := w) (fuel := 25)
      (m := 5) (t0 := 26) (start := 14) (ms := [6,5,5,5,5,5,5,5,5,5,5,5]) hw (by decide +kernel)
  have e := go (v+14) (by omega)
  rwa [show 5+2*(v+14)=(3*11+2*v) by omega,show 2+3*(v+14)=(4*11+3*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray2u12 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(3*12+2*v)+2^(4*12+3*v)) := by
  have go (w : ℕ) (hw : 16 ≤ w) : Good (9+2^(4+2*w)+2^(0+3*w)) := by
    have he : 9+2^(4+2*w)+2^(0+3*w) = eval [9,0,16,1] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,16,1]) (t := w) (fuel := 27)
      (m := 5) (t0 := 22) (start := 16) (ms := [5,5,7,7,7,5]) hw (by decide +kernel)
  have e := go (v+16) (by omega)
  rwa [show 4+2*(v+16)=(3*12+2*v) by omega,show 0+3*(v+16)=(4*12+3*v) by omega] at e

private theorem edge2u (u v : ℕ) (h : 4 ≤ (3*u+2*v)) (g : (3*u+2*v) < (4*u+3*v)) (lim : u < 13) :
    Good (9+2^(3*u+2*v)+2^(4*u+3*v)) := by
  interval_cases u
  · exact ray2u0 v (by omega)
  · exact ray2u1 v (by omega)
  · exact ray2u2 v (by omega)
  · exact ray2u3 v (by omega)
  · exact ray2u4 v (by omega)
  · exact ray2u5 v (by omega)
  · exact ray2u6 v (by omega)
  · exact ray2u7 v (by omega)
  · exact ray2u8 v (by omega)
  · exact ray2u9 v (by omega)
  · exact ray2u10 v (by omega)
  · exact ray2u11 v (by omega)
  · exact ray2u12 v (by omega)

set_option maxRecDepth 8000 in
private theorem ray2v0 (u : ℕ) (h : 2 ≤ u) : Good (9+2^(3*u+2*0)+2^(4*u+3*0)) := by
  have go (w : ℕ) (hw : 2 ≤ w) : Good (9+2^(0+3*w)+2^(0+4*w)) := by
    have he : 9+2^(0+3*w)+2^(0+4*w) = eval [9,0,0,1,1] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,0,1,1]) (t := w) (fuel := 41)
      (m := 6) (t0 := 19) (start := 2) (ms := [2,2,3,3,4,4,5,4,5,6,5,5,6,5,10,6,6]) hw (by decide +kernel)
  have e := go (u+0) (by omega)
  rwa [show 0+3*(u+0)=(3*u+2*0) by omega,show 0+4*(u+0)=(4*u+3*0) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray2v1 (u : ℕ) (h : 1 ≤ u) : Good (9+2^(3*u+2*1)+2^(4*u+3*1)) := by
  have go (w : ℕ) (hw : 1 ≤ w) : Good (9+2^(2+3*w)+2^(3+4*w)) := by
    have he : 9+2^(2+3*w)+2^(3+4*w) = eval [9,0,0,4,8] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,0,4,8]) (t := w) (fuel := 36)
      (m := 6) (t0 := 24) (start := 1) (ms := [2,2,3,4,4,4,5,4,5,5,5,5,7,5,6,6,6,6,6,6,6,6,6]) hw (by decide +kernel)
  have e := go (u+0) (by omega)
  rwa [show 2+3*(u+0)=(3*u+2*1) by omega,show 3+4*(u+0)=(4*u+3*1) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray2v2 (u : ℕ) (h : 0 ≤ u) : Good (9+2^(3*u+2*2)+2^(4*u+3*2)) := by
  have go (w : ℕ) (hw : 1 ≤ w) : Good (9+2^(1+3*w)+2^(2+4*w)) := by
    have he : 9+2^(1+3*w)+2^(2+4*w) = eval [9,0,0,2,4] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,0,2,4]) (t := w) (fuel := 31)
      (m := 6) (t0 := 21) (start := 1) (ms := [2,7,3,3,3,4,5,4,5,6,7,5,7,5,7,6,6,6,6,6]) hw (by decide +kernel)
  have e := go (u+1) (by omega)
  rwa [show 1+3*(u+1)=(3*u+2*2) by omega,show 2+4*(u+1)=(4*u+3*2) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray2v3 (u : ℕ) (h : 0 ≤ u) : Good (9+2^(3*u+2*3)+2^(4*u+3*3)) := by
  have go (w : ℕ) (hw : 2 ≤ w) : Good (9+2^(0+3*w)+2^(1+4*w)) := by
    have he : 9+2^(0+3*w)+2^(1+4*w) = eval [9,0,0,1,2] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,0,1,2]) (t := w) (fuel := 25)
      (m := 5) (t0 := 16) (start := 2) (ms := [2,4,4,5,3,5,4,5,6,6,5,5,7,5]) hw (by decide +kernel)
  have e := go (u+2) (by omega)
  rwa [show 0+3*(u+2)=(3*u+2*3) by omega,show 1+4*(u+2)=(4*u+3*3) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray2v4 (u : ℕ) (h : 0 ≤ u) : Good (9+2^(3*u+2*4)+2^(4*u+3*4)) := by
  have go (w : ℕ) (hw : 2 ≤ w) : Good (9+2^(2+3*w)+2^(4+4*w)) := by
    have he : 9+2^(2+3*w)+2^(4+4*w) = eval [9,0,0,4,16] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,0,4,16]) (t := w) (fuel := 93)
      (m := 9) (t0 := 41) (start := 2) (ms := [2,3,4,4,3,4,5,5,5,6,5,5,7,7,10,7,9,9,7,7,8,8,14,13,10,9,9,9,9,9,9,9,9,9,9,9,9,9,9]) hw (by decide +kernel)
  have e := go (u+2) (by omega)
  rwa [show 2+3*(u+2)=(3*u+2*4) by omega,show 4+4*(u+2)=(4*u+3*4) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray2v5 (u : ℕ) (h : 0 ≤ u) : Good (9+2^(3*u+2*5)+2^(4*u+3*5)) := by
  have go (w : ℕ) (hw : 3 ≤ w) : Good (9+2^(1+3*w)+2^(3+4*w)) := by
    have he : 9+2^(1+3*w)+2^(3+4*w) = eval [9,0,0,2,8] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,0,2,8]) (t := w) (fuel := 24)
      (m := 5) (t0 := 19) (start := 3) (ms := [4,3,5,6,3,5,5,5,6,6,5,5,5,5,5,5]) hw (by decide +kernel)
  have e := go (u+3) (by omega)
  rwa [show 1+3*(u+3)=(3*u+2*5) by omega,show 3+4*(u+3)=(4*u+3*5) by omega] at e

private theorem edge2v (u v : ℕ) (h : 4 ≤ (3*u+2*v)) (g : (3*u+2*v) < (4*u+3*v)) (lim : v < 6) :
    Good (9+2^(3*u+2*v)+2^(4*u+3*v)) := by
  interval_cases v
  · exact ray2v0 u (by omega)
  · exact ray2v1 u (by omega)
  · exact ray2v2 u (by omega)
  · exact ray2v3 u (by omega)
  · exact ray2v4 u (by omega)
  · exact ray2v5 u (by omega)

private theorem cover2 (b c : ℕ) (hb : 4 ≤ b) (hc : b < c)
    (_l : 4*b ≤ 3*c) (_r : 2*c ≤ 3*b) : Good (9+2^b+2^c) := by
  let u := 3*b-2*c
  let v := 3*c-4*b
  have e : b = (3*u+2*v) := by omega
  have f : c = (4*u+3*v) := by omega
  rw [e,f]
  by_cases hu : 13 ≤ u
  · by_cases hv : 6 ≤ v
    · exact chamber2 u v hu hv
    · exact edge2v u v (by omega) (by omega) (by omega)
  · exact edge2u u v (by omega) (by omega) (by omega)

private theorem chamber3 (u v : ℕ) (hu : 10 ≤ u) (hv : 10 ≤ v) :
    Good (9+2^(2*u+3*v)+2^(3*u+5*v)) := by
  refine ⟨5,by decide,?_⟩
  let xs : List (ℕ × ℕ × ℕ) := [(59049,2,3),(32805,1,2),(32805,1,1),(7290,1,2),(14580,1,1),(810,0,1),(7290,1,1),(2430,1,1),(45,0,1),(2430,1,1),(180,0,1),(810,1,0),(1,0,1),(270,1,1),(5,0,1),(180,1,1),(10,0,1),(45,1,1),(10,1,2),(5,1,2),(1,1,1)]
  have he : (9+2^(2*u+3*v)+2^(3*u+5*v))^5 = nest u v xs := by
    simp only [xs,nest,pow_add,pow_mul']
    ring
  rw [he,digitCount u v 10 10 hu hv xs (by decide +kernel)]
  exact Nat.odd_iff.mpr (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem ray3u0 (v : ℕ) (h : 2 ≤ v) : Good (9+2^(2*0+3*v)+2^(3*0+5*v)) := by
  have go (w : ℕ) (hw : 2 ≤ w) : Good (9+2^(0+3*w)+2^(0+5*w)) := by
    have he : 9+2^(0+3*w)+2^(0+5*w) = eval [9,0,0,1,0,1] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,0,1,0,1]) (t := w) (fuel := 29)
      (m := 5) (t0 := 16) (start := 2) (ms := [5,4,2,5,4,4,4,4,9,7,6,5,6,5]) hw (by decide +kernel)
  have e := go (v+0) (by omega)
  rwa [show 0+3*(v+0)=(2*0+3*v) by omega,show 0+5*(v+0)=(3*0+5*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray3u1 (v : ℕ) (h : 1 ≤ v) : Good (9+2^(2*1+3*v)+2^(3*1+5*v)) := by
  have go (w : ℕ) (hw : 1 ≤ w) : Good (9+2^(2+3*w)+2^(3+5*w)) := by
    have he : 9+2^(2+3*w)+2^(3+5*w) = eval [9,0,0,4,0,8] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,0,4,0,8]) (t := w) (fuel := 163)
      (m := 11) (t0 := 45) (start := 1) (ms := [2,3,2,9,4,4,4,4,5,5,5,6,5,9,7,6,7,7,7,7,9,8,10,9,10,11,10,10,10,10,11,11,12,15,11,11,11,11,11,11,11,11,11,11]) hw (by decide +kernel)
  have e := go (v+0) (by omega)
  rwa [show 2+3*(v+0)=(2*1+3*v) by omega,show 3+5*(v+0)=(3*1+5*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray3u2 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(2*2+3*v)+2^(3*2+5*v)) := by
  have go (w : ℕ) (hw : 1 ≤ w) : Good (9+2^(1+3*w)+2^(1+5*w)) := by
    have he : 9+2^(1+3*w)+2^(1+5*w) = eval [9,0,0,2,0,2] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,0,2,0,2]) (t := w) (fuel := 46)
      (m := 5) (t0 := 17) (start := 1) (ms := [2,4,2,5,4,4,4,4,5,6,6,5,11,5,5,5]) hw (by decide +kernel)
  have e := go (v+1) (by omega)
  rwa [show 1+3*(v+1)=(2*2+3*v) by omega,show 1+5*(v+1)=(3*2+5*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray3u3 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(2*3+3*v)+2^(3*3+5*v)) := by
  have go (w : ℕ) (hw : 1 ≤ w) : Good (9+2^(3+3*w)+2^(4+5*w)) := by
    have he : 9+2^(3+3*w)+2^(4+5*w) = eval [9,0,0,8,0,16] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,0,8,0,16]) (t := w) (fuel := 147)
      (m := 10) (t0 := 47) (start := 1) (ms := [2,2,4,5,4,4,4,5,7,5,6,5,7,7,6,7,8,9,7,8,8,9,11,9,10,10,11,10,11,12,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10]) hw (by decide +kernel)
  have e := go (v+1) (by omega)
  rwa [show 3+3*(v+1)=(2*3+3*v) by omega,show 4+5*(v+1)=(3*3+5*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray3u4 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(2*4+3*v)+2^(3*4+5*v)) := by
  have go (w : ℕ) (hw : 2 ≤ w) : Good (9+2^(2+3*w)+2^(2+5*w)) := by
    have he : 9+2^(2+3*w)+2^(2+5*w) = eval [9,0,0,4,0,4] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,0,4,0,4]) (t := w) (fuel := 28)
      (m := 5) (t0 := 18) (start := 2) (ms := [2,5,4,10,4,4,5,6,5,5,6,5,5,5,5,5]) hw (by decide +kernel)
  have e := go (v+2) (by omega)
  rwa [show 2+3*(v+2)=(2*4+3*v) by omega,show 2+5*(v+2)=(3*4+5*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray3u5 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(2*5+3*v)+2^(3*5+5*v)) := by
  have go (w : ℕ) (hw : 3 ≤ w) : Good (9+2^(1+3*w)+2^(0+5*w)) := by
    have he : 9+2^(1+3*w)+2^(0+5*w) = eval [9,0,0,2,0,1] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,0,2,0,1]) (t := w) (fuel := 69)
      (m := 8) (t0 := 26) (start := 3) (ms := [4,5,4,5,4,12,12,5,5,5,7,9,6,8,7,9,10,7,8,10,8,8,8]) hw (by decide +kernel)
  have e := go (v+3) (by omega)
  rwa [show 1+3*(v+3)=(2*5+3*v) by omega,show 0+5*(v+3)=(3*5+5*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray3u6 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(2*6+3*v)+2^(3*6+5*v)) := by
  have go (w : ℕ) (hw : 3 ≤ w) : Good (9+2^(3+3*w)+2^(3+5*w)) := by
    have he : 9+2^(3+3*w)+2^(3+5*w) = eval [9,0,0,8,0,8] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,0,8,0,8]) (t := w) (fuel := 33)
      (m := 5) (t0 := 21) (start := 3) (ms := [4,5,4,5,6,7,5,5,5,5,5,5,5,5,5,5,5,5]) hw (by decide +kernel)
  have e := go (v+3) (by omega)
  rwa [show 3+3*(v+3)=(2*6+3*v) by omega,show 3+5*(v+3)=(3*6+5*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray3u7 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(2*7+3*v)+2^(3*7+5*v)) := by
  have go (w : ℕ) (hw : 4 ≤ w) : Good (9+2^(2+3*w)+2^(1+5*w)) := by
    have he : 9+2^(2+3*w)+2^(1+5*w) = eval [9,0,0,4,0,2] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,0,4,0,2]) (t := w) (fuel := 29)
      (m := 5) (t0 := 17) (start := 4) (ms := [6,6,4,4,5,6,9,6,7,5,5,5,5]) hw (by decide +kernel)
  have e := go (v+4) (by omega)
  rwa [show 2+3*(v+4)=(2*7+3*v) by omega,show 1+5*(v+4)=(3*7+5*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray3u8 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(2*8+3*v)+2^(3*8+5*v)) := by
  have go (w : ℕ) (hw : 4 ≤ w) : Good (9+2^(4+3*w)+2^(4+5*w)) := by
    have he : 9+2^(4+3*w)+2^(4+5*w) = eval [9,0,0,16,0,16] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,0,16,0,16]) (t := w) (fuel := 39)
      (m := 5) (t0 := 25) (start := 4) (ms := [5,4,5,4,7,5,5,5,6,5,5,5,5,5,5,5,5,5,5,5,5]) hw (by decide +kernel)
  have e := go (v+4) (by omega)
  rwa [show 4+3*(v+4)=(2*8+3*v) by omega,show 4+5*(v+4)=(3*8+5*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray3u9 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(2*9+3*v)+2^(3*9+5*v)) := by
  have go (w : ℕ) (hw : 5 ≤ w) : Good (9+2^(3+3*w)+2^(2+5*w)) := by
    have he : 9+2^(3+3*w)+2^(2+5*w) = eval [9,0,0,8,0,4] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,0,8,0,4]) (t := w) (fuel := 44)
      (m := 6) (t0 := 24) (start := 5) (ms := [6,5,5,4,12,5,5,8,5,7,6,6,6,6,6,6,6,6,6]) hw (by decide +kernel)
  have e := go (v+5) (by omega)
  rwa [show 3+3*(v+5)=(2*9+3*v) by omega,show 2+5*(v+5)=(3*9+5*v) by omega] at e

private theorem edge3u (u v : ℕ) (h : 4 ≤ (2*u+3*v)) (g : (2*u+3*v) < (3*u+5*v)) (lim : u < 10) :
    Good (9+2^(2*u+3*v)+2^(3*u+5*v)) := by
  interval_cases u
  · exact ray3u0 v (by omega)
  · exact ray3u1 v (by omega)
  · exact ray3u2 v (by omega)
  · exact ray3u3 v (by omega)
  · exact ray3u4 v (by omega)
  · exact ray3u5 v (by omega)
  · exact ray3u6 v (by omega)
  · exact ray3u7 v (by omega)
  · exact ray3u8 v (by omega)
  · exact ray3u9 v (by omega)

set_option maxRecDepth 8000 in
private theorem ray3v0 (u : ℕ) (h : 2 ≤ u) : Good (9+2^(2*u+3*0)+2^(3*u+5*0)) := by
  have go (w : ℕ) (hw : 2 ≤ w) : Good (9+2^(0+2*w)+2^(0+3*w)) := by
    have he : 9+2^(0+2*w)+2^(0+3*w) = eval [9,0,1,1] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,1,1]) (t := w) (fuel := 26)
      (m := 6) (t0 := 19) (start := 2) (ms := [2,2,2,4,4,6,5,6,5,6,6,5,5,5,7,8,6]) hw (by decide +kernel)
  have e := go (u+0) (by omega)
  rwa [show 0+2*(u+0)=(2*u+3*0) by omega,show 0+3*(u+0)=(3*u+5*0) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray3v1 (u : ℕ) (h : 1 ≤ u) : Good (9+2^(2*u+3*1)+2^(3*u+5*1)) := by
  have go (w : ℕ) (hw : 2 ≤ w) : Good (9+2^(1+2*w)+2^(2+3*w)) := by
    have he : 9+2^(1+2*w)+2^(2+3*w) = eval [9,0,2,4] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,2,4]) (t := w) (fuel := 33)
      (m := 7) (t0 := 25) (start := 2) (ms := [2,4,2,5,5,5,6,4,5,6,5,6,6,6,6,6,9,7,8,7,7,7,7]) hw (by decide +kernel)
  have e := go (u+1) (by omega)
  rwa [show 1+2*(u+1)=(2*u+3*1) by omega,show 2+3*(u+1)=(3*u+5*1) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray3v2 (u : ℕ) (h : 0 ≤ u) : Good (9+2^(2*u+3*2)+2^(3*u+5*2)) := by
  have go (w : ℕ) (hw : 3 ≤ w) : Good (9+2^(0+2*w)+2^(1+3*w)) := by
    have he : 9+2^(0+2*w)+2^(1+3*w) = eval [9,0,1,2] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,1,2]) (t := w) (fuel := 21)
      (m := 5) (t0 := 17) (start := 3) (ms := [5,3,2,4,4,4,4,4,5,5,8,6,6,5]) hw (by decide +kernel)
  have e := go (u+3) (by omega)
  rwa [show 0+2*(u+3)=(2*u+3*2) by omega,show 1+3*(u+3)=(3*u+5*2) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray3v3 (u : ℕ) (h : 0 ≤ u) : Good (9+2^(2*u+3*3)+2^(3*u+5*3)) := by
  have go (w : ℕ) (hw : 4 ≤ w) : Good (9+2^(1+2*w)+2^(3+3*w)) := by
    have he : 9+2^(1+2*w)+2^(3+3*w) = eval [9,0,2,8] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,2,8]) (t := w) (fuel := 17)
      (m := 4) (t0 := 15) (start := 4) (ms := [4,2,5,5,10,5,5,4,4,4,4]) hw (by decide +kernel)
  have e := go (u+4) (by omega)
  rwa [show 1+2*(u+4)=(2*u+3*3) by omega,show 3+3*(u+4)=(3*u+5*3) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray3v4 (u : ℕ) (h : 0 ≤ u) : Good (9+2^(2*u+3*4)+2^(3*u+5*4)) := by
  have go (w : ℕ) (hw : 6 ≤ w) : Good (9+2^(0+2*w)+2^(2+3*w)) := by
    have he : 9+2^(0+2*w)+2^(2+3*w) = eval [9,0,1,4] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,1,4]) (t := w) (fuel := 36)
      (m := 5) (t0 := 18) (start := 6) (ms := [2,9,4,4,4,4,6,5,7,12,9,5]) hw (by decide +kernel)
  have e := go (u+6) (by omega)
  rwa [show 0+2*(u+6)=(2*u+3*4) by omega,show 2+3*(u+6)=(3*u+5*4) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray3v5 (u : ℕ) (h : 0 ≤ u) : Good (9+2^(2*u+3*5)+2^(3*u+5*5)) := by
  have go (w : ℕ) (hw : 7 ≤ w) : Good (9+2^(1+2*w)+2^(4+3*w)) := by
    have he : 9+2^(1+2*w)+2^(4+3*w) = eval [9,0,2,16] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,2,16]) (t := w) (fuel := 31)
      (m := 5) (t0 := 22) (start := 7) (ms := [5,4,4,4,4,12,7,6,5,5,5,5,5,5,5]) hw (by decide +kernel)
  have e := go (u+7) (by omega)
  rwa [show 1+2*(u+7)=(2*u+3*5) by omega,show 4+3*(u+7)=(3*u+5*5) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray3v6 (u : ℕ) (h : 0 ≤ u) : Good (9+2^(2*u+3*6)+2^(3*u+5*6)) := by
  have go (w : ℕ) (hw : 9 ≤ w) : Good (9+2^(0+2*w)+2^(3+3*w)) := by
    have he : 9+2^(0+2*w)+2^(3+3*w) = eval [9,0,1,8] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,1,8]) (t := w) (fuel := 42)
      (m := 6) (t0 := 23) (start := 9) (ms := [4,4,4,4,5,12,5,9,5,5,11,7,7,6]) hw (by decide +kernel)
  have e := go (u+9) (by omega)
  rwa [show 0+2*(u+9)=(2*u+3*6) by omega,show 3+3*(u+9)=(3*u+5*6) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray3v7 (u : ℕ) (h : 0 ≤ u) : Good (9+2^(2*u+3*7)+2^(3*u+5*7)) := by
  have go (w : ℕ) (hw : 10 ≤ w) : Good (9+2^(1+2*w)+2^(5+3*w)) := by
    have he : 9+2^(1+2*w)+2^(5+3*w) = eval [9,0,2,32] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,2,32]) (t := w) (fuel := 32)
      (m := 5) (t0 := 26) (start := 10) (ms := [4,4,4,5,6,5,5,6,5,8,5,5,5,5,5,5]) hw (by decide +kernel)
  have e := go (u+10) (by omega)
  rwa [show 1+2*(u+10)=(2*u+3*7) by omega,show 5+3*(u+10)=(3*u+5*7) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray3v8 (u : ℕ) (h : 0 ≤ u) : Good (9+2^(2*u+3*8)+2^(3*u+5*8)) := by
  have go (w : ℕ) (hw : 12 ≤ w) : Good (9+2^(0+2*w)+2^(4+3*w)) := by
    have he : 9+2^(0+2*w)+2^(4+3*w) = eval [9,0,1,16] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,1,16]) (t := w) (fuel := 69)
      (m := 7) (t0 := 31) (start := 12) (ms := [4,4,5,7,5,5,5,7,6,5,6,8,6,10,7,8,8,12,7]) hw (by decide +kernel)
  have e := go (u+12) (by omega)
  rwa [show 0+2*(u+12)=(2*u+3*8) by omega,show 4+3*(u+12)=(3*u+5*8) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray3v9 (u : ℕ) (h : 0 ≤ u) : Good (9+2^(2*u+3*9)+2^(3*u+5*9)) := by
  have go (w : ℕ) (hw : 13 ≤ w) : Good (9+2^(1+2*w)+2^(6+3*w)) := by
    have he : 9+2^(1+2*w)+2^(6+3*w) = eval [9,0,2,64] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,2,64]) (t := w) (fuel := 32)
      (m := 5) (t0 := 30) (start := 13) (ms := [4,5,6,5,5,5,5,5,5,7,5,5,5,5,5,5,5]) hw (by decide +kernel)
  have e := go (u+13) (by omega)
  rwa [show 1+2*(u+13)=(2*u+3*9) by omega,show 6+3*(u+13)=(3*u+5*9) by omega] at e

private theorem edge3v (u v : ℕ) (h : 4 ≤ (2*u+3*v)) (g : (2*u+3*v) < (3*u+5*v)) (lim : v < 10) :
    Good (9+2^(2*u+3*v)+2^(3*u+5*v)) := by
  interval_cases v
  · exact ray3v0 u (by omega)
  · exact ray3v1 u (by omega)
  · exact ray3v2 u (by omega)
  · exact ray3v3 u (by omega)
  · exact ray3v4 u (by omega)
  · exact ray3v5 u (by omega)
  · exact ray3v6 u (by omega)
  · exact ray3v7 u (by omega)
  · exact ray3v8 u (by omega)
  · exact ray3v9 u (by omega)

private theorem cover3 (b c : ℕ) (hb : 4 ≤ b) (hc : b < c)
    (_l : 3*b ≤ 2*c) (_r : 3*c ≤ 5*b) : Good (9+2^b+2^c) := by
  let u := 5*b-3*c
  let v := 2*c-3*b
  have e : b = (2*u+3*v) := by omega
  have f : c = (3*u+5*v) := by omega
  rw [e,f]
  by_cases hu : 10 ≤ u
  · by_cases hv : 10 ≤ v
    · exact chamber3 u v hu hv
    · exact edge3v u v (by omega) (by omega) (by omega)
  · exact edge3u u v (by omega) (by omega) (by omega)

private theorem chamber4 (u v : ℕ) (hu : 16 ≤ u) (hv : 1 ≤ v) :
    Good (9+2^(3*u+1*v)+2^(5*u+2*v)) := by
  refine ⟨5,by decide,?_⟩
  let xs : List (ℕ × ℕ × ℕ) := [(59049,3,1),(32805,2,1),(32805,1,0),(7290,2,1),(14580,1,0),(810,1,1),(7290,1,0),(2430,1,0),(45,1,1),(2430,1,0),(180,1,0),(1,0,1),(810,1,0),(270,1,0),(5,1,1),(180,1,0),(10,1,1),(45,1,0),(10,2,1),(5,2,1),(1,1,1)]
  have he : (9+2^(3*u+1*v)+2^(5*u+2*v))^5 = nest u v xs := by
    simp only [xs,nest,pow_add,pow_mul']
    ring
  rw [he,digitCount u v 16 1 hu hv xs (by decide +kernel)]
  exact Nat.odd_iff.mpr (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem ray4u0 (v : ℕ) (h : 4 ≤ v) : Good (9+2^(3*0+1*v)+2^(5*0+2*v)) := by
  have go (w : ℕ) (hw : 4 ≤ w) : Good (9+2^(0+1*w)+2^(0+2*w)) := by
    have he : 9+2^(0+1*w)+2^(0+2*w) = eval [9,1,1] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,1,1]) (t := w) (fuel := 7)
      (m := 4) (t0 := 13) (start := 4) (ms := [4,2,5,3,4,4,4,4,4]) hw (by decide +kernel)
  have e := go (v+0) (by omega)
  rwa [show 0+1*(v+0)=(3*0+1*v) by omega,show 0+2*(v+0)=(5*0+2*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray4u1 (v : ℕ) (h : 1 ≤ v) : Good (9+2^(3*1+1*v)+2^(5*1+2*v)) := by
  have go (w : ℕ) (hw : 3 ≤ w) : Good (9+2^(1+1*w)+2^(1+2*w)) := by
    have he : 9+2^(1+1*w)+2^(1+2*w) = eval [9,2,2] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,2,2]) (t := w) (fuel := 2)
      (m := 2) (t0 := 7) (start := 3) (ms := [2,3,2,2]) hw (by decide +kernel)
  have e := go (v+2) (by omega)
  rwa [show 1+1*(v+2)=(3*1+1*v) by omega,show 1+2*(v+2)=(5*1+2*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray4u2 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(3*2+1*v)+2^(5*2+2*v)) := by
  have go (w : ℕ) (hw : 5 ≤ w) : Good (9+2^(1+1*w)+2^(0+2*w)) := by
    have he : 9+2^(1+1*w)+2^(0+2*w) = eval [9,2,1] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,2,1]) (t := w) (fuel := 15)
      (m := 5) (t0 := 17) (start := 5) (ms := [5,5,4,3,5,5,10,5,5,5,5,7]) hw (by decide +kernel)
  have e := go (v+5) (by omega)
  rwa [show 1+1*(v+5)=(3*2+1*v) by omega,show 0+2*(v+5)=(5*2+2*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray4u3 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(3*3+1*v)+2^(5*3+2*v)) := by
  have go (w : ℕ) (hw : 7 ≤ w) : Good (9+2^(2+1*w)+2^(1+2*w)) := by
    have he : 9+2^(2+1*w)+2^(1+2*w) = eval [9,4,2] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,4,2]) (t := w) (fuel := 9)
      (m := 4) (t0 := 14) (start := 7) (ms := [4,5,7,6,4,4,4]) hw (by decide +kernel)
  have e := go (v+7) (by omega)
  rwa [show 2+1*(v+7)=(3*3+1*v) by omega,show 1+2*(v+7)=(5*3+2*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray4u4 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(3*4+1*v)+2^(5*4+2*v)) := by
  have go (w : ℕ) (hw : 10 ≤ w) : Good (9+2^(2+1*w)+2^(0+2*w)) := by
    have he : 9+2^(2+1*w)+2^(0+2*w) = eval [9,4,1] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,4,1]) (t := w) (fuel := 0)
      (m := 2) (t0 := 10) (start := 10) (ms := []) hw (by decide +kernel)
  have e := go (v+10) (by omega)
  rwa [show 2+1*(v+10)=(3*4+1*v) by omega,show 0+2*(v+10)=(5*4+2*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray4u5 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(3*5+1*v)+2^(5*5+2*v)) := by
  have go (w : ℕ) (hw : 12 ≤ w) : Good (9+2^(3+1*w)+2^(1+2*w)) := by
    have he : 9+2^(3+1*w)+2^(1+2*w) = eval [9,8,2] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,8,2]) (t := w) (fuel := 21)
      (m := 6) (t0 := 24) (start := 12) (ms := [5,5,6,5,5,5,6,6,8,6,6,6]) hw (by decide +kernel)
  have e := go (v+12) (by omega)
  rwa [show 3+1*(v+12)=(3*5+1*v) by omega,show 1+2*(v+12)=(5*5+2*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray4u6 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(3*6+1*v)+2^(5*6+2*v)) := by
  have go (w : ℕ) (hw : 15 ≤ w) : Good (9+2^(3+1*w)+2^(0+2*w)) := by
    have he : 9+2^(3+1*w)+2^(0+2*w) = eval [9,8,1] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,8,1]) (t := w) (fuel := 8)
      (m := 4) (t0 := 16) (start := 15) (ms := [4]) hw (by decide +kernel)
  have e := go (v+15) (by omega)
  rwa [show 3+1*(v+15)=(3*6+1*v) by omega,show 0+2*(v+15)=(5*6+2*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray4u7 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(3*7+1*v)+2^(5*7+2*v)) := by
  have go (w : ℕ) (hw : 17 ≤ w) : Good (9+2^(4+1*w)+2^(1+2*w)) := by
    have he : 9+2^(4+1*w)+2^(1+2*w) = eval [9,16,2] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,16,2]) (t := w) (fuel := 9)
      (m := 4) (t0 := 18) (start := 17) (ms := [4]) hw (by decide +kernel)
  have e := go (v+17) (by omega)
  rwa [show 4+1*(v+17)=(3*7+1*v) by omega,show 1+2*(v+17)=(5*7+2*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray4u8 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(3*8+1*v)+2^(5*8+2*v)) := by
  have go (w : ℕ) (hw : 20 ≤ w) : Good (9+2^(4+1*w)+2^(0+2*w)) := by
    have he : 9+2^(4+1*w)+2^(0+2*w) = eval [9,16,1] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,16,1]) (t := w) (fuel := 0)
      (m := 4) (t0 := 20) (start := 20) (ms := []) hw (by decide +kernel)
  have e := go (v+20) (by omega)
  rwa [show 4+1*(v+20)=(3*8+1*v) by omega,show 0+2*(v+20)=(5*8+2*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray4u9 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(3*9+1*v)+2^(5*9+2*v)) := by
  have go (w : ℕ) (hw : 22 ≤ w) : Good (9+2^(5+1*w)+2^(1+2*w)) := by
    have he : 9+2^(5+1*w)+2^(1+2*w) = eval [9,32,2] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,32,2]) (t := w) (fuel := 0)
      (m := 4) (t0 := 22) (start := 22) (ms := []) hw (by decide +kernel)
  have e := go (v+22) (by omega)
  rwa [show 5+1*(v+22)=(3*9+1*v) by omega,show 1+2*(v+22)=(5*9+2*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray4u10 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(3*10+1*v)+2^(5*10+2*v)) := by
  have go (w : ℕ) (hw : 25 ≤ w) : Good (9+2^(5+1*w)+2^(0+2*w)) := by
    have he : 9+2^(5+1*w)+2^(0+2*w) = eval [9,32,1] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,32,1]) (t := w) (fuel := 44)
      (m := 8) (t0 := 42) (start := 25) (ms := [9,7,8,6,11,7,9,7,7,7,8,9,8,9,9,8,8]) hw (by decide +kernel)
  have e := go (v+25) (by omega)
  rwa [show 5+1*(v+25)=(3*10+1*v) by omega,show 0+2*(v+25)=(5*10+2*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray4u11 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(3*11+1*v)+2^(5*11+2*v)) := by
  have go (w : ℕ) (hw : 27 ≤ w) : Good (9+2^(6+1*w)+2^(1+2*w)) := by
    have he : 9+2^(6+1*w)+2^(1+2*w) = eval [9,64,2] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,64,2]) (t := w) (fuel := 28)
      (m := 6) (t0 := 37) (start := 27) (ms := [7,6,6,7,6,6,6,6,6,6]) hw (by decide +kernel)
  have e := go (v+27) (by omega)
  rwa [show 6+1*(v+27)=(3*11+1*v) by omega,show 1+2*(v+27)=(5*11+2*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray4u12 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(3*12+1*v)+2^(5*12+2*v)) := by
  have go (w : ℕ) (hw : 30 ≤ w) : Good (9+2^(6+1*w)+2^(0+2*w)) := by
    have he : 9+2^(6+1*w)+2^(0+2*w) = eval [9,64,1] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,64,1]) (t := w) (fuel := 29)
      (m := 6) (t0 := 37) (start := 30) (ms := [6,6,6,7,6,6,6]) hw (by decide +kernel)
  have e := go (v+30) (by omega)
  rwa [show 6+1*(v+30)=(3*12+1*v) by omega,show 0+2*(v+30)=(5*12+2*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray4u13 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(3*13+1*v)+2^(5*13+2*v)) := by
  have go (w : ℕ) (hw : 32 ≤ w) : Good (9+2^(7+1*w)+2^(1+2*w)) := by
    have he : 9+2^(7+1*w)+2^(1+2*w) = eval [9,128,2] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,128,2]) (t := w) (fuel := 23)
      (m := 5) (t0 := 36) (start := 32) (ms := [5,5,5,5]) hw (by decide +kernel)
  have e := go (v+32) (by omega)
  rwa [show 7+1*(v+32)=(3*13+1*v) by omega,show 1+2*(v+32)=(5*13+2*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray4u14 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(3*14+1*v)+2^(5*14+2*v)) := by
  have go (w : ℕ) (hw : 35 ≤ w) : Good (9+2^(7+1*w)+2^(0+2*w)) := by
    have he : 9+2^(7+1*w)+2^(0+2*w) = eval [9,128,1] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,128,1]) (t := w) (fuel := 34)
      (m := 6) (t0 := 43) (start := 35) (ms := [6,6,6,7,6,6,6,6]) hw (by decide +kernel)
  have e := go (v+35) (by omega)
  rwa [show 7+1*(v+35)=(3*14+1*v) by omega,show 0+2*(v+35)=(5*14+2*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray4u15 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(3*15+1*v)+2^(5*15+2*v)) := by
  have go (w : ℕ) (hw : 37 ≤ w) : Good (9+2^(8+1*w)+2^(1+2*w)) := by
    have he : 9+2^(8+1*w)+2^(1+2*w) = eval [9,256,2] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,256,2]) (t := w) (fuel := 26)
      (m := 5) (t0 := 41) (start := 37) (ms := [5,5,5,5]) hw (by decide +kernel)
  have e := go (v+37) (by omega)
  rwa [show 8+1*(v+37)=(3*15+1*v) by omega,show 1+2*(v+37)=(5*15+2*v) by omega] at e

private theorem edge4u (u v : ℕ) (h : 4 ≤ (3*u+1*v)) (g : (3*u+1*v) < (5*u+2*v)) (lim : u < 16) :
    Good (9+2^(3*u+1*v)+2^(5*u+2*v)) := by
  interval_cases u
  · exact ray4u0 v (by omega)
  · exact ray4u1 v (by omega)
  · exact ray4u2 v (by omega)
  · exact ray4u3 v (by omega)
  · exact ray4u4 v (by omega)
  · exact ray4u5 v (by omega)
  · exact ray4u6 v (by omega)
  · exact ray4u7 v (by omega)
  · exact ray4u8 v (by omega)
  · exact ray4u9 v (by omega)
  · exact ray4u10 v (by omega)
  · exact ray4u11 v (by omega)
  · exact ray4u12 v (by omega)
  · exact ray4u13 v (by omega)
  · exact ray4u14 v (by omega)
  · exact ray4u15 v (by omega)

set_option maxRecDepth 8000 in
private theorem ray4v0 (u : ℕ) (h : 2 ≤ u) : Good (9+2^(3*u+1*0)+2^(5*u+2*0)) := by
  have go (w : ℕ) (hw : 2 ≤ w) : Good (9+2^(0+3*w)+2^(0+5*w)) := by
    have he : 9+2^(0+3*w)+2^(0+5*w) = eval [9,0,0,1,0,1] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,0,1,0,1]) (t := w) (fuel := 29)
      (m := 5) (t0 := 16) (start := 2) (ms := [5,4,2,5,4,4,4,4,9,7,6,5,6,5]) hw (by decide +kernel)
  have e := go (u+0) (by omega)
  rwa [show 0+3*(u+0)=(3*u+1*0) by omega,show 0+5*(u+0)=(5*u+2*0) by omega] at e

private theorem edge4v (u v : ℕ) (h : 4 ≤ (3*u+1*v)) (g : (3*u+1*v) < (5*u+2*v)) (lim : v < 1) :
    Good (9+2^(3*u+1*v)+2^(5*u+2*v)) := by
  interval_cases v
  · exact ray4v0 u (by omega)

private theorem cover4 (b c : ℕ) (hb : 4 ≤ b) (hc : b < c)
    (_l : 5*b ≤ 3*c) (_r : 1*c ≤ 2*b) : Good (9+2^b+2^c) := by
  let u := 2*b-1*c
  let v := 3*c-5*b
  have e : b = (3*u+1*v) := by omega
  have f : c = (5*u+2*v) := by omega
  rw [e,f]
  by_cases hu : 16 ≤ u
  · by_cases hv : 1 ≤ v
    · exact chamber4 u v hu hv
    · exact edge4v u v (by omega) (by omega) (by omega)
  · exact edge4u u v (by omega) (by omega) (by omega)

private theorem chamber5 (u v : ℕ) (hu : 13 ≤ u) (hv : 13 ≤ v) :
    Good (9+2^(1*u+2*v)+2^(2*u+5*v)) := by
  refine ⟨5,by decide,?_⟩
  let xs : List (ℕ × ℕ × ℕ) := [(59049,1,2),(32805,1,2),(7290,0,1),(32805,1,1),(810,0,1),(14580,1,1),(45,0,1),(2430,0,1),(7290,1,0),(1,0,1),(180,0,1),(2430,1,1),(5,0,1),(270,0,1),(810,1,1),(10,0,1),(180,1,2),(10,0,1),(45,1,2),(5,1,3),(1,1,1)]
  have he : (9+2^(1*u+2*v)+2^(2*u+5*v))^5 = nest u v xs := by
    simp only [xs,nest,pow_add,pow_mul']
    ring
  rw [he,digitCount u v 13 13 hu hv xs (by decide +kernel)]
  exact Nat.odd_iff.mpr (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem ray5u0 (v : ℕ) (h : 2 ≤ v) : Good (9+2^(1*0+2*v)+2^(2*0+5*v)) := by
  have go (w : ℕ) (hw : 2 ≤ w) : Good (9+2^(0+2*w)+2^(0+5*w)) := by
    have he : 9+2^(0+2*w)+2^(0+5*w) = eval [9,0,1,0,0,1] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,1,0,0,1]) (t := w) (fuel := 45)
      (m := 5) (t0 := 16) (start := 2) (ms := [2,4,3,3,4,3,7,9,5,5,5,11,6,5]) hw (by decide +kernel)
  have e := go (v+0) (by omega)
  rwa [show 0+2*(v+0)=(1*0+2*v) by omega,show 0+5*(v+0)=(2*0+5*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray5u1 (v : ℕ) (h : 2 ≤ v) : Good (9+2^(1*1+2*v)+2^(2*1+5*v)) := by
  have go (w : ℕ) (hw : 2 ≤ w) : Good (9+2^(1+2*w)+2^(2+5*w)) := by
    have he : 9+2^(1+2*w)+2^(2+5*w) = eval [9,0,2,0,0,4] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,2,0,0,4]) (t := w) (fuel := 151)
      (m := 11) (t0 := 40) (start := 2) (ms := [2,3,3,6,3,6,5,5,6,6,8,5,7,6,7,7,7,8,7,8,10,9,10,10,9,9,12,10,10,11,12,11,14,11,11,11,11,11]) hw (by decide +kernel)
  have e := go (v+0) (by omega)
  rwa [show 1+2*(v+0)=(1*1+2*v) by omega,show 2+5*(v+0)=(2*1+5*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray5u2 (v : ℕ) (h : 1 ≤ v) : Good (9+2^(1*2+2*v)+2^(2*2+5*v)) := by
  have go (w : ℕ) (hw : 1 ≤ w) : Good (9+2^(2+2*w)+2^(4+5*w)) := by
    have he : 9+2^(2+2*w)+2^(4+5*w) = eval [9,0,4,0,0,16] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,4,0,0,16]) (t := w) (fuel := 35)
      (m := 5) (t0 := 22) (start := 1) (ms := [2,4,4,6,3,4,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5]) hw (by decide +kernel)
  have e := go (v+0) (by omega)
  rwa [show 2+2*(v+0)=(1*2+2*v) by omega,show 4+5*(v+0)=(2*2+5*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray5u3 (v : ℕ) (h : 1 ≤ v) : Good (9+2^(1*3+2*v)+2^(2*3+5*v)) := by
  have go (w : ℕ) (hw : 2 ≤ w) : Good (9+2^(1+2*w)+2^(1+5*w)) := by
    have he : 9+2^(1+2*w)+2^(1+5*w) = eval [9,0,2,0,0,2] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,2,0,0,2]) (t := w) (fuel := 34)
      (m := 5) (t0 := 17) (start := 2) (ms := [2,3,4,3,5,4,5,10,8,6,5,8,5,5,5]) hw (by decide +kernel)
  have e := go (v+1) (by omega)
  rwa [show 1+2*(v+1)=(1*3+2*v) by omega,show 1+5*(v+1)=(2*3+5*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray5u4 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(1*4+2*v)+2^(2*4+5*v)) := by
  have go (w : ℕ) (hw : 1 ≤ w) : Good (9+2^(2+2*w)+2^(3+5*w)) := by
    have he : 9+2^(2+2*w)+2^(3+5*w) = eval [9,0,4,0,0,8] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,4,0,0,8]) (t := w) (fuel := 75)
      (m := 7) (t0 := 28) (start := 1) (ms := [4,3,3,3,4,5,4,5,6,5,5,5,5,6,6,8,7,7,8,10,11,7,7,7,7,7,7]) hw (by decide +kernel)
  have e := go (v+1) (by omega)
  rwa [show 2+2*(v+1)=(1*4+2*v) by omega,show 3+5*(v+1)=(2*4+5*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray5u5 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(1*5+2*v)+2^(2*5+5*v)) := by
  have go (w : ℕ) (hw : 2 ≤ w) : Good (9+2^(1+2*w)+2^(0+5*w)) := by
    have he : 9+2^(1+2*w)+2^(0+5*w) = eval [9,0,2,0,0,1] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,2,0,0,1]) (t := w) (fuel := 36)
      (m := 5) (t0 := 16) (start := 2) (ms := [2,4,3,4,4,5,4,5,6,7,5,8,8,5]) hw (by decide +kernel)
  have e := go (v+2) (by omega)
  rwa [show 1+2*(v+2)=(1*5+2*v) by omega,show 0+5*(v+2)=(2*5+5*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray5u6 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(1*6+2*v)+2^(2*6+5*v)) := by
  have go (w : ℕ) (hw : 2 ≤ w) : Good (9+2^(2+2*w)+2^(2+5*w)) := by
    have he : 9+2^(2+2*w)+2^(2+5*w) = eval [9,0,4,0,0,4] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,4,0,0,4]) (t := w) (fuel := 94)
      (m := 9) (t0 := 34) (start := 2) (ms := [5,3,9,4,4,5,4,5,8,6,7,5,5,6,6,8,8,7,7,7,7,8,9,10,9,10,9,10,9,9,9,9]) hw (by decide +kernel)
  have e := go (v+2) (by omega)
  rwa [show 2+2*(v+2)=(1*6+2*v) by omega,show 2+5*(v+2)=(2*6+5*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray5u7 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(1*7+2*v)+2^(2*7+5*v)) := by
  have go (w : ℕ) (hw : 2 ≤ w) : Good (9+2^(3+2*w)+2^(4+5*w)) := by
    have he : 9+2^(3+2*w)+2^(4+5*w) = eval [9,0,8,0,0,16] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,8,0,0,16]) (t := w) (fuel := 36)
      (m := 5) (t0 := 23) (start := 2) (ms := [3,3,4,4,4,9,4,10,7,5,5,6,6,5,5,5,5,5,5,5,5]) hw (by decide +kernel)
  have e := go (v+2) (by omega)
  rwa [show 3+2*(v+2)=(1*7+2*v) by omega,show 4+5*(v+2)=(2*7+5*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray5u8 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(1*8+2*v)+2^(2*8+5*v)) := by
  have go (w : ℕ) (hw : 3 ≤ w) : Good (9+2^(2+2*w)+2^(1+5*w)) := by
    have he : 9+2^(2+2*w)+2^(1+5*w) = eval [9,0,4,0,0,2] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,4,0,0,2]) (t := w) (fuel := 34)
      (m := 5) (t0 := 17) (start := 3) (ms := [4,6,4,4,4,5,4,7,5,5,5,7,7,5]) hw (by decide +kernel)
  have e := go (v+3) (by omega)
  rwa [show 2+2*(v+3)=(1*8+2*v) by omega,show 1+5*(v+3)=(2*8+5*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray5u9 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(1*9+2*v)+2^(2*9+5*v)) := by
  have go (w : ℕ) (hw : 3 ≤ w) : Good (9+2^(3+2*w)+2^(3+5*w)) := by
    have he : 9+2^(3+2*w)+2^(3+5*w) = eval [9,0,8,0,0,8] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,8,0,0,8]) (t := w) (fuel := 35)
      (m := 5) (t0 := 21) (start := 3) (ms := [4,4,4,4,4,5,4,7,5,5,5,7,7,5,5,5,5,5]) hw (by decide +kernel)
  have e := go (v+3) (by omega)
  rwa [show 3+2*(v+3)=(1*9+2*v) by omega,show 3+5*(v+3)=(2*9+5*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray5u10 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(1*10+2*v)+2^(2*10+5*v)) := by
  have go (w : ℕ) (hw : 4 ≤ w) : Good (9+2^(2+2*w)+2^(0+5*w)) := by
    have he : 9+2^(2+2*w)+2^(0+5*w) = eval [9,0,4,0,0,1] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,4,0,0,1]) (t := w) (fuel := 62)
      (m := 6) (t0 := 21) (start := 4) (ms := [4,4,4,4,4,5,4,5,6,7,9,5,5,8,11,6,6]) hw (by decide +kernel)
  have e := go (v+4) (by omega)
  rwa [show 2+2*(v+4)=(1*10+2*v) by omega,show 0+5*(v+4)=(2*10+5*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray5u11 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(1*11+2*v)+2^(2*11+5*v)) := by
  have go (w : ℕ) (hw : 4 ≤ w) : Good (9+2^(3+2*w)+2^(2+5*w)) := by
    have he : 9+2^(3+2*w)+2^(2+5*w) = eval [9,0,8,0,0,4] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,8,0,0,4]) (t := w) (fuel := 31)
      (m := 5) (t0 := 20) (start := 4) (ms := [4,4,4,4,4,6,4,8,5,5,5,6,6,5,5,5]) hw (by decide +kernel)
  have e := go (v+4) (by omega)
  rwa [show 3+2*(v+4)=(1*11+2*v) by omega,show 2+5*(v+4)=(2*11+5*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray5u12 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(1*12+2*v)+2^(2*12+5*v)) := by
  have go (w : ℕ) (hw : 4 ≤ w) : Good (9+2^(4+2*w)+2^(4+5*w)) := by
    have he : 9+2^(4+2*w)+2^(4+5*w) = eval [9,0,16,0,0,16] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,16,0,0,16]) (t := w) (fuel := 192)
      (m := 11) (t0 := 56) (start := 4) (ms := [4,4,4,4,4,5,4,5,9,6,6,5,5,6,6,9,8,7,7,7,7,8,10,9,11,9,10,9,10,10,10,13,14,11,12,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11]) hw (by decide +kernel)
  have e := go (v+4) (by omega)
  rwa [show 4+2*(v+4)=(1*12+2*v) by omega,show 4+5*(v+4)=(2*12+5*v) by omega] at e

private theorem edge5u (u v : ℕ) (h : 4 ≤ (1*u+2*v)) (g : (1*u+2*v) < (2*u+5*v)) (lim : u < 13) :
    Good (9+2^(1*u+2*v)+2^(2*u+5*v)) := by
  interval_cases u
  · exact ray5u0 v (by omega)
  · exact ray5u1 v (by omega)
  · exact ray5u2 v (by omega)
  · exact ray5u3 v (by omega)
  · exact ray5u4 v (by omega)
  · exact ray5u5 v (by omega)
  · exact ray5u6 v (by omega)
  · exact ray5u7 v (by omega)
  · exact ray5u8 v (by omega)
  · exact ray5u9 v (by omega)
  · exact ray5u10 v (by omega)
  · exact ray5u11 v (by omega)
  · exact ray5u12 v (by omega)

set_option maxRecDepth 8000 in
private theorem ray5v0 (u : ℕ) (h : 4 ≤ u) : Good (9+2^(1*u+2*0)+2^(2*u+5*0)) := by
  have go (w : ℕ) (hw : 4 ≤ w) : Good (9+2^(0+1*w)+2^(0+2*w)) := by
    have he : 9+2^(0+1*w)+2^(0+2*w) = eval [9,1,1] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,1,1]) (t := w) (fuel := 7)
      (m := 4) (t0 := 13) (start := 4) (ms := [4,2,5,3,4,4,4,4,4]) hw (by decide +kernel)
  have e := go (u+0) (by omega)
  rwa [show 0+1*(u+0)=(1*u+2*0) by omega,show 0+2*(u+0)=(2*u+5*0) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray5v1 (u : ℕ) (h : 2 ≤ u) : Good (9+2^(1*u+2*1)+2^(2*u+5*1)) := by
  have go (w : ℕ) (hw : 4 ≤ w) : Good (9+2^(0+1*w)+2^(1+2*w)) := by
    have he : 9+2^(0+1*w)+2^(1+2*w) = eval [9,1,2] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,1,2]) (t := w) (fuel := 8)
      (m := 4) (t0 := 13) (start := 4) (ms := [2,2,3,4,3,3,6,4,4]) hw (by decide +kernel)
  have e := go (u+2) (by omega)
  rwa [show 0+1*(u+2)=(1*u+2*1) by omega,show 1+2*(u+2)=(2*u+5*1) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray5v2 (u : ℕ) (h : 0 ≤ u) : Good (9+2^(1*u+2*2)+2^(2*u+5*2)) := by
  have go (w : ℕ) (hw : 4 ≤ w) : Good (9+2^(0+1*w)+2^(2+2*w)) := by
    have he : 9+2^(0+1*w)+2^(2+2*w) = eval [9,1,4] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,1,4]) (t := w) (fuel := 13)
      (m := 4) (t0 := 14) (start := 4) (ms := [2,2,4,3,3,3,9,4,4,4]) hw (by decide +kernel)
  have e := go (u+4) (by omega)
  rwa [show 0+1*(u+4)=(1*u+2*2) by omega,show 2+2*(u+4)=(2*u+5*2) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray5v3 (u : ℕ) (h : 0 ≤ u) : Good (9+2^(1*u+2*3)+2^(2*u+5*3)) := by
  have go (w : ℕ) (hw : 6 ≤ w) : Good (9+2^(0+1*w)+2^(3+2*w)) := by
    have he : 9+2^(0+1*w)+2^(3+2*w) = eval [9,1,8] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,1,8]) (t := w) (fuel := 8)
      (m := 4) (t0 := 15) (start := 6) (ms := [4,3,4,4,3,4,4,4,4]) hw (by decide +kernel)
  have e := go (u+6) (by omega)
  rwa [show 0+1*(u+6)=(1*u+2*3) by omega,show 3+2*(u+6)=(2*u+5*3) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray5v4 (u : ℕ) (h : 0 ≤ u) : Good (9+2^(1*u+2*4)+2^(2*u+5*4)) := by
  have go (w : ℕ) (hw : 8 ≤ w) : Good (9+2^(0+1*w)+2^(4+2*w)) := by
    have he : 9+2^(0+1*w)+2^(4+2*w) = eval [9,1,16] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,1,16]) (t := w) (fuel := 10)
      (m := 4) (t0 := 18) (start := 8) (ms := [3,3,6,3,4,4,4,4,4,4]) hw (by decide +kernel)
  have e := go (u+8) (by omega)
  rwa [show 0+1*(u+8)=(1*u+2*4) by omega,show 4+2*(u+8)=(2*u+5*4) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray5v5 (u : ℕ) (h : 0 ≤ u) : Good (9+2^(1*u+2*5)+2^(2*u+5*5)) := by
  have go (w : ℕ) (hw : 10 ≤ w) : Good (9+2^(0+1*w)+2^(5+2*w)) := by
    have he : 9+2^(0+1*w)+2^(5+2*w) = eval [9,1,32] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,1,32]) (t := w) (fuel := 29)
      (m := 6) (t0 := 31) (start := 10) (ms := [3,6,3,5,5,5,5,9,5,5,5,6,5,9,6,8,6,6,6,6,6]) hw (by decide +kernel)
  have e := go (u+10) (by omega)
  rwa [show 0+1*(u+10)=(1*u+2*5) by omega,show 5+2*(u+10)=(2*u+5*5) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray5v6 (u : ℕ) (h : 0 ≤ u) : Good (9+2^(1*u+2*6)+2^(2*u+5*6)) := by
  have go (w : ℕ) (hw : 12 ≤ w) : Good (9+2^(0+1*w)+2^(6+2*w)) := by
    have he : 9+2^(0+1*w)+2^(6+2*w) = eval [9,1,64] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,1,64]) (t := w) (fuel := 14)
      (m := 4) (t0 := 24) (start := 12) (ms := [4,3,4,4,4,4,4,4,4,4,4,4]) hw (by decide +kernel)
  have e := go (u+12) (by omega)
  rwa [show 0+1*(u+12)=(1*u+2*6) by omega,show 6+2*(u+12)=(2*u+5*6) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray5v7 (u : ℕ) (h : 0 ≤ u) : Good (9+2^(1*u+2*7)+2^(2*u+5*7)) := by
  have go (w : ℕ) (hw : 14 ≤ w) : Good (9+2^(0+1*w)+2^(7+2*w)) := by
    have he : 9+2^(0+1*w)+2^(7+2*w) = eval [9,1,128] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,1,128]) (t := w) (fuel := 33)
      (m := 6) (t0 := 41) (start := 14) (ms := [3,6,5,5,5,5,5,10,7,7,5,8,5,8,6,7,6,6,6,6,6,6,6,6,6,6,6]) hw (by decide +kernel)
  have e := go (u+14) (by omega)
  rwa [show 0+1*(u+14)=(1*u+2*7) by omega,show 7+2*(u+14)=(2*u+5*7) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray5v8 (u : ℕ) (h : 0 ≤ u) : Good (9+2^(1*u+2*8)+2^(2*u+5*8)) := by
  have go (w : ℕ) (hw : 16 ≤ w) : Good (9+2^(0+1*w)+2^(8+2*w)) := by
    have he : 9+2^(0+1*w)+2^(8+2*w) = eval [9,1,256] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,1,256]) (t := w) (fuel := 37)
      (m := 5) (t0 := 38) (start := 16) (ms := [7,5,5,10,6,6,8,7,5,5,6,5,9,5,5,5,5,5,5,5,5,5]) hw (by decide +kernel)
  have e := go (u+16) (by omega)
  rwa [show 0+1*(u+16)=(1*u+2*8) by omega,show 8+2*(u+16)=(2*u+5*8) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray5v9 (u : ℕ) (h : 0 ≤ u) : Good (9+2^(1*u+2*9)+2^(2*u+5*9)) := by
  have go (w : ℕ) (hw : 18 ≤ w) : Good (9+2^(0+1*w)+2^(9+2*w)) := by
    have he : 9+2^(0+1*w)+2^(9+2*w) = eval [9,1,512] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,1,512]) (t := w) (fuel := 29)
      (m := 5) (t0 := 42) (start := 18) (ms := [9,5,5,8,5,7,6,5,5,5,7,5,6,5,5,5,5,5,5,5,5,5,5,5]) hw (by decide +kernel)
  have e := go (u+18) (by omega)
  rwa [show 0+1*(u+18)=(1*u+2*9) by omega,show 9+2*(u+18)=(2*u+5*9) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray5v10 (u : ℕ) (h : 0 ≤ u) : Good (9+2^(1*u+2*10)+2^(2*u+5*10)) := by
  have go (w : ℕ) (hw : 20 ≤ w) : Good (9+2^(0+1*w)+2^(10+2*w)) := by
    have he : 9+2^(0+1*w)+2^(10+2*w) = eval [9,1,1024] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,1,1024]) (t := w) (fuel := 40)
      (m := 5) (t0 := 46) (start := 20) (ms := [5,6,5,6,5,5,7,5,5,5,9,5,6,5,5,5,5,5,5,5,5,5,5,5,5,5]) hw (by decide +kernel)
  have e := go (u+20) (by omega)
  rwa [show 0+1*(u+20)=(1*u+2*10) by omega,show 10+2*(u+20)=(2*u+5*10) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray5v11 (u : ℕ) (h : 0 ≤ u) : Good (9+2^(1*u+2*11)+2^(2*u+5*11)) := by
  have go (w : ℕ) (hw : 22 ≤ w) : Good (9+2^(0+1*w)+2^(11+2*w)) := by
    have he : 9+2^(0+1*w)+2^(11+2*w) = eval [9,1,2048] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,1,2048]) (t := w) (fuel := 67)
      (m := 7) (t0 := 72) (start := 22) (ms := [5,6,5,5,5,8,5,6,7,7,5,6,5,6,10,6,12,7,7,9,8,7,7,7,7,7,8,7,8,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7]) hw (by decide +kernel)
  have e := go (u+22) (by omega)
  rwa [show 0+1*(u+22)=(1*u+2*11) by omega,show 11+2*(u+22)=(2*u+5*11) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray5v12 (u : ℕ) (h : 0 ≤ u) : Good (9+2^(1*u+2*12)+2^(2*u+5*12)) := by
  have go (w : ℕ) (hw : 24 ≤ w) : Good (9+2^(0+1*w)+2^(12+2*w)) := by
    have he : 9+2^(0+1*w)+2^(12+2*w) = eval [9,1,4096] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,1,4096]) (t := w) (fuel := 86)
      (m := 7) (t0 := 78) (start := 24) (ms := [5,8,5,8,5,8,5,6,7,7,5,6,5,6,7,6,12,7,7,7,7,7,7,7,7,7,7,12,7,9,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7]) hw (by decide +kernel)
  have e := go (u+24) (by omega)
  rwa [show 0+1*(u+24)=(1*u+2*12) by omega,show 12+2*(u+24)=(2*u+5*12) by omega] at e

private theorem edge5v (u v : ℕ) (h : 4 ≤ (1*u+2*v)) (g : (1*u+2*v) < (2*u+5*v)) (lim : v < 13) :
    Good (9+2^(1*u+2*v)+2^(2*u+5*v)) := by
  interval_cases v
  · exact ray5v0 u (by omega)
  · exact ray5v1 u (by omega)
  · exact ray5v2 u (by omega)
  · exact ray5v3 u (by omega)
  · exact ray5v4 u (by omega)
  · exact ray5v5 u (by omega)
  · exact ray5v6 u (by omega)
  · exact ray5v7 u (by omega)
  · exact ray5v8 u (by omega)
  · exact ray5v9 u (by omega)
  · exact ray5v10 u (by omega)
  · exact ray5v11 u (by omega)
  · exact ray5v12 u (by omega)

private theorem cover5 (b c : ℕ) (hb : 4 ≤ b) (hc : b < c)
    (_l : 2*b ≤ 1*c) (_r : 2*c ≤ 5*b) : Good (9+2^b+2^c) := by
  let u := 5*b-2*c
  let v := 1*c-2*b
  have e : b = (1*u+2*v) := by omega
  have f : c = (2*u+5*v) := by omega
  rw [e,f]
  by_cases hu : 13 ≤ u
  · by_cases hv : 13 ≤ v
    · exact chamber5 u v hu hv
    · exact edge5v u v (by omega) (by omega) (by omega)
  · exact edge5u u v (by omega) (by omega) (by omega)

private theorem chamber6 (u v : ℕ) (hu : 16 ≤ u) (hv : 1 ≤ v) :
    Good (9+2^(2*u+1*v)+2^(5*u+3*v)) := by
  refine ⟨5,by decide,?_⟩
  let xs : List (ℕ × ℕ × ℕ) := [(59049,2,1),(32805,2,1),(7290,1,1),(32805,1,0),(810,1,1),(14580,1,0),(45,1,1),(2430,1,0),(1,0,1),(7290,1,0),(180,1,1),(2430,1,0),(5,1,1),(270,1,1),(810,1,0),(10,1,1),(180,2,1),(10,1,1),(45,2,1),(5,3,2),(1,1,1)]
  have he : (9+2^(2*u+1*v)+2^(5*u+3*v))^5 = nest u v xs := by
    simp only [xs,nest,pow_add,pow_mul']
    ring
  rw [he,digitCount u v 16 1 hu hv xs (by decide +kernel)]
  exact Nat.odd_iff.mpr (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem ray6u0 (v : ℕ) (h : 4 ≤ v) : Good (9+2^(2*0+1*v)+2^(5*0+3*v)) := by
  have go (w : ℕ) (hw : 4 ≤ w) : Good (9+2^(0+1*w)+2^(0+3*w)) := by
    have he : 9+2^(0+1*w)+2^(0+3*w) = eval [9,1,0,1] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,1,0,1]) (t := w) (fuel := 15)
      (m := 5) (t0 := 16) (start := 4) (ms := [2,2,4,3,3,5,4,4,6,5,5,5]) hw (by decide +kernel)
  have e := go (v+0) (by omega)
  rwa [show 0+1*(v+0)=(2*0+1*v) by omega,show 0+3*(v+0)=(5*0+3*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray6u1 (v : ℕ) (h : 2 ≤ v) : Good (9+2^(2*1+1*v)+2^(5*1+3*v)) := by
  have go (w : ℕ) (hw : 3 ≤ w) : Good (9+2^(1+1*w)+2^(2+3*w)) := by
    have he : 9+2^(1+1*w)+2^(2+3*w) = eval [9,2,0,4] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,2,0,4]) (t := w) (fuel := 6)
      (m := 3) (t0 := 10) (start := 3) (ms := [2,2,3,4,4,3,3]) hw (by decide +kernel)
  have e := go (v+1) (by omega)
  rwa [show 1+1*(v+1)=(2*1+1*v) by omega,show 2+3*(v+1)=(5*1+3*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray6u2 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(2*2+1*v)+2^(5*2+3*v)) := by
  have go (w : ℕ) (hw : 3 ≤ w) : Good (9+2^(1+1*w)+2^(1+3*w)) := by
    have he : 9+2^(1+1*w)+2^(1+3*w) = eval [9,2,0,2] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,2,0,2]) (t := w) (fuel := 22)
      (m := 5) (t0 := 17) (start := 3) (ms := [2,2,3,3,3,4,4,5,6,6,6,8,5,5]) hw (by decide +kernel)
  have e := go (v+3) (by omega)
  rwa [show 1+1*(v+3)=(2*2+1*v) by omega,show 1+3*(v+3)=(5*2+3*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray6u3 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(2*3+1*v)+2^(5*3+3*v)) := by
  have go (w : ℕ) (hw : 5 ≤ w) : Good (9+2^(1+1*w)+2^(0+3*w)) := by
    have he : 9+2^(1+1*w)+2^(0+3*w) = eval [9,2,0,1] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,2,0,1]) (t := w) (fuel := 12)
      (m := 4) (t0 := 13) (start := 5) (ms := [4,3,3,5,7,4,4,4]) hw (by decide +kernel)
  have e := go (v+5) (by omega)
  rwa [show 1+1*(v+5)=(2*3+1*v) by omega,show 0+3*(v+5)=(5*3+3*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray6u4 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(2*4+1*v)+2^(5*4+3*v)) := by
  have go (w : ℕ) (hw : 6 ≤ w) : Good (9+2^(2+1*w)+2^(2+3*w)) := by
    have he : 9+2^(2+1*w)+2^(2+3*w) = eval [9,4,0,4] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,4,0,4]) (t := w) (fuel := 11)
      (m := 4) (t0 := 14) (start := 6) (ms := [3,4,4,4,4,4,4,4]) hw (by decide +kernel)
  have e := go (v+6) (by omega)
  rwa [show 2+1*(v+6)=(2*4+1*v) by omega,show 2+3*(v+6)=(5*4+3*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray6u5 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(2*5+1*v)+2^(5*5+3*v)) := by
  have go (w : ℕ) (hw : 8 ≤ w) : Good (9+2^(2+1*w)+2^(1+3*w)) := by
    have he : 9+2^(2+1*w)+2^(1+3*w) = eval [9,4,0,2] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,4,0,2]) (t := w) (fuel := 6)
      (m := 3) (t0 := 10) (start := 8) (ms := [3,3]) hw (by decide +kernel)
  have e := go (v+8) (by omega)
  rwa [show 2+1*(v+8)=(2*5+1*v) by omega,show 1+3*(v+8)=(5*5+3*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray6u6 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(2*6+1*v)+2^(5*6+3*v)) := by
  have go (w : ℕ) (hw : 10 ≤ w) : Good (9+2^(2+1*w)+2^(0+3*w)) := by
    have he : 9+2^(2+1*w)+2^(0+3*w) = eval [9,4,0,1] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,4,0,1]) (t := w) (fuel := 19)
      (m := 5) (t0 := 18) (start := 10) (ms := [4,7,6,6,5,6,6,5]) hw (by decide +kernel)
  have e := go (v+10) (by omega)
  rwa [show 2+1*(v+10)=(2*6+1*v) by omega,show 0+3*(v+10)=(5*6+3*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray6u7 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(2*7+1*v)+2^(5*7+3*v)) := by
  have go (w : ℕ) (hw : 11 ≤ w) : Good (9+2^(3+1*w)+2^(2+3*w)) := by
    have he : 9+2^(3+1*w)+2^(2+3*w) = eval [9,8,0,4] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,8,0,4]) (t := w) (fuel := 0)
      (m := 3) (t0 := 11) (start := 11) (ms := []) hw (by decide +kernel)
  have e := go (v+11) (by omega)
  rwa [show 3+1*(v+11)=(2*7+1*v) by omega,show 2+3*(v+11)=(5*7+3*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray6u8 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(2*8+1*v)+2^(5*8+3*v)) := by
  have go (w : ℕ) (hw : 13 ≤ w) : Good (9+2^(3+1*w)+2^(1+3*w)) := by
    have he : 9+2^(3+1*w)+2^(1+3*w) = eval [9,8,0,2] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,8,0,2]) (t := w) (fuel := 27)
      (m := 5) (t0 := 19) (start := 13) (ms := [7,5,5,6,8,5]) hw (by decide +kernel)
  have e := go (v+13) (by omega)
  rwa [show 3+1*(v+13)=(2*8+1*v) by omega,show 1+3*(v+13)=(5*8+3*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray6u9 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(2*9+1*v)+2^(5*9+3*v)) := by
  have go (w : ℕ) (hw : 15 ≤ w) : Good (9+2^(3+1*w)+2^(0+3*w)) := by
    have he : 9+2^(3+1*w)+2^(0+3*w) = eval [9,8,0,1] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,8,0,1]) (t := w) (fuel := 83)
      (m := 10) (t0 := 40) (start := 15) (ms := [9,6,5,5,6,9,6,13,8,7,12,8,8,8,9,9,13,11,10,13,10,11,10,10,11]) hw (by decide +kernel)
  have e := go (v+15) (by omega)
  rwa [show 3+1*(v+15)=(2*9+1*v) by omega,show 0+3*(v+15)=(5*9+3*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray6u10 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(2*10+1*v)+2^(5*10+3*v)) := by
  have go (w : ℕ) (hw : 16 ≤ w) : Good (9+2^(4+1*w)+2^(2+3*w)) := by
    have he : 9+2^(4+1*w)+2^(2+3*w) = eval [9,16,0,4] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,16,0,4]) (t := w) (fuel := 24)
      (m := 5) (t0 := 22) (start := 16) (ms := [5,7,6,5,5,5]) hw (by decide +kernel)
  have e := go (v+16) (by omega)
  rwa [show 4+1*(v+16)=(2*10+1*v) by omega,show 2+3*(v+16)=(5*10+3*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray6u11 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(2*11+1*v)+2^(5*11+3*v)) := by
  have go (w : ℕ) (hw : 18 ≤ w) : Good (9+2^(4+1*w)+2^(1+3*w)) := by
    have he : 9+2^(4+1*w)+2^(1+3*w) = eval [9,16,0,2] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,16,0,2]) (t := w) (fuel := 22)
      (m := 5) (t0 := 22) (start := 18) (ms := [5,6,5,5]) hw (by decide +kernel)
  have e := go (v+18) (by omega)
  rwa [show 4+1*(v+18)=(2*11+1*v) by omega,show 1+3*(v+18)=(5*11+3*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray6u12 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(2*12+1*v)+2^(5*12+3*v)) := by
  have go (w : ℕ) (hw : 20 ≤ w) : Good (9+2^(4+1*w)+2^(0+3*w)) := by
    have he : 9+2^(4+1*w)+2^(0+3*w) = eval [9,16,0,1] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,16,0,1]) (t := w) (fuel := 35)
      (m := 6) (t0 := 27) (start := 20) (ms := [5,7,6,8,6,7,6]) hw (by decide +kernel)
  have e := go (v+20) (by omega)
  rwa [show 4+1*(v+20)=(2*12+1*v) by omega,show 0+3*(v+20)=(5*12+3*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray6u13 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(2*13+1*v)+2^(5*13+3*v)) := by
  have go (w : ℕ) (hw : 21 ≤ w) : Good (9+2^(5+1*w)+2^(2+3*w)) := by
    have he : 9+2^(5+1*w)+2^(2+3*w) = eval [9,32,0,4] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,32,0,4]) (t := w) (fuel := 45)
      (m := 6) (t0 := 31) (start := 21) (ms := [11,7,8,6,6,6,6,6,6,6]) hw (by decide +kernel)
  have e := go (v+21) (by omega)
  rwa [show 5+1*(v+21)=(2*13+1*v) by omega,show 2+3*(v+21)=(5*13+3*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray6u14 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(2*14+1*v)+2^(5*14+3*v)) := by
  have go (w : ℕ) (hw : 23 ≤ w) : Good (9+2^(5+1*w)+2^(1+3*w)) := by
    have he : 9+2^(5+1*w)+2^(1+3*w) = eval [9,32,0,2] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,32,0,2]) (t := w) (fuel := 104)
      (m := 7) (t0 := 37) (start := 23) (ms := [6,6,6,7,8,7,9,7,9,17,9,7,7,7]) hw (by decide +kernel)
  have e := go (v+23) (by omega)
  rwa [show 5+1*(v+23)=(2*14+1*v) by omega,show 1+3*(v+23)=(5*14+3*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray6u15 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(2*15+1*v)+2^(5*15+3*v)) := by
  have go (w : ℕ) (hw : 25 ≤ w) : Good (9+2^(5+1*w)+2^(0+3*w)) := by
    have he : 9+2^(5+1*w)+2^(0+3*w) = eval [9,32,0,1] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,32,0,1]) (t := w) (fuel := 24)
      (m := 5) (t0 := 26) (start := 25) (ms := [5]) hw (by decide +kernel)
  have e := go (v+25) (by omega)
  rwa [show 5+1*(v+25)=(2*15+1*v) by omega,show 0+3*(v+25)=(5*15+3*v) by omega] at e

private theorem edge6u (u v : ℕ) (h : 4 ≤ (2*u+1*v)) (g : (2*u+1*v) < (5*u+3*v)) (lim : u < 16) :
    Good (9+2^(2*u+1*v)+2^(5*u+3*v)) := by
  interval_cases u
  · exact ray6u0 v (by omega)
  · exact ray6u1 v (by omega)
  · exact ray6u2 v (by omega)
  · exact ray6u3 v (by omega)
  · exact ray6u4 v (by omega)
  · exact ray6u5 v (by omega)
  · exact ray6u6 v (by omega)
  · exact ray6u7 v (by omega)
  · exact ray6u8 v (by omega)
  · exact ray6u9 v (by omega)
  · exact ray6u10 v (by omega)
  · exact ray6u11 v (by omega)
  · exact ray6u12 v (by omega)
  · exact ray6u13 v (by omega)
  · exact ray6u14 v (by omega)
  · exact ray6u15 v (by omega)

set_option maxRecDepth 8000 in
private theorem ray6v0 (u : ℕ) (h : 2 ≤ u) : Good (9+2^(2*u+1*0)+2^(5*u+3*0)) := by
  have go (w : ℕ) (hw : 2 ≤ w) : Good (9+2^(0+2*w)+2^(0+5*w)) := by
    have he : 9+2^(0+2*w)+2^(0+5*w) = eval [9,0,1,0,0,1] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,0,1,0,0,1]) (t := w) (fuel := 45)
      (m := 5) (t0 := 16) (start := 2) (ms := [2,4,3,3,4,3,7,9,5,5,5,11,6,5]) hw (by decide +kernel)
  have e := go (u+0) (by omega)
  rwa [show 0+2*(u+0)=(2*u+1*0) by omega,show 0+5*(u+0)=(5*u+3*0) by omega] at e

private theorem edge6v (u v : ℕ) (h : 4 ≤ (2*u+1*v)) (g : (2*u+1*v) < (5*u+3*v)) (lim : v < 1) :
    Good (9+2^(2*u+1*v)+2^(5*u+3*v)) := by
  interval_cases v
  · exact ray6v0 u (by omega)

private theorem cover6 (b c : ℕ) (hb : 4 ≤ b) (hc : b < c)
    (_l : 5*b ≤ 2*c) (_r : 1*c ≤ 3*b) : Good (9+2^b+2^c) := by
  let u := 3*b-1*c
  let v := 2*c-5*b
  have e : b = (2*u+1*v) := by omega
  have f : c = (5*u+3*v) := by omega
  rw [e,f]
  by_cases hu : 16 ≤ u
  · by_cases hv : 1 ≤ v
    · exact chamber6 u v hu hv
    · exact edge6v u v (by omega) (by omega) (by omega)
  · exact edge6u u v (by omega) (by omega) (by omega)

private theorem chamber7 (u v : ℕ) (hu : 16 ≤ u) (hv : 10 ≤ v) :
    Good (9+2^(1*u+1*v)+2^(3*u+4*v)) := by
  refine ⟨5,by decide,?_⟩
  let xs : List (ℕ × ℕ × ℕ) := [(59049,1,1),(32805,1,1),(7290,1,1),(810,0,1),(32805,1,0),(45,0,1),(14580,1,0),(1,0,1),(2430,1,1),(180,0,1),(7290,1,0),(5,0,1),(2430,1,1),(270,1,1),(10,0,1),(810,1,1),(180,1,1),(10,1,2),(45,1,1),(5,2,3),(1,1,1)]
  have he : (9+2^(1*u+1*v)+2^(3*u+4*v))^5 = nest u v xs := by
    simp only [xs,nest,pow_add,pow_mul']
    ring
  rw [he,digitCount u v 16 10 hu hv xs (by decide +kernel)]
  exact Nat.odd_iff.mpr (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem ray7u0 (v : ℕ) (h : 4 ≤ v) : Good (9+2^(1*0+1*v)+2^(3*0+4*v)) := by
  have go (w : ℕ) (hw : 4 ≤ w) : Good (9+2^(0+1*w)+2^(0+4*w)) := by
    have he : 9+2^(0+1*w)+2^(0+4*w) = eval [9,1,0,0,1] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,1,0,0,1]) (t := w) (fuel := 19)
      (m := 5) (t0 := 16) (start := 4) (ms := [2,2,5,3,3,4,4,5,5,5,5,5]) hw (by decide +kernel)
  have e := go (v+0) (by omega)
  rwa [show 0+1*(v+0)=(1*0+1*v) by omega,show 0+4*(v+0)=(3*0+4*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray7u1 (v : ℕ) (h : 3 ≤ v) : Good (9+2^(1*1+1*v)+2^(3*1+4*v)) := by
  have go (w : ℕ) (hw : 3 ≤ w) : Good (9+2^(1+1*w)+2^(3+4*w)) := by
    have he : 9+2^(1+1*w)+2^(3+4*w) = eval [9,2,0,0,8] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,2,0,0,8]) (t := w) (fuel := 38)
      (m := 6) (t0 := 23) (start := 3) (ms := [2,2,6,3,3,4,4,6,6,6,6,5,6,9,6,6,6,6,6,6]) hw (by decide +kernel)
  have e := go (v+0) (by omega)
  rwa [show 1+1*(v+0)=(1*1+1*v) by omega,show 3+4*(v+0)=(3*1+4*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray7u2 (v : ℕ) (h : 2 ≤ v) : Good (9+2^(1*2+1*v)+2^(3*2+4*v)) := by
  have go (w : ℕ) (hw : 3 ≤ w) : Good (9+2^(1+1*w)+2^(2+4*w)) := by
    have he : 9+2^(1+1*w)+2^(2+4*w) = eval [9,2,0,0,4] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,2,0,0,4]) (t := w) (fuel := 15)
      (m := 4) (t0 := 14) (start := 3) (ms := [2,2,4,3,3,6,6,4,4,4,4]) hw (by decide +kernel)
  have e := go (v+1) (by omega)
  rwa [show 1+1*(v+1)=(1*2+1*v) by omega,show 2+4*(v+1)=(3*2+4*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray7u3 (v : ℕ) (h : 1 ≤ v) : Good (9+2^(1*3+1*v)+2^(3*3+4*v)) := by
  have go (w : ℕ) (hw : 3 ≤ w) : Good (9+2^(1+1*w)+2^(1+4*w)) := by
    have he : 9+2^(1+1*w)+2^(1+4*w) = eval [9,2,0,0,2] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,2,0,0,2]) (t := w) (fuel := 25)
      (m := 5) (t0 := 17) (start := 3) (ms := [2,2,5,3,3,4,4,5,5,6,5,7,5,5]) hw (by decide +kernel)
  have e := go (v+2) (by omega)
  rwa [show 1+1*(v+2)=(1*3+1*v) by omega,show 1+4*(v+2)=(3*3+4*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray7u4 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(1*4+1*v)+2^(3*4+4*v)) := by
  have go (w : ℕ) (hw : 3 ≤ w) : Good (9+2^(1+1*w)+2^(0+4*w)) := by
    have he : 9+2^(1+1*w)+2^(0+4*w) = eval [9,2,0,0,1] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,2,0,0,1]) (t := w) (fuel := 29)
      (m := 6) (t0 := 20) (start := 3) (ms := [2,2,6,3,3,4,4,5,5,5,7,5,6,7,6,6,6]) hw (by decide +kernel)
  have e := go (v+3) (by omega)
  rwa [show 1+1*(v+3)=(1*4+1*v) by omega,show 0+4*(v+3)=(3*4+4*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray7u5 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(1*5+1*v)+2^(3*5+4*v)) := by
  have go (w : ℕ) (hw : 3 ≤ w) : Good (9+2^(2+1*w)+2^(3+4*w)) := by
    have he : 9+2^(2+1*w)+2^(3+4*w) = eval [9,4,0,0,8] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,4,0,0,8]) (t := w) (fuel := 36)
      (m := 6) (t0 := 24) (start := 3) (ms := [2,4,3,3,4,4,6,5,5,5,5,6,6,6,6,6,6,6,6,6,6]) hw (by decide +kernel)
  have e := go (v+3) (by omega)
  rwa [show 2+1*(v+3)=(1*5+1*v) by omega,show 3+4*(v+3)=(3*5+4*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray7u6 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(1*6+1*v)+2^(3*6+4*v)) := by
  have go (w : ℕ) (hw : 4 ≤ w) : Good (9+2^(2+1*w)+2^(2+4*w)) := by
    have he : 9+2^(2+1*w)+2^(2+4*w) = eval [9,4,0,0,4] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,4,0,0,4]) (t := w) (fuel := 14)
      (m := 4) (t0 := 14) (start := 4) (ms := [4,3,3,4,6,4,4,4,4,4]) hw (by decide +kernel)
  have e := go (v+4) (by omega)
  rwa [show 2+1*(v+4)=(1*6+1*v) by omega,show 2+4*(v+4)=(3*6+4*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray7u7 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(1*7+1*v)+2^(3*7+4*v)) := by
  have go (w : ℕ) (hw : 5 ≤ w) : Good (9+2^(2+1*w)+2^(1+4*w)) := by
    have he : 9+2^(2+1*w)+2^(1+4*w) = eval [9,4,0,0,2] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,4,0,0,2]) (t := w) (fuel := 33)
      (m := 6) (t0 := 21) (start := 5) (ms := [3,3,4,7,6,5,5,5,9,5,6,8,6,6,6,6]) hw (by decide +kernel)
  have e := go (v+5) (by omega)
  rwa [show 2+1*(v+5)=(1*7+1*v) by omega,show 1+4*(v+5)=(3*7+4*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray7u8 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(1*8+1*v)+2^(3*8+4*v)) := by
  have go (w : ℕ) (hw : 6 ≤ w) : Good (9+2^(2+1*w)+2^(0+4*w)) := by
    have he : 9+2^(2+1*w)+2^(0+4*w) = eval [9,4,0,0,1] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,4,0,0,1]) (t := w) (fuel := 31)
      (m := 6) (t0 := 21) (start := 6) (ms := [3,4,4,4,8,5,5,6,5,5,7,7,6,6,6]) hw (by decide +kernel)
  have e := go (v+6) (by omega)
  rwa [show 2+1*(v+6)=(1*8+1*v) by omega,show 0+4*(v+6)=(3*8+4*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray7u9 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(1*9+1*v)+2^(3*9+4*v)) := by
  have go (w : ℕ) (hw : 6 ≤ w) : Good (9+2^(3+1*w)+2^(3+4*w)) := by
    have he : 9+2^(3+1*w)+2^(3+4*w) = eval [9,8,0,0,8] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,8,0,0,8]) (t := w) (fuel := 16)
      (m := 4) (t0 := 16) (start := 6) (ms := [5,5,4,5,4,4,4,4,4,4]) hw (by decide +kernel)
  have e := go (v+6) (by omega)
  rwa [show 3+1*(v+6)=(1*9+1*v) by omega,show 3+4*(v+6)=(3*9+4*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray7u10 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(1*10+1*v)+2^(3*10+4*v)) := by
  have go (w : ℕ) (hw : 7 ≤ w) : Good (9+2^(3+1*w)+2^(2+4*w)) := by
    have he : 9+2^(3+1*w)+2^(2+4*w) = eval [9,8,0,0,4] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,8,0,0,4]) (t := w) (fuel := 41)
      (m := 5) (t0 := 20) (start := 7) (ms := [4,5,7,4,14,5,8,6,6,6,5,5,5]) hw (by decide +kernel)
  have e := go (v+7) (by omega)
  rwa [show 3+1*(v+7)=(1*10+1*v) by omega,show 2+4*(v+7)=(3*10+4*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray7u11 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(1*11+1*v)+2^(3*11+4*v)) := by
  have go (w : ℕ) (hw : 8 ≤ w) : Good (9+2^(3+1*w)+2^(1+4*w)) := by
    have he : 9+2^(3+1*w)+2^(1+4*w) = eval [9,8,0,0,2] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,8,0,0,2]) (t := w) (fuel := 17)
      (m := 4) (t0 := 15) (start := 8) (ms := [4,4,4,6,4,4,4]) hw (by decide +kernel)
  have e := go (v+8) (by omega)
  rwa [show 3+1*(v+8)=(1*11+1*v) by omega,show 1+4*(v+8)=(3*11+4*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray7u12 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(1*12+1*v)+2^(3*12+4*v)) := by
  have go (w : ℕ) (hw : 9 ≤ w) : Good (9+2^(3+1*w)+2^(0+4*w)) := by
    have he : 9+2^(3+1*w)+2^(0+4*w) = eval [9,8,0,0,1] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,8,0,0,1]) (t := w) (fuel := 43)
      (m := 5) (t0 := 19) (start := 9) (ms := [6,5,7,4,5,7,6,10,10,6]) hw (by decide +kernel)
  have e := go (v+9) (by omega)
  rwa [show 3+1*(v+9)=(1*12+1*v) by omega,show 0+4*(v+9)=(3*12+4*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray7u13 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(1*13+1*v)+2^(3*13+4*v)) := by
  have go (w : ℕ) (hw : 9 ≤ w) : Good (9+2^(4+1*w)+2^(3+4*w)) := by
    have he : 9+2^(4+1*w)+2^(3+4*w) = eval [9,16,0,0,8] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,16,0,0,8]) (t := w) (fuel := 117)
      (m := 10) (t0 := 47) (start := 9) (ms := [5,5,6,4,6,5,5,5,5,5,8,6,7,8,7,8,8,7,8,8,10,10,9,12,10,9,12,11,11,10,11,10,10,10,10,10,10,10]) hw (by decide +kernel)
  have e := go (v+9) (by omega)
  rwa [show 4+1*(v+9)=(1*13+1*v) by omega,show 3+4*(v+9)=(3*13+4*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray7u14 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(1*14+1*v)+2^(3*14+4*v)) := by
  have go (w : ℕ) (hw : 10 ≤ w) : Good (9+2^(4+1*w)+2^(2+4*w)) := by
    have he : 9+2^(4+1*w)+2^(2+4*w) = eval [9,16,0,0,4] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,16,0,0,4]) (t := w) (fuel := 35)
      (m := 5) (t0 := 22) (start := 10) (ms := [5,9,6,4,5,6,6,6,6,7,5,5]) hw (by decide +kernel)
  have e := go (v+10) (by omega)
  rwa [show 4+1*(v+10)=(1*14+1*v) by omega,show 2+4*(v+10)=(3*14+4*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray7u15 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(1*15+1*v)+2^(3*15+4*v)) := by
  have go (w : ℕ) (hw : 11 ≤ w) : Good (9+2^(4+1*w)+2^(1+4*w)) := by
    have he : 9+2^(4+1*w)+2^(1+4*w) = eval [9,16,0,0,2] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,16,0,0,2]) (t := w) (fuel := 40)
      (m := 6) (t0 := 27) (start := 11) (ms := [5,6,5,4,10,5,5,5,5,5,6,7,6,6,6,6]) hw (by decide +kernel)
  have e := go (v+11) (by omega)
  rwa [show 4+1*(v+11)=(1*15+1*v) by omega,show 1+4*(v+11)=(3*15+4*v) by omega] at e

private theorem edge7u (u v : ℕ) (h : 4 ≤ (1*u+1*v)) (g : (1*u+1*v) < (3*u+4*v)) (lim : u < 16) :
    Good (9+2^(1*u+1*v)+2^(3*u+4*v)) := by
  interval_cases u
  · exact ray7u0 v (by omega)
  · exact ray7u1 v (by omega)
  · exact ray7u2 v (by omega)
  · exact ray7u3 v (by omega)
  · exact ray7u4 v (by omega)
  · exact ray7u5 v (by omega)
  · exact ray7u6 v (by omega)
  · exact ray7u7 v (by omega)
  · exact ray7u8 v (by omega)
  · exact ray7u9 v (by omega)
  · exact ray7u10 v (by omega)
  · exact ray7u11 v (by omega)
  · exact ray7u12 v (by omega)
  · exact ray7u13 v (by omega)
  · exact ray7u14 v (by omega)
  · exact ray7u15 v (by omega)

set_option maxRecDepth 8000 in
private theorem ray7v0 (u : ℕ) (h : 4 ≤ u) : Good (9+2^(1*u+1*0)+2^(3*u+4*0)) := by
  have go (w : ℕ) (hw : 4 ≤ w) : Good (9+2^(0+1*w)+2^(0+3*w)) := by
    have he : 9+2^(0+1*w)+2^(0+3*w) = eval [9,1,0,1] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,1,0,1]) (t := w) (fuel := 15)
      (m := 5) (t0 := 16) (start := 4) (ms := [2,2,4,3,3,5,4,4,6,5,5,5]) hw (by decide +kernel)
  have e := go (u+0) (by omega)
  rwa [show 0+1*(u+0)=(1*u+1*0) by omega,show 0+3*(u+0)=(3*u+4*0) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray7v1 (u : ℕ) (h : 3 ≤ u) : Good (9+2^(1*u+1*1)+2^(3*u+4*1)) := by
  have go (w : ℕ) (hw : 4 ≤ w) : Good (9+2^(0+1*w)+2^(1+3*w)) := by
    have he : 9+2^(0+1*w)+2^(1+3*w) = eval [9,1,0,2] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,1,0,2]) (t := w) (fuel := 26)
      (m := 5) (t0 := 17) (start := 4) (ms := [2,2,4,3,3,4,5,5,4,5,5,9,6]) hw (by decide +kernel)
  have e := go (u+1) (by omega)
  rwa [show 0+1*(u+1)=(1*u+1*1) by omega,show 1+3*(u+1)=(3*u+4*1) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray7v2 (u : ℕ) (h : 2 ≤ u) : Good (9+2^(1*u+1*2)+2^(3*u+4*2)) := by
  have go (w : ℕ) (hw : 4 ≤ w) : Good (9+2^(0+1*w)+2^(2+3*w)) := by
    have he : 9+2^(0+1*w)+2^(2+3*w) = eval [9,1,0,4] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,1,0,4]) (t := w) (fuel := 28)
      (m := 6) (t0 := 21) (start := 4) (ms := [2,2,6,3,3,4,4,4,7,4,7,6,6,5,7,6,7]) hw (by decide +kernel)
  have e := go (u+2) (by omega)
  rwa [show 0+1*(u+2)=(1*u+1*2) by omega,show 2+3*(u+2)=(3*u+4*2) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray7v3 (u : ℕ) (h : 1 ≤ u) : Good (9+2^(1*u+1*3)+2^(3*u+4*3)) := by
  have go (w : ℕ) (hw : 4 ≤ w) : Good (9+2^(0+1*w)+2^(3+3*w)) := by
    have he : 9+2^(0+1*w)+2^(3+3*w) = eval [9,1,0,8] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,1,0,8]) (t := w) (fuel := 17)
      (m := 4) (t0 := 15) (start := 4) (ms := [2,2,5,3,3,4,7,4,5,4,6]) hw (by decide +kernel)
  have e := go (u+3) (by omega)
  rwa [show 0+1*(u+3)=(1*u+1*3) by omega,show 3+3*(u+3)=(3*u+4*3) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray7v4 (u : ℕ) (h : 0 ≤ u) : Good (9+2^(1*u+1*4)+2^(3*u+4*4)) := by
  have go (w : ℕ) (hw : 4 ≤ w) : Good (9+2^(0+1*w)+2^(4+3*w)) := by
    have he : 9+2^(0+1*w)+2^(4+3*w) = eval [9,1,0,16] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,1,0,16]) (t := w) (fuel := 41)
      (m := 5) (t0 := 22) (start := 4) (ms := [2,2,4,3,3,4,6,6,8,4,14,4,5,6,5,10,5,5]) hw (by decide +kernel)
  have e := go (u+4) (by omega)
  rwa [show 0+1*(u+4)=(1*u+1*4) by omega,show 4+3*(u+4)=(3*u+4*4) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray7v5 (u : ℕ) (h : 0 ≤ u) : Good (9+2^(1*u+1*5)+2^(3*u+4*5)) := by
  have go (w : ℕ) (hw : 5 ≤ w) : Good (9+2^(0+1*w)+2^(5+3*w)) := by
    have he : 9+2^(0+1*w)+2^(5+3*w) = eval [9,1,0,32] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,1,0,32]) (t := w) (fuel := 47)
      (m := 6) (t0 := 31) (start := 5) (ms := [2,6,3,3,4,4,4,5,5,4,5,4,7,5,6,5,11,6,7,6,6,6,6,6,6,6]) hw (by decide +kernel)
  have e := go (u+5) (by omega)
  rwa [show 0+1*(u+5)=(1*u+1*5) by omega,show 5+3*(u+5)=(3*u+4*5) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray7v6 (u : ℕ) (h : 0 ≤ u) : Good (9+2^(1*u+1*6)+2^(3*u+4*6)) := by
  have go (w : ℕ) (hw : 6 ≤ w) : Good (9+2^(0+1*w)+2^(6+3*w)) := by
    have he : 9+2^(0+1*w)+2^(6+3*w) = eval [9,1,0,64] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,1,0,64]) (t := w) (fuel := 57)
      (m := 7) (t0 := 42) (start := 6) (ms := [5,3,3,4,4,6,4,5,5,4,8,4,6,5,6,5,9,6,7,7,9,7,7,8,7,7,8,7,7,7,7,7,7,7,7,7]) hw (by decide +kernel)
  have e := go (u+6) (by omega)
  rwa [show 0+1*(u+6)=(1*u+1*6) by omega,show 6+3*(u+6)=(3*u+4*6) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray7v7 (u : ℕ) (h : 0 ≤ u) : Good (9+2^(1*u+1*7)+2^(3*u+4*7)) := by
  have go (w : ℕ) (hw : 7 ≤ w) : Good (9+2^(0+1*w)+2^(7+3*w)) := by
    have he : 9+2^(0+1*w)+2^(7+3*w) = eval [9,1,0,128] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,1,0,128]) (t := w) (fuel := 65)
      (m := 7) (t0 := 48) (start := 7) (ms := [3,3,6,4,5,5,4,5,6,4,6,4,10,5,6,5,7,6,8,9,7,8,11,7,10,7,7,8,7,7,7,7,7,7,7,7,7,7,7,7,7]) hw (by decide +kernel)
  have e := go (u+7) (by omega)
  rwa [show 0+1*(u+7)=(1*u+1*7) by omega,show 7+3*(u+7)=(3*u+4*7) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray7v8 (u : ℕ) (h : 0 ≤ u) : Good (9+2^(1*u+1*8)+2^(3*u+4*8)) := by
  have go (w : ℕ) (hw : 8 ≤ w) : Good (9+2^(0+1*w)+2^(8+3*w)) := by
    have he : 9+2^(0+1*w)+2^(8+3*w) = eval [9,1,0,256] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,1,0,256]) (t := w) (fuel := 81)
      (m := 7) (t0 := 54) (start := 8) (ms := [3,4,6,5,5,5,4,9,5,4,6,4,10,5,6,5,7,6,7,7,8,7,7,8,7,12,7,7,8,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7]) hw (by decide +kernel)
  have e := go (u+8) (by omega)
  rwa [show 0+1*(u+8)=(1*u+1*8) by omega,show 8+3*(u+8)=(3*u+4*8) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray7v9 (u : ℕ) (h : 0 ≤ u) : Good (9+2^(1*u+1*9)+2^(3*u+4*9)) := by
  have go (w : ℕ) (hw : 9 ≤ w) : Good (9+2^(0+1*w)+2^(9+3*w)) := by
    have he : 9+2^(0+1*w)+2^(9+3*w) = eval [9,1,0,512] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,1,0,512]) (t := w) (fuel := 60)
      (m := 6) (t0 := 51) (start := 9) (ms := [4,4,4,5,5,5,4,5,5,4,6,4,6,5,7,5,6,8,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6]) hw (by decide +kernel)
  have e := go (u+9) (by omega)
  rwa [show 0+1*(u+9)=(1*u+1*9) by omega,show 9+3*(u+9)=(3*u+4*9) by omega] at e

private theorem edge7v (u v : ℕ) (h : 4 ≤ (1*u+1*v)) (g : (1*u+1*v) < (3*u+4*v)) (lim : v < 10) :
    Good (9+2^(1*u+1*v)+2^(3*u+4*v)) := by
  interval_cases v
  · exact ray7v0 u (by omega)
  · exact ray7v1 u (by omega)
  · exact ray7v2 u (by omega)
  · exact ray7v3 u (by omega)
  · exact ray7v4 u (by omega)
  · exact ray7v5 u (by omega)
  · exact ray7v6 u (by omega)
  · exact ray7v7 u (by omega)
  · exact ray7v8 u (by omega)
  · exact ray7v9 u (by omega)

private theorem cover7 (b c : ℕ) (hb : 4 ≤ b) (hc : b < c)
    (_l : 3*b ≤ 1*c) (_r : 1*c ≤ 4*b) : Good (9+2^b+2^c) := by
  let u := 4*b-1*c
  let v := 1*c-3*b
  have e : b = (1*u+1*v) := by omega
  have f : c = (3*u+4*v) := by omega
  rw [e,f]
  by_cases hu : 16 ≤ u
  · by_cases hv : 10 ≤ v
    · exact chamber7 u v hu hv
    · exact edge7v u v (by omega) (by omega) (by omega)
  · exact edge7u u v (by omega) (by omega) (by omega)

private theorem chamber8 (u v : ℕ) (hu : 16 ≤ u) (hv : 6 ≤ v) :
    Good (9+2^(1*u+1*v)+2^(4*u+5*v)) := by
  refine ⟨5,by decide,?_⟩
  let xs : List (ℕ × ℕ × ℕ) := [(59049,1,1),(32805,1,1),(7290,1,1),(810,1,1),(45,0,1),(32805,1,0),(1,0,1),(14580,1,1),(2430,1,1),(180,1,1),(5,0,1),(7290,1,1),(2430,1,1),(270,1,1),(10,1,2),(810,1,1),(180,1,1),(10,2,3),(45,1,1),(5,3,4),(1,1,1)]
  have he : (9+2^(1*u+1*v)+2^(4*u+5*v))^5 = nest u v xs := by
    simp only [xs,nest,pow_add,pow_mul']
    ring
  rw [he,digitCount u v 16 6 hu hv xs (by decide +kernel)]
  exact Nat.odd_iff.mpr (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem ray8u0 (v : ℕ) (h : 4 ≤ v) : Good (9+2^(1*0+1*v)+2^(4*0+5*v)) := by
  have go (w : ℕ) (hw : 4 ≤ w) : Good (9+2^(0+1*w)+2^(0+5*w)) := by
    have he : 9+2^(0+1*w)+2^(0+5*w) = eval [9,1,0,0,0,1] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,1,0,0,0,1]) (t := w) (fuel := 57)
      (m := 7) (t0 := 23) (start := 4) (ms := [2,2,6,3,3,4,4,7,9,11,9,5,6,8,6,7,9,7,8]) hw (by decide +kernel)
  have e := go (v+0) (by omega)
  rwa [show 0+1*(v+0)=(1*0+1*v) by omega,show 0+5*(v+0)=(4*0+5*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray8u1 (v : ℕ) (h : 3 ≤ v) : Good (9+2^(1*1+1*v)+2^(4*1+5*v)) := by
  have go (w : ℕ) (hw : 3 ≤ w) : Good (9+2^(1+1*w)+2^(4+5*w)) := by
    have he : 9+2^(1+1*w)+2^(4+5*w) = eval [9,2,0,0,0,16] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,2,0,0,0,16]) (t := w) (fuel := 42)
      (m := 5) (t0 := 22) (start := 3) (ms := [2,2,6,3,3,4,4,5,5,5,5,9,5,5,5,5,5,5,5]) hw (by decide +kernel)
  have e := go (v+0) (by omega)
  rwa [show 1+1*(v+0)=(1*1+1*v) by omega,show 4+5*(v+0)=(4*1+5*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray8u2 (v : ℕ) (h : 2 ≤ v) : Good (9+2^(1*2+1*v)+2^(4*2+5*v)) := by
  have go (w : ℕ) (hw : 3 ≤ w) : Good (9+2^(1+1*w)+2^(3+5*w)) := by
    have he : 9+2^(1+1*w)+2^(3+5*w) = eval [9,2,0,0,0,8] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,2,0,0,0,8]) (t := w) (fuel := 124)
      (m := 10) (t0 := 40) (start := 3) (ms := [2,2,7,3,3,4,4,9,8,8,6,5,7,6,7,7,7,9,7,8,9,9,12,10,9,10,10,11,10,10,10,10,10,10,10,10,10]) hw (by decide +kernel)
  have e := go (v+1) (by omega)
  rwa [show 1+1*(v+1)=(1*2+1*v) by omega,show 3+5*(v+1)=(4*2+5*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray8u3 (v : ℕ) (h : 1 ≤ v) : Good (9+2^(1*3+1*v)+2^(4*3+5*v)) := by
  have go (w : ℕ) (hw : 3 ≤ w) : Good (9+2^(1+1*w)+2^(2+5*w)) := by
    have he : 9+2^(1+1*w)+2^(2+5*w) = eval [9,2,0,0,0,4] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,2,0,0,0,4]) (t := w) (fuel := 28)
      (m := 5) (t0 := 18) (start := 3) (ms := [2,2,5,3,3,4,4,5,5,5,5,6,5,5,5]) hw (by decide +kernel)
  have e := go (v+2) (by omega)
  rwa [show 1+1*(v+2)=(1*3+1*v) by omega,show 2+5*(v+2)=(4*3+5*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray8u4 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(1*4+1*v)+2^(4*4+5*v)) := by
  have go (w : ℕ) (hw : 3 ≤ w) : Good (9+2^(1+1*w)+2^(1+5*w)) := by
    have he : 9+2^(1+1*w)+2^(1+5*w) = eval [9,2,0,0,0,2] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,2,0,0,0,2]) (t := w) (fuel := 27)
      (m := 5) (t0 := 17) (start := 3) (ms := [2,2,7,3,3,4,4,5,5,5,5,6,5,5]) hw (by decide +kernel)
  have e := go (v+3) (by omega)
  rwa [show 1+1*(v+3)=(1*4+1*v) by omega,show 1+5*(v+3)=(4*4+5*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray8u5 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(1*5+1*v)+2^(4*5+5*v)) := by
  have go (w : ℕ) (hw : 4 ≤ w) : Good (9+2^(1+1*w)+2^(0+5*w)) := by
    have he : 9+2^(1+1*w)+2^(0+5*w) = eval [9,2,0,0,0,1] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,2,0,0,0,1]) (t := w) (fuel := 36)
      (m := 6) (t0 := 20) (start := 4) (ms := [2,7,3,3,4,4,6,6,6,7,5,6,7,6,6,6]) hw (by decide +kernel)
  have e := go (v+4) (by omega)
  rwa [show 1+1*(v+4)=(1*5+1*v) by omega,show 0+5*(v+4)=(4*5+5*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray8u6 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(1*6+1*v)+2^(4*6+5*v)) := by
  have go (w : ℕ) (hw : 4 ≤ w) : Good (9+2^(2+1*w)+2^(4+5*w)) := by
    have he : 9+2^(2+1*w)+2^(4+5*w) = eval [9,4,0,0,0,16] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,4,0,0,0,16]) (t := w) (fuel := 35)
      (m := 5) (t0 := 22) (start := 4) (ms := [5,3,3,4,4,6,5,5,5,7,5,5,5,5,5,5,5,5]) hw (by decide +kernel)
  have e := go (v+4) (by omega)
  rwa [show 2+1*(v+4)=(1*6+1*v) by omega,show 4+5*(v+4)=(4*6+5*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray8u7 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(1*7+1*v)+2^(4*7+5*v)) := by
  have go (w : ℕ) (hw : 5 ≤ w) : Good (9+2^(2+1*w)+2^(3+5*w)) := by
    have he : 9+2^(2+1*w)+2^(3+5*w) = eval [9,4,0,0,0,8] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,4,0,0,0,8]) (t := w) (fuel := 39)
      (m := 5) (t0 := 20) (start := 5) (ms := [3,3,4,4,5,6,5,5,9,5,5,5,5,5,5]) hw (by decide +kernel)
  have e := go (v+5) (by omega)
  rwa [show 2+1*(v+5)=(1*7+1*v) by omega,show 3+5*(v+5)=(4*7+5*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray8u8 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(1*8+1*v)+2^(4*8+5*v)) := by
  have go (w : ℕ) (hw : 6 ≤ w) : Good (9+2^(2+1*w)+2^(2+5*w)) := by
    have he : 9+2^(2+1*w)+2^(2+5*w) = eval [9,4,0,0,0,4] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,4,0,0,0,4]) (t := w) (fuel := 34)
      (m := 5) (t0 := 18) (start := 6) (ms := [3,4,4,5,5,7,5,8,5,5,5,5]) hw (by decide +kernel)
  have e := go (v+6) (by omega)
  rwa [show 2+1*(v+6)=(1*8+1*v) by omega,show 2+5*(v+6)=(4*8+5*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray8u9 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(1*9+1*v)+2^(4*9+5*v)) := by
  have go (w : ℕ) (hw : 7 ≤ w) : Good (9+2^(2+1*w)+2^(1+5*w)) := by
    have he : 9+2^(2+1*w)+2^(1+5*w) = eval [9,4,0,0,0,2] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,4,0,0,0,2]) (t := w) (fuel := 31)
      (m := 5) (t0 := 18) (start := 7) (ms := [4,4,5,5,5,8,6,5,5,5,5]) hw (by decide +kernel)
  have e := go (v+7) (by omega)
  rwa [show 2+1*(v+7)=(1*9+1*v) by omega,show 1+5*(v+7)=(4*9+5*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray8u10 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(1*10+1*v)+2^(4*10+5*v)) := by
  have go (w : ℕ) (hw : 8 ≤ w) : Good (9+2^(2+1*w)+2^(0+5*w)) := by
    have he : 9+2^(2+1*w)+2^(0+5*w) = eval [9,4,0,0,0,1] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,4,0,0,0,1]) (t := w) (fuel := 27)
      (m := 5) (t0 := 18) (start := 8) (ms := [4,5,5,5,5,5,5,5,5,5]) hw (by decide +kernel)
  have e := go (v+8) (by omega)
  rwa [show 2+1*(v+8)=(1*10+1*v) by omega,show 0+5*(v+8)=(4*10+5*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray8u11 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(1*11+1*v)+2^(4*11+5*v)) := by
  have go (w : ℕ) (hw : 8 ≤ w) : Good (9+2^(3+1*w)+2^(4+5*w)) := by
    have he : 9+2^(3+1*w)+2^(4+5*w) = eval [9,8,0,0,0,16] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,8,0,0,0,16]) (t := w) (fuel := 36)
      (m := 5) (t0 := 23) (start := 8) (ms := [5,5,5,5,6,8,5,5,5,5,5,5,5,5,5]) hw (by decide +kernel)
  have e := go (v+8) (by omega)
  rwa [show 3+1*(v+8)=(1*11+1*v) by omega,show 4+5*(v+8)=(4*11+5*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray8u12 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(1*12+1*v)+2^(4*12+5*v)) := by
  have go (w : ℕ) (hw : 9 ≤ w) : Good (9+2^(3+1*w)+2^(3+5*w)) := by
    have he : 9+2^(3+1*w)+2^(3+5*w) = eval [9,8,0,0,0,8] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,8,0,0,0,8]) (t := w) (fuel := 33)
      (m := 5) (t0 := 21) (start := 9) (ms := [5,5,5,7,5,7,5,5,5,5,5,5]) hw (by decide +kernel)
  have e := go (v+9) (by omega)
  rwa [show 3+1*(v+9)=(1*12+1*v) by omega,show 3+5*(v+9)=(4*12+5*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray8u13 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(1*13+1*v)+2^(4*13+5*v)) := by
  have go (w : ℕ) (hw : 10 ≤ w) : Good (9+2^(3+1*w)+2^(2+5*w)) := by
    have he : 9+2^(3+1*w)+2^(2+5*w) = eval [9,8,0,0,0,4] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,8,0,0,0,4]) (t := w) (fuel := 31)
      (m := 5) (t0 := 20) (start := 10) (ms := [5,5,7,5,5,6,5,5,5,5]) hw (by decide +kernel)
  have e := go (v+10) (by omega)
  rwa [show 3+1*(v+10)=(1*13+1*v) by omega,show 2+5*(v+10)=(4*13+5*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray8u14 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(1*14+1*v)+2^(4*14+5*v)) := by
  have go (w : ℕ) (hw : 11 ≤ w) : Good (9+2^(3+1*w)+2^(1+5*w)) := by
    have he : 9+2^(3+1*w)+2^(1+5*w) = eval [9,8,0,0,0,2] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,8,0,0,0,2]) (t := w) (fuel := 31)
      (m := 5) (t0 := 19) (start := 11) (ms := [5,7,5,5,5,6,5,5]) hw (by decide +kernel)
  have e := go (v+11) (by omega)
  rwa [show 3+1*(v+11)=(1*14+1*v) by omega,show 1+5*(v+11)=(4*14+5*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray8u15 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(1*15+1*v)+2^(4*15+5*v)) := by
  have go (w : ℕ) (hw : 12 ≤ w) : Good (9+2^(3+1*w)+2^(0+5*w)) := by
    have he : 9+2^(3+1*w)+2^(0+5*w) = eval [9,8,0,0,0,1] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,8,0,0,0,1]) (t := w) (fuel := 57)
      (m := 6) (t0 := 23) (start := 12) (ms := [5,6,6,9,8,5,8,8,9,6,6]) hw (by decide +kernel)
  have e := go (v+12) (by omega)
  rwa [show 3+1*(v+12)=(1*15+1*v) by omega,show 0+5*(v+12)=(4*15+5*v) by omega] at e

private theorem edge8u (u v : ℕ) (h : 4 ≤ (1*u+1*v)) (g : (1*u+1*v) < (4*u+5*v)) (lim : u < 16) :
    Good (9+2^(1*u+1*v)+2^(4*u+5*v)) := by
  interval_cases u
  · exact ray8u0 v (by omega)
  · exact ray8u1 v (by omega)
  · exact ray8u2 v (by omega)
  · exact ray8u3 v (by omega)
  · exact ray8u4 v (by omega)
  · exact ray8u5 v (by omega)
  · exact ray8u6 v (by omega)
  · exact ray8u7 v (by omega)
  · exact ray8u8 v (by omega)
  · exact ray8u9 v (by omega)
  · exact ray8u10 v (by omega)
  · exact ray8u11 v (by omega)
  · exact ray8u12 v (by omega)
  · exact ray8u13 v (by omega)
  · exact ray8u14 v (by omega)
  · exact ray8u15 v (by omega)

set_option maxRecDepth 8000 in
private theorem ray8v0 (u : ℕ) (h : 4 ≤ u) : Good (9+2^(1*u+1*0)+2^(4*u+5*0)) := by
  have go (w : ℕ) (hw : 4 ≤ w) : Good (9+2^(0+1*w)+2^(0+4*w)) := by
    have he : 9+2^(0+1*w)+2^(0+4*w) = eval [9,1,0,0,1] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,1,0,0,1]) (t := w) (fuel := 19)
      (m := 5) (t0 := 16) (start := 4) (ms := [2,2,5,3,3,4,4,5,5,5,5,5]) hw (by decide +kernel)
  have e := go (u+0) (by omega)
  rwa [show 0+1*(u+0)=(1*u+1*0) by omega,show 0+4*(u+0)=(4*u+5*0) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray8v1 (u : ℕ) (h : 3 ≤ u) : Good (9+2^(1*u+1*1)+2^(4*u+5*1)) := by
  have go (w : ℕ) (hw : 4 ≤ w) : Good (9+2^(0+1*w)+2^(1+4*w)) := by
    have he : 9+2^(0+1*w)+2^(1+4*w) = eval [9,1,0,0,2] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,1,0,0,2]) (t := w) (fuel := 27)
      (m := 5) (t0 := 17) (start := 4) (ms := [2,2,7,3,3,4,4,5,5,5,5,7,6]) hw (by decide +kernel)
  have e := go (u+1) (by omega)
  rwa [show 0+1*(u+1)=(1*u+1*1) by omega,show 1+4*(u+1)=(4*u+5*1) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray8v2 (u : ℕ) (h : 2 ≤ u) : Good (9+2^(1*u+1*2)+2^(4*u+5*2)) := by
  have go (w : ℕ) (hw : 4 ≤ w) : Good (9+2^(0+1*w)+2^(2+4*w)) := by
    have he : 9+2^(0+1*w)+2^(2+4*w) = eval [9,1,0,0,4] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,1,0,0,4]) (t := w) (fuel := 28)
      (m := 5) (t0 := 18) (start := 4) (ms := [2,2,7,3,3,4,4,5,5,5,5,7,5,6]) hw (by decide +kernel)
  have e := go (u+2) (by omega)
  rwa [show 0+1*(u+2)=(1*u+1*2) by omega,show 2+4*(u+2)=(4*u+5*2) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray8v3 (u : ℕ) (h : 1 ≤ u) : Good (9+2^(1*u+1*3)+2^(4*u+5*3)) := by
  have go (w : ℕ) (hw : 4 ≤ w) : Good (9+2^(0+1*w)+2^(3+4*w)) := by
    have he : 9+2^(0+1*w)+2^(3+4*w) = eval [9,1,0,0,8] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,1,0,0,8]) (t := w) (fuel := 43)
      (m := 5) (t0 := 19) (start := 4) (ms := [2,2,5,3,3,4,4,5,5,5,5,7,5,5,9]) hw (by decide +kernel)
  have e := go (u+3) (by omega)
  rwa [show 0+1*(u+3)=(1*u+1*3) by omega,show 3+4*(u+3)=(4*u+5*3) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray8v4 (u : ℕ) (h : 0 ≤ u) : Good (9+2^(1*u+1*4)+2^(4*u+5*4)) := by
  have go (w : ℕ) (hw : 4 ≤ w) : Good (9+2^(0+1*w)+2^(4+4*w)) := by
    have he : 9+2^(0+1*w)+2^(4+4*w) = eval [9,1,0,0,16] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,1,0,0,16]) (t := w) (fuel := 41)
      (m := 5) (t0 := 22) (start := 4) (ms := [2,2,7,3,3,4,4,5,5,5,5,6,5,5,5,8,5,5]) hw (by decide +kernel)
  have e := go (u+4) (by omega)
  rwa [show 0+1*(u+4)=(1*u+1*4) by omega,show 4+4*(u+4)=(4*u+5*4) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray8v5 (u : ℕ) (h : 0 ≤ u) : Good (9+2^(1*u+1*5)+2^(4*u+5*5)) := by
  have go (w : ℕ) (hw : 5 ≤ w) : Good (9+2^(0+1*w)+2^(5+4*w)) := by
    have he : 9+2^(0+1*w)+2^(5+4*w) = eval [9,1,0,0,32] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,1,0,0,32]) (t := w) (fuel := 64)
      (m := 7) (t0 := 36) (start := 5) (ms := [2,6,3,3,4,4,6,6,7,8,5,8,7,6,6,5,6,6,9,8,8,7,7,7,7,7,7,7,7,7,7]) hw (by decide +kernel)
  have e := go (u+5) (by omega)
  rwa [show 0+1*(u+5)=(1*u+1*5) by omega,show 5+4*(u+5)=(4*u+5*5) by omega] at e

private theorem edge8v (u v : ℕ) (h : 4 ≤ (1*u+1*v)) (g : (1*u+1*v) < (4*u+5*v)) (lim : v < 6) :
    Good (9+2^(1*u+1*v)+2^(4*u+5*v)) := by
  interval_cases v
  · exact ray8v0 u (by omega)
  · exact ray8v1 u (by omega)
  · exact ray8v2 u (by omega)
  · exact ray8v3 u (by omega)
  · exact ray8v4 u (by omega)
  · exact ray8v5 u (by omega)

private theorem cover8 (b c : ℕ) (hb : 4 ≤ b) (hc : b < c)
    (_l : 4*b ≤ 1*c) (_r : 1*c ≤ 5*b) : Good (9+2^b+2^c) := by
  let u := 5*b-1*c
  let v := 1*c-4*b
  have e : b = (1*u+1*v) := by omega
  have f : c = (4*u+5*v) := by omega
  rw [e,f]
  by_cases hu : 16 ≤ u
  · by_cases hv : 6 ≤ v
    · exact chamber8 u v hu hv
    · exact edge8v u v (by omega) (by omega) (by omega)
  · exact edge8u u v (by omega) (by omega) (by omega)

private theorem chamber9 (u v : ℕ) (hu : 16 ≤ u) (hv : 1 ≤ v) :
    Good (9+2^(1*u+0*v)+2^(5*u+1*v)) := by
  refine ⟨5,by decide,?_⟩
  let xs : List (ℕ × ℕ × ℕ) := [(59049,1,0),(32805,1,0),(7290,1,0),(810,1,0),(45,1,0),(1,0,1),(32805,1,0),(14580,1,0),(2430,1,0),(180,1,0),(5,1,1),(7290,1,0),(2430,1,0),(270,1,0),(10,2,1),(810,1,0),(180,1,0),(10,3,1),(45,1,0),(5,4,1),(1,1,1)]
  have he : (9+2^(1*u+0*v)+2^(5*u+1*v))^5 = nest u v xs := by
    simp only [xs,nest,pow_add,pow_mul']
    ring
  rw [he,digitCount u v 16 1 hu hv xs (by decide +kernel)]
  exact Nat.odd_iff.mpr (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem ray9u4 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(1*4+0*v)+2^(5*4+1*v)) := by
  have go (w : ℕ) (hw : 20 ≤ w) : Good (9+2^(4+0*w)+2^(0+1*w)) := by
    have he : 9+2^(4+0*w)+2^(0+1*w) = eval [25,1] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [25,1]) (t := w) (fuel := 0)
      (m := 2) (t0 := 20) (start := 20) (ms := []) hw (by decide +kernel)
  have e := go (v+20) (by omega)
  rwa [show 4+0*(v+20)=(1*4+0*v) by omega,show 0+1*(v+20)=(5*4+1*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray9u5 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(1*5+0*v)+2^(5*5+1*v)) := by
  have go (w : ℕ) (hw : 25 ≤ w) : Good (9+2^(5+0*w)+2^(0+1*w)) := by
    have he : 9+2^(5+0*w)+2^(0+1*w) = eval [41,1] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [41,1]) (t := w) (fuel := 0)
      (m := 2) (t0 := 25) (start := 25) (ms := []) hw (by decide +kernel)
  have e := go (v+25) (by omega)
  rwa [show 5+0*(v+25)=(1*5+0*v) by omega,show 0+1*(v+25)=(5*5+1*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray9u6 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(1*6+0*v)+2^(5*6+1*v)) := by
  have go (w : ℕ) (hw : 30 ≤ w) : Good (9+2^(6+0*w)+2^(0+1*w)) := by
    have he : 9+2^(6+0*w)+2^(0+1*w) = eval [73,1] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [73,1]) (t := w) (fuel := 12)
      (m := 5) (t0 := 31) (start := 30) (ms := [6]) hw (by decide +kernel)
  have e := go (v+30) (by omega)
  rwa [show 6+0*(v+30)=(1*6+0*v) by omega,show 0+1*(v+30)=(5*6+1*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray9u7 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(1*7+0*v)+2^(5*7+1*v)) := by
  have go (w : ℕ) (hw : 35 ≤ w) : Good (9+2^(7+0*w)+2^(0+1*w)) := by
    have he : 9+2^(7+0*w)+2^(0+1*w) = eval [137,1] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [137,1]) (t := w) (fuel := 0)
      (m := 3) (t0 := 35) (start := 35) (ms := []) hw (by decide +kernel)
  have e := go (v+35) (by omega)
  rwa [show 7+0*(v+35)=(1*7+0*v) by omega,show 0+1*(v+35)=(5*7+1*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray9u8 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(1*8+0*v)+2^(5*8+1*v)) := by
  have go (w : ℕ) (hw : 40 ≤ w) : Good (9+2^(8+0*w)+2^(0+1*w)) := by
    have he : 9+2^(8+0*w)+2^(0+1*w) = eval [265,1] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [265,1]) (t := w) (fuel := 0)
      (m := 3) (t0 := 40) (start := 40) (ms := []) hw (by decide +kernel)
  have e := go (v+40) (by omega)
  rwa [show 8+0*(v+40)=(1*8+0*v) by omega,show 0+1*(v+40)=(5*8+1*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray9u9 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(1*9+0*v)+2^(5*9+1*v)) := by
  have go (w : ℕ) (hw : 45 ≤ w) : Good (9+2^(9+0*w)+2^(0+1*w)) := by
    have he : 9+2^(9+0*w)+2^(0+1*w) = eval [521,1] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [521,1]) (t := w) (fuel := 0)
      (m := 4) (t0 := 45) (start := 45) (ms := []) hw (by decide +kernel)
  have e := go (v+45) (by omega)
  rwa [show 9+0*(v+45)=(1*9+0*v) by omega,show 0+1*(v+45)=(5*9+1*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray9u10 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(1*10+0*v)+2^(5*10+1*v)) := by
  have go (w : ℕ) (hw : 50 ≤ w) : Good (9+2^(10+0*w)+2^(0+1*w)) := by
    have he : 9+2^(10+0*w)+2^(0+1*w) = eval [1033,1] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [1033,1]) (t := w) (fuel := 0)
      (m := 4) (t0 := 50) (start := 50) (ms := []) hw (by decide +kernel)
  have e := go (v+50) (by omega)
  rwa [show 10+0*(v+50)=(1*10+0*v) by omega,show 0+1*(v+50)=(5*10+1*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray9u11 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(1*11+0*v)+2^(5*11+1*v)) := by
  have go (w : ℕ) (hw : 55 ≤ w) : Good (9+2^(11+0*w)+2^(0+1*w)) := by
    have he : 9+2^(11+0*w)+2^(0+1*w) = eval [2057,1] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [2057,1]) (t := w) (fuel := 25)
      (m := 5) (t0 := 56) (start := 55) (ms := [7]) hw (by decide +kernel)
  have e := go (v+55) (by omega)
  rwa [show 11+0*(v+55)=(1*11+0*v) by omega,show 0+1*(v+55)=(5*11+1*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray9u12 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(1*12+0*v)+2^(5*12+1*v)) := by
  have go (w : ℕ) (hw : 60 ≤ w) : Good (9+2^(12+0*w)+2^(0+1*w)) := by
    have he : 9+2^(12+0*w)+2^(0+1*w) = eval [4105,1] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [4105,1]) (t := w) (fuel := 34)
      (m := 5) (t0 := 61) (start := 60) (ms := [9]) hw (by decide +kernel)
  have e := go (v+60) (by omega)
  rwa [show 12+0*(v+60)=(1*12+0*v) by omega,show 0+1*(v+60)=(5*12+1*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray9u13 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(1*13+0*v)+2^(5*13+1*v)) := by
  have go (w : ℕ) (hw : 65 ≤ w) : Good (9+2^(13+0*w)+2^(0+1*w)) := by
    have he : 9+2^(13+0*w)+2^(0+1*w) = eval [8201,1] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [8201,1]) (t := w) (fuel := 45)
      (m := 5) (t0 := 66) (start := 65) (ms := [11]) hw (by decide +kernel)
  have e := go (v+65) (by omega)
  rwa [show 13+0*(v+65)=(1*13+0*v) by omega,show 0+1*(v+65)=(5*13+1*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray9u14 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(1*14+0*v)+2^(5*14+1*v)) := by
  have go (w : ℕ) (hw : 70 ≤ w) : Good (9+2^(14+0*w)+2^(0+1*w)) := by
    have he : 9+2^(14+0*w)+2^(0+1*w) = eval [16393,1] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [16393,1]) (t := w) (fuel := 40)
      (m := 5) (t0 := 71) (start := 70) (ms := [9]) hw (by decide +kernel)
  have e := go (v+70) (by omega)
  rwa [show 14+0*(v+70)=(1*14+0*v) by omega,show 0+1*(v+70)=(5*14+1*v) by omega] at e

set_option maxRecDepth 8000 in
private theorem ray9u15 (v : ℕ) (h : 0 ≤ v) : Good (9+2^(1*15+0*v)+2^(5*15+1*v)) := by
  have go (w : ℕ) (hw : 75 ≤ w) : Good (9+2^(15+0*w)+2^(0+1*w)) := by
    have he : 9+2^(15+0*w)+2^(0+1*w) = eval [32777,1] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [32777,1]) (t := w) (fuel := 56)
      (m := 6) (t0 := 91) (start := 75) (ms := [5,7,7,6,6,9,6,7,6,7,6,7,6,10,6,6]) hw (by decide +kernel)
  have e := go (v+75) (by omega)
  rwa [show 15+0*(v+75)=(1*15+0*v) by omega,show 0+1*(v+75)=(5*15+1*v) by omega] at e

private theorem edge9u (u v : ℕ) (h : 4 ≤ (1*u+0*v)) (g : (1*u+0*v) < (5*u+1*v)) (lim : u < 16) :
    Good (9+2^(1*u+0*v)+2^(5*u+1*v)) := by
  interval_cases u
  · omega
  · omega
  · omega
  · omega
  · exact ray9u4 v (by omega)
  · exact ray9u5 v (by omega)
  · exact ray9u6 v (by omega)
  · exact ray9u7 v (by omega)
  · exact ray9u8 v (by omega)
  · exact ray9u9 v (by omega)
  · exact ray9u10 v (by omega)
  · exact ray9u11 v (by omega)
  · exact ray9u12 v (by omega)
  · exact ray9u13 v (by omega)
  · exact ray9u14 v (by omega)
  · exact ray9u15 v (by omega)

set_option maxRecDepth 8000 in
private theorem ray9v0 (u : ℕ) (h : 4 ≤ u) : Good (9+2^(1*u+0*0)+2^(5*u+1*0)) := by
  have go (w : ℕ) (hw : 4 ≤ w) : Good (9+2^(0+1*w)+2^(0+5*w)) := by
    have he : 9+2^(0+1*w)+2^(0+5*w) = eval [9,1,0,0,0,1] (2^w) := by
      simp only [eval,List.foldr_cons,List.foldr_nil,pow_add,pow_mul']
      ring
    rw [he]
    exact odd_of_checkRayFull (P := [9,1,0,0,0,1]) (t := w) (fuel := 57)
      (m := 7) (t0 := 23) (start := 4) (ms := [2,2,6,3,3,4,4,7,9,11,9,5,6,8,6,7,9,7,8]) hw (by decide +kernel)
  have e := go (u+0) (by omega)
  rwa [show 0+1*(u+0)=(1*u+0*0) by omega,show 0+5*(u+0)=(5*u+1*0) by omega] at e

private theorem edge9v (u v : ℕ) (h : 4 ≤ (1*u+0*v)) (g : (1*u+0*v) < (5*u+1*v)) (lim : v < 1) :
    Good (9+2^(1*u+0*v)+2^(5*u+1*v)) := by
  interval_cases v
  · exact ray9v0 u (by omega)

private theorem cover9 (b c : ℕ) (hb : 4 ≤ b) (hc : b < c)
    (_l : 5*b ≤ 1*c) (_r : 0*c ≤ 1*b) : Good (9+2^b+2^c) := by
  let u := 1*b-0*c
  let v := 1*c-5*b
  have e : b = (1*u+0*v) := by omega
  have f : c = (5*u+1*v) := by omega
  rw [e,f]
  by_cases hu : 16 ≤ u
  · by_cases hv : 1 ≤ v
    · exact chamber9 u v hu hv
    · exact edge9v u v (by omega) (by omega) (by omega)
  · exact edge9u u v (by omega) (by omega) (by omega)

theorem finish (b c : ℕ) (hb : 4 ≤ b) (hc : b < c) : Good (9+2^b+2^c) := by
  by_cases h0 : 4*c ≤ 5*b
  · exact cover0 b c hb hc (by omega) h0
  by_cases h1 : 3*c ≤ 4*b
  · exact cover1 b c hb hc (by omega) h1
  by_cases h2 : 2*c ≤ 3*b
  · exact cover2 b c hb hc (by omega) h2
  by_cases h3 : 3*c ≤ 5*b
  · exact cover3 b c hb hc (by omega) h3
  by_cases h4 : 1*c ≤ 2*b
  · exact cover4 b c hb hc (by omega) h4
  by_cases h5 : 2*c ≤ 5*b
  · exact cover5 b c hb hc (by omega) h5
  by_cases h6 : 1*c ≤ 3*b
  · exact cover6 b c hb hc (by omega) h6
  by_cases h7 : 1*c ≤ 4*b
  · exact cover7 b c hb hc (by omega) h7
  by_cases h8 : 1*c ≤ 5*b
  · exact cover8 b c hb hc (by omega) h8
  exact cover9 b c hb hc (by omega) (by omega)

end WeightFour

theorem OMA.solution : OMA.R_oeis_a178253_R1_H1_R1.H1 := by
  intro y hm hd
  obtain ⟨b,c,hb,hc,rfl⟩ := WeightFour.decompose hm hd
  exact WeightFour.finish b c hb hc

