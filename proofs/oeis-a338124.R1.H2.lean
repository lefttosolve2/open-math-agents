import OMAReductions.R_oeis_a338124_R1
import Mathlib
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Squarefree
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic
set_option maxHeartbeats 8000000 in
section
set_option maxRecDepth 55000 in
section
open OMA.S_oeis_a338124 (Ray)

/- A338124. Subdivision of the ray traces gives the edge count from the
proper pair and triple crossings. Pair crossings are counted by lattice
triangles. Triple crossings satisfy a six-term relation between roots of
unity. The final coordinate homeomorphism identifies the geometric count
with the real coordinate pairs in the merged statement.. -/

/-!
# A338124: Edges formed by rays from three equally spaced points

Source: https://oeis.org/A338124, Lars Blomberg (CC BY-SA 4.0).
Drawing convention: https://oeis.org/A338122.

The first ray from each vertex of an equilateral triangle points away from the
center. A ray stops upon reaching either of the other two starting points.
For the illustrated arrangements the outer polygon joins the unbounded rays
beyond all their intersections. Each unbounded edge contributes one polygon
side. The published initial values 3 and 9 count just the ray edges.
-/
namespace ThreeRays.Model

/-- Rotation by one of k equal angular steps about zero in the complex plane. -/
noncomputable def turn (j k : ℕ) : ℂ :=
  Complex.exp (((2 * Real.pi * (j : ℝ) / (k : ℝ) : ℝ) : ℂ) * Complex.I)

noncomputable def origin (s : Fin 3) : ℂ := turn s.val 3

noncomputable def direction {n : ℕ} (r : Ray n) : ℂ := origin r.1 * turn r.2.val n

noncomputable def point {n : ℕ} (r : Ray n) (t : ℝ) : ℂ :=
  origin r.1 + (t : ℂ) * direction r

/-- Another starting point stops the ray only after that point has been included. -/
def trace {n : ℕ} (r : Ray n) : Set ℂ :=
  {z | ∃ t : ℝ, 0 ≤ t ∧ z = point r t ∧
    ∀ (v : Fin 3) (u : ℝ), v ≠ r.1 → 0 < u → u < t → point r u ≠ origin v}

end ThreeRays.Model

namespace ThreeRays
open ThreeRays.Model
open Real

lemma turn_add (a b k : ℕ) : turn (a+b) k = turn a k * turn b k := by
  unfold turn
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma turn_norm (j k : ℕ) : ‖turn j k‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma turn_zero (k : ℕ) : turn 0 k = 1 := by simp [turn]

lemma full_turn {k : ℕ} (hk : k ≠ 0) : turn k k = 1 := by
  have ck : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  unfold turn
  rw [show 2*π*(k:ℝ)/(k:ℝ)=2*π by field_simp]
  push_cast
  exact Complex.exp_two_pi_mul_I

end ThreeRays

namespace ThreeRays.Edges
open ThreeRays.Model

def wedge (a b : ℂ) : ℝ := a.re*b.im - a.im*b.re

end ThreeRays.Edges

namespace ThreeRays.PairCount

def angSign (n t : ℤ) : ℤ :=
  let x := t%(12*n)
  if x=0 ∨ x=6*n then 0 else if x<6*n then 1 else -1

end ThreeRays.PairCount

namespace ThreeRays.PairCount

/-- Integer grid of circumference 12n, translated by a fixed phase. -/
def Grid (n : ℕ) (c : ℤ) := {x : ℤ // 0≤x ∧ x<12*(n:ℤ) ∧ x%12=c%12}

def pos (n : ℕ) (c : ℤ) (i : Fin n) : ℤ := (12*(i.val:ℤ)+c)%(12*(n:ℤ))

end ThreeRays.PairCount

namespace ThreeRays.PairCount

def active (n i : ℕ) : Prop := 12*i≠5*n ∧ 12*i≠7*n

end ThreeRays.PairCount

namespace ThreeRays
open ThreeRays.Model
open Real

/-- Directions making less than one full revolution agree just when
their angular fractions agree. -/
lemma turn_eq_iff {j n k m : ℕ} (jn : j < n) (km : k < m) :
    turn j n = turn k m ↔ m*j=k*n := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt jn)
  have hm : 0 < (m:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt km)
  have a : 0 ≤ (j:ℝ)/n := by positivity
  have b : 0 ≤ (k:ℝ)/m := by positivity
  have c : (j:ℝ)/n < 1 := (div_lt_one hn).2 (by exact_mod_cast jn)
  have d : (k:ℝ)/m < 1 := (div_lt_one hm).2 (by exact_mod_cast km)
  constructor
  · intro h
    obtain ⟨z,hz⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
    have y := congrArg Complex.im hz
    simp [Complex.mul_im] at y
    have frac : (j:ℝ)/n=(k:ℝ)/m+z := by
      apply mul_left_cancel₀ (a:=2*π) (by positivity)
      simpa only [mul_add,mul_div_assoc,mul_comm (2*π) (z:ℝ)] using y
    have zlo : (-1:ℝ) < z := by linarith
    have zhi : (z:ℝ) < 1 := by linarith
    norm_cast at zlo zhi
    have zero : z=0 := by omega
    rw [zero, Int.cast_zero, add_zero] at frac
    have prod := (div_eq_div_iff hn.ne' hm.ne').1 frac
    exact_mod_cast (show (m:ℝ)*j=k*n by linarith)
  · intro h
    have prod : (j:ℝ)*m=k*n := by exact_mod_cast (show j*m=k*n by simpa only [Nat.mul_comm j m] using h)
    have frac := (div_eq_div_iff hn.ne' hm.ne').2 prod
    unfold turn
    simp only [mul_div_assoc,frac]

end ThreeRays

namespace ThreeRays.Edges
open ThreeRays.Model

def rayAngle {n : ℕ} (r : Ray n) : ℤ := 4*(n:ℤ)*r.1.val+12*r.2.val

def offset (s v : Fin 3) : ℕ := if v.val=(s.val+1)%3 then 5 else 7

def chordAngle (n : ℕ) (s v : Fin 3) : ℤ := 4*(n:ℤ)*s.val+offset s v*(n:ℤ)

def hit {n : ℕ} (r s : Ray n) : Prop :=
  let a:=rayAngle r
  let b:=rayAngle s
  let c:=chordAngle n r.1 s.1
  let d:=PairCount.angSign n (b-a)
  PairCount.active n r.2.val ∧ PairCount.active n s.2.val ∧ d≠0 ∧
    PairCount.angSign n (a-c)=d ∧ PairCount.angSign n (b-c)=d

end ThreeRays.Edges

namespace ThreeRays
open ThreeRays.Model
open ComplexConjugate

noncomputable def slope {n : ℕ} (r : Ray n) : ℂ := direction r ^ 2
noncomputable def intercept {n : ℕ} (r : Ray n) : ℂ :=
  origin r.1 - slope r * conj (origin r.1)

noncomputable def determinant {n : ℕ} (a b c : Ray n) : ℂ :=
  intercept a*(slope b-slope c) + intercept b*(slope c-slope a) +
    intercept c*(slope a-slope b)

end ThreeRays

namespace ThreeRays.Edges
open ThreeRays.Model Set Topology ComplexConjugate

noncomputable def parameter {n : ℕ} (r : Ray n) (z : ℂ) : ℝ :=
  ((z-origin r.1)*conj (direction r)).re

end ThreeRays.Edges

namespace ThreeRays.Edges
open ThreeRays.Model Set

abbrev Tracks (n : ℕ) := {r : Ray n // 12*r.2.val ≠ 7*n}

end ThreeRays.Edges

namespace ThreeRays.Edges
open ThreeRays.Model Set Topology

noncomputable def crossTime {n : ℕ} (r s : Tracks n) : ℝ :=
  wedge (origin s.val.1-origin r.val.1) (direction s.val) / wedge (direction r.val) (direction s.val)

def touches {n : ℕ} (r s : Tracks n) : Prop :=
  r≠s ∧ ∃ z : ℂ, z∉range origin ∧ z∈trace r.val ∧ z∈trace s.val

noncomputable def cuts {n : ℕ} (r : Tracks n) : Finset ℝ := by
  classical
  exact (Finset.univ.filter (touches r)).image (crossTime r)

end ThreeRays.Edges

namespace ThreeRays
open ThreeRays.Model
open ComplexConjugate

noncomputable def radial {n : ℕ} (i : Fin n) := turn i.val n ^ 2
noncomputable def rotation := turn 1 3

lemma rotation_sq : rotation^2=origin 2 := by
  change turn 1 3 ^ 2 = turn 2 3
  rw [pow_two,←turn_add]
lemma rotation_cube : rotation^3=1 := by
  calc
    rotation^3 = turn 3 3 := by
      change turn 1 3 ^ 3 = turn 3 3
      rw [pow_succ,pow_two,←turn_add,←turn_add]
    _ = 1 := full_turn (by decide)
lemma rotation_ne_one : rotation≠1 := by
  intro h
  have e : turn 1 3=turn 0 3 := by rw [turn_zero]; exact h
  exact (by decide : ¬3*1=0*3) ((turn_eq_iff (by decide : 1 < 3) (by decide : 0 < 3)).1 e)

lemma origin_data {n : ℕ} (s : Fin 3) (i : Fin n) :
    slope (s,i)=origin s^2*radial i ∧ intercept (s,i)=origin s*(1-radial i) := by
  have unit : origin s*conj (origin s)=1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, origin,turn_norm]
    norm_num
  constructor
  · simp only [slope,direction,radial,mul_pow]
  · unfold intercept slope direction radial
    linear_combination -(origin s * turn i.val n^2)*unit

lemma radial_determinant {n : ℕ} (i j k : Fin n) :
    determinant (0,i) (1,j) (2,k) = (rotation^2-rotation) *
      (radial i+radial j+radial k-radial i*radial j-radial j*radial k-radial k*radial i) := by
  have o0 : origin 0=1 := turn_zero 3
  have o1 : origin 1=rotation := rfl
  have z4 : rotation^4=rotation := by rw [pow_succ,rotation_cube,one_mul]
  have z5 : rotation^5=rotation^2 := by rw [pow_succ,z4,pow_two]
  unfold determinant
  simp only [(origin_data 0 i).1,(origin_data 0 i).2,(origin_data 1 j).1,(origin_data 1 j).2,
    (origin_data 2 k).1,(origin_data 2 k).2,o0,o1,←rotation_sq]
  ring_nf
  simp only [z4,z5]
  ring

/-- For three distinct pencils of rays, line concurrency reduces to one symmetric
vanishing sum of six roots of unity whose exponents are linear in the ray indices. -/
theorem six_root_criterion {n : ℕ} (i j k : Fin n) :
    determinant (0,i) (1,j) (2,k) = 0 ↔
      radial i+radial j+radial k = radial i*radial j+radial j*radial k+radial k*radial i := by
  have nonzero : rotation^2-rotation≠0 := by
    rw [show rotation^2-rotation=rotation*(rotation-1) by ring]
    exact mul_ne_zero (Complex.exp_ne_zero _) (sub_ne_zero.mpr rotation_ne_one)
  rw [radial_determinant,mul_eq_zero]
  constructor
  · intro h
    have := h.resolve_left nonzero
    linear_combination this
  · intro h
    right
    linear_combination h

end ThreeRays

/- The directions are represented on a circle of 12n angle units. A proper
intersection between two unbounded rays is determined by the signs of three
sines. For a triple, equilateral rotation symmetry gives the six-root relation.
The finite boundary correction at multiples of twelve includes the three
segments joining the origins. -/
namespace ThreeRays.Reduction
open ThreeRays.Model

/- Graph subdivision in terms of the proper pair and triple crossings. -/
/- Pair crossings between the first two pencils of unbounded rays. -/
def H2 : Prop := ∀ n : ℕ, 3 ≤ n →
  let sign := fun t : ℤ =>
    let x := t % (12*(n:ℤ))
    if x=0 ∨ x=6*(n:ℤ) then (0:ℤ) else if x<6*(n:ℤ) then 1 else -1
  let active := fun i : ℕ => 12*i≠5*n ∧ 12*i≠7*n
  let hit := fun (s i v j : ℕ) =>
    let a : ℤ := 4*(n:ℤ)*s+12*i
    let b : ℤ := 4*(n:ℤ)*v+12*j
    let c : ℤ := 4*(n:ℤ)*s+(if v=(s+1)%3 then 5 else 7)*(n:ℤ)
    active i ∧ active j ∧ sign (b-a)≠0 ∧ sign (a-c)=sign (b-a) ∧ sign (b-c)=sign (b-a)
  let P := Nat.card {ij : Fin n × Fin n // hit 0 ij.1.val 1 ij.2.val}
  12*(P:ℤ) = (let x : ℤ := n
   match n%12 with
   | 0 => 3*x^2-26*x+60
   | 1 | 11 => 3*x^2-3
   | 3 | 9 => 3*x^2-6*x+3
   | 5 | 7 => 3*x^2+9
   | 6 => 3*x^2-6*x
   | _ => 3*x^2)

/- Exact triple crossings from three ray pencils, with the unbounded directions selected. -/
def H3 : Prop := ∀ n : ℕ, 3 ≤ n →
  let sign := fun t : ℤ =>
    let x := t % (12*(n:ℤ))
    if x=0 ∨ x=6*(n:ℤ) then (0:ℤ) else if x<6*(n:ℤ) then 1 else -1
  let active := fun i : ℕ => 12*i≠5*n ∧ 12*i≠7*n
  let hit := fun (s i v j : ℕ) =>
    let a : ℤ := 4*(n:ℤ)*s+12*i
    let b : ℤ := 4*(n:ℤ)*v+12*j
    let c : ℤ := 4*(n:ℤ)*s+(if v=(s+1)%3 then 5 else 7)*(n:ℤ)
    active i ∧ active j ∧ sign (b-a)≠0 ∧ sign (a-c)=sign (b-a) ∧ sign (b-c)=sign (b-a)
  let u := fun i : Fin n => turn i.val n ^ 2
  let T := Nat.card {ijk : Fin n × Fin n × Fin n //
    let (i,j,k) := ijk
    hit 0 i.val 1 j.val ∧ hit 0 i.val 2 k.val ∧ hit 1 j.val 2 k.val ∧
      u i+u j+u k=u i*u j+u j*u k+u k*u i}
  4*(T:ℤ) = (let x : ℤ := n
   match n%12 with
   | 1 => x-1
   | 2 | 10 => 6*x-8
   | 3 => x-3
   | 5 => x+7
   | 6 => 8*x-32
   | 7 => x-7
   | 9 => x-9
   | 11 => x+1
   | 4 | 8 => if n%24=4 ∨ n%24=20 then 12*x-32 else 12*x-56
   | _ => match n%120 with
      | 0 => 14*x+28
      | 12 | 36 | 84 | 108 => 14*x-140
      | 60 => 14*x+52
      | _ => 14*x-164)

section

end

end ThreeRays.Reduction

namespace ThreeRays.PairCount

def first (a : ℤ) : ℤ := (a-1)%12+1

def extra (a b : ℤ) : ℕ := if first a<first b then 1 else 0

end ThreeRays.PairCount

namespace ThreeRays.PairCount

end ThreeRays.PairCount

namespace ThreeRays.PairCount

end ThreeRays.PairCount

namespace ThreeRays.PairCount

end ThreeRays.PairCount

namespace ThreeRays.PairCount

end ThreeRays.PairCount

namespace ThreeRays.PairCount

open scoped BigOperators
open Finset

end ThreeRays.PairCount

namespace ThreeRays.PairCount

end ThreeRays.PairCount

namespace ThreeRays.PairCount

end ThreeRays.PairCount

namespace ThreeRays.PairCount

end ThreeRays.PairCount

namespace ThreeRays.Charts.Small
open PairCount

def density : ℤ := 24
def phase (n u : ℤ) : ℤ :=
  let X:=density*u
  2*(X/n)+(if X%n=0 then 0 else 1)

/-- The half-step sample identifies both open intervals and their endpoints
for every rational cut with denominator 24. -/
lemma phase_cut (n u k : ℤ) (hn : 0<n) :
    (density*u<k*n ↔ phase n u<2*k) ∧ (density*u=k*n ↔ phase n u=2*k) := by
  let X:=density*u
  have hl:=Int.emod_nonneg X hn.ne'
  have hu:=Int.emod_lt_of_pos X hn
  have d:=Int.emod_add_ediv_mul X n
  change (X<k*n ↔ 2*(X/n)+(if X%n=0 then 0 else 1)<2*k) ∧
    (X=k*n ↔ 2*(X/n)+(if X%n=0 then 0 else 1)=2*k)
  have lt : X<k*n ↔ X/n<k := (Int.ediv_lt_iff_lt_mul hn).symm
  have eq : X=k*n ↔ X/n=k ∧ X%n=0 := by
    constructor
    · intro h
      simp [h,Int.mul_ediv_cancel _ hn.ne']
    · rintro ⟨e,r⟩
      rw [e,r,zero_add] at d
      exact d.symm
  rw [lt,eq]
  split_ifs <;> omega

theorem affine_phase (n u a b : ℤ) (hn : 0<n) (hd : a=0 ∨ a∣density*b) :
    (a*u+b*n<0 ↔ a*phase n u+b*(2*density)<0) ∧
    (a*u+b*n=0 ↔ a*phase n u+b*(2*density)=0) := by
  rcases hd with rfl|⟨v,hv⟩
  · simp only [zero_mul,zero_add,density]
    constructor
    · rw [mul_neg_iff,mul_neg_iff]
      norm_num [hn,not_lt_of_ge hn.le]
    · simp [mul_eq_zero,hn.ne']
  · by_cases az : a=0
    · subst a
      have b0 : b=0 := by norm_num [density] at hv;omega
      simp [b0]
    have cut:=phase_cut n u (-v) hn
    let X:=density*u+v*n
    let Y:=phase n u+2*v
    have lo : X<0 ↔ Y<0 := by dsimp [X,Y];simp only [neg_mul,mul_neg] at cut;omega
    have ze : X=0 ↔ Y=0 := by dsimp [X,Y];simp only [neg_mul,mul_neg] at cut;omega
    have hi : 0<X ↔ 0<Y := by omega
    have e : density*(a*u+b*n)=a*X := by dsimp [X];linear_combination n*hv
    have f : a*phase n u+b*(2*density)=a*Y := by dsimp [Y];linear_combination 2*hv
    have pos : 0<density := by decide
    have eq : density*(a*u+b*n)=0 ↔ a*phase n u+b*(2*density)=0 := by rw [e,f];simp [mul_eq_zero,az,ze]
    have lt : density*(a*u+b*n)<0 ↔ a*phase n u+b*(2*density)<0 := by
      rw [e,f];simp only [mul_neg_iff,lo,hi]
    simpa only [mul_eq_zero,pos.ne',false_or,mul_neg_iff,pos,not_lt_of_ge pos.le,true_and,false_and,or_false] using And.intro lt eq

end ThreeRays.Charts.Small

namespace ThreeRays.Roots
open Finset Polynomial
open scoped BigOperators

lemma powers_equal_iff {p : ℕ} {z : ℂ} (hp : 0<p) (h : IsPrimitiveRoot z p) (a b : ℕ) :
    z^a=z^b ↔ a%p=b%p := by
  have red (k : ℕ) : z^k=z^(k%p) := by
    conv_lhs => rw [←Nat.mod_add_div k p,pow_add,pow_mul,h.pow_eq_one,one_pow,mul_one]
  rw [red a,red b]
  constructor
  · exact h.pow_inj (Nat.mod_lt _ hp) (Nat.mod_lt _ hp)
  · exact congrArg (fun k : ℕ => z^k)

lemma character_sum {p : ℕ} {z : ℂ} (hp : 0<p) (h : IsPrimitiveRoot z p) (a b : ℕ) :
    (∑ t ∈ range p, (z^a/z^b)^t) = if a%p=b%p then (p:ℂ) else 0 := by
  have nz:=h.ne_zero hp.ne'
  by_cases eql : a%p=b%p
  · rw [if_pos eql,(powers_equal_iff hp h a b).2 eql,div_self (pow_ne_zero _ nz)]
    simp
  · rw [if_neg eql]
    have neq : z^a/z^b≠1 := fun e => eql ((powers_equal_iff hp h a b).1 ((div_eq_one_iff_eq (pow_ne_zero _ nz)).1 e))
    have eqn : (z^a/z^b)^p=1 := by
      rw [div_pow,←pow_mul,←pow_mul,Nat.mul_comm a p,Nat.mul_comm b p,pow_mul,pow_mul,h.pow_eq_one];simp
    have zero := geom_sum_mul (z^a/z^b) p
    rw [eqn,sub_self] at zero
    exact (mul_eq_zero.mp zero).resolve_right (sub_ne_zero.mpr neq)

def twisted {k : ℕ} (base z : ℂ) (e : Fin k → ℕ) (t : ℕ) :=
  ∑ i, base^(e i)*(z^(e i))^t

def residueSum {k : ℕ} (base : ℂ) (e : Fin k → ℕ) (p r : ℕ) :=
  ∑ i, if e i%p=r%p then base^(e i) else 0

/-- Fourier projection onto a single residue class of a vanishing sum. -/
theorem project_residue {k p : ℕ} (base z : ℂ) (e : Fin k→ℕ)
    (hp : 0<p) (h : IsPrimitiveRoot z p) (r : ℕ) :
    (∑ t ∈ range p, twisted base z e t/(z^r)^t) = (p:ℂ)*residueSum base e p r := by
  unfold twisted residueSum
  simp_rw [Finset.sum_div, mul_div_assoc,←div_pow]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Finset.mul_sum,character_sum hp h]
  split_ifs <;> ring

/-- A rational relation among powers of a primitive root persists after
raising it to any exponent coprime to its order. -/
theorem coprime_conjugate {k N : ℕ} (z : ℂ) (e : Fin k→ℕ)
    (hn : 0<N) (h : IsPrimitiveRoot z N) (zero : (∑ i, z^(e i))=0)
    (t : ℕ) (cop : t.Coprime N) : (∑ i, (z^t)^(e i))=0 := by
  let f : ℚ[X] := ∑ i, X^(e i)
  have hz : aeval z f=0 := by simpa [f] using zero
  have ht:=h.pow_of_coprime t cop
  have d : minpoly ℚ z ∣ f := minpoly.dvd ℚ z hz
  have eqmin : minpoly ℚ (z^t)=minpoly ℚ z := by
    rw [←cyclotomic_eq_minpoly_rat h hn,←cyclotomic_eq_minpoly_rat ht hn]
  rw [←eqmin] at d
  have out := (minpoly.dvd_iff.mp d)
  simpa [f] using out

end ThreeRays.Roots

namespace ThreeRays.Roots
open Finset
open scoped BigOperators

lemma good_exponent {p m t : ℕ} (hp : p.Prime) (h : ¬p∣1+t*m) :
    (1+t*m).Coprime (m*p) := by
  apply Nat.coprime_mul_iff_right.mpr
  constructor
  · simpa [Nat.add_comm] using (Nat.coprime_mul_right_add_right m 1 t).2 (Nat.coprime_one_right m) |>.symm
  · exact (hp.coprime_iff_not_dvd.mpr h).symm

lemma unique_bad {p m t s : ℕ} (hp : p.Prime) (m_not : ¬p∣m)
    (ht : t<p) (hs : s<p) (bt : p∣1+t*m) (bs : p∣1+s*m) : t=s := by
  letI : Fact p.Prime := ⟨hp⟩
  have zero (j : ℕ) (b : p∣1+j*m) : (1:ZMod p)+(j:ZMod p)*m=0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (1+j*m) p).2 b
  have h : ((t:ZMod p)-s)*m=0 := by linear_combination zero t bt-zero s bs
  have mn : (m:ZMod p)≠0 := fun e => m_not ((ZMod.natCast_eq_zero_iff m p).1 e)
  have elt := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right mn)
  have eqmod := (ZMod.natCast_eq_natCast_iff t s p).1 elt
  exact eqmod.eq_of_lt_of_lt ht hs

lemma twist_zero_of_good {k m p : ℕ} (base : ℂ) (e : Fin k → ℕ)
    (hn : 0 < m*p) (pr : IsPrimitiveRoot base (m*p)) (zero : (∑ i,base^(e i))=0)
    (t : ℕ) (good : (1+t*m).Coprime (m*p)) : twisted base (base^m) e t=0 := by
  have z:=coprime_conjugate base e hn pr zero _ good
  rw [←z]
  unfold twisted
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_add,pow_one,mul_pow,←pow_mul,←pow_mul,←pow_mul]
  congr 2
  ring

lemma absent_residue {k p : ℕ} (less : k<p) (e : Fin k→ℕ) :
    ∃ r : Fin p, ∀ i, e i%p≠r.val := by
  classical
  let f : Fin k→Fin p := fun i=>⟨e i%p,Nat.mod_lt _ (by omega)⟩
  by_contra! h
  have sur : Function.Surjective f := by
    intro r
    obtain ⟨i,hi⟩ := h r
    exact ⟨i,Fin.ext hi⟩
  have := Fintype.card_le_of_surjective f sur
  simp only [Fintype.card_fin] at this
  omega

/-- When one residue is missing and all nonzero Fourier modes are concentrated
at one frequency, evaluation at that missing residue forces every mode to vanish. -/
lemma no_lone_mode {k p : ℕ} (base z : ℂ) (e : Fin k→ℕ) (hp : 0<p)
    (pr : IsPrimitiveRoot z p) (absent : ∃ r : Fin p, ∀ i, e i%p≠r.val)
    (unique : ∀ t s, t<p → s<p → twisted base z e t≠0 → twisted base z e s≠0 → t=s)
    (t : ℕ) (ht : t<p) : twisted base z e t=0 := by
  classical
  by_contra hn
  obtain ⟨r,hr⟩:=absent
  have total:=project_residue base z e hp pr r.val
  have miss : residueSum base e p r.val=0 := by
    simp [residueSum,Nat.mod_eq_of_lt r.isLt,hr]
  rw [miss,mul_zero,Finset.sum_eq_single t] at total
  · exact hn ((div_eq_zero_iff.mp total).resolve_right (pow_ne_zero _ (pow_ne_zero _ (pr.ne_zero hp.ne'))))
  · intro j hj ne
    have h : twisted base z e j=0 := by
      by_contra h
      exact ne (unique j t (Finset.mem_range.mp hj) ht h hn)
    simp [h]
  · simp [ht]

end ThreeRays.Roots

namespace ThreeRays.Roots
open Finset
open scoped BigOperators

def minimal {k : ℕ} (f : Fin k→ℂ) :=
  ∀ s : Finset (Fin k), s.Nonempty → (∑ i ∈ s, f i)=0 → s=univ

/-- A repeated prime factor of the common order may be removed from every
exponent of a minimal normalized relation. The same holds for primes larger
than the number of terms. -/
theorem strip_prime {k m p : ℕ} (base : ℂ) (e : Fin k→ℕ)
    (hm : 0 < m) (hp : p.Prime) (pr : IsPrimitiveRoot base (m*p))
    (zero : (∑ i,base^(e i))=0) (minim : minimal fun i=>base^(e i))
    (first : ∃ i, e i=0) (factor : p∣m ∨ k<p) : ∀ i, p∣e i := by
  classical
  let z:=base^m
  have hz : IsPrimitiveRoot z p := by
    have a:=pr.pow_of_dvd hm.ne' (dvd_mul_right m p)
    simpa [z,Nat.mul_div_cancel_left _ hm] using a
  have orderPos := Nat.mul_pos hm hp.pos
  have good (t : ℕ) (h : ¬p∣1+t*m) : twisted base z e t=0 :=
    twist_zero_of_good base e orderPos pr zero t (good_exponent hp h)
  have modes (t : ℕ) (ht : t<p) : twisted base z e t=0 := by
    by_cases sub : p∣m
    · apply good t
      intro bad
      have h := Nat.dvd_sub bad (dvd_mul_of_dvd_right sub t)
      exact hp.not_dvd_one (by simpa using h)
    · apply no_lone_mode base z e hp.pos hz (absent_residue (factor.resolve_left sub) e) _ t ht
      intro a b ha hb za zb
      apply unique_bad hp sub ha hb
      · by_contra ng
        exact za (good a ng)
      · by_contra ng
        exact zb (good b ng)
  have proj:=project_residue base z e hp.pos hz 0
  have lhs : (∑ t ∈ range p, twisted base z e t/(z^0)^t)=0 :=
    Finset.sum_eq_zero (fun t h => by rw [modes t (mem_range.mp h)];simp)
  rw [lhs] at proj
  have zp : (p:ℂ)≠0 := by exact_mod_cast hp.ne_zero
  have sum0 := (mul_eq_zero.mp proj.symm).resolve_left zp
  let S := univ.filter fun i=>e i%p=0
  obtain ⟨i,hi⟩:=first
  have nonempty : S.Nonempty := ⟨i,by simp [S,hi]⟩
  have van : (∑ i ∈ S,base^(e i))=0 := by
    calc
      _ = residueSum base e p 0 := by
        unfold S residueSum
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro a _
        by_cases h:e a%p=0 <;> simp [h]
      _ = 0 := sum0
  have all := minim S nonempty van
  intro j
  have mem : j∈S := all ▸ mem_univ j
  have modzero : e j%p=0 := (mem_filter.mp mem).2
  exact Nat.dvd_of_mod_eq_zero modzero

end ThreeRays.Roots

namespace ThreeRays.Roots

theorem bad_prime {n : ℕ} (hn : 0<n) (not_small : ¬n∣30) :
    ∃ p, p.Prime ∧ p∣n ∧ (p∣n/p ∨ 6<p) := by
  by_contra! h
  have sf : Squarefree n := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hd
    obtain ⟨b,hb⟩:=hd
    have dp : p∣n := hb ▸ dvd_mul_of_dvd_left (dvd_mul_right p p) b
    have b' : n/p=p*b := by
      rw [hb,Nat.mul_assoc,Nat.mul_div_cancel_left _ hp.pos]
    exact (h p hp dp).1 (b' ▸ dvd_mul_right p b)
  apply not_small
  rw [←Nat.prod_primeFactors_of_squarefree sf,Nat.prod_primeFactors_dvd_iff (by decide : (30:ℕ)≠0)]
  intro p hp
  obtain ⟨prime,div,_⟩:=Nat.mem_primeFactors.mp hp
  have bound:=(h p prime div).2
  apply Nat.mem_primeFactors.mpr
  refine ⟨prime,?_,by decide⟩
  interval_cases p <;> first | decide | norm_num at prime

end ThreeRays.Roots

namespace ThreeRays.Roots
open Finset
open scoped BigOperators

/-- Mann's order bound for an irreducible six-term vanishing sum, normalized
to contain 1. Every term is a thirtieth root of unity. -/
theorem mann_six (N : ℕ) (z : ℂ) (e : Fin 6→ℕ) (hn : 0<N)
    (pr : IsPrimitiveRoot z N) (zero : (∑ i,z^(e i))=0)
    (mn : minimal fun i=>z^(e i)) (first : ∃ i, e i=0) : ∀i,(z^(e i))^30=1 := by
  induction N using Nat.strong_induction_on generalizing z e with
  | h N ih =>
    intro i
    by_cases d : N∣30
    · obtain ⟨t,ht⟩:=d
      calc
        (z^(e i))^30=(z^N)^(e i*t) := by rw [←pow_mul,←pow_mul,ht];congr 1;ring
        _ = 1 := by rw [pr.pow_eq_one,one_pow]
    · obtain ⟨p,prime,dp,factor⟩:=bad_prime hn d
      let m:=N/p
      have eq : m*p=N := Nat.div_mul_cancel dp
      have mpos : 0 < m := Nat.div_pos (Nat.le_of_dvd hn dp) prime.pos
      have mlt : m<N := Nat.div_lt_self hn prime.one_lt
      have all:=strip_prime z e mpos prime (eq.symm ▸ pr) zero mn first factor
      let next:=fun i=>e i/p
      have rep (j : Fin 6) : (z^p)^(next j)=z^(e j) := by
        rw [←pow_mul,Nat.mul_comm]
        dsimp only [next]
        rw [Nat.div_mul_cancel (all j)]
      have z0 : (∑ j,(z^p)^(next j))=0 := by simp only [rep];exact zero
      have min' : minimal fun j=>(z^p)^(next j) := by simpa only [rep] using mn
      have first' : ∃ j,next j=0 := by obtain ⟨j,hj⟩:=first;exact ⟨j,by simp [next,hj]⟩
      rw [←rep i]
      exact ih m mlt (z^p) next mpos (pr.pow_of_dvd prime.ne_zero dp) z0 min' first' i

end ThreeRays.Roots

namespace ThreeRays.Roots
open ComplexConjugate

def unit (x : ℂ) := x*conj x=1
def sumEquation (u v w : ℂ) := u+v+w=u*v+v*w+w*u
def inversePair (a b : ℂ) := a+b=1 ∧ a*b=1
def fixedSixths (u v w : ℂ) := inversePair u v ∨ inversePair v w ∨ inversePair w u

lemma unit_ne {x : ℂ} (h : unit x) : x≠0 := by
  intro e
  simp [unit,e] at h

lemma unit_mul {x y : ℂ} (u : unit x) (v : unit y) : unit (x*y) := by
  unfold unit at *
  rw [map_mul]
  linear_combination (y*conj y)*u+v

/-- Two unit vectors whose sum also has length one are separated by 120 degrees. -/
lemma equilateral {x y : ℂ} (hx : unit x) (hy : unit y) (hs : unit (x+y)) :
    x^2+x*y+y^2=0 := by
  unfold unit at *
  rw [map_add] at hs
  linear_combination (x*y)*hs - (x*y+y^2)*hx - (x^2+x*y)*hy

lemma shared_product {u v : ℂ} (hu : unit u) (hv : unit v) (h : u+v=u*v) :
    inversePair u v := by
  have c:=congrArg (fun z:ℂ=>conj z) h
  simp only [map_add,map_mul] at c
  unfold unit at hu hv
  have h1 : u+v=1 := by
    linear_combination (u*v)*c - v*hu - u*hv + (v*conj v)*hu + hv
  exact ⟨h1,h ▸ h1⟩

lemma mixed_product {u v w : ℂ} (hu : unit u) (hv : unit v) (hw : unit w)
    (eq : sumEquation u v w) (tri : u+v=v*w) : fixedSixths u v w := by
  have cv := congrArg (fun z:ℂ=>conj z) tri
  simp only [map_add,map_mul] at cv
  have uv : u=v*(w-1) := by linear_combination tri
  have sw : unit (v+w) := by
    have comp : w=u*(v+w) := by unfold sumEquation at eq;linear_combination eq-tri
    unfold unit at hu hw ⊢
    rw [comp,map_mul] at hw
    linear_combination hw-((v+w)*conj (v+w))*hu
  have q := equilateral hv hw sw
  have wq : w^2-w+1=0 := by
    have ss : unit (u+v) := tri ▸ unit_mul hv hw
    have e := equilateral hu hv ss
    rw [uv] at e
    have p : v^2*(w^2-w+1)=0 := by linear_combination e
    exact (mul_eq_zero.mp p).resolve_left (pow_ne_zero _ (unit_ne hv))
  have f : (v+1)*(v+w-1)=0 := by linear_combination q-wq
  rcases mul_eq_zero.mp f with one|other
  · right;right
    constructor
    · linear_combination uv+(w-1)*one
    · linear_combination w*uv+w*(w-1)*one-wq
  · right;left
    constructor
    · linear_combination other
    · linear_combination w*other-wq

end ThreeRays.Roots

namespace ThreeRays.Roots

/-- The three one-parameter families coming from an opposite pair of terms. -/
def inverseTriple (u v w : ℂ) :=
  (u=1 ∧ v*w=1) ∨ (v=1 ∧ w*u=1) ∨ (w=1 ∧ u*v=1)
def negativeTriple (u v w : ℂ) :=
  (u+v=0 ∧ w=u*v) ∨ (v+w=0 ∧ u=v*w) ∨ (w+u=0 ∧ v=w*u)
def cancels (u v w : ℂ) :=
  u+v=0 ∨ v+w=0 ∨ w+u=0 ∨ u*v+v*w=0 ∨ v*w+w*u=0 ∨ w*u+u*v=0 ∨
  u=u*v ∨ u=v*w ∨ u=w*u ∨ v=u*v ∨ v=v*w ∨ v=w*u ∨ w=u*v ∨ w=v*w ∨ w=w*u

lemma rotating (u v w : ℂ) : sumEquation u v w ↔ sumEquation v w u := by
  unfold sumEquation
  constructor <;> intro h <;> linear_combination h
lemma rotClass (u v w : ℂ) :
    (inverseTriple u v w ∨ negativeTriple u v w) ↔ (inverseTriple v w u ∨ negativeTriple v w u) := by
  unfold inverseTriple negativeTriple
  tauto

lemma oppositeSingles {u v w : ℂ} (eq : sumEquation u v w) (h : u+v=0) :
    inverseTriple u v w ∨ negativeTriple u v w := by
  right;left;refine ⟨h,?_⟩
  unfold sumEquation at eq
  linear_combination eq+(w-1)*h

lemma diagonal {u v w : ℂ} (eq : sumEquation u v w) (h : u=v*w) :
    inverseTriple u v w ∨ negativeTriple u v w := by
  have f : (v+w)*(1-u)=0 := by unfold sumEquation at eq;linear_combination eq-h
  rcases mul_eq_zero.mp f with z|z
  · right;right;left;exact ⟨z,h⟩
  · left;left;exact ⟨by linear_combination -z,by linear_combination -z-h⟩

lemma fixed_one {u v w : ℂ} (eq : sumEquation u v w) (h : u=1) :
    inverseTriple u v w ∨ negativeTriple u v w := by
  left;left;refine ⟨h,?_⟩
  unfold sumEquation at eq
  linear_combination -eq+(1-v-w)*h

lemma distinct_factor {u v : ℂ} (h : u=u*v) (nz : u≠0) : v=1 := by
  have e : u*(1-v)=0 := by linear_combination h
  have b:=(mul_eq_zero.mp e).resolve_left nz
  linear_combination -b

theorem classify_opposite {u v w : ℂ} (hu : unit u) (hv : unit v) (hw : unit w)
    (eq : sumEquation u v w) (c : cancels u v w) : inverseTriple u v w ∨ negativeTriple u v w := by
  have e1:=(rotating u v w).1 eq
  have e2:=(rotating v w u).1 e1
  have r1:=(rotClass u v w).2
  have r2:=fun h => r1 ((rotClass v w u).2 h)
  have nz:=unit_ne hu
  have nv:=unit_ne hv
  have nw:=unit_ne hw
  rcases c with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact oppositeSingles eq h
  · exact r1 (oppositeSingles e1 h)
  · exact r2 (oppositeSingles e2 h)
  · have f : v*(w+u)=0 := by linear_combination h
    exact r2 (oppositeSingles e2 ((mul_eq_zero.mp f).resolve_left nv))
  · have f : w*(u+v)=0 := by linear_combination h
    exact oppositeSingles eq ((mul_eq_zero.mp f).resolve_left nw)
  · have f : u*(v+w)=0 := by linear_combination h
    exact r1 (oppositeSingles e1 ((mul_eq_zero.mp f).resolve_left nz))
  · exact r1 (fixed_one e1 (distinct_factor h nz))
  · exact diagonal eq h
  · exact r2 (fixed_one e2 (distinct_factor (mul_comm w u ▸ h) nz))
  · exact fixed_one eq (distinct_factor (mul_comm u v ▸ h) nv)
  · exact r2 (fixed_one e2 (distinct_factor h nv))
  · exact r1 (diagonal e1 h)
  · exact r2 (diagonal e2 h)
  · exact r1 (fixed_one e1 (distinct_factor (mul_comm v w ▸ h) nw))
  · exact fixed_one eq (distinct_factor h nw)

end ThreeRays.Roots

namespace ThreeRays.Roots

def regular (u v w : ℂ) := u+v+w=0 ∧ u^3=v^3 ∧ v^3=w^3 ∧ u≠v ∧ v≠w ∧ w≠u

lemma rotateEq (u v w : ℂ) : sumEquation u v w ↔ sumEquation v w u := by
  unfold sumEquation;constructor <;> intro h <;> linear_combination h

lemma swapEq (u v w : ℂ) : sumEquation u v w ↔ sumEquation v u w := by
  unfold sumEquation;constructor <;> intro h <;> linear_combination h

lemma rotateFixed (u v w : ℂ) : fixedSixths u v w ↔ fixedSixths v w u := by
  unfold fixedSixths;tauto

lemma oppositeOrder (u v : ℂ) : inversePair u v ↔ inversePair v u := by
  unfold inversePair;rw [add_comm,mul_comm]

lemma swapFixed (u v w : ℂ) : fixedSixths u v w ↔ fixedSixths v u w := by
  unfold fixedSixths
  rw [oppositeOrder u v,oppositeOrder v w,oppositeOrder w u]
  tauto

lemma pureTriangle {u v w : ℂ} (hu : unit u) (hv : unit v) (hw : unit w)
    (eq : sumEquation u v w) (tri : u+v+w=0) : regular u v w := by
  have product : u*v+v*w+w*u=0 := by unfold sumEquation at eq;linear_combination tri-eq
  have pair {a b c : ℂ} (ha : a≠0) (s : a+b+c=0) (p : a*b+b*c+c*a=0) :
      a^3=b^3 ∧ a≠b := by
    have q : a^2+a*b+b^2=0 := by linear_combination (a+b)*s-p
    constructor
    · linear_combination (a-b)*q
    · intro e
      rw [←e] at q
      exact (pow_ne_zero 2 ha) (by linear_combination (1/3:ℂ)*q)
  have p:=pair (unit_ne hu) tri product
  have q:=pair (a:=v) (b:=w) (c:=u) (unit_ne hv) (by linear_combination tri) (by linear_combination product)
  have r:=pair (a:=w) (b:=u) (c:=v) (unit_ne hw) (by linear_combination tri) (by linear_combination product)
  exact ⟨tri,p.1,q.1,p.2,q.2,r.2⟩

/-- Up to exchanging a zero triangle with its complement, three signed terms
sum either as three originals or as two originals equal to one product. -/
def triangleCut (u v w : ℂ) :=
  u+v+w=0 ∨ u+v=u*v ∨ u+v=v*w ∨ u+v=w*u ∨
  v+w=v*w ∨ v+w=w*u ∨ v+w=u*v ∨ w+u=w*u ∨ w+u=u*v ∨ w+u=v*w

theorem classify_triangle {u v w : ℂ} (hu : unit u) (hv : unit v) (hw : unit w)
    (eq : sumEquation u v w) (tri : triangleCut u v w) : regular u v w ∨ fixedSixths u v w := by
  have e1:=(rotateEq u v w).1 eq
  have e2:=(rotateEq v w u).1 e1
  have shared {a b c : ℂ} (ha : unit a) (hb : unit b) (hc : unit c)
      (he : sumEquation a b c) (h : a+b=c*a) : fixedSixths a b c := by
    apply (swapFixed a b c).2
    apply mixed_product hb ha hc ((swapEq a b c).1 he)
    linear_combination h
  rcases tri with h|h|h|h|h|h|h|h|h|h
  · exact Or.inl (pureTriangle hu hv hw eq h)
  · exact Or.inr (Or.inl (shared_product hu hv h))
  · exact Or.inr (mixed_product hu hv hw eq h)
  · exact Or.inr (shared hu hv hw eq h)
  · exact Or.inr (Or.inr (Or.inl (shared_product hv hw h)))
  · exact Or.inr ((rotateFixed u v w).2 (mixed_product hv hw hu e1 h))
  · exact Or.inr ((rotateFixed u v w).2 (shared hv hw hu e1 h))
  · exact Or.inr (Or.inr (Or.inr (shared_product hw hu h)))
  · exact Or.inr ((rotateFixed u v w).2 ((rotateFixed v w u).2 (mixed_product hw hu hv e2 h)))
  · exact Or.inr ((rotateFixed u v w).2 ((rotateFixed v w u).2 (shared hw hu hv e2 h)))

end ThreeRays.Roots

namespace ThreeRays.Roots

def terms (u v w : ℂ) : Fin 6 → ℂ := ![u,v,w,-(u*v),-(v*w),-(w*u)]

def subsum (u v w : ℂ) (s : Finset (Fin 6)) := ∑ i ∈ s,terms u v w i

def decomposable (u v w : ℂ) :=
  ∃ s : Finset (Fin 6), s.Nonempty ∧ s≠Finset.univ ∧ subsum u v w s=0

/-- A mask states a particular finite vanishing relation between these six terms. -/
def maskSum (u v w : ℂ) (mask : ℕ) : ℂ :=
  ∑ i : Fin 6, if mask.testBit i.val then terms u v w i else 0

def mask (s : Finset (Fin 6)) : ℕ :=
  (if 0∈s then 1 else 0)+(if 1∈s then 2 else 0)+(if 2∈s then 4 else 0)+
  (if 3∈s then 8 else 0)+(if 4∈s then 16 else 0)+(if 5∈s then 32 else 0)

lemma mask_correct (s : Finset (Fin 6)) :
    (∀ i : Fin 6, (mask s).testBit i.val=true ↔ i∈s) ∧ mask s < 64 ∧
    (mask s=0 ↔ s=∅) ∧ (mask s=63 ↔ s=Finset.univ) := by
  revert s
  decide +kernel

lemma subsum_mask (u v w : ℂ) (s : Finset (Fin 6)) :
    subsum u v w s=maskSum u v w (mask s) := by
  unfold subsum maskSum
  simp_rw [(mask_correct s).1]
  rw [←Finset.sum_filter]
  simp

end ThreeRays.Roots

namespace ThreeRays.Roots

theorem classify_decomposable {u v w : ℂ} (hu : unit u) (hv : unit v) (hw : unit w)
    (he : sumEquation u v w) (de : decomposable u v w) :
    (inverseTriple u v w ∨ negativeTriple u v w) ∨ (regular u v w ∨ fixedSixths u v w) := by
  obtain ⟨s,hs,hsu,hz⟩:=de
  rw [subsum_mask] at hz
  have hl : 0 < mask s := Nat.pos_of_ne_zero (fun e => hs.ne_empty ((mask_correct s).2.2.1.1 e))
  have hh : mask s<63 := by
    have a:=(mask_correct s).2.1
    have b : mask s ≠ 63 := fun e => hsu ((mask_correct s).2.2.2.1 e)
    omega
  generalize e : mask s=k at hz hl hh
  unfold sumEquation at he
  have nu:=unit_ne hu
  have nv:=unit_ne hv
  have nw:=unit_ne hw
  interval_cases k
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 1 0=true by decide,show Nat.testBit 1 1=false by decide,show Nat.testBit 1 2=false by decide,show Nat.testBit 1 3=false by decide,show Nat.testBit 1 4=false by decide,show Nat.testBit 1 5=false by decide] at hz
    exact False.elim (nu (by linear_combination hz))
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 2 0=false by decide,show Nat.testBit 2 1=true by decide,show Nat.testBit 2 2=false by decide,show Nat.testBit 2 3=false by decide,show Nat.testBit 2 4=false by decide,show Nat.testBit 2 5=false by decide] at hz
    exact False.elim (nv (by linear_combination hz))
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 3 0=true by decide,show Nat.testBit 3 1=true by decide,show Nat.testBit 3 2=false by decide,show Nat.testBit 3 3=false by decide,show Nat.testBit 3 4=false by decide,show Nat.testBit 3 5=false by decide] at hz
    left
    apply classify_opposite hu hv hw he
    unfold cancels
    left
    linear_combination hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 4 0=false by decide,show Nat.testBit 4 1=false by decide,show Nat.testBit 4 2=true by decide,show Nat.testBit 4 3=false by decide,show Nat.testBit 4 4=false by decide,show Nat.testBit 4 5=false by decide] at hz
    exact False.elim (nw (by linear_combination hz))
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 5 0=true by decide,show Nat.testBit 5 1=false by decide,show Nat.testBit 5 2=true by decide,show Nat.testBit 5 3=false by decide,show Nat.testBit 5 4=false by decide,show Nat.testBit 5 5=false by decide] at hz
    left
    apply classify_opposite hu hv hw he
    unfold cancels
    right
    right
    left
    linear_combination hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 6 0=false by decide,show Nat.testBit 6 1=true by decide,show Nat.testBit 6 2=true by decide,show Nat.testBit 6 3=false by decide,show Nat.testBit 6 4=false by decide,show Nat.testBit 6 5=false by decide] at hz
    left
    apply classify_opposite hu hv hw he
    unfold cancels
    right
    left
    linear_combination hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 7 0=true by decide,show Nat.testBit 7 1=true by decide,show Nat.testBit 7 2=true by decide,show Nat.testBit 7 3=false by decide,show Nat.testBit 7 4=false by decide,show Nat.testBit 7 5=false by decide] at hz
    right
    apply classify_triangle hu hv hw he
    unfold triangleCut
    left
    linear_combination hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 8 0=false by decide,show Nat.testBit 8 1=false by decide,show Nat.testBit 8 2=false by decide,show Nat.testBit 8 3=true by decide,show Nat.testBit 8 4=false by decide,show Nat.testBit 8 5=false by decide] at hz
    tauto
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 9 0=true by decide,show Nat.testBit 9 1=false by decide,show Nat.testBit 9 2=false by decide,show Nat.testBit 9 3=true by decide,show Nat.testBit 9 4=false by decide,show Nat.testBit 9 5=false by decide] at hz
    left
    apply classify_opposite hu hv hw he
    unfold cancels
    right
    right
    right
    right
    right
    right
    left
    linear_combination hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 10 0=false by decide,show Nat.testBit 10 1=true by decide,show Nat.testBit 10 2=false by decide,show Nat.testBit 10 3=true by decide,show Nat.testBit 10 4=false by decide,show Nat.testBit 10 5=false by decide] at hz
    left
    apply classify_opposite hu hv hw he
    unfold cancels
    right
    right
    right
    right
    right
    right
    right
    right
    right
    left
    linear_combination hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 11 0=true by decide,show Nat.testBit 11 1=true by decide,show Nat.testBit 11 2=false by decide,show Nat.testBit 11 3=true by decide,show Nat.testBit 11 4=false by decide,show Nat.testBit 11 5=false by decide] at hz
    right
    apply classify_triangle hu hv hw he
    unfold triangleCut
    right
    left
    linear_combination hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 12 0=false by decide,show Nat.testBit 12 1=false by decide,show Nat.testBit 12 2=true by decide,show Nat.testBit 12 3=true by decide,show Nat.testBit 12 4=false by decide,show Nat.testBit 12 5=false by decide] at hz
    left
    apply classify_opposite hu hv hw he
    unfold cancels
    right
    right
    right
    right
    right
    right
    right
    right
    right
    right
    right
    right
    left
    linear_combination hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 13 0=true by decide,show Nat.testBit 13 1=false by decide,show Nat.testBit 13 2=true by decide,show Nat.testBit 13 3=true by decide,show Nat.testBit 13 4=false by decide,show Nat.testBit 13 5=false by decide] at hz
    right
    apply classify_triangle hu hv hw he
    unfold triangleCut
    right
    right
    right
    right
    right
    right
    right
    right
    left
    linear_combination hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 14 0=false by decide,show Nat.testBit 14 1=true by decide,show Nat.testBit 14 2=true by decide,show Nat.testBit 14 3=true by decide,show Nat.testBit 14 4=false by decide,show Nat.testBit 14 5=false by decide] at hz
    right
    apply classify_triangle hu hv hw he
    unfold triangleCut
    right
    right
    right
    right
    right
    right
    left
    linear_combination hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 15 0=true by decide,show Nat.testBit 15 1=true by decide,show Nat.testBit 15 2=true by decide,show Nat.testBit 15 3=true by decide,show Nat.testBit 15 4=false by decide,show Nat.testBit 15 5=false by decide] at hz
    left
    apply classify_opposite hu hv hw he
    unfold cancels
    right
    right
    right
    right
    left
    linear_combination -(he-hz)
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 16 0=false by decide,show Nat.testBit 16 1=false by decide,show Nat.testBit 16 2=false by decide,show Nat.testBit 16 3=false by decide,show Nat.testBit 16 4=true by decide,show Nat.testBit 16 5=false by decide] at hz
    tauto
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 17 0=true by decide,show Nat.testBit 17 1=false by decide,show Nat.testBit 17 2=false by decide,show Nat.testBit 17 3=false by decide,show Nat.testBit 17 4=true by decide,show Nat.testBit 17 5=false by decide] at hz
    left
    apply classify_opposite hu hv hw he
    unfold cancels
    right
    right
    right
    right
    right
    right
    right
    left
    linear_combination hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 18 0=false by decide,show Nat.testBit 18 1=true by decide,show Nat.testBit 18 2=false by decide,show Nat.testBit 18 3=false by decide,show Nat.testBit 18 4=true by decide,show Nat.testBit 18 5=false by decide] at hz
    left
    apply classify_opposite hu hv hw he
    unfold cancels
    right
    right
    right
    right
    right
    right
    right
    right
    right
    right
    left
    linear_combination hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 19 0=true by decide,show Nat.testBit 19 1=true by decide,show Nat.testBit 19 2=false by decide,show Nat.testBit 19 3=false by decide,show Nat.testBit 19 4=true by decide,show Nat.testBit 19 5=false by decide] at hz
    right
    apply classify_triangle hu hv hw he
    unfold triangleCut
    right
    right
    left
    linear_combination hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 20 0=false by decide,show Nat.testBit 20 1=false by decide,show Nat.testBit 20 2=true by decide,show Nat.testBit 20 3=false by decide,show Nat.testBit 20 4=true by decide,show Nat.testBit 20 5=false by decide] at hz
    left
    apply classify_opposite hu hv hw he
    unfold cancels
    right
    right
    right
    right
    right
    right
    right
    right
    right
    right
    right
    right
    right
    left
    linear_combination hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 21 0=true by decide,show Nat.testBit 21 1=false by decide,show Nat.testBit 21 2=true by decide,show Nat.testBit 21 3=false by decide,show Nat.testBit 21 4=true by decide,show Nat.testBit 21 5=false by decide] at hz
    right
    apply classify_triangle hu hv hw he
    unfold triangleCut
    right
    right
    right
    right
    right
    right
    right
    right
    right
    linear_combination hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 22 0=false by decide,show Nat.testBit 22 1=true by decide,show Nat.testBit 22 2=true by decide,show Nat.testBit 22 3=false by decide,show Nat.testBit 22 4=true by decide,show Nat.testBit 22 5=false by decide] at hz
    right
    apply classify_triangle hu hv hw he
    unfold triangleCut
    right
    right
    right
    right
    left
    linear_combination hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 23 0=true by decide,show Nat.testBit 23 1=true by decide,show Nat.testBit 23 2=true by decide,show Nat.testBit 23 3=false by decide,show Nat.testBit 23 4=true by decide,show Nat.testBit 23 5=false by decide] at hz
    left
    apply classify_opposite hu hv hw he
    unfold cancels
    right
    right
    right
    right
    right
    left
    linear_combination -(he-hz)
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 24 0=false by decide,show Nat.testBit 24 1=false by decide,show Nat.testBit 24 2=false by decide,show Nat.testBit 24 3=true by decide,show Nat.testBit 24 4=true by decide,show Nat.testBit 24 5=false by decide] at hz
    left
    apply classify_opposite hu hv hw he
    unfold cancels
    right
    right
    right
    left
    linear_combination -(hz)
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 25 0=true by decide,show Nat.testBit 25 1=false by decide,show Nat.testBit 25 2=false by decide,show Nat.testBit 25 3=true by decide,show Nat.testBit 25 4=true by decide,show Nat.testBit 25 5=false by decide] at hz
    right
    apply classify_triangle hu hv hw he
    unfold triangleCut
    right
    right
    right
    right
    right
    left
    linear_combination he-hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 26 0=false by decide,show Nat.testBit 26 1=true by decide,show Nat.testBit 26 2=false by decide,show Nat.testBit 26 3=true by decide,show Nat.testBit 26 4=true by decide,show Nat.testBit 26 5=false by decide] at hz
    right
    apply classify_triangle hu hv hw he
    unfold triangleCut
    right
    right
    right
    right
    right
    right
    right
    left
    linear_combination he-hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 27 0=true by decide,show Nat.testBit 27 1=true by decide,show Nat.testBit 27 2=false by decide,show Nat.testBit 27 3=true by decide,show Nat.testBit 27 4=true by decide,show Nat.testBit 27 5=false by decide] at hz
    left
    apply classify_opposite hu hv hw he
    unfold cancels
    right
    right
    right
    right
    right
    right
    right
    right
    right
    right
    right
    right
    right
    right
    linear_combination he-hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 28 0=false by decide,show Nat.testBit 28 1=false by decide,show Nat.testBit 28 2=true by decide,show Nat.testBit 28 3=true by decide,show Nat.testBit 28 4=true by decide,show Nat.testBit 28 5=false by decide] at hz
    right
    apply classify_triangle hu hv hw he
    unfold triangleCut
    right
    right
    right
    left
    linear_combination he-hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 29 0=true by decide,show Nat.testBit 29 1=false by decide,show Nat.testBit 29 2=true by decide,show Nat.testBit 29 3=true by decide,show Nat.testBit 29 4=true by decide,show Nat.testBit 29 5=false by decide] at hz
    left
    apply classify_opposite hu hv hw he
    unfold cancels
    right
    right
    right
    right
    right
    right
    right
    right
    right
    right
    right
    left
    linear_combination he-hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 30 0=false by decide,show Nat.testBit 30 1=true by decide,show Nat.testBit 30 2=true by decide,show Nat.testBit 30 3=true by decide,show Nat.testBit 30 4=true by decide,show Nat.testBit 30 5=false by decide] at hz
    left
    apply classify_opposite hu hv hw he
    unfold cancels
    right
    right
    right
    right
    right
    right
    right
    right
    left
    linear_combination he-hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 31 0=true by decide,show Nat.testBit 31 1=true by decide,show Nat.testBit 31 2=true by decide,show Nat.testBit 31 3=true by decide,show Nat.testBit 31 4=true by decide,show Nat.testBit 31 5=false by decide] at hz
    exact False.elim ((mul_ne_zero nw nu) (by linear_combination -(he-hz)))
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 32 0=false by decide,show Nat.testBit 32 1=false by decide,show Nat.testBit 32 2=false by decide,show Nat.testBit 32 3=false by decide,show Nat.testBit 32 4=false by decide,show Nat.testBit 32 5=true by decide] at hz
    tauto
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 33 0=true by decide,show Nat.testBit 33 1=false by decide,show Nat.testBit 33 2=false by decide,show Nat.testBit 33 3=false by decide,show Nat.testBit 33 4=false by decide,show Nat.testBit 33 5=true by decide] at hz
    left
    apply classify_opposite hu hv hw he
    unfold cancels
    right
    right
    right
    right
    right
    right
    right
    right
    left
    linear_combination hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 34 0=false by decide,show Nat.testBit 34 1=true by decide,show Nat.testBit 34 2=false by decide,show Nat.testBit 34 3=false by decide,show Nat.testBit 34 4=false by decide,show Nat.testBit 34 5=true by decide] at hz
    left
    apply classify_opposite hu hv hw he
    unfold cancels
    right
    right
    right
    right
    right
    right
    right
    right
    right
    right
    right
    left
    linear_combination hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 35 0=true by decide,show Nat.testBit 35 1=true by decide,show Nat.testBit 35 2=false by decide,show Nat.testBit 35 3=false by decide,show Nat.testBit 35 4=false by decide,show Nat.testBit 35 5=true by decide] at hz
    right
    apply classify_triangle hu hv hw he
    unfold triangleCut
    right
    right
    right
    left
    linear_combination hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 36 0=false by decide,show Nat.testBit 36 1=false by decide,show Nat.testBit 36 2=true by decide,show Nat.testBit 36 3=false by decide,show Nat.testBit 36 4=false by decide,show Nat.testBit 36 5=true by decide] at hz
    left
    apply classify_opposite hu hv hw he
    unfold cancels
    right
    right
    right
    right
    right
    right
    right
    right
    right
    right
    right
    right
    right
    right
    linear_combination hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 37 0=true by decide,show Nat.testBit 37 1=false by decide,show Nat.testBit 37 2=true by decide,show Nat.testBit 37 3=false by decide,show Nat.testBit 37 4=false by decide,show Nat.testBit 37 5=true by decide] at hz
    right
    apply classify_triangle hu hv hw he
    unfold triangleCut
    right
    right
    right
    right
    right
    right
    right
    left
    linear_combination hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 38 0=false by decide,show Nat.testBit 38 1=true by decide,show Nat.testBit 38 2=true by decide,show Nat.testBit 38 3=false by decide,show Nat.testBit 38 4=false by decide,show Nat.testBit 38 5=true by decide] at hz
    right
    apply classify_triangle hu hv hw he
    unfold triangleCut
    right
    right
    right
    right
    right
    left
    linear_combination hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 39 0=true by decide,show Nat.testBit 39 1=true by decide,show Nat.testBit 39 2=true by decide,show Nat.testBit 39 3=false by decide,show Nat.testBit 39 4=false by decide,show Nat.testBit 39 5=true by decide] at hz
    left
    apply classify_opposite hu hv hw he
    unfold cancels
    right
    right
    right
    left
    linear_combination -(he-hz)
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 40 0=false by decide,show Nat.testBit 40 1=false by decide,show Nat.testBit 40 2=false by decide,show Nat.testBit 40 3=true by decide,show Nat.testBit 40 4=false by decide,show Nat.testBit 40 5=true by decide] at hz
    left
    apply classify_opposite hu hv hw he
    unfold cancels
    right
    right
    right
    right
    right
    left
    linear_combination -(hz)
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 41 0=true by decide,show Nat.testBit 41 1=false by decide,show Nat.testBit 41 2=false by decide,show Nat.testBit 41 3=true by decide,show Nat.testBit 41 4=false by decide,show Nat.testBit 41 5=true by decide] at hz
    right
    apply classify_triangle hu hv hw he
    unfold triangleCut
    right
    right
    right
    right
    left
    linear_combination he-hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 42 0=false by decide,show Nat.testBit 42 1=true by decide,show Nat.testBit 42 2=false by decide,show Nat.testBit 42 3=true by decide,show Nat.testBit 42 4=false by decide,show Nat.testBit 42 5=true by decide] at hz
    right
    apply classify_triangle hu hv hw he
    unfold triangleCut
    right
    right
    right
    right
    right
    right
    right
    right
    right
    linear_combination he-hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 43 0=true by decide,show Nat.testBit 43 1=true by decide,show Nat.testBit 43 2=false by decide,show Nat.testBit 43 3=true by decide,show Nat.testBit 43 4=false by decide,show Nat.testBit 43 5=true by decide] at hz
    left
    apply classify_opposite hu hv hw he
    unfold cancels
    right
    right
    right
    right
    right
    right
    right
    right
    right
    right
    right
    right
    right
    left
    linear_combination he-hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 44 0=false by decide,show Nat.testBit 44 1=false by decide,show Nat.testBit 44 2=true by decide,show Nat.testBit 44 3=true by decide,show Nat.testBit 44 4=false by decide,show Nat.testBit 44 5=true by decide] at hz
    right
    apply classify_triangle hu hv hw he
    unfold triangleCut
    right
    right
    left
    linear_combination he-hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 45 0=true by decide,show Nat.testBit 45 1=false by decide,show Nat.testBit 45 2=true by decide,show Nat.testBit 45 3=true by decide,show Nat.testBit 45 4=false by decide,show Nat.testBit 45 5=true by decide] at hz
    left
    apply classify_opposite hu hv hw he
    unfold cancels
    right
    right
    right
    right
    right
    right
    right
    right
    right
    right
    left
    linear_combination he-hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 46 0=false by decide,show Nat.testBit 46 1=true by decide,show Nat.testBit 46 2=true by decide,show Nat.testBit 46 3=true by decide,show Nat.testBit 46 4=false by decide,show Nat.testBit 46 5=true by decide] at hz
    left
    apply classify_opposite hu hv hw he
    unfold cancels
    right
    right
    right
    right
    right
    right
    right
    left
    linear_combination he-hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 47 0=true by decide,show Nat.testBit 47 1=true by decide,show Nat.testBit 47 2=true by decide,show Nat.testBit 47 3=true by decide,show Nat.testBit 47 4=false by decide,show Nat.testBit 47 5=true by decide] at hz
    exact False.elim ((mul_ne_zero nv nw) (by linear_combination -(he-hz)))
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 48 0=false by decide,show Nat.testBit 48 1=false by decide,show Nat.testBit 48 2=false by decide,show Nat.testBit 48 3=false by decide,show Nat.testBit 48 4=true by decide,show Nat.testBit 48 5=true by decide] at hz
    left
    apply classify_opposite hu hv hw he
    unfold cancels
    right
    right
    right
    right
    left
    linear_combination -(hz)
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 49 0=true by decide,show Nat.testBit 49 1=false by decide,show Nat.testBit 49 2=false by decide,show Nat.testBit 49 3=false by decide,show Nat.testBit 49 4=true by decide,show Nat.testBit 49 5=true by decide] at hz
    right
    apply classify_triangle hu hv hw he
    unfold triangleCut
    right
    right
    right
    right
    right
    right
    left
    linear_combination he-hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 50 0=false by decide,show Nat.testBit 50 1=true by decide,show Nat.testBit 50 2=false by decide,show Nat.testBit 50 3=false by decide,show Nat.testBit 50 4=true by decide,show Nat.testBit 50 5=true by decide] at hz
    right
    apply classify_triangle hu hv hw he
    unfold triangleCut
    right
    right
    right
    right
    right
    right
    right
    right
    left
    linear_combination he-hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 51 0=true by decide,show Nat.testBit 51 1=true by decide,show Nat.testBit 51 2=false by decide,show Nat.testBit 51 3=false by decide,show Nat.testBit 51 4=true by decide,show Nat.testBit 51 5=true by decide] at hz
    left
    apply classify_opposite hu hv hw he
    unfold cancels
    right
    right
    right
    right
    right
    right
    right
    right
    right
    right
    right
    right
    left
    linear_combination he-hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 52 0=false by decide,show Nat.testBit 52 1=false by decide,show Nat.testBit 52 2=true by decide,show Nat.testBit 52 3=false by decide,show Nat.testBit 52 4=true by decide,show Nat.testBit 52 5=true by decide] at hz
    right
    apply classify_triangle hu hv hw he
    unfold triangleCut
    right
    left
    linear_combination he-hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 53 0=true by decide,show Nat.testBit 53 1=false by decide,show Nat.testBit 53 2=true by decide,show Nat.testBit 53 3=false by decide,show Nat.testBit 53 4=true by decide,show Nat.testBit 53 5=true by decide] at hz
    left
    apply classify_opposite hu hv hw he
    unfold cancels
    right
    right
    right
    right
    right
    right
    right
    right
    right
    left
    linear_combination he-hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 54 0=false by decide,show Nat.testBit 54 1=true by decide,show Nat.testBit 54 2=true by decide,show Nat.testBit 54 3=false by decide,show Nat.testBit 54 4=true by decide,show Nat.testBit 54 5=true by decide] at hz
    left
    apply classify_opposite hu hv hw he
    unfold cancels
    right
    right
    right
    right
    right
    right
    left
    linear_combination he-hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 55 0=true by decide,show Nat.testBit 55 1=true by decide,show Nat.testBit 55 2=true by decide,show Nat.testBit 55 3=false by decide,show Nat.testBit 55 4=true by decide,show Nat.testBit 55 5=true by decide] at hz
    exact False.elim ((mul_ne_zero nu nv) (by linear_combination -(he-hz)))
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 56 0=false by decide,show Nat.testBit 56 1=false by decide,show Nat.testBit 56 2=false by decide,show Nat.testBit 56 3=true by decide,show Nat.testBit 56 4=true by decide,show Nat.testBit 56 5=true by decide] at hz
    right
    apply classify_triangle hu hv hw he
    unfold triangleCut
    left
    linear_combination he-hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 57 0=true by decide,show Nat.testBit 57 1=false by decide,show Nat.testBit 57 2=false by decide,show Nat.testBit 57 3=true by decide,show Nat.testBit 57 4=true by decide,show Nat.testBit 57 5=true by decide] at hz
    left
    apply classify_opposite hu hv hw he
    unfold cancels
    right
    left
    linear_combination he-hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 58 0=false by decide,show Nat.testBit 58 1=true by decide,show Nat.testBit 58 2=false by decide,show Nat.testBit 58 3=true by decide,show Nat.testBit 58 4=true by decide,show Nat.testBit 58 5=true by decide] at hz
    left
    apply classify_opposite hu hv hw he
    unfold cancels
    right
    right
    left
    linear_combination he-hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 59 0=true by decide,show Nat.testBit 59 1=true by decide,show Nat.testBit 59 2=false by decide,show Nat.testBit 59 3=true by decide,show Nat.testBit 59 4=true by decide,show Nat.testBit 59 5=true by decide] at hz
    exact False.elim (nw (by linear_combination he-hz))
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 60 0=false by decide,show Nat.testBit 60 1=false by decide,show Nat.testBit 60 2=true by decide,show Nat.testBit 60 3=true by decide,show Nat.testBit 60 4=true by decide,show Nat.testBit 60 5=true by decide] at hz
    left
    apply classify_opposite hu hv hw he
    unfold cancels
    left
    linear_combination he-hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 61 0=true by decide,show Nat.testBit 61 1=false by decide,show Nat.testBit 61 2=true by decide,show Nat.testBit 61 3=true by decide,show Nat.testBit 61 4=true by decide,show Nat.testBit 61 5=true by decide] at hz
    exact False.elim (nv (by linear_combination he-hz))
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 62 0=false by decide,show Nat.testBit 62 1=true by decide,show Nat.testBit 62 2=true by decide,show Nat.testBit 62 3=true by decide,show Nat.testBit 62 4=true by decide,show Nat.testBit 62 5=true by decide] at hz
    exact False.elim (nu (by linear_combination he-hz))

end ThreeRays.Roots

namespace ThreeRays.Roots
open Finset
open scoped BigOperators

theorem ratio_order {N : ℕ} (f : Fin 6→ℂ) (hn : 0<N)
    (root : ∀ i,(f i)^N=1) (zero : (∑ i,f i)=0) (minim : minimal f) (a b : Fin 6) :
    (f a/f b)^30=1 := by
  classical
  letI : NeZero N := ⟨hn.ne'⟩
  let z:=Complex.exp (2*Real.pi*Complex.I/N)
  have pr : IsPrimitiveRoot z N := Complex.isPrimitiveRoot_exp N hn.ne'
  have nz (i : Fin 6) : f i≠0 := by
    intro h
    have h1:=root i
    rw [h,zero_pow hn.ne'] at h1
    exact zero_ne_one h1
  have rr (i : Fin 6) : (f i/f b)^N=1 := by rw [div_pow,root,root,div_one]
  choose e es rep using fun i=>pr.eq_pow_of_pow_eq_one (rr i)
  have base0 : e b=0 := pr.pow_inj (es b) hn (by rw [rep b,div_self (nz b),pow_zero])
  have sum0 : (∑ i,z^(e i))=0 := by
    simp only [rep,←Finset.sum_div,zero,zero_div]
  have small : minimal fun i=>z^(e i) := by
    intro S nS v
    apply minim S nS
    simp only [rep,←Finset.sum_div] at v
    exact (div_eq_zero_iff.mp v).resolve_right (nz b)
  rw [←rep a]
  exact mann_six N z e hn pr sum0 small ⟨b,base0⟩ a

lemma even_order {n : ℕ} {u : ℂ} (h : u^n=1) :
    u^(2*n)=1 ∧ (-u)^(2*n)=1 := by
  have h1 : u^(2*n)=1 := by rw [Nat.mul_comm,pow_mul,h,one_pow]
  refine ⟨h1,?_⟩
  simpa only [pow_mul,neg_sq] using h1

theorem bounded_or_family {n : ℕ} (hn : 0<n) {u v w : ℂ}
    (hu : unit u) (hv : unit v) (hw : unit w)
    (ru : u^n=1) (rv : v^n=1) (rw' : w^n=1) (eq : sumEquation u v w) :
    ((inverseTriple u v w ∨ negativeTriple u v w) ∨ (regular u v w ∨ fixedSixths u v w)) ∨
     (u^30=1 ∧ v^30=1 ∧ w^30=1) := by
  classical
  by_cases de : decomposable u v w
  · exact Or.inl (classify_decomposable hu hv hw eq de)
  right
  have minimal' : minimal (terms u v w) := by
    intro s hs z
    by_contra h
    exact de ⟨s,hs,h,z⟩
  have total : (∑ i,terms u v w i)=0 := by
    simp only [Fin.sum_univ_succ,terms,Matrix.cons_val_zero,Matrix.cons_val_succ,Finset.univ_unique,Finset.sum_singleton,Fin.default_eq_zero]
    change u+(v+(w+(-(u*v)+(-(v*w)+ -(w*u)))))=0
    unfold sumEquation at eq
    linear_combination eq
  have ru1:=even_order ru
  have rv1:=even_order rv
  have rw1:=even_order rw'
  have prod {x y : ℂ} (hx:x^n=1) (hy:y^n=1) : (-(x*y))^(2*n)=1 :=
    (even_order (by rw [mul_pow,hx,hy,one_mul] : (x*y)^n=1)).2
  have roots (i : Fin 6) : terms u v w i^(2*n)=1 := by
    fin_cases i
    · exact ru1.1
    · exact rv1.1
    · exact rw1.1
    · exact prod ru rv
    · exact prod rv rw'
    · exact prod rw' ru
  have get:=ratio_order (N:=2*n) (terms u v w) (show 0<2*n by omega) roots total minimal'
  have nz:=unit_ne hu
  have nv:=unit_ne hv
  have nw:=unit_ne hw
  have x:=get 5 2
  have y:=get 3 0
  have z:=get 4 1
  change (-(w*u)/w)^30=1 at x
  change (-(u*v)/u)^30=1 at y
  change (-(v*w)/v)^30=1 at z
  have clean (r s : ℂ) (ne : r≠0) : (-(r*s)/r)^30=s^30 := by
    rw [show -(r*s)/r = -s by field_simp]
    ring
  rw [clean _ _ nw] at x
  rw [clean _ _ nz] at y
  rw [clean _ _ nv] at z
  exact ⟨x,y,z⟩

end ThreeRays.Roots

namespace ThreeRays
open ThreeRays.Model

lemma powers_of_turn (j n : ℕ) : (turn 1 n)^j = turn j n := by
  induction j with
  | zero => simp [turn_zero]
  | succ j ih => rw [pow_succ,ih,←turn_add]

lemma turn_primitive {n : ℕ} (hn : 0<n) : IsPrimitiveRoot (turn 1 n) n := by
  convert Complex.isPrimitiveRoot_exp n hn.ne' using 1
  unfold turn
  congr 1
  push_cast
  ring

theorem radial_finite {n : ℕ} (hn : 0<n) (i : Fin n) : (radial i)^n=1 := by
  unfold radial
  rw [←powers_of_turn,←pow_mul,←pow_mul]
  have e : i.val*(2*n)=n*(2*i.val) := by ring
  rw [e,pow_mul,(turn_primitive hn).pow_eq_one,one_pow]

theorem radial_order_30_iff {n : ℕ} (hn : 0<n) (i : Fin n) :
    (radial i)^30=1 ↔ n∣60*i.val := by
  unfold radial
  rw [←powers_of_turn,←pow_mul,←pow_mul,(turn_primitive hn).pow_eq_one_iff_dvd]
  congr 1
  ring

end ThreeRays

namespace ThreeRays
open ThreeRays.Model

lemma radial_unit {n : ℕ} (i : Fin n) : Roots.unit (radial i) := by
  unfold Roots.unit
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp [radial,norm_pow,turn_norm]

/-- Every concurrent triple belongs to the four explicitly parametrized
families, or to the finite angular grid with denominator sixty. -/
theorem classified_directions {n : ℕ} (hn : 0<n) (i j k : Fin n)
    (concurrent : determinant (0,i) (1,j) (2,k)=0) :
    ((Roots.inverseTriple (radial i) (radial j) (radial k) ∨
       Roots.negativeTriple (radial i) (radial j) (radial k)) ∨
     (Roots.regular (radial i) (radial j) (radial k) ∨
       Roots.fixedSixths (radial i) (radial j) (radial k))) ∨
    (n∣60*i.val ∧ n∣60*j.val ∧ n∣60*k.val) := by
  have eq:=(six_root_criterion i j k).1 concurrent
  have out:=Roots.bounded_or_family hn (radial_unit i) (radial_unit j) (radial_unit k)
    (radial_finite hn i) (radial_finite hn j) (radial_finite hn k) eq
  simpa only [radial_order_30_iff hn] using out

end ThreeRays

namespace ThreeRays
open ThreeRays.Model

noncomputable def zeta (n : ℕ) := turn 1 (12*n)
noncomputable def omega3 (n : ℕ) := (zeta n)^(4*n)
noncomputable def alpha6 (n : ℕ) := (zeta n)^(2*n)

lemma sector_primitive {n : ℕ} (hn : 0<n) : IsPrimitiveRoot (zeta n) (12*n) :=
  turn_primitive (by omega)

lemma primitive3 {n : ℕ} (hn : 0<n) : IsPrimitiveRoot (omega3 n) 3 := by
  have p:=sector_primitive hn
  have eq : 12*n=4*n*3 := by ring
  have d : 4*n∣12*n := ⟨3,eq⟩
  have h:=p.pow_of_dvd (show 4*n≠0 by omega) d
  simpa [omega3,eq,Nat.mul_div_cancel_left _ (show 0<4*n by omega)] using h

lemma primitive6 {n : ℕ} (hn : 0<n) : IsPrimitiveRoot (alpha6 n) 6 := by
  have p:=sector_primitive hn
  have eq : 12*n=2*n*6 := by ring
  have d : 2*n∣12*n := ⟨6,eq⟩
  have h:=p.pow_of_dvd (show 2*n≠0 by omega) d
  simpa [alpha6,eq,Nat.mul_div_cancel_left _ (show 0<2*n by omega)] using h

lemma omega_polynomial {n : ℕ} (hn : 0<n) :
    (omega3 n)^2 + omega3 n + 1=0 := by
  have s:=(primitive3 hn).geom_sum_eq_zero (by decide)
  simpa [Finset.sum_range_succ,add_comm,add_left_comm,add_assoc] using s

lemma half_turn_negative {n : ℕ} (hn : 0<n) : (zeta n)^(6*n)= -1 := by
  let t:=(zeta n)^(6*n)
  have sq:t^2=1 := by
    change ((zeta n)^(6*n))^2=1
    rw [←pow_mul,show 6*n*2=12*n by ring,(sector_primitive hn).pow_eq_one]
  have ne:t≠1:= (sector_primitive hn).pow_ne_one_of_pos_of_lt (by omega) (by omega)
  linear_combination ((mul_eq_zero.mp (show (t-1)*(t+1)=0 by linear_combination sq)).resolve_left (sub_ne_zero.mpr ne))

lemma alpha_polynomial {n : ℕ} (hn : 0<n) : (alpha6 n)^2-alpha6 n+1=0 := by
  let a:=alpha6 n
  have cube:a^3= -1 := by
    change ((zeta n)^(2*n))^3= -1
    rw [←pow_mul,show 2*n*3=6*n by ring,half_turn_negative hn]
  have ne:a≠ -1 := by
    intro h
    have sq:a^2=1 := by rw [h];norm_num
    exact (by decide : ¬6∣2) ((primitive6 hn).dvd_of_pow_eq_one _ sq)
  have f : (a+1)*(a^2-a+1)=0 := by linear_combination cube
  exact (mul_eq_zero.mp f).resolve_left (by simpa [add_eq_zero_iff_eq_neg] using ne)

lemma alpha_fifth {n : ℕ} (hn : 0<n) : (alpha6 n)^5=1-alpha6 n := by
  have h:=alpha_polynomial hn
  linear_combination ((alpha6 n)^3+(alpha6 n)^2-1)*h

lemma radial_sector {n : ℕ} (hn : 0<n) (i : Fin n) : radial i=(zeta n)^(24*i.val) := by
  have n0:(n:ℝ)≠0 := by exact_mod_cast hn.ne'
  rw [zeta,powers_of_turn,radial,pow_two,←turn_add]
  unfold turn
  congr 1
  push_cast
  field_simp
  ring

end ThreeRays

namespace ThreeRays
open Roots

lemma linear_regular {n : ℕ} (hn : 0<n) {u v w : ℂ} (nu : unit u)
    (h : regular u v w) :
    (v=u*omega3 n ∧ w=u*(omega3 n)^2) ∨ (w=u*omega3 n ∧ v=u*(omega3 n)^2) := by
  obtain ⟨total,cubes,_,neq,_,_⟩:=h
  have q:(u-v)*(u^2+u*v+v^2)=0 := by linear_combination cubes
  have quadratic:=(mul_eq_zero.mp q).resolve_left (sub_ne_zero.mpr neq)
  let o:=omega3 n
  have o3 : o^3=1 := (primitive3 hn).pow_eq_one
  have o2 : o^2+o+1=0 := omega_polynomial hn
  have split:(v-u*o)*(v-u*o^2)=0 := by
    linear_combination quadratic - u*v*o2+u^2*o3
  rcases mul_eq_zero.mp split with a|a
  · left;exact ⟨sub_eq_zero.mp a,by linear_combination total-a-u*o2⟩
  · right;exact ⟨by linear_combination total-a-u*o2,sub_eq_zero.mp a⟩

lemma linear_fixed {n : ℕ} (hn : 0<n) {u v : ℂ} (h : inversePair u v) :
    (u=alpha6 n ∧ v=(alpha6 n)^5) ∨ (v=alpha6 n ∧ u=(alpha6 n)^5) := by
  let a:=alpha6 n
  have q : a^2-a+1=0 := alpha_polynomial hn
  have r:=alpha_fifth hn
  obtain ⟨add,mul⟩:=h
  have split:(u-a)*(u-(1-a))=0 := by linear_combination u*add-mul-q
  rw [r]
  rcases mul_eq_zero.mp split with l|l
  · left;exact ⟨sub_eq_zero.mp l,by linear_combination add-l⟩
  · right;exact ⟨by linear_combination add-l,sub_eq_zero.mp l⟩

end ThreeRays

namespace ThreeRays
open Roots

def symmetric3 (p : ℂ→ℂ→ℂ→Prop) (u v w : ℂ) := p u v w ∨ p v w u ∨ p w u v

noncomputable def equilateralParam (n : ℕ) (u v w : ℂ) :=
  (v=u*omega3 n ∧ w=u*(omega3 n)^2) ∨ (w=u*omega3 n ∧ v=u*(omega3 n)^2)
noncomputable def sixthParam (n : ℕ) (u v : ℂ) :=
  (u=alpha6 n ∧ v=(alpha6 n)^5) ∨ (v=alpha6 n ∧ u=(alpha6 n)^5)
noncomputable def parameter (n : ℕ) (u v w : ℂ) :=
  inverseTriple u v w ∨ negativeTriple u v w ∨ equilateralParam n u v w ∨
  symmetric3 (fun a b _=>sixthParam n a b) u v w

lemma parameterized {n : ℕ} (hn : 0<n) {u v w : ℂ} (hu : unit u)
    (families : ((inverseTriple u v w ∨ negativeTriple u v w) ∨ (regular u v w ∨ fixedSixths u v w))) :
    parameter n u v w := by
  rcases families with (a|b)|(c|d)
  · exact Or.inl a
  · exact Or.inr (Or.inl b)
  · exact Or.inr (Or.inr (Or.inl (linear_regular hn hu c)))
  · right;right;right
    rcases d with p|p|p
    · exact Or.inl (linear_fixed hn p)
    · exact Or.inr (Or.inl (linear_fixed hn p))
    · exact Or.inr (Or.inr (linear_fixed hn p))

lemma parameter_equation {n : ℕ} (hn : 0<n) {u v w : ℂ} (h : parameter n u v w) :
    sumEquation u v w := by
  have inverse {a b c : ℂ} (p : a=1 ∧ b*c=1) : sumEquation a b c := by
    rcases p with ⟨rfl,eq⟩
    unfold sumEquation
    linear_combination -eq
  have negative {a b c : ℂ} (p : a+b=0 ∧ c=a*b) : sumEquation a b c := by
    rcases p with ⟨eq,h⟩
    unfold sumEquation
    linear_combination (1-c)*eq+h
  have fixed {a b c : ℂ} (p : sixthParam n a b) : sumEquation a b c := by
    have f:=alpha_fifth hn
    have f2:=alpha_polynomial hn
    rcases p with p|p <;> obtain ⟨rfl,rfl⟩:=p <;> unfold sumEquation <;> rw [f] <;> linear_combination f2
  have regular' {a b c : ℂ} (p : b=a*omega3 n) (q : c=a*(omega3 n)^2) : sumEquation a b c := by
    let o:=omega3 n
    have h3:o^3=1 := (primitive3 hn).pow_eq_one
    have h2:o^2+o+1=0 := omega_polynomial hn
    subst b;subst c
    unfold sumEquation
    change a+a*o+a*o^2=a*(a*o)+(a*o)*(a*o^2)+(a*o^2)*a
    linear_combination (a-a^2)*h2-a^2*h3
  rcases h with (a|b|c)|(a|b|c)|(a|a)|(a|b|c)
  · exact inverse a
  · exact (rotateEq u v w).2 (inverse b)
  · exact (rotateEq u v w).2 ((rotateEq v w u).2 (inverse c))
  · exact negative a
  · exact (rotateEq u v w).2 (negative b)
  · exact (rotateEq u v w).2 ((rotateEq v w u).2 (negative c))
  · exact regular' a.1 a.2
  · have z:=regular' a.1 a.2
    unfold sumEquation at z ⊢
    linear_combination z
  · exact fixed a
  · exact (rotateEq u v w).2 (fixed b)
  · exact (rotateEq u v w).2 ((rotateEq v w u).2 (fixed c))

end ThreeRays

namespace ThreeRays

def eqAngle (n a b : ℕ) := a%(12*n)=b%(12*n)
def liftIndices (n a b c : ℕ) :=
  let E:=eqAngle n
  let ordinary:=fun x y z=>E x 0 ∧ E (y+z) 0
  let opposite:=fun x y z=>E x (y+6*n) ∧ E z (x+y)
  let rotation:=fun x y z=>E y (x+4*n) ∧ E z (x+8*n)
  let sixth:=fun x y=>E x (2*n) ∧ E y (10*n)
  (ordinary a b c ∨ ordinary b c a ∨ ordinary c a b) ∨
  (opposite a b c ∨ opposite b c a ∨ opposite c a b) ∨
  (rotation a b c ∨ rotation a c b) ∨
  ((sixth a b ∨ sixth b a) ∨ (sixth b c ∨ sixth c b) ∨ (sixth c a ∨ sixth a c))

lemma eq_angle_iff {n : ℕ} (hn:0<n) (a b : ℕ) : (zeta n)^a=(zeta n)^b ↔ eqAngle n a b :=
  Roots.powers_equal_iff (by omega) (sector_primitive hn) a b

theorem angular_parameters {n : ℕ} (hn : 0<n) (a b c : ℕ) :
    parameter n ((zeta n)^a) ((zeta n)^b) ((zeta n)^c) ↔ liftIndices n a b c := by
  let z:=zeta n
  have equal := eq_angle_iff hn
  have one (k : ℕ) : z^k=1 ↔ eqAngle n k 0 := by simpa [z] using equal k 0
  have prodOne (i j : ℕ) : z^i*z^j=1 ↔ eqAngle n (i+j) 0 := by rw [←pow_add,one]
  have opposite (i j : ℕ) : z^i+z^j=0 ↔ eqAngle n i (j+6*n) := by
    rw [←equal,pow_add,half_turn_negative hn]
    simp [z,eq_neg_iff_add_eq_zero]
  have prodEq (i j k : ℕ) : z^k=z^i*z^j ↔ eqAngle n k (i+j) := by rw [←pow_add];exact equal k _
  have rot1 (i j : ℕ) : z^j=z^i*omega3 n ↔ eqAngle n j (i+4*n) := by
    unfold omega3;change z^j=z^i*z^(4*n) ↔ _;rw [←pow_add];exact equal _ _
  have rot2 (i j : ℕ) : z^j=z^i*(omega3 n)^2 ↔ eqAngle n j (i+8*n) := by
    unfold omega3
    change z^j=z^i*(z^(4*n))^2 ↔ _
    rw [←pow_mul,show 4*n*2=8*n by ring,←pow_add]
    exact equal _ _
  have a1 (i : ℕ) : z^i=alpha6 n ↔ eqAngle n i (2*n) := equal _ _
  have a5 (i : ℕ) : z^i=(alpha6 n)^5 ↔ eqAngle n i (10*n) := by
    change z^i=(z^(2*n))^5 ↔ _
    rw [←pow_mul,show 2*n*5=10*n by ring]
    exact equal _ _
  change parameter n (z^a) (z^b) (z^c) ↔ _
  simp only [parameter,Roots.inverseTriple,Roots.negativeTriple,equilateralParam,symmetric3,sixthParam,
    one,prodOne,opposite,prodEq,rot1,rot2,a1,a5,liftIndices]

end ThreeRays

namespace ThreeRays.Charts

/-- The angular moduli grow with n, but each unreduced angle here is less
than four turns. The congruence is therefore a bounded linear equation. -/
def shifts (n a b : ℤ) : Prop :=
  ∃ k : ℤ, -3≤k ∧ k≤3 ∧ a-b=k*(12*n)

theorem angle_shifts {n a b : ℕ} (hn : 0<n) (ha : a<4*(12*n)) (hb : b<4*(12*n)) :
    eqAngle n a b ↔ shifts n a b := by
  let m:=12*n
  have hm : 0 < m := by dsimp [m];omega
  have qa : a/m<4 := (Nat.div_lt_iff_lt_mul hm).2 (by simpa [m] using ha)
  have qb : b/m<4 := (Nat.div_lt_iff_lt_mul hm).2 (by simpa [m] using hb)
  have pqa : (0:ℤ)≤((a/m:ℕ):ℤ) := Int.natCast_nonneg _
  have pqb : (0:ℤ)≤((b/m:ℕ):ℤ) := Int.natCast_nonneg _
  have ma:=Nat.mod_add_div a m
  have mb:=Nat.mod_add_div b m
  have za : ((a%m:ℕ):ℤ)+(m:ℤ)*(a/m:ℕ)=a := by exact_mod_cast ma
  have zb : ((b%m:ℕ):ℤ)+(m:ℤ)*(b/m:ℕ)=b := by exact_mod_cast mb
  change a%m=b%m ↔ _
  constructor
  · intro h
    refine ⟨((a/m:ℕ):ℤ)-((b/m:ℕ):ℤ),by omega,by omega,?_⟩
    change (a:ℤ)-b=_*(12*(n:ℤ))
    have h' : ((a%m:ℕ):ℤ)=(b%m:ℕ) := by exact_mod_cast h
    have zm : (m:ℤ)=12*(n:ℤ) := by simp [m]
    rw [←zm]
    linear_combination -za+zb+h'
  · rintro ⟨k,_,_,e⟩
    have castm : (12*(n:ℤ))=(m:ℤ) := by simp [m]
    rw [castm] at e
    have d : (m:ℤ)∣(a:ℤ)-b := ⟨k,by linear_combination e⟩
    have h : (a:ℤ) ≡ (b:ℤ) [ZMOD (m:ℤ)] := (Int.modEq_iff_dvd).2 (by obtain ⟨l,h⟩:=d; exact ⟨-l,by linear_combination -h⟩)
    exact_mod_cast h.eq

/-- The four root families as linear equations in the actual ray indices. -/
def rawCharts (n i j k : ℤ) : Prop :=
  let A:=fun x y z=>shifts n (24*x) 0 ∧ shifts n (24*(y+z)) 0
  let B:=fun x y z=>shifts n (24*x) (24*y+6*n) ∧ shifts n (24*z) (24*(x+y))
  let C:=fun x y z=>shifts n (24*y) (24*x+4*n) ∧ shifts n (24*z) (24*x+8*n)
  let D:=fun x y=>shifts n (24*x) (2*n) ∧ shifts n (24*y) (10*n)
  (A i j k ∨ A j k i ∨ A k i j) ∨ (B i j k ∨ B j k i ∨ B k i j) ∨
    (C i j k ∨ C i k j) ∨ ((D i j ∨ D j i) ∨ (D j k ∨ D k j) ∨ (D k i ∨ D i k))

theorem linear_chart_iff {n : ℕ} (hn : 0<n) (i j k : Fin n) :
    liftIndices n (24*i.val) (24*j.val) (24*k.val) ↔ rawCharts n i.val j.val k.val := by
  have hi:=i.isLt
  have hj:=j.isLt
  have hk:=k.isLt
  simp (disch := omega) only [liftIndices,rawCharts,angle_shifts hn,Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_zero,mul_add]

end ThreeRays.Charts

namespace ThreeRays.Charts
def onChart (n i j k : ℤ) (id : ℕ) : Prop :=
  match id with
  | 0 => 12*j=(-12)*i+(0)*n ∧ 12*k=(0)*i+(0)*n
  | 1 => 12*j=(-12)*i+(0)*n ∧ 12*k=(0)*i+(6)*n
  | 2 => 12*j=(-12)*i+(6)*n ∧ 12*k=(0)*i+(0)*n
  | 3 => 12*j=(-12)*i+(6)*n ∧ 12*k=(0)*i+(6)*n
  | 4 => 12*j=(-12)*i+(12)*n ∧ 12*k=(0)*i+(0)*n
  | 5 => 12*j=(-12)*i+(12)*n ∧ 12*k=(0)*i+(6)*n
  | 6 => 12*j=(-12)*i+(18)*n ∧ 12*k=(0)*i+(0)*n
  | 7 => 12*j=(-12)*i+(18)*n ∧ 12*k=(0)*i+(6)*n
  | 8 => 12*j=(0)*i+(0)*n ∧ 12*k=(-12)*i+(0)*n
  | 9 => 12*j=(0)*i+(0)*n ∧ 12*k=(-12)*i+(6)*n
  | 10 => 12*j=(0)*i+(0)*n ∧ 12*k=(-12)*i+(12)*n
  | 11 => 12*j=(0)*i+(0)*n ∧ 12*k=(-12)*i+(18)*n
  | 12 => 12*j=(0)*i+(6)*n ∧ 12*k=(-12)*i+(0)*n
  | 13 => 12*j=(0)*i+(6)*n ∧ 12*k=(-12)*i+(6)*n
  | 14 => 12*j=(0)*i+(6)*n ∧ 12*k=(-12)*i+(12)*n
  | 15 => 12*j=(0)*i+(6)*n ∧ 12*k=(-12)*i+(18)*n
  | 16 => 12*j=(0)*i+(1)*n ∧ 12*k=(0)*i+(5)*n
  | 17 => 12*j=(0)*i+(1)*n ∧ 12*k=(0)*i+(11)*n
  | 18 => 12*j=(0)*i+(5)*n ∧ 12*k=(0)*i+(1)*n
  | 19 => 12*j=(0)*i+(5)*n ∧ 12*k=(0)*i+(7)*n
  | 20 => 12*j=(0)*i+(7)*n ∧ 12*k=(0)*i+(5)*n
  | 21 => 12*j=(0)*i+(7)*n ∧ 12*k=(0)*i+(11)*n
  | 22 => 12*j=(0)*i+(11)*n ∧ 12*k=(0)*i+(1)*n
  | 23 => 12*j=(0)*i+(11)*n ∧ 12*k=(0)*i+(7)*n
  | 24 => 12*j=(12)*i+(-10)*n ∧ 12*k=(12)*i+(-8)*n
  | 25 => 12*j=(12)*i+(-10)*n ∧ 12*k=(12)*i+(-2)*n
  | 26 => 12*j=(12)*i+(-8)*n ∧ 12*k=(12)*i+(-10)*n
  | 27 => 12*j=(12)*i+(-8)*n ∧ 12*k=(12)*i+(-4)*n
  | 28 => 12*j=(12)*i+(-8)*n ∧ 12*k=(12)*i+(2)*n
  | 29 => 12*j=(12)*i+(-4)*n ∧ 12*k=(12)*i+(-8)*n
  | 30 => 12*j=(12)*i+(-4)*n ∧ 12*k=(12)*i+(-2)*n
  | 31 => 12*j=(12)*i+(-4)*n ∧ 12*k=(12)*i+(4)*n
  | 32 => 12*j=(12)*i+(-2)*n ∧ 12*k=(12)*i+(-10)*n
  | 33 => 12*j=(12)*i+(-2)*n ∧ 12*k=(12)*i+(-4)*n
  | 34 => 12*j=(12)*i+(-2)*n ∧ 12*k=(12)*i+(2)*n
  | 35 => 12*j=(12)*i+(-2)*n ∧ 12*k=(12)*i+(8)*n
  | 36 => 12*j=(12)*i+(2)*n ∧ 12*k=(12)*i+(-8)*n
  | 37 => 12*j=(12)*i+(2)*n ∧ 12*k=(12)*i+(-2)*n
  | 38 => 12*j=(12)*i+(2)*n ∧ 12*k=(12)*i+(4)*n
  | 39 => 12*j=(12)*i+(2)*n ∧ 12*k=(12)*i+(10)*n
  | 40 => 12*j=(12)*i+(4)*n ∧ 12*k=(12)*i+(-4)*n
  | 41 => 12*j=(12)*i+(4)*n ∧ 12*k=(12)*i+(2)*n
  | 42 => 12*j=(12)*i+(4)*n ∧ 12*k=(12)*i+(8)*n
  | 43 => 12*j=(12)*i+(8)*n ∧ 12*k=(12)*i+(-2)*n
  | 44 => 12*j=(12)*i+(8)*n ∧ 12*k=(12)*i+(4)*n
  | 45 => 12*j=(12)*i+(8)*n ∧ 12*k=(12)*i+(10)*n
  | 46 => 12*j=(12)*i+(10)*n ∧ 12*k=(12)*i+(2)*n
  | 47 => 12*j=(12)*i+(10)*n ∧ 12*k=(12)*i+(8)*n
  | 48 => 12*j=(12)*i+(-9)*n ∧ 12*k=(24)*i+(-21)*n
  | 49 => 12*j=(12)*i+(-9)*n ∧ 12*k=(24)*i+(-15)*n
  | 50 => 12*j=(12)*i+(-9)*n ∧ 12*k=(24)*i+(-9)*n
  | 51 => 12*j=(12)*i+(-3)*n ∧ 12*k=(24)*i+(-21)*n
  | 52 => 12*j=(12)*i+(-3)*n ∧ 12*k=(24)*i+(-15)*n
  | 53 => 12*j=(12)*i+(-3)*n ∧ 12*k=(24)*i+(-9)*n
  | 54 => 12*j=(12)*i+(-3)*n ∧ 12*k=(24)*i+(-3)*n
  | 55 => 12*j=(12)*i+(-3)*n ∧ 12*k=(24)*i+(3)*n
  | 56 => 12*j=(12)*i+(3)*n ∧ 12*k=(24)*i+(-15)*n
  | 57 => 12*j=(12)*i+(3)*n ∧ 12*k=(24)*i+(-9)*n
  | 58 => 12*j=(12)*i+(3)*n ∧ 12*k=(24)*i+(-3)*n
  | 59 => 12*j=(12)*i+(3)*n ∧ 12*k=(24)*i+(3)*n
  | 60 => 12*j=(12)*i+(3)*n ∧ 12*k=(24)*i+(9)*n
  | 61 => 12*j=(12)*i+(9)*n ∧ 12*k=(24)*i+(-3)*n
  | 62 => 12*j=(12)*i+(9)*n ∧ 12*k=(24)*i+(3)*n
  | 63 => 12*j=(12)*i+(9)*n ∧ 12*k=(24)*i+(9)*n
  | 64 => 12*j=(24)*i+(-21)*n ∧ 12*k=(12)*i+(-9)*n
  | 65 => 12*j=(24)*i+(-21)*n ∧ 12*k=(12)*i+(-3)*n
  | 66 => 12*j=(24)*i+(-15)*n ∧ 12*k=(12)*i+(-9)*n
  | 67 => 12*j=(24)*i+(-15)*n ∧ 12*k=(12)*i+(-3)*n
  | 68 => 12*j=(24)*i+(-15)*n ∧ 12*k=(12)*i+(3)*n
  | 69 => 12*j=(24)*i+(-9)*n ∧ 12*k=(12)*i+(-9)*n
  | 70 => 12*j=(24)*i+(-9)*n ∧ 12*k=(12)*i+(-3)*n
  | 71 => 12*j=(24)*i+(-9)*n ∧ 12*k=(12)*i+(3)*n
  | 72 => 12*j=(24)*i+(-3)*n ∧ 12*k=(12)*i+(-3)*n
  | 73 => 12*j=(24)*i+(-3)*n ∧ 12*k=(12)*i+(3)*n
  | 74 => 12*j=(24)*i+(-3)*n ∧ 12*k=(12)*i+(9)*n
  | 75 => 12*j=(24)*i+(3)*n ∧ 12*k=(12)*i+(-3)*n
  | 76 => 12*j=(24)*i+(3)*n ∧ 12*k=(12)*i+(3)*n
  | 77 => 12*j=(24)*i+(3)*n ∧ 12*k=(12)*i+(9)*n
  | 78 => 12*j=(24)*i+(9)*n ∧ 12*k=(12)*i+(3)*n
  | 79 => 12*j=(24)*i+(9)*n ∧ 12*k=(12)*i+(9)*n
  | 80 => 12*i=(0)*j+(0)*n ∧ 12*k=(-12)*j+(0)*n
  | 81 => 12*i=(0)*j+(0)*n ∧ 12*k=(-12)*j+(6)*n
  | 82 => 12*i=(0)*j+(0)*n ∧ 12*k=(-12)*j+(12)*n
  | 83 => 12*i=(0)*j+(0)*n ∧ 12*k=(-12)*j+(18)*n
  | 84 => 12*i=(0)*j+(6)*n ∧ 12*k=(-12)*j+(0)*n
  | 85 => 12*i=(0)*j+(6)*n ∧ 12*k=(-12)*j+(6)*n
  | 86 => 12*i=(0)*j+(6)*n ∧ 12*k=(-12)*j+(12)*n
  | 87 => 12*i=(0)*j+(6)*n ∧ 12*k=(-12)*j+(18)*n
  | 88 => 12*i=(0)*j+(1)*n ∧ 12*k=(0)*j+(5)*n
  | 89 => 12*i=(0)*j+(1)*n ∧ 12*k=(0)*j+(11)*n
  | 90 => 12*i=(0)*j+(5)*n ∧ 12*k=(0)*j+(1)*n
  | 91 => 12*i=(0)*j+(5)*n ∧ 12*k=(0)*j+(7)*n
  | 92 => 12*i=(0)*j+(7)*n ∧ 12*k=(0)*j+(5)*n
  | 93 => 12*i=(0)*j+(7)*n ∧ 12*k=(0)*j+(11)*n
  | 94 => 12*i=(0)*j+(11)*n ∧ 12*k=(0)*j+(1)*n
  | 95 => 12*i=(0)*j+(11)*n ∧ 12*k=(0)*j+(7)*n
  | 96 => 12*i=(24)*j+(-21)*n ∧ 12*k=(12)*j+(-9)*n
  | 97 => 12*i=(24)*j+(-21)*n ∧ 12*k=(12)*j+(-3)*n
  | 98 => 12*i=(24)*j+(-15)*n ∧ 12*k=(12)*j+(-9)*n
  | 99 => 12*i=(24)*j+(-15)*n ∧ 12*k=(12)*j+(-3)*n
  | 100 => 12*i=(24)*j+(-15)*n ∧ 12*k=(12)*j+(3)*n
  | 101 => 12*i=(24)*j+(-9)*n ∧ 12*k=(12)*j+(-9)*n
  | 102 => 12*i=(24)*j+(-9)*n ∧ 12*k=(12)*j+(-3)*n
  | 103 => 12*i=(24)*j+(-9)*n ∧ 12*k=(12)*j+(3)*n
  | 104 => 12*i=(24)*j+(-3)*n ∧ 12*k=(12)*j+(-3)*n
  | 105 => 12*i=(24)*j+(-3)*n ∧ 12*k=(12)*j+(3)*n
  | 106 => 12*i=(24)*j+(-3)*n ∧ 12*k=(12)*j+(9)*n
  | 107 => 12*i=(24)*j+(3)*n ∧ 12*k=(12)*j+(-3)*n
  | 108 => 12*i=(24)*j+(3)*n ∧ 12*k=(12)*j+(3)*n
  | 109 => 12*i=(24)*j+(3)*n ∧ 12*k=(12)*j+(9)*n
  | 110 => 12*i=(24)*j+(9)*n ∧ 12*k=(12)*j+(3)*n
  | 111 => 12*i=(24)*j+(9)*n ∧ 12*k=(12)*j+(9)*n
  | 112 => 12*i=(0)*k+(1)*n ∧ 12*j=(0)*k+(5)*n
  | 113 => 12*i=(0)*k+(1)*n ∧ 12*j=(0)*k+(11)*n
  | 114 => 12*i=(0)*k+(5)*n ∧ 12*j=(0)*k+(1)*n
  | 115 => 12*i=(0)*k+(5)*n ∧ 12*j=(0)*k+(7)*n
  | 116 => 12*i=(0)*k+(7)*n ∧ 12*j=(0)*k+(5)*n
  | 117 => 12*i=(0)*k+(7)*n ∧ 12*j=(0)*k+(11)*n
  | 118 => 12*i=(0)*k+(11)*n ∧ 12*j=(0)*k+(1)*n
  | 119 => 12*i=(0)*k+(11)*n ∧ 12*j=(0)*k+(7)*n
  | _ => False
def covered (n i j k : ℤ) : Prop := ∃ l : Fin 120, onChart n i j k l.val
end ThreeRays.Charts

namespace ThreeRays.Charts
theorem select0 (n i j k : ℤ) (hn : 0 < n) (a0 : 0 ≤ i) (a1 : i < n) (b0 : 0 ≤ j) (b1 : j < n) (c0 : 0 ≤ k) (c1 : k < n) (h : shifts n (24*i) 0 ∧ shifts n (24*(j+k)) 0) : covered n i j k := by
  obtain ⟨⟨r,ra,rb,er⟩,⟨t,ta,tb,et⟩⟩:=h
  interval_cases r <;> interval_cases t
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · refine ⟨⟨80,by decide⟩,?_⟩
    change 12*i=(0)*j+(0)*n ∧ 12*k=(-12)*j+(0)*n
    constructor <;> omega
  · refine ⟨⟨81,by decide⟩,?_⟩
    change 12*i=(0)*j+(0)*n ∧ 12*k=(-12)*j+(6)*n
    constructor <;> omega
  · refine ⟨⟨82,by decide⟩,?_⟩
    change 12*i=(0)*j+(0)*n ∧ 12*k=(-12)*j+(12)*n
    constructor <;> omega
  · refine ⟨⟨83,by decide⟩,?_⟩
    change 12*i=(0)*j+(0)*n ∧ 12*k=(-12)*j+(18)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · refine ⟨⟨84,by decide⟩,?_⟩
    change 12*i=(0)*j+(6)*n ∧ 12*k=(-12)*j+(0)*n
    constructor <;> omega
  · refine ⟨⟨85,by decide⟩,?_⟩
    change 12*i=(0)*j+(6)*n ∧ 12*k=(-12)*j+(6)*n
    constructor <;> omega
  · refine ⟨⟨86,by decide⟩,?_⟩
    change 12*i=(0)*j+(6)*n ∧ 12*k=(-12)*j+(12)*n
    constructor <;> omega
  · refine ⟨⟨87,by decide⟩,?_⟩
    change 12*i=(0)*j+(6)*n ∧ 12*k=(-12)*j+(18)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
end ThreeRays.Charts

namespace ThreeRays.Charts
theorem select1 (n i j k : ℤ) (hn : 0 < n) (a0 : 0 ≤ i) (a1 : i < n) (b0 : 0 ≤ j) (b1 : j < n) (c0 : 0 ≤ k) (c1 : k < n) (h : shifts n (24*j) 0 ∧ shifts n (24*(k+i)) 0) : covered n i j k := by
  obtain ⟨⟨r,ra,rb,er⟩,⟨t,ta,tb,et⟩⟩:=h
  interval_cases r <;> interval_cases t
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · refine ⟨⟨8,by decide⟩,?_⟩
    change 12*j=(0)*i+(0)*n ∧ 12*k=(-12)*i+(0)*n
    constructor <;> omega
  · refine ⟨⟨9,by decide⟩,?_⟩
    change 12*j=(0)*i+(0)*n ∧ 12*k=(-12)*i+(6)*n
    constructor <;> omega
  · refine ⟨⟨10,by decide⟩,?_⟩
    change 12*j=(0)*i+(0)*n ∧ 12*k=(-12)*i+(12)*n
    constructor <;> omega
  · refine ⟨⟨11,by decide⟩,?_⟩
    change 12*j=(0)*i+(0)*n ∧ 12*k=(-12)*i+(18)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · refine ⟨⟨12,by decide⟩,?_⟩
    change 12*j=(0)*i+(6)*n ∧ 12*k=(-12)*i+(0)*n
    constructor <;> omega
  · refine ⟨⟨13,by decide⟩,?_⟩
    change 12*j=(0)*i+(6)*n ∧ 12*k=(-12)*i+(6)*n
    constructor <;> omega
  · refine ⟨⟨14,by decide⟩,?_⟩
    change 12*j=(0)*i+(6)*n ∧ 12*k=(-12)*i+(12)*n
    constructor <;> omega
  · refine ⟨⟨15,by decide⟩,?_⟩
    change 12*j=(0)*i+(6)*n ∧ 12*k=(-12)*i+(18)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
end ThreeRays.Charts

namespace ThreeRays.Charts
theorem select2 (n i j k : ℤ) (hn : 0 < n) (a0 : 0 ≤ i) (a1 : i < n) (b0 : 0 ≤ j) (b1 : j < n) (c0 : 0 ≤ k) (c1 : k < n) (h : shifts n (24*k) 0 ∧ shifts n (24*(i+j)) 0) : covered n i j k := by
  obtain ⟨⟨r,ra,rb,er⟩,⟨t,ta,tb,et⟩⟩:=h
  interval_cases r <;> interval_cases t
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · refine ⟨⟨0,by decide⟩,?_⟩
    change 12*j=(-12)*i+(0)*n ∧ 12*k=(0)*i+(0)*n
    constructor <;> omega
  · refine ⟨⟨2,by decide⟩,?_⟩
    change 12*j=(-12)*i+(6)*n ∧ 12*k=(0)*i+(0)*n
    constructor <;> omega
  · refine ⟨⟨4,by decide⟩,?_⟩
    change 12*j=(-12)*i+(12)*n ∧ 12*k=(0)*i+(0)*n
    constructor <;> omega
  · refine ⟨⟨6,by decide⟩,?_⟩
    change 12*j=(-12)*i+(18)*n ∧ 12*k=(0)*i+(0)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · refine ⟨⟨1,by decide⟩,?_⟩
    change 12*j=(-12)*i+(0)*n ∧ 12*k=(0)*i+(6)*n
    constructor <;> omega
  · refine ⟨⟨3,by decide⟩,?_⟩
    change 12*j=(-12)*i+(6)*n ∧ 12*k=(0)*i+(6)*n
    constructor <;> omega
  · refine ⟨⟨5,by decide⟩,?_⟩
    change 12*j=(-12)*i+(12)*n ∧ 12*k=(0)*i+(6)*n
    constructor <;> omega
  · refine ⟨⟨7,by decide⟩,?_⟩
    change 12*j=(-12)*i+(18)*n ∧ 12*k=(0)*i+(6)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
end ThreeRays.Charts

namespace ThreeRays.Charts
theorem select3 (n i j k : ℤ) (hn : 0 < n) (a0 : 0 ≤ i) (a1 : i < n) (b0 : 0 ≤ j) (b1 : j < n) (c0 : 0 ≤ k) (c1 : k < n) (h : shifts n (24*i) (24*j+6*n) ∧ shifts n (24*k) (24*(i+j))) : covered n i j k := by
  obtain ⟨⟨r,ra,rb,er⟩,⟨t,ta,tb,et⟩⟩:=h
  interval_cases r <;> interval_cases t
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · refine ⟨⟨61,by decide⟩,?_⟩
    change 12*j=(12)*i+(9)*n ∧ 12*k=(24)*i+(-3)*n
    constructor <;> omega
  · refine ⟨⟨62,by decide⟩,?_⟩
    change 12*j=(12)*i+(9)*n ∧ 12*k=(24)*i+(3)*n
    constructor <;> omega
  · refine ⟨⟨63,by decide⟩,?_⟩
    change 12*j=(12)*i+(9)*n ∧ 12*k=(24)*i+(9)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · refine ⟨⟨56,by decide⟩,?_⟩
    change 12*j=(12)*i+(3)*n ∧ 12*k=(24)*i+(-15)*n
    constructor <;> omega
  · refine ⟨⟨57,by decide⟩,?_⟩
    change 12*j=(12)*i+(3)*n ∧ 12*k=(24)*i+(-9)*n
    constructor <;> omega
  · refine ⟨⟨58,by decide⟩,?_⟩
    change 12*j=(12)*i+(3)*n ∧ 12*k=(24)*i+(-3)*n
    constructor <;> omega
  · refine ⟨⟨59,by decide⟩,?_⟩
    change 12*j=(12)*i+(3)*n ∧ 12*k=(24)*i+(3)*n
    constructor <;> omega
  · refine ⟨⟨60,by decide⟩,?_⟩
    change 12*j=(12)*i+(3)*n ∧ 12*k=(24)*i+(9)*n
    constructor <;> omega
  · omega
  · omega
  · refine ⟨⟨51,by decide⟩,?_⟩
    change 12*j=(12)*i+(-3)*n ∧ 12*k=(24)*i+(-21)*n
    constructor <;> omega
  · refine ⟨⟨52,by decide⟩,?_⟩
    change 12*j=(12)*i+(-3)*n ∧ 12*k=(24)*i+(-15)*n
    constructor <;> omega
  · refine ⟨⟨53,by decide⟩,?_⟩
    change 12*j=(12)*i+(-3)*n ∧ 12*k=(24)*i+(-9)*n
    constructor <;> omega
  · refine ⟨⟨54,by decide⟩,?_⟩
    change 12*j=(12)*i+(-3)*n ∧ 12*k=(24)*i+(-3)*n
    constructor <;> omega
  · refine ⟨⟨55,by decide⟩,?_⟩
    change 12*j=(12)*i+(-3)*n ∧ 12*k=(24)*i+(3)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · refine ⟨⟨48,by decide⟩,?_⟩
    change 12*j=(12)*i+(-9)*n ∧ 12*k=(24)*i+(-21)*n
    constructor <;> omega
  · refine ⟨⟨49,by decide⟩,?_⟩
    change 12*j=(12)*i+(-9)*n ∧ 12*k=(24)*i+(-15)*n
    constructor <;> omega
  · refine ⟨⟨50,by decide⟩,?_⟩
    change 12*j=(12)*i+(-9)*n ∧ 12*k=(24)*i+(-9)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
end ThreeRays.Charts

namespace ThreeRays.Charts
theorem select4 (n i j k : ℤ) (hn : 0 < n) (a0 : 0 ≤ i) (a1 : i < n) (b0 : 0 ≤ j) (b1 : j < n) (c0 : 0 ≤ k) (c1 : k < n) (h : shifts n (24*j) (24*k+6*n) ∧ shifts n (24*i) (24*(j+k))) : covered n i j k := by
  obtain ⟨⟨r,ra,rb,er⟩,⟨t,ta,tb,et⟩⟩:=h
  interval_cases r <;> interval_cases t
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · refine ⟨⟨106,by decide⟩,?_⟩
    change 12*i=(24)*j+(-3)*n ∧ 12*k=(12)*j+(9)*n
    constructor <;> omega
  · refine ⟨⟨109,by decide⟩,?_⟩
    change 12*i=(24)*j+(3)*n ∧ 12*k=(12)*j+(9)*n
    constructor <;> omega
  · refine ⟨⟨111,by decide⟩,?_⟩
    change 12*i=(24)*j+(9)*n ∧ 12*k=(12)*j+(9)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · refine ⟨⟨100,by decide⟩,?_⟩
    change 12*i=(24)*j+(-15)*n ∧ 12*k=(12)*j+(3)*n
    constructor <;> omega
  · refine ⟨⟨103,by decide⟩,?_⟩
    change 12*i=(24)*j+(-9)*n ∧ 12*k=(12)*j+(3)*n
    constructor <;> omega
  · refine ⟨⟨105,by decide⟩,?_⟩
    change 12*i=(24)*j+(-3)*n ∧ 12*k=(12)*j+(3)*n
    constructor <;> omega
  · refine ⟨⟨108,by decide⟩,?_⟩
    change 12*i=(24)*j+(3)*n ∧ 12*k=(12)*j+(3)*n
    constructor <;> omega
  · refine ⟨⟨110,by decide⟩,?_⟩
    change 12*i=(24)*j+(9)*n ∧ 12*k=(12)*j+(3)*n
    constructor <;> omega
  · omega
  · omega
  · refine ⟨⟨97,by decide⟩,?_⟩
    change 12*i=(24)*j+(-21)*n ∧ 12*k=(12)*j+(-3)*n
    constructor <;> omega
  · refine ⟨⟨99,by decide⟩,?_⟩
    change 12*i=(24)*j+(-15)*n ∧ 12*k=(12)*j+(-3)*n
    constructor <;> omega
  · refine ⟨⟨102,by decide⟩,?_⟩
    change 12*i=(24)*j+(-9)*n ∧ 12*k=(12)*j+(-3)*n
    constructor <;> omega
  · refine ⟨⟨104,by decide⟩,?_⟩
    change 12*i=(24)*j+(-3)*n ∧ 12*k=(12)*j+(-3)*n
    constructor <;> omega
  · refine ⟨⟨107,by decide⟩,?_⟩
    change 12*i=(24)*j+(3)*n ∧ 12*k=(12)*j+(-3)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · refine ⟨⟨96,by decide⟩,?_⟩
    change 12*i=(24)*j+(-21)*n ∧ 12*k=(12)*j+(-9)*n
    constructor <;> omega
  · refine ⟨⟨98,by decide⟩,?_⟩
    change 12*i=(24)*j+(-15)*n ∧ 12*k=(12)*j+(-9)*n
    constructor <;> omega
  · refine ⟨⟨101,by decide⟩,?_⟩
    change 12*i=(24)*j+(-9)*n ∧ 12*k=(12)*j+(-9)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
end ThreeRays.Charts

namespace ThreeRays.Charts
theorem select5 (n i j k : ℤ) (hn : 0 < n) (a0 : 0 ≤ i) (a1 : i < n) (b0 : 0 ≤ j) (b1 : j < n) (c0 : 0 ≤ k) (c1 : k < n) (h : shifts n (24*k) (24*i+6*n) ∧ shifts n (24*j) (24*(k+i))) : covered n i j k := by
  obtain ⟨⟨r,ra,rb,er⟩,⟨t,ta,tb,et⟩⟩:=h
  interval_cases r <;> interval_cases t
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · refine ⟨⟨64,by decide⟩,?_⟩
    change 12*j=(24)*i+(-21)*n ∧ 12*k=(12)*i+(-9)*n
    constructor <;> omega
  · refine ⟨⟨66,by decide⟩,?_⟩
    change 12*j=(24)*i+(-15)*n ∧ 12*k=(12)*i+(-9)*n
    constructor <;> omega
  · refine ⟨⟨69,by decide⟩,?_⟩
    change 12*j=(24)*i+(-9)*n ∧ 12*k=(12)*i+(-9)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · refine ⟨⟨65,by decide⟩,?_⟩
    change 12*j=(24)*i+(-21)*n ∧ 12*k=(12)*i+(-3)*n
    constructor <;> omega
  · refine ⟨⟨67,by decide⟩,?_⟩
    change 12*j=(24)*i+(-15)*n ∧ 12*k=(12)*i+(-3)*n
    constructor <;> omega
  · refine ⟨⟨70,by decide⟩,?_⟩
    change 12*j=(24)*i+(-9)*n ∧ 12*k=(12)*i+(-3)*n
    constructor <;> omega
  · refine ⟨⟨72,by decide⟩,?_⟩
    change 12*j=(24)*i+(-3)*n ∧ 12*k=(12)*i+(-3)*n
    constructor <;> omega
  · refine ⟨⟨75,by decide⟩,?_⟩
    change 12*j=(24)*i+(3)*n ∧ 12*k=(12)*i+(-3)*n
    constructor <;> omega
  · omega
  · omega
  · refine ⟨⟨68,by decide⟩,?_⟩
    change 12*j=(24)*i+(-15)*n ∧ 12*k=(12)*i+(3)*n
    constructor <;> omega
  · refine ⟨⟨71,by decide⟩,?_⟩
    change 12*j=(24)*i+(-9)*n ∧ 12*k=(12)*i+(3)*n
    constructor <;> omega
  · refine ⟨⟨73,by decide⟩,?_⟩
    change 12*j=(24)*i+(-3)*n ∧ 12*k=(12)*i+(3)*n
    constructor <;> omega
  · refine ⟨⟨76,by decide⟩,?_⟩
    change 12*j=(24)*i+(3)*n ∧ 12*k=(12)*i+(3)*n
    constructor <;> omega
  · refine ⟨⟨78,by decide⟩,?_⟩
    change 12*j=(24)*i+(9)*n ∧ 12*k=(12)*i+(3)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · refine ⟨⟨74,by decide⟩,?_⟩
    change 12*j=(24)*i+(-3)*n ∧ 12*k=(12)*i+(9)*n
    constructor <;> omega
  · refine ⟨⟨77,by decide⟩,?_⟩
    change 12*j=(24)*i+(3)*n ∧ 12*k=(12)*i+(9)*n
    constructor <;> omega
  · refine ⟨⟨79,by decide⟩,?_⟩
    change 12*j=(24)*i+(9)*n ∧ 12*k=(12)*i+(9)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
end ThreeRays.Charts

namespace ThreeRays.Charts
theorem select6 (n i j k : ℤ) (hn : 0 < n) (a0 : 0 ≤ i) (a1 : i < n) (b0 : 0 ≤ j) (b1 : j < n) (c0 : 0 ≤ k) (c1 : k < n) (h : shifts n (24*j) (24*i+4*n) ∧ shifts n (24*k) (24*i+8*n)) : covered n i j k := by
  obtain ⟨⟨r,ra,rb,er⟩,⟨t,ta,tb,et⟩⟩:=h
  interval_cases r <;> interval_cases t
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · refine ⟨⟨24,by decide⟩,?_⟩
    change 12*j=(12)*i+(-10)*n ∧ 12*k=(12)*i+(-8)*n
    constructor <;> omega
  · refine ⟨⟨25,by decide⟩,?_⟩
    change 12*j=(12)*i+(-10)*n ∧ 12*k=(12)*i+(-2)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · refine ⟨⟨29,by decide⟩,?_⟩
    change 12*j=(12)*i+(-4)*n ∧ 12*k=(12)*i+(-8)*n
    constructor <;> omega
  · refine ⟨⟨30,by decide⟩,?_⟩
    change 12*j=(12)*i+(-4)*n ∧ 12*k=(12)*i+(-2)*n
    constructor <;> omega
  · refine ⟨⟨31,by decide⟩,?_⟩
    change 12*j=(12)*i+(-4)*n ∧ 12*k=(12)*i+(4)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · omega
  · refine ⟨⟨36,by decide⟩,?_⟩
    change 12*j=(12)*i+(2)*n ∧ 12*k=(12)*i+(-8)*n
    constructor <;> omega
  · refine ⟨⟨37,by decide⟩,?_⟩
    change 12*j=(12)*i+(2)*n ∧ 12*k=(12)*i+(-2)*n
    constructor <;> omega
  · refine ⟨⟨38,by decide⟩,?_⟩
    change 12*j=(12)*i+(2)*n ∧ 12*k=(12)*i+(4)*n
    constructor <;> omega
  · refine ⟨⟨39,by decide⟩,?_⟩
    change 12*j=(12)*i+(2)*n ∧ 12*k=(12)*i+(10)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · omega
  · refine ⟨⟨43,by decide⟩,?_⟩
    change 12*j=(12)*i+(8)*n ∧ 12*k=(12)*i+(-2)*n
    constructor <;> omega
  · refine ⟨⟨44,by decide⟩,?_⟩
    change 12*j=(12)*i+(8)*n ∧ 12*k=(12)*i+(4)*n
    constructor <;> omega
  · refine ⟨⟨45,by decide⟩,?_⟩
    change 12*j=(12)*i+(8)*n ∧ 12*k=(12)*i+(10)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
end ThreeRays.Charts

namespace ThreeRays.Charts
theorem select7 (n i j k : ℤ) (hn : 0 < n) (a0 : 0 ≤ i) (a1 : i < n) (b0 : 0 ≤ j) (b1 : j < n) (c0 : 0 ≤ k) (c1 : k < n) (h : shifts n (24*k) (24*i+4*n) ∧ shifts n (24*j) (24*i+8*n)) : covered n i j k := by
  obtain ⟨⟨r,ra,rb,er⟩,⟨t,ta,tb,et⟩⟩:=h
  interval_cases r <;> interval_cases t
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · refine ⟨⟨26,by decide⟩,?_⟩
    change 12*j=(12)*i+(-8)*n ∧ 12*k=(12)*i+(-10)*n
    constructor <;> omega
  · refine ⟨⟨32,by decide⟩,?_⟩
    change 12*j=(12)*i+(-2)*n ∧ 12*k=(12)*i+(-10)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · refine ⟨⟨27,by decide⟩,?_⟩
    change 12*j=(12)*i+(-8)*n ∧ 12*k=(12)*i+(-4)*n
    constructor <;> omega
  · refine ⟨⟨33,by decide⟩,?_⟩
    change 12*j=(12)*i+(-2)*n ∧ 12*k=(12)*i+(-4)*n
    constructor <;> omega
  · refine ⟨⟨40,by decide⟩,?_⟩
    change 12*j=(12)*i+(4)*n ∧ 12*k=(12)*i+(-4)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · omega
  · refine ⟨⟨28,by decide⟩,?_⟩
    change 12*j=(12)*i+(-8)*n ∧ 12*k=(12)*i+(2)*n
    constructor <;> omega
  · refine ⟨⟨34,by decide⟩,?_⟩
    change 12*j=(12)*i+(-2)*n ∧ 12*k=(12)*i+(2)*n
    constructor <;> omega
  · refine ⟨⟨41,by decide⟩,?_⟩
    change 12*j=(12)*i+(4)*n ∧ 12*k=(12)*i+(2)*n
    constructor <;> omega
  · refine ⟨⟨46,by decide⟩,?_⟩
    change 12*j=(12)*i+(10)*n ∧ 12*k=(12)*i+(2)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · omega
  · refine ⟨⟨35,by decide⟩,?_⟩
    change 12*j=(12)*i+(-2)*n ∧ 12*k=(12)*i+(8)*n
    constructor <;> omega
  · refine ⟨⟨42,by decide⟩,?_⟩
    change 12*j=(12)*i+(4)*n ∧ 12*k=(12)*i+(8)*n
    constructor <;> omega
  · refine ⟨⟨47,by decide⟩,?_⟩
    change 12*j=(12)*i+(10)*n ∧ 12*k=(12)*i+(8)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
end ThreeRays.Charts

namespace ThreeRays.Charts
theorem select8 (n i j k : ℤ) (hn : 0 < n) (a0 : 0 ≤ i) (a1 : i < n) (b0 : 0 ≤ j) (b1 : j < n) (c0 : 0 ≤ k) (c1 : k < n) (h : shifts n (24*i) (2*n) ∧ shifts n (24*j) (10*n)) : covered n i j k := by
  obtain ⟨⟨r,ra,rb,er⟩,⟨t,ta,tb,et⟩⟩:=h
  interval_cases r <;> interval_cases t
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · refine ⟨⟨112,by decide⟩,?_⟩
    change 12*i=(0)*k+(1)*n ∧ 12*j=(0)*k+(5)*n
    constructor <;> omega
  · refine ⟨⟨113,by decide⟩,?_⟩
    change 12*i=(0)*k+(1)*n ∧ 12*j=(0)*k+(11)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · refine ⟨⟨116,by decide⟩,?_⟩
    change 12*i=(0)*k+(7)*n ∧ 12*j=(0)*k+(5)*n
    constructor <;> omega
  · refine ⟨⟨117,by decide⟩,?_⟩
    change 12*i=(0)*k+(7)*n ∧ 12*j=(0)*k+(11)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
end ThreeRays.Charts

namespace ThreeRays.Charts
theorem select9 (n i j k : ℤ) (hn : 0 < n) (a0 : 0 ≤ i) (a1 : i < n) (b0 : 0 ≤ j) (b1 : j < n) (c0 : 0 ≤ k) (c1 : k < n) (h : shifts n (24*j) (2*n) ∧ shifts n (24*i) (10*n)) : covered n i j k := by
  obtain ⟨⟨r,ra,rb,er⟩,⟨t,ta,tb,et⟩⟩:=h
  interval_cases r <;> interval_cases t
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · refine ⟨⟨114,by decide⟩,?_⟩
    change 12*i=(0)*k+(5)*n ∧ 12*j=(0)*k+(1)*n
    constructor <;> omega
  · refine ⟨⟨118,by decide⟩,?_⟩
    change 12*i=(0)*k+(11)*n ∧ 12*j=(0)*k+(1)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · refine ⟨⟨115,by decide⟩,?_⟩
    change 12*i=(0)*k+(5)*n ∧ 12*j=(0)*k+(7)*n
    constructor <;> omega
  · refine ⟨⟨119,by decide⟩,?_⟩
    change 12*i=(0)*k+(11)*n ∧ 12*j=(0)*k+(7)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
end ThreeRays.Charts

namespace ThreeRays.Charts
theorem select10 (n i j k : ℤ) (hn : 0 < n) (a0 : 0 ≤ i) (a1 : i < n) (b0 : 0 ≤ j) (b1 : j < n) (c0 : 0 ≤ k) (c1 : k < n) (h : shifts n (24*j) (2*n) ∧ shifts n (24*k) (10*n)) : covered n i j k := by
  obtain ⟨⟨r,ra,rb,er⟩,⟨t,ta,tb,et⟩⟩:=h
  interval_cases r <;> interval_cases t
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · refine ⟨⟨16,by decide⟩,?_⟩
    change 12*j=(0)*i+(1)*n ∧ 12*k=(0)*i+(5)*n
    constructor <;> omega
  · refine ⟨⟨17,by decide⟩,?_⟩
    change 12*j=(0)*i+(1)*n ∧ 12*k=(0)*i+(11)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · refine ⟨⟨20,by decide⟩,?_⟩
    change 12*j=(0)*i+(7)*n ∧ 12*k=(0)*i+(5)*n
    constructor <;> omega
  · refine ⟨⟨21,by decide⟩,?_⟩
    change 12*j=(0)*i+(7)*n ∧ 12*k=(0)*i+(11)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
end ThreeRays.Charts

namespace ThreeRays.Charts
theorem select11 (n i j k : ℤ) (hn : 0 < n) (a0 : 0 ≤ i) (a1 : i < n) (b0 : 0 ≤ j) (b1 : j < n) (c0 : 0 ≤ k) (c1 : k < n) (h : shifts n (24*k) (2*n) ∧ shifts n (24*j) (10*n)) : covered n i j k := by
  obtain ⟨⟨r,ra,rb,er⟩,⟨t,ta,tb,et⟩⟩:=h
  interval_cases r <;> interval_cases t
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · refine ⟨⟨18,by decide⟩,?_⟩
    change 12*j=(0)*i+(5)*n ∧ 12*k=(0)*i+(1)*n
    constructor <;> omega
  · refine ⟨⟨22,by decide⟩,?_⟩
    change 12*j=(0)*i+(11)*n ∧ 12*k=(0)*i+(1)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · refine ⟨⟨19,by decide⟩,?_⟩
    change 12*j=(0)*i+(5)*n ∧ 12*k=(0)*i+(7)*n
    constructor <;> omega
  · refine ⟨⟨23,by decide⟩,?_⟩
    change 12*j=(0)*i+(11)*n ∧ 12*k=(0)*i+(7)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
end ThreeRays.Charts

namespace ThreeRays.Charts
theorem select12 (n i j k : ℤ) (hn : 0 < n) (a0 : 0 ≤ i) (a1 : i < n) (b0 : 0 ≤ j) (b1 : j < n) (c0 : 0 ≤ k) (c1 : k < n) (h : shifts n (24*k) (2*n) ∧ shifts n (24*i) (10*n)) : covered n i j k := by
  obtain ⟨⟨r,ra,rb,er⟩,⟨t,ta,tb,et⟩⟩:=h
  interval_cases r <;> interval_cases t
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · refine ⟨⟨90,by decide⟩,?_⟩
    change 12*i=(0)*j+(5)*n ∧ 12*k=(0)*j+(1)*n
    constructor <;> omega
  · refine ⟨⟨94,by decide⟩,?_⟩
    change 12*i=(0)*j+(11)*n ∧ 12*k=(0)*j+(1)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · refine ⟨⟨91,by decide⟩,?_⟩
    change 12*i=(0)*j+(5)*n ∧ 12*k=(0)*j+(7)*n
    constructor <;> omega
  · refine ⟨⟨95,by decide⟩,?_⟩
    change 12*i=(0)*j+(11)*n ∧ 12*k=(0)*j+(7)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
end ThreeRays.Charts

namespace ThreeRays.Charts
theorem select13 (n i j k : ℤ) (hn : 0 < n) (a0 : 0 ≤ i) (a1 : i < n) (b0 : 0 ≤ j) (b1 : j < n) (c0 : 0 ≤ k) (c1 : k < n) (h : shifts n (24*i) (2*n) ∧ shifts n (24*k) (10*n)) : covered n i j k := by
  obtain ⟨⟨r,ra,rb,er⟩,⟨t,ta,tb,et⟩⟩:=h
  interval_cases r <;> interval_cases t
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · refine ⟨⟨88,by decide⟩,?_⟩
    change 12*i=(0)*j+(1)*n ∧ 12*k=(0)*j+(5)*n
    constructor <;> omega
  · refine ⟨⟨89,by decide⟩,?_⟩
    change 12*i=(0)*j+(1)*n ∧ 12*k=(0)*j+(11)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · refine ⟨⟨92,by decide⟩,?_⟩
    change 12*i=(0)*j+(7)*n ∧ 12*k=(0)*j+(5)*n
    constructor <;> omega
  · refine ⟨⟨93,by decide⟩,?_⟩
    change 12*i=(0)*j+(7)*n ∧ 12*k=(0)*j+(11)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
end ThreeRays.Charts

namespace ThreeRays.Charts
private lemma put0 (n i j k : ℤ) (h : shifts n (24*i) 0 ∧ shifts n (24*(j+k)) 0) : rawCharts n i j k := Or.inl (Or.inl (h))
private lemma put1 (n i j k : ℤ) (h : shifts n (24*j) 0 ∧ shifts n (24*(k+i)) 0) : rawCharts n i j k := Or.inl (Or.inr (Or.inl (h)))
private lemma put2 (n i j k : ℤ) (h : shifts n (24*k) 0 ∧ shifts n (24*(i+j)) 0) : rawCharts n i j k := Or.inl (Or.inr (Or.inr (h)))
private lemma put3 (n i j k : ℤ) (h : shifts n (24*i) (24*j+6*n) ∧ shifts n (24*k) (24*(i+j))) : rawCharts n i j k := Or.inr (Or.inl (Or.inl (h)))
private lemma put4 (n i j k : ℤ) (h : shifts n (24*j) (24*k+6*n) ∧ shifts n (24*i) (24*(j+k))) : rawCharts n i j k := Or.inr (Or.inl (Or.inr (Or.inl (h))))
private lemma put5 (n i j k : ℤ) (h : shifts n (24*k) (24*i+6*n) ∧ shifts n (24*j) (24*(k+i))) : rawCharts n i j k := Or.inr (Or.inl (Or.inr (Or.inr (h))))
private lemma put6 (n i j k : ℤ) (h : shifts n (24*j) (24*i+4*n) ∧ shifts n (24*k) (24*i+8*n)) : rawCharts n i j k := Or.inr (Or.inr (Or.inl (Or.inl (h))))
private lemma put7 (n i j k : ℤ) (h : shifts n (24*k) (24*i+4*n) ∧ shifts n (24*j) (24*i+8*n)) : rawCharts n i j k := Or.inr (Or.inr (Or.inl (Or.inr (h))))
private lemma put8 (n i j k : ℤ) (h : shifts n (24*i) (2*n) ∧ shifts n (24*j) (10*n)) : rawCharts n i j k := Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (h)))))
private lemma put9 (n i j k : ℤ) (h : shifts n (24*j) (2*n) ∧ shifts n (24*i) (10*n)) : rawCharts n i j k := Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (h)))))
private lemma put10 (n i j k : ℤ) (h : shifts n (24*j) (2*n) ∧ shifts n (24*k) (10*n)) : rawCharts n i j k := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (h))))))
private lemma put11 (n i j k : ℤ) (h : shifts n (24*k) (2*n) ∧ shifts n (24*j) (10*n)) : rawCharts n i j k := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (h))))))
private lemma put12 (n i j k : ℤ) (h : shifts n (24*k) (2*n) ∧ shifts n (24*i) (10*n)) : rawCharts n i j k := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h))))))
private lemma put13 (n i j k : ℤ) (h : shifts n (24*i) (2*n) ∧ shifts n (24*k) (10*n)) : rawCharts n i j k := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h))))))
theorem chart_sound (n i j k : ℤ) (h : covered n i j k) : rawCharts n i j k := by
  obtain ⟨⟨l,hl⟩,h⟩:=h
  interval_cases l
  · change 12*j=(-12)*i+(0)*n ∧ 12*k=(0)*i+(0)*n at h
    obtain ⟨a,b⟩:=h
    apply put2
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(-12)*i+(0)*n ∧ 12*k=(0)*i+(6)*n at h
    obtain ⟨a,b⟩:=h
    apply put2
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(-12)*i+(6)*n ∧ 12*k=(0)*i+(0)*n at h
    obtain ⟨a,b⟩:=h
    apply put2
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(-12)*i+(6)*n ∧ 12*k=(0)*i+(6)*n at h
    obtain ⟨a,b⟩:=h
    apply put2
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(-12)*i+(12)*n ∧ 12*k=(0)*i+(0)*n at h
    obtain ⟨a,b⟩:=h
    apply put2
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨2,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(-12)*i+(12)*n ∧ 12*k=(0)*i+(6)*n at h
    obtain ⟨a,b⟩:=h
    apply put2
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨2,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(-12)*i+(18)*n ∧ 12*k=(0)*i+(0)*n at h
    obtain ⟨a,b⟩:=h
    apply put2
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨3,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(-12)*i+(18)*n ∧ 12*k=(0)*i+(6)*n at h
    obtain ⟨a,b⟩:=h
    apply put2
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨3,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(0)*i+(0)*n ∧ 12*k=(-12)*i+(0)*n at h
    obtain ⟨a,b⟩:=h
    apply put1
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(0)*i+(0)*n ∧ 12*k=(-12)*i+(6)*n at h
    obtain ⟨a,b⟩:=h
    apply put1
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(0)*i+(0)*n ∧ 12*k=(-12)*i+(12)*n at h
    obtain ⟨a,b⟩:=h
    apply put1
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨2,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(0)*i+(0)*n ∧ 12*k=(-12)*i+(18)*n at h
    obtain ⟨a,b⟩:=h
    apply put1
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨3,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(0)*i+(6)*n ∧ 12*k=(-12)*i+(0)*n at h
    obtain ⟨a,b⟩:=h
    apply put1
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(0)*i+(6)*n ∧ 12*k=(-12)*i+(6)*n at h
    obtain ⟨a,b⟩:=h
    apply put1
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(0)*i+(6)*n ∧ 12*k=(-12)*i+(12)*n at h
    obtain ⟨a,b⟩:=h
    apply put1
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨2,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(0)*i+(6)*n ∧ 12*k=(-12)*i+(18)*n at h
    obtain ⟨a,b⟩:=h
    apply put1
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨3,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(0)*i+(1)*n ∧ 12*k=(0)*i+(5)*n at h
    obtain ⟨a,b⟩:=h
    apply put10
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(0)*i+(1)*n ∧ 12*k=(0)*i+(11)*n at h
    obtain ⟨a,b⟩:=h
    apply put10
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(0)*i+(5)*n ∧ 12*k=(0)*i+(1)*n at h
    obtain ⟨a,b⟩:=h
    apply put11
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(0)*i+(5)*n ∧ 12*k=(0)*i+(7)*n at h
    obtain ⟨a,b⟩:=h
    apply put11
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(0)*i+(7)*n ∧ 12*k=(0)*i+(5)*n at h
    obtain ⟨a,b⟩:=h
    apply put10
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(0)*i+(7)*n ∧ 12*k=(0)*i+(11)*n at h
    obtain ⟨a,b⟩:=h
    apply put10
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(0)*i+(11)*n ∧ 12*k=(0)*i+(1)*n at h
    obtain ⟨a,b⟩:=h
    apply put11
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(0)*i+(11)*n ∧ 12*k=(0)*i+(7)*n at h
    obtain ⟨a,b⟩:=h
    apply put11
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(-10)*n ∧ 12*k=(12)*i+(-8)*n at h
    obtain ⟨a,b⟩:=h
    apply put6
    refine ⟨⟨-2,by decide,by decide,?_⟩,⟨-2,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(-10)*n ∧ 12*k=(12)*i+(-2)*n at h
    obtain ⟨a,b⟩:=h
    apply put6
    refine ⟨⟨-2,by decide,by decide,?_⟩,⟨-1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(-8)*n ∧ 12*k=(12)*i+(-10)*n at h
    obtain ⟨a,b⟩:=h
    apply put7
    refine ⟨⟨-2,by decide,by decide,?_⟩,⟨-2,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(-8)*n ∧ 12*k=(12)*i+(-4)*n at h
    obtain ⟨a,b⟩:=h
    apply put7
    refine ⟨⟨-1,by decide,by decide,?_⟩,⟨-2,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(-8)*n ∧ 12*k=(12)*i+(2)*n at h
    obtain ⟨a,b⟩:=h
    apply put7
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨-2,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(-4)*n ∧ 12*k=(12)*i+(-8)*n at h
    obtain ⟨a,b⟩:=h
    apply put6
    refine ⟨⟨-1,by decide,by decide,?_⟩,⟨-2,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(-4)*n ∧ 12*k=(12)*i+(-2)*n at h
    obtain ⟨a,b⟩:=h
    apply put6
    refine ⟨⟨-1,by decide,by decide,?_⟩,⟨-1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(-4)*n ∧ 12*k=(12)*i+(4)*n at h
    obtain ⟨a,b⟩:=h
    apply put6
    refine ⟨⟨-1,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(-2)*n ∧ 12*k=(12)*i+(-10)*n at h
    obtain ⟨a,b⟩:=h
    apply put7
    refine ⟨⟨-2,by decide,by decide,?_⟩,⟨-1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(-2)*n ∧ 12*k=(12)*i+(-4)*n at h
    obtain ⟨a,b⟩:=h
    apply put7
    refine ⟨⟨-1,by decide,by decide,?_⟩,⟨-1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(-2)*n ∧ 12*k=(12)*i+(2)*n at h
    obtain ⟨a,b⟩:=h
    apply put7
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨-1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(-2)*n ∧ 12*k=(12)*i+(8)*n at h
    obtain ⟨a,b⟩:=h
    apply put7
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨-1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(2)*n ∧ 12*k=(12)*i+(-8)*n at h
    obtain ⟨a,b⟩:=h
    apply put6
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨-2,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(2)*n ∧ 12*k=(12)*i+(-2)*n at h
    obtain ⟨a,b⟩:=h
    apply put6
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨-1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(2)*n ∧ 12*k=(12)*i+(4)*n at h
    obtain ⟨a,b⟩:=h
    apply put6
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(2)*n ∧ 12*k=(12)*i+(10)*n at h
    obtain ⟨a,b⟩:=h
    apply put6
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(4)*n ∧ 12*k=(12)*i+(-4)*n at h
    obtain ⟨a,b⟩:=h
    apply put7
    refine ⟨⟨-1,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(4)*n ∧ 12*k=(12)*i+(2)*n at h
    obtain ⟨a,b⟩:=h
    apply put7
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(4)*n ∧ 12*k=(12)*i+(8)*n at h
    obtain ⟨a,b⟩:=h
    apply put7
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(8)*n ∧ 12*k=(12)*i+(-2)*n at h
    obtain ⟨a,b⟩:=h
    apply put6
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨-1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(8)*n ∧ 12*k=(12)*i+(4)*n at h
    obtain ⟨a,b⟩:=h
    apply put6
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(8)*n ∧ 12*k=(12)*i+(10)*n at h
    obtain ⟨a,b⟩:=h
    apply put6
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(10)*n ∧ 12*k=(12)*i+(2)*n at h
    obtain ⟨a,b⟩:=h
    apply put7
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(10)*n ∧ 12*k=(12)*i+(8)*n at h
    obtain ⟨a,b⟩:=h
    apply put7
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(-9)*n ∧ 12*k=(24)*i+(-21)*n at h
    obtain ⟨a,b⟩:=h
    apply put3
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨-2,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(-9)*n ∧ 12*k=(24)*i+(-15)*n at h
    obtain ⟨a,b⟩:=h
    apply put3
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨-1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(-9)*n ∧ 12*k=(24)*i+(-9)*n at h
    obtain ⟨a,b⟩:=h
    apply put3
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(-3)*n ∧ 12*k=(24)*i+(-21)*n at h
    obtain ⟨a,b⟩:=h
    apply put3
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨-3,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(-3)*n ∧ 12*k=(24)*i+(-15)*n at h
    obtain ⟨a,b⟩:=h
    apply put3
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨-2,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(-3)*n ∧ 12*k=(24)*i+(-9)*n at h
    obtain ⟨a,b⟩:=h
    apply put3
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨-1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(-3)*n ∧ 12*k=(24)*i+(-3)*n at h
    obtain ⟨a,b⟩:=h
    apply put3
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(-3)*n ∧ 12*k=(24)*i+(3)*n at h
    obtain ⟨a,b⟩:=h
    apply put3
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(3)*n ∧ 12*k=(24)*i+(-15)*n at h
    obtain ⟨a,b⟩:=h
    apply put3
    refine ⟨⟨-1,by decide,by decide,?_⟩,⟨-3,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(3)*n ∧ 12*k=(24)*i+(-9)*n at h
    obtain ⟨a,b⟩:=h
    apply put3
    refine ⟨⟨-1,by decide,by decide,?_⟩,⟨-2,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(3)*n ∧ 12*k=(24)*i+(-3)*n at h
    obtain ⟨a,b⟩:=h
    apply put3
    refine ⟨⟨-1,by decide,by decide,?_⟩,⟨-1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(3)*n ∧ 12*k=(24)*i+(3)*n at h
    obtain ⟨a,b⟩:=h
    apply put3
    refine ⟨⟨-1,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(3)*n ∧ 12*k=(24)*i+(9)*n at h
    obtain ⟨a,b⟩:=h
    apply put3
    refine ⟨⟨-1,by decide,by decide,?_⟩,⟨1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(9)*n ∧ 12*k=(24)*i+(-3)*n at h
    obtain ⟨a,b⟩:=h
    apply put3
    refine ⟨⟨-2,by decide,by decide,?_⟩,⟨-2,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(9)*n ∧ 12*k=(24)*i+(3)*n at h
    obtain ⟨a,b⟩:=h
    apply put3
    refine ⟨⟨-2,by decide,by decide,?_⟩,⟨-1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(9)*n ∧ 12*k=(24)*i+(9)*n at h
    obtain ⟨a,b⟩:=h
    apply put3
    refine ⟨⟨-2,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(24)*i+(-21)*n ∧ 12*k=(12)*i+(-9)*n at h
    obtain ⟨a,b⟩:=h
    apply put5
    refine ⟨⟨-2,by decide,by decide,?_⟩,⟨-2,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(24)*i+(-21)*n ∧ 12*k=(12)*i+(-3)*n at h
    obtain ⟨a,b⟩:=h
    apply put5
    refine ⟨⟨-1,by decide,by decide,?_⟩,⟨-3,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(24)*i+(-15)*n ∧ 12*k=(12)*i+(-9)*n at h
    obtain ⟨a,b⟩:=h
    apply put5
    refine ⟨⟨-2,by decide,by decide,?_⟩,⟨-1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(24)*i+(-15)*n ∧ 12*k=(12)*i+(-3)*n at h
    obtain ⟨a,b⟩:=h
    apply put5
    refine ⟨⟨-1,by decide,by decide,?_⟩,⟨-2,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(24)*i+(-15)*n ∧ 12*k=(12)*i+(3)*n at h
    obtain ⟨a,b⟩:=h
    apply put5
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨-3,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(24)*i+(-9)*n ∧ 12*k=(12)*i+(-9)*n at h
    obtain ⟨a,b⟩:=h
    apply put5
    refine ⟨⟨-2,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(24)*i+(-9)*n ∧ 12*k=(12)*i+(-3)*n at h
    obtain ⟨a,b⟩:=h
    apply put5
    refine ⟨⟨-1,by decide,by decide,?_⟩,⟨-1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(24)*i+(-9)*n ∧ 12*k=(12)*i+(3)*n at h
    obtain ⟨a,b⟩:=h
    apply put5
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨-2,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(24)*i+(-3)*n ∧ 12*k=(12)*i+(-3)*n at h
    obtain ⟨a,b⟩:=h
    apply put5
    refine ⟨⟨-1,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(24)*i+(-3)*n ∧ 12*k=(12)*i+(3)*n at h
    obtain ⟨a,b⟩:=h
    apply put5
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨-1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(24)*i+(-3)*n ∧ 12*k=(12)*i+(9)*n at h
    obtain ⟨a,b⟩:=h
    apply put5
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨-2,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(24)*i+(3)*n ∧ 12*k=(12)*i+(-3)*n at h
    obtain ⟨a,b⟩:=h
    apply put5
    refine ⟨⟨-1,by decide,by decide,?_⟩,⟨1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(24)*i+(3)*n ∧ 12*k=(12)*i+(3)*n at h
    obtain ⟨a,b⟩:=h
    apply put5
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(24)*i+(3)*n ∧ 12*k=(12)*i+(9)*n at h
    obtain ⟨a,b⟩:=h
    apply put5
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨-1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(24)*i+(9)*n ∧ 12*k=(12)*i+(3)*n at h
    obtain ⟨a,b⟩:=h
    apply put5
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(24)*i+(9)*n ∧ 12*k=(12)*i+(9)*n at h
    obtain ⟨a,b⟩:=h
    apply put5
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(0)*j+(0)*n ∧ 12*k=(-12)*j+(0)*n at h
    obtain ⟨a,b⟩:=h
    apply put0
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(0)*j+(0)*n ∧ 12*k=(-12)*j+(6)*n at h
    obtain ⟨a,b⟩:=h
    apply put0
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(0)*j+(0)*n ∧ 12*k=(-12)*j+(12)*n at h
    obtain ⟨a,b⟩:=h
    apply put0
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨2,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(0)*j+(0)*n ∧ 12*k=(-12)*j+(18)*n at h
    obtain ⟨a,b⟩:=h
    apply put0
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨3,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(0)*j+(6)*n ∧ 12*k=(-12)*j+(0)*n at h
    obtain ⟨a,b⟩:=h
    apply put0
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(0)*j+(6)*n ∧ 12*k=(-12)*j+(6)*n at h
    obtain ⟨a,b⟩:=h
    apply put0
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(0)*j+(6)*n ∧ 12*k=(-12)*j+(12)*n at h
    obtain ⟨a,b⟩:=h
    apply put0
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨2,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(0)*j+(6)*n ∧ 12*k=(-12)*j+(18)*n at h
    obtain ⟨a,b⟩:=h
    apply put0
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨3,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(0)*j+(1)*n ∧ 12*k=(0)*j+(5)*n at h
    obtain ⟨a,b⟩:=h
    apply put13
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(0)*j+(1)*n ∧ 12*k=(0)*j+(11)*n at h
    obtain ⟨a,b⟩:=h
    apply put13
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(0)*j+(5)*n ∧ 12*k=(0)*j+(1)*n at h
    obtain ⟨a,b⟩:=h
    apply put12
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(0)*j+(5)*n ∧ 12*k=(0)*j+(7)*n at h
    obtain ⟨a,b⟩:=h
    apply put12
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(0)*j+(7)*n ∧ 12*k=(0)*j+(5)*n at h
    obtain ⟨a,b⟩:=h
    apply put13
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(0)*j+(7)*n ∧ 12*k=(0)*j+(11)*n at h
    obtain ⟨a,b⟩:=h
    apply put13
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(0)*j+(11)*n ∧ 12*k=(0)*j+(1)*n at h
    obtain ⟨a,b⟩:=h
    apply put12
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(0)*j+(11)*n ∧ 12*k=(0)*j+(7)*n at h
    obtain ⟨a,b⟩:=h
    apply put12
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(24)*j+(-21)*n ∧ 12*k=(12)*j+(-9)*n at h
    obtain ⟨a,b⟩:=h
    apply put4
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨-2,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(24)*j+(-21)*n ∧ 12*k=(12)*j+(-3)*n at h
    obtain ⟨a,b⟩:=h
    apply put4
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨-3,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(24)*j+(-15)*n ∧ 12*k=(12)*j+(-9)*n at h
    obtain ⟨a,b⟩:=h
    apply put4
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨-1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(24)*j+(-15)*n ∧ 12*k=(12)*j+(-3)*n at h
    obtain ⟨a,b⟩:=h
    apply put4
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨-2,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(24)*j+(-15)*n ∧ 12*k=(12)*j+(3)*n at h
    obtain ⟨a,b⟩:=h
    apply put4
    refine ⟨⟨-1,by decide,by decide,?_⟩,⟨-3,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(24)*j+(-9)*n ∧ 12*k=(12)*j+(-9)*n at h
    obtain ⟨a,b⟩:=h
    apply put4
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(24)*j+(-9)*n ∧ 12*k=(12)*j+(-3)*n at h
    obtain ⟨a,b⟩:=h
    apply put4
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨-1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(24)*j+(-9)*n ∧ 12*k=(12)*j+(3)*n at h
    obtain ⟨a,b⟩:=h
    apply put4
    refine ⟨⟨-1,by decide,by decide,?_⟩,⟨-2,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(24)*j+(-3)*n ∧ 12*k=(12)*j+(-3)*n at h
    obtain ⟨a,b⟩:=h
    apply put4
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(24)*j+(-3)*n ∧ 12*k=(12)*j+(3)*n at h
    obtain ⟨a,b⟩:=h
    apply put4
    refine ⟨⟨-1,by decide,by decide,?_⟩,⟨-1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(24)*j+(-3)*n ∧ 12*k=(12)*j+(9)*n at h
    obtain ⟨a,b⟩:=h
    apply put4
    refine ⟨⟨-2,by decide,by decide,?_⟩,⟨-2,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(24)*j+(3)*n ∧ 12*k=(12)*j+(-3)*n at h
    obtain ⟨a,b⟩:=h
    apply put4
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(24)*j+(3)*n ∧ 12*k=(12)*j+(3)*n at h
    obtain ⟨a,b⟩:=h
    apply put4
    refine ⟨⟨-1,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(24)*j+(3)*n ∧ 12*k=(12)*j+(9)*n at h
    obtain ⟨a,b⟩:=h
    apply put4
    refine ⟨⟨-2,by decide,by decide,?_⟩,⟨-1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(24)*j+(9)*n ∧ 12*k=(12)*j+(3)*n at h
    obtain ⟨a,b⟩:=h
    apply put4
    refine ⟨⟨-1,by decide,by decide,?_⟩,⟨1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(24)*j+(9)*n ∧ 12*k=(12)*j+(9)*n at h
    obtain ⟨a,b⟩:=h
    apply put4
    refine ⟨⟨-2,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(0)*k+(1)*n ∧ 12*j=(0)*k+(5)*n at h
    obtain ⟨a,b⟩:=h
    apply put8
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(0)*k+(1)*n ∧ 12*j=(0)*k+(11)*n at h
    obtain ⟨a,b⟩:=h
    apply put8
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(0)*k+(5)*n ∧ 12*j=(0)*k+(1)*n at h
    obtain ⟨a,b⟩:=h
    apply put9
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(0)*k+(5)*n ∧ 12*j=(0)*k+(7)*n at h
    obtain ⟨a,b⟩:=h
    apply put9
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(0)*k+(7)*n ∧ 12*j=(0)*k+(5)*n at h
    obtain ⟨a,b⟩:=h
    apply put8
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(0)*k+(7)*n ∧ 12*j=(0)*k+(11)*n at h
    obtain ⟨a,b⟩:=h
    apply put8
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(0)*k+(11)*n ∧ 12*j=(0)*k+(1)*n at h
    obtain ⟨a,b⟩:=h
    apply put9
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(0)*k+(11)*n ∧ 12*j=(0)*k+(7)*n at h
    obtain ⟨a,b⟩:=h
    apply put9
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨1,by decide,by decide,?_⟩⟩ <;> omega
end ThreeRays.Charts

namespace ThreeRays.Charts
theorem chart_complete (n i j k : ℤ) (hn : 0 < n) (a0 : 0 ≤ i) (a1 : i < n) (b0 : 0 ≤ j) (b1 : j < n) (c0 : 0 ≤ k) (c1 : k < n) (h : rawCharts n i j k) : covered n i j k := by
  rcases h with (h|h|h)|(h|h|h)|(h|h)|((h|h)|(h|h)|(h|h))
  · exact select0 n i j k hn a0 a1 b0 b1 c0 c1 h
  · exact select1 n i j k hn a0 a1 b0 b1 c0 c1 h
  · exact select2 n i j k hn a0 a1 b0 b1 c0 c1 h
  · exact select3 n i j k hn a0 a1 b0 b1 c0 c1 h
  · exact select4 n i j k hn a0 a1 b0 b1 c0 c1 h
  · exact select5 n i j k hn a0 a1 b0 b1 c0 c1 h
  · exact select6 n i j k hn a0 a1 b0 b1 c0 c1 h
  · exact select7 n i j k hn a0 a1 b0 b1 c0 c1 h
  · exact select8 n i j k hn a0 a1 b0 b1 c0 c1 h
  · exact select9 n i j k hn a0 a1 b0 b1 c0 c1 h
  · exact select10 n i j k hn a0 a1 b0 b1 c0 c1 h
  · exact select11 n i j k hn a0 a1 b0 b1 c0 c1 h
  · exact select12 n i j k hn a0 a1 b0 b1 c0 c1 h
  · exact select13 n i j k hn a0 a1 b0 b1 c0 c1 h
theorem indexed_coverage {n : ℕ} (hn : 0<n) (i j k : Fin n) :
    liftIndices n (24*i.val) (24*j.val) (24*k.val) ↔ covered n i.val j.val k.val := by
  rw [linear_chart_iff hn]
  exact ⟨chart_complete _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),chart_sound _ _ _ _⟩
end ThreeRays.Charts

namespace ThreeRays.Charts
structure Chart where
  anchor : Fin 3
  velocity : Fin 3 → ℤ
  intercept : Fin 3 → ℤ
deriving Inhabited

def atlas : Array Chart := #[
  ⟨0,![1,-1,0],![0,0,0]⟩,
  ⟨0,![1,-1,0],![0,0,6]⟩,
  ⟨0,![1,-1,0],![0,6,0]⟩,
  ⟨0,![1,-1,0],![0,6,6]⟩,
  ⟨0,![1,-1,0],![0,12,0]⟩,
  ⟨0,![1,-1,0],![0,12,6]⟩,
  ⟨0,![1,-1,0],![0,18,0]⟩,
  ⟨0,![1,-1,0],![0,18,6]⟩,
  ⟨0,![1,0,-1],![0,0,0]⟩,
  ⟨0,![1,0,-1],![0,0,6]⟩,
  ⟨0,![1,0,-1],![0,0,12]⟩,
  ⟨0,![1,0,-1],![0,0,18]⟩,
  ⟨0,![1,0,-1],![0,6,0]⟩,
  ⟨0,![1,0,-1],![0,6,6]⟩,
  ⟨0,![1,0,-1],![0,6,12]⟩,
  ⟨0,![1,0,-1],![0,6,18]⟩,
  ⟨0,![1,0,0],![0,1,5]⟩,
  ⟨0,![1,0,0],![0,1,11]⟩,
  ⟨0,![1,0,0],![0,5,1]⟩,
  ⟨0,![1,0,0],![0,5,7]⟩,
  ⟨0,![1,0,0],![0,7,5]⟩,
  ⟨0,![1,0,0],![0,7,11]⟩,
  ⟨0,![1,0,0],![0,11,1]⟩,
  ⟨0,![1,0,0],![0,11,7]⟩,
  ⟨0,![1,1,1],![0,-10,-8]⟩,
  ⟨0,![1,1,1],![0,-10,-2]⟩,
  ⟨0,![1,1,1],![0,-8,-10]⟩,
  ⟨0,![1,1,1],![0,-8,-4]⟩,
  ⟨0,![1,1,1],![0,-8,2]⟩,
  ⟨0,![1,1,1],![0,-4,-8]⟩,
  ⟨0,![1,1,1],![0,-4,-2]⟩,
  ⟨0,![1,1,1],![0,-4,4]⟩,
  ⟨0,![1,1,1],![0,-2,-10]⟩,
  ⟨0,![1,1,1],![0,-2,-4]⟩,
  ⟨0,![1,1,1],![0,-2,2]⟩,
  ⟨0,![1,1,1],![0,-2,8]⟩,
  ⟨0,![1,1,1],![0,2,-8]⟩,
  ⟨0,![1,1,1],![0,2,-2]⟩,
  ⟨0,![1,1,1],![0,2,4]⟩,
  ⟨0,![1,1,1],![0,2,10]⟩,
  ⟨0,![1,1,1],![0,4,-4]⟩,
  ⟨0,![1,1,1],![0,4,2]⟩,
  ⟨0,![1,1,1],![0,4,8]⟩,
  ⟨0,![1,1,1],![0,8,-2]⟩,
  ⟨0,![1,1,1],![0,8,4]⟩,
  ⟨0,![1,1,1],![0,8,10]⟩,
  ⟨0,![1,1,1],![0,10,2]⟩,
  ⟨0,![1,1,1],![0,10,8]⟩,
  ⟨0,![1,1,2],![0,-9,-21]⟩,
  ⟨0,![1,1,2],![0,-9,-15]⟩,
  ⟨0,![1,1,2],![0,-9,-9]⟩,
  ⟨0,![1,1,2],![0,-3,-21]⟩,
  ⟨0,![1,1,2],![0,-3,-15]⟩,
  ⟨0,![1,1,2],![0,-3,-9]⟩,
  ⟨0,![1,1,2],![0,-3,-3]⟩,
  ⟨0,![1,1,2],![0,-3,3]⟩,
  ⟨0,![1,1,2],![0,3,-15]⟩,
  ⟨0,![1,1,2],![0,3,-9]⟩,
  ⟨0,![1,1,2],![0,3,-3]⟩,
  ⟨0,![1,1,2],![0,3,3]⟩,
  ⟨0,![1,1,2],![0,3,9]⟩,
  ⟨0,![1,1,2],![0,9,-3]⟩,
  ⟨0,![1,1,2],![0,9,3]⟩,
  ⟨0,![1,1,2],![0,9,9]⟩,
  ⟨0,![1,2,1],![0,-21,-9]⟩,
  ⟨0,![1,2,1],![0,-21,-3]⟩,
  ⟨0,![1,2,1],![0,-15,-9]⟩,
  ⟨0,![1,2,1],![0,-15,-3]⟩,
  ⟨0,![1,2,1],![0,-15,3]⟩,
  ⟨0,![1,2,1],![0,-9,-9]⟩,
  ⟨0,![1,2,1],![0,-9,-3]⟩,
  ⟨0,![1,2,1],![0,-9,3]⟩,
  ⟨0,![1,2,1],![0,-3,-3]⟩,
  ⟨0,![1,2,1],![0,-3,3]⟩,
  ⟨0,![1,2,1],![0,-3,9]⟩,
  ⟨0,![1,2,1],![0,3,-3]⟩,
  ⟨0,![1,2,1],![0,3,3]⟩,
  ⟨0,![1,2,1],![0,3,9]⟩,
  ⟨0,![1,2,1],![0,9,3]⟩,
  ⟨0,![1,2,1],![0,9,9]⟩,
  ⟨1,![0,1,-1],![0,0,0]⟩,
  ⟨1,![0,1,-1],![0,0,6]⟩,
  ⟨1,![0,1,-1],![0,0,12]⟩,
  ⟨1,![0,1,-1],![0,0,18]⟩,
  ⟨1,![0,1,-1],![6,0,0]⟩,
  ⟨1,![0,1,-1],![6,0,6]⟩,
  ⟨1,![0,1,-1],![6,0,12]⟩,
  ⟨1,![0,1,-1],![6,0,18]⟩,
  ⟨1,![0,1,0],![1,0,5]⟩,
  ⟨1,![0,1,0],![1,0,11]⟩,
  ⟨1,![0,1,0],![5,0,1]⟩,
  ⟨1,![0,1,0],![5,0,7]⟩,
  ⟨1,![0,1,0],![7,0,5]⟩,
  ⟨1,![0,1,0],![7,0,11]⟩,
  ⟨1,![0,1,0],![11,0,1]⟩,
  ⟨1,![0,1,0],![11,0,7]⟩,
  ⟨1,![2,1,1],![-21,0,-9]⟩,
  ⟨1,![2,1,1],![-21,0,-3]⟩,
  ⟨1,![2,1,1],![-15,0,-9]⟩,
  ⟨1,![2,1,1],![-15,0,-3]⟩,
  ⟨1,![2,1,1],![-15,0,3]⟩,
  ⟨1,![2,1,1],![-9,0,-9]⟩,
  ⟨1,![2,1,1],![-9,0,-3]⟩,
  ⟨1,![2,1,1],![-9,0,3]⟩,
  ⟨1,![2,1,1],![-3,0,-3]⟩,
  ⟨1,![2,1,1],![-3,0,3]⟩,
  ⟨1,![2,1,1],![-3,0,9]⟩,
  ⟨1,![2,1,1],![3,0,-3]⟩,
  ⟨1,![2,1,1],![3,0,3]⟩,
  ⟨1,![2,1,1],![3,0,9]⟩,
  ⟨1,![2,1,1],![9,0,3]⟩,
  ⟨1,![2,1,1],![9,0,9]⟩,
  ⟨2,![0,0,1],![1,5,0]⟩,
  ⟨2,![0,0,1],![1,11,0]⟩,
  ⟨2,![0,0,1],![5,1,0]⟩,
  ⟨2,![0,0,1],![5,7,0]⟩,
  ⟨2,![0,0,1],![7,5,0]⟩,
  ⟨2,![0,0,1],![7,11,0]⟩,
  ⟨2,![0,0,1],![11,1,0]⟩,
  ⟨2,![0,0,1],![11,7,0]⟩]

def chart (l : Fin 120) := atlas[l.val]!
def coordinates (i j k : ℤ) : Fin 3 → ℤ := ![12*i,12*j,12*k]

def lies (c : Chart) (n : ℤ) (x : Fin 3 → ℤ) : Prop :=
  ∀ t, x t=c.velocity t*x c.anchor+c.intercept t*n

lemma anchor_data : ∀ l : Fin 120, (chart l).velocity (chart l).anchor=1 ∧
    (chart l).intercept (chart l).anchor=0 := by decide +kernel

lemma velocity_bounds : ∀ l : Fin 120, ∀ t : Fin 3,
    -2≤(chart l).velocity t ∧ (chart l).velocity t≤2 := by decide +kernel

theorem param_chart (l : Fin 120) (n i j k : ℤ) :
    onChart n i j k l.val ↔ lies (chart l) n (coordinates i j k) := by
  obtain ⟨l,hl⟩:=l
  interval_cases l
  · change (12*j=(-12)*i+(0)*n ∧ 12*k=(0)*i+(0)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,-1,0] : Fin 3 → ℤ) t*(12*i)+(![0,0,0] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(-12)*i+(0)*n ∧ 12*k=(0)*i+(6)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,-1,0] : Fin 3 → ℤ) t*(12*i)+(![0,0,6] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(-12)*i+(6)*n ∧ 12*k=(0)*i+(0)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,-1,0] : Fin 3 → ℤ) t*(12*i)+(![0,6,0] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(-12)*i+(6)*n ∧ 12*k=(0)*i+(6)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,-1,0] : Fin 3 → ℤ) t*(12*i)+(![0,6,6] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(-12)*i+(12)*n ∧ 12*k=(0)*i+(0)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,-1,0] : Fin 3 → ℤ) t*(12*i)+(![0,12,0] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(-12)*i+(12)*n ∧ 12*k=(0)*i+(6)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,-1,0] : Fin 3 → ℤ) t*(12*i)+(![0,12,6] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(-12)*i+(18)*n ∧ 12*k=(0)*i+(0)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,-1,0] : Fin 3 → ℤ) t*(12*i)+(![0,18,0] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(-12)*i+(18)*n ∧ 12*k=(0)*i+(6)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,-1,0] : Fin 3 → ℤ) t*(12*i)+(![0,18,6] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(0)*i+(0)*n ∧ 12*k=(-12)*i+(0)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,0,-1] : Fin 3 → ℤ) t*(12*i)+(![0,0,0] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(0)*i+(0)*n ∧ 12*k=(-12)*i+(6)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,0,-1] : Fin 3 → ℤ) t*(12*i)+(![0,0,6] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(0)*i+(0)*n ∧ 12*k=(-12)*i+(12)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,0,-1] : Fin 3 → ℤ) t*(12*i)+(![0,0,12] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(0)*i+(0)*n ∧ 12*k=(-12)*i+(18)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,0,-1] : Fin 3 → ℤ) t*(12*i)+(![0,0,18] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(0)*i+(6)*n ∧ 12*k=(-12)*i+(0)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,0,-1] : Fin 3 → ℤ) t*(12*i)+(![0,6,0] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(0)*i+(6)*n ∧ 12*k=(-12)*i+(6)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,0,-1] : Fin 3 → ℤ) t*(12*i)+(![0,6,6] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(0)*i+(6)*n ∧ 12*k=(-12)*i+(12)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,0,-1] : Fin 3 → ℤ) t*(12*i)+(![0,6,12] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(0)*i+(6)*n ∧ 12*k=(-12)*i+(18)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,0,-1] : Fin 3 → ℤ) t*(12*i)+(![0,6,18] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(0)*i+(1)*n ∧ 12*k=(0)*i+(5)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,0,0] : Fin 3 → ℤ) t*(12*i)+(![0,1,5] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(0)*i+(1)*n ∧ 12*k=(0)*i+(11)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,0,0] : Fin 3 → ℤ) t*(12*i)+(![0,1,11] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(0)*i+(5)*n ∧ 12*k=(0)*i+(1)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,0,0] : Fin 3 → ℤ) t*(12*i)+(![0,5,1] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(0)*i+(5)*n ∧ 12*k=(0)*i+(7)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,0,0] : Fin 3 → ℤ) t*(12*i)+(![0,5,7] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(0)*i+(7)*n ∧ 12*k=(0)*i+(5)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,0,0] : Fin 3 → ℤ) t*(12*i)+(![0,7,5] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(0)*i+(7)*n ∧ 12*k=(0)*i+(11)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,0,0] : Fin 3 → ℤ) t*(12*i)+(![0,7,11] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(0)*i+(11)*n ∧ 12*k=(0)*i+(1)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,0,0] : Fin 3 → ℤ) t*(12*i)+(![0,11,1] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(0)*i+(11)*n ∧ 12*k=(0)*i+(7)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,0,0] : Fin 3 → ℤ) t*(12*i)+(![0,11,7] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(-10)*n ∧ 12*k=(12)*i+(-8)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,1] : Fin 3 → ℤ) t*(12*i)+(![0,-10,-8] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(-10)*n ∧ 12*k=(12)*i+(-2)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,1] : Fin 3 → ℤ) t*(12*i)+(![0,-10,-2] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(-8)*n ∧ 12*k=(12)*i+(-10)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,1] : Fin 3 → ℤ) t*(12*i)+(![0,-8,-10] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(-8)*n ∧ 12*k=(12)*i+(-4)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,1] : Fin 3 → ℤ) t*(12*i)+(![0,-8,-4] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(-8)*n ∧ 12*k=(12)*i+(2)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,1] : Fin 3 → ℤ) t*(12*i)+(![0,-8,2] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(-4)*n ∧ 12*k=(12)*i+(-8)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,1] : Fin 3 → ℤ) t*(12*i)+(![0,-4,-8] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(-4)*n ∧ 12*k=(12)*i+(-2)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,1] : Fin 3 → ℤ) t*(12*i)+(![0,-4,-2] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(-4)*n ∧ 12*k=(12)*i+(4)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,1] : Fin 3 → ℤ) t*(12*i)+(![0,-4,4] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(-2)*n ∧ 12*k=(12)*i+(-10)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,1] : Fin 3 → ℤ) t*(12*i)+(![0,-2,-10] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(-2)*n ∧ 12*k=(12)*i+(-4)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,1] : Fin 3 → ℤ) t*(12*i)+(![0,-2,-4] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(-2)*n ∧ 12*k=(12)*i+(2)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,1] : Fin 3 → ℤ) t*(12*i)+(![0,-2,2] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(-2)*n ∧ 12*k=(12)*i+(8)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,1] : Fin 3 → ℤ) t*(12*i)+(![0,-2,8] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(2)*n ∧ 12*k=(12)*i+(-8)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,1] : Fin 3 → ℤ) t*(12*i)+(![0,2,-8] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(2)*n ∧ 12*k=(12)*i+(-2)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,1] : Fin 3 → ℤ) t*(12*i)+(![0,2,-2] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(2)*n ∧ 12*k=(12)*i+(4)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,1] : Fin 3 → ℤ) t*(12*i)+(![0,2,4] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(2)*n ∧ 12*k=(12)*i+(10)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,1] : Fin 3 → ℤ) t*(12*i)+(![0,2,10] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(4)*n ∧ 12*k=(12)*i+(-4)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,1] : Fin 3 → ℤ) t*(12*i)+(![0,4,-4] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(4)*n ∧ 12*k=(12)*i+(2)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,1] : Fin 3 → ℤ) t*(12*i)+(![0,4,2] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(4)*n ∧ 12*k=(12)*i+(8)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,1] : Fin 3 → ℤ) t*(12*i)+(![0,4,8] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(8)*n ∧ 12*k=(12)*i+(-2)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,1] : Fin 3 → ℤ) t*(12*i)+(![0,8,-2] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(8)*n ∧ 12*k=(12)*i+(4)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,1] : Fin 3 → ℤ) t*(12*i)+(![0,8,4] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(8)*n ∧ 12*k=(12)*i+(10)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,1] : Fin 3 → ℤ) t*(12*i)+(![0,8,10] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(10)*n ∧ 12*k=(12)*i+(2)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,1] : Fin 3 → ℤ) t*(12*i)+(![0,10,2] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(10)*n ∧ 12*k=(12)*i+(8)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,1] : Fin 3 → ℤ) t*(12*i)+(![0,10,8] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(-9)*n ∧ 12*k=(24)*i+(-21)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,2] : Fin 3 → ℤ) t*(12*i)+(![0,-9,-21] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(-9)*n ∧ 12*k=(24)*i+(-15)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,2] : Fin 3 → ℤ) t*(12*i)+(![0,-9,-15] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(-9)*n ∧ 12*k=(24)*i+(-9)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,2] : Fin 3 → ℤ) t*(12*i)+(![0,-9,-9] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(-3)*n ∧ 12*k=(24)*i+(-21)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,2] : Fin 3 → ℤ) t*(12*i)+(![0,-3,-21] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(-3)*n ∧ 12*k=(24)*i+(-15)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,2] : Fin 3 → ℤ) t*(12*i)+(![0,-3,-15] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(-3)*n ∧ 12*k=(24)*i+(-9)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,2] : Fin 3 → ℤ) t*(12*i)+(![0,-3,-9] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(-3)*n ∧ 12*k=(24)*i+(-3)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,2] : Fin 3 → ℤ) t*(12*i)+(![0,-3,-3] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(-3)*n ∧ 12*k=(24)*i+(3)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,2] : Fin 3 → ℤ) t*(12*i)+(![0,-3,3] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(3)*n ∧ 12*k=(24)*i+(-15)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,2] : Fin 3 → ℤ) t*(12*i)+(![0,3,-15] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(3)*n ∧ 12*k=(24)*i+(-9)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,2] : Fin 3 → ℤ) t*(12*i)+(![0,3,-9] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(3)*n ∧ 12*k=(24)*i+(-3)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,2] : Fin 3 → ℤ) t*(12*i)+(![0,3,-3] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(3)*n ∧ 12*k=(24)*i+(3)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,2] : Fin 3 → ℤ) t*(12*i)+(![0,3,3] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(3)*n ∧ 12*k=(24)*i+(9)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,2] : Fin 3 → ℤ) t*(12*i)+(![0,3,9] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(9)*n ∧ 12*k=(24)*i+(-3)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,2] : Fin 3 → ℤ) t*(12*i)+(![0,9,-3] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(9)*n ∧ 12*k=(24)*i+(3)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,2] : Fin 3 → ℤ) t*(12*i)+(![0,9,3] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(9)*n ∧ 12*k=(24)*i+(9)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,2] : Fin 3 → ℤ) t*(12*i)+(![0,9,9] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(24)*i+(-21)*n ∧ 12*k=(12)*i+(-9)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,2,1] : Fin 3 → ℤ) t*(12*i)+(![0,-21,-9] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(24)*i+(-21)*n ∧ 12*k=(12)*i+(-3)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,2,1] : Fin 3 → ℤ) t*(12*i)+(![0,-21,-3] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(24)*i+(-15)*n ∧ 12*k=(12)*i+(-9)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,2,1] : Fin 3 → ℤ) t*(12*i)+(![0,-15,-9] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(24)*i+(-15)*n ∧ 12*k=(12)*i+(-3)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,2,1] : Fin 3 → ℤ) t*(12*i)+(![0,-15,-3] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(24)*i+(-15)*n ∧ 12*k=(12)*i+(3)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,2,1] : Fin 3 → ℤ) t*(12*i)+(![0,-15,3] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(24)*i+(-9)*n ∧ 12*k=(12)*i+(-9)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,2,1] : Fin 3 → ℤ) t*(12*i)+(![0,-9,-9] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(24)*i+(-9)*n ∧ 12*k=(12)*i+(-3)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,2,1] : Fin 3 → ℤ) t*(12*i)+(![0,-9,-3] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(24)*i+(-9)*n ∧ 12*k=(12)*i+(3)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,2,1] : Fin 3 → ℤ) t*(12*i)+(![0,-9,3] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(24)*i+(-3)*n ∧ 12*k=(12)*i+(-3)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,2,1] : Fin 3 → ℤ) t*(12*i)+(![0,-3,-3] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(24)*i+(-3)*n ∧ 12*k=(12)*i+(3)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,2,1] : Fin 3 → ℤ) t*(12*i)+(![0,-3,3] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(24)*i+(-3)*n ∧ 12*k=(12)*i+(9)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,2,1] : Fin 3 → ℤ) t*(12*i)+(![0,-3,9] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(24)*i+(3)*n ∧ 12*k=(12)*i+(-3)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,2,1] : Fin 3 → ℤ) t*(12*i)+(![0,3,-3] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(24)*i+(3)*n ∧ 12*k=(12)*i+(3)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,2,1] : Fin 3 → ℤ) t*(12*i)+(![0,3,3] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(24)*i+(3)*n ∧ 12*k=(12)*i+(9)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,2,1] : Fin 3 → ℤ) t*(12*i)+(![0,3,9] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(24)*i+(9)*n ∧ 12*k=(12)*i+(3)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,2,1] : Fin 3 → ℤ) t*(12*i)+(![0,9,3] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(24)*i+(9)*n ∧ 12*k=(12)*i+(9)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,2,1] : Fin 3 → ℤ) t*(12*i)+(![0,9,9] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(0)*j+(0)*n ∧ 12*k=(-12)*j+(0)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![0,1,-1] : Fin 3 → ℤ) t*(12*j)+(![0,0,0] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(0)*j+(0)*n ∧ 12*k=(-12)*j+(6)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![0,1,-1] : Fin 3 → ℤ) t*(12*j)+(![0,0,6] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(0)*j+(0)*n ∧ 12*k=(-12)*j+(12)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![0,1,-1] : Fin 3 → ℤ) t*(12*j)+(![0,0,12] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(0)*j+(0)*n ∧ 12*k=(-12)*j+(18)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![0,1,-1] : Fin 3 → ℤ) t*(12*j)+(![0,0,18] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(0)*j+(6)*n ∧ 12*k=(-12)*j+(0)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![0,1,-1] : Fin 3 → ℤ) t*(12*j)+(![6,0,0] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(0)*j+(6)*n ∧ 12*k=(-12)*j+(6)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![0,1,-1] : Fin 3 → ℤ) t*(12*j)+(![6,0,6] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(0)*j+(6)*n ∧ 12*k=(-12)*j+(12)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![0,1,-1] : Fin 3 → ℤ) t*(12*j)+(![6,0,12] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(0)*j+(6)*n ∧ 12*k=(-12)*j+(18)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![0,1,-1] : Fin 3 → ℤ) t*(12*j)+(![6,0,18] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(0)*j+(1)*n ∧ 12*k=(0)*j+(5)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![0,1,0] : Fin 3 → ℤ) t*(12*j)+(![1,0,5] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(0)*j+(1)*n ∧ 12*k=(0)*j+(11)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![0,1,0] : Fin 3 → ℤ) t*(12*j)+(![1,0,11] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(0)*j+(5)*n ∧ 12*k=(0)*j+(1)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![0,1,0] : Fin 3 → ℤ) t*(12*j)+(![5,0,1] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(0)*j+(5)*n ∧ 12*k=(0)*j+(7)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![0,1,0] : Fin 3 → ℤ) t*(12*j)+(![5,0,7] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(0)*j+(7)*n ∧ 12*k=(0)*j+(5)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![0,1,0] : Fin 3 → ℤ) t*(12*j)+(![7,0,5] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(0)*j+(7)*n ∧ 12*k=(0)*j+(11)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![0,1,0] : Fin 3 → ℤ) t*(12*j)+(![7,0,11] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(0)*j+(11)*n ∧ 12*k=(0)*j+(1)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![0,1,0] : Fin 3 → ℤ) t*(12*j)+(![11,0,1] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(0)*j+(11)*n ∧ 12*k=(0)*j+(7)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![0,1,0] : Fin 3 → ℤ) t*(12*j)+(![11,0,7] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(24)*j+(-21)*n ∧ 12*k=(12)*j+(-9)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![2,1,1] : Fin 3 → ℤ) t*(12*j)+(![-21,0,-9] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(24)*j+(-21)*n ∧ 12*k=(12)*j+(-3)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![2,1,1] : Fin 3 → ℤ) t*(12*j)+(![-21,0,-3] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(24)*j+(-15)*n ∧ 12*k=(12)*j+(-9)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![2,1,1] : Fin 3 → ℤ) t*(12*j)+(![-15,0,-9] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(24)*j+(-15)*n ∧ 12*k=(12)*j+(-3)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![2,1,1] : Fin 3 → ℤ) t*(12*j)+(![-15,0,-3] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(24)*j+(-15)*n ∧ 12*k=(12)*j+(3)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![2,1,1] : Fin 3 → ℤ) t*(12*j)+(![-15,0,3] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(24)*j+(-9)*n ∧ 12*k=(12)*j+(-9)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![2,1,1] : Fin 3 → ℤ) t*(12*j)+(![-9,0,-9] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(24)*j+(-9)*n ∧ 12*k=(12)*j+(-3)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![2,1,1] : Fin 3 → ℤ) t*(12*j)+(![-9,0,-3] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(24)*j+(-9)*n ∧ 12*k=(12)*j+(3)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![2,1,1] : Fin 3 → ℤ) t*(12*j)+(![-9,0,3] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(24)*j+(-3)*n ∧ 12*k=(12)*j+(-3)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![2,1,1] : Fin 3 → ℤ) t*(12*j)+(![-3,0,-3] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(24)*j+(-3)*n ∧ 12*k=(12)*j+(3)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![2,1,1] : Fin 3 → ℤ) t*(12*j)+(![-3,0,3] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(24)*j+(-3)*n ∧ 12*k=(12)*j+(9)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![2,1,1] : Fin 3 → ℤ) t*(12*j)+(![-3,0,9] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(24)*j+(3)*n ∧ 12*k=(12)*j+(-3)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![2,1,1] : Fin 3 → ℤ) t*(12*j)+(![3,0,-3] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(24)*j+(3)*n ∧ 12*k=(12)*j+(3)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![2,1,1] : Fin 3 → ℤ) t*(12*j)+(![3,0,3] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(24)*j+(3)*n ∧ 12*k=(12)*j+(9)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![2,1,1] : Fin 3 → ℤ) t*(12*j)+(![3,0,9] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(24)*j+(9)*n ∧ 12*k=(12)*j+(3)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![2,1,1] : Fin 3 → ℤ) t*(12*j)+(![9,0,3] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(24)*j+(9)*n ∧ 12*k=(12)*j+(9)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![2,1,1] : Fin 3 → ℤ) t*(12*j)+(![9,0,9] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(0)*k+(1)*n ∧ 12*j=(0)*k+(5)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![0,0,1] : Fin 3 → ℤ) t*(12*k)+(![1,5,0] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(0)*k+(1)*n ∧ 12*j=(0)*k+(11)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![0,0,1] : Fin 3 → ℤ) t*(12*k)+(![1,11,0] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(0)*k+(5)*n ∧ 12*j=(0)*k+(1)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![0,0,1] : Fin 3 → ℤ) t*(12*k)+(![5,1,0] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(0)*k+(5)*n ∧ 12*j=(0)*k+(7)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![0,0,1] : Fin 3 → ℤ) t*(12*k)+(![5,7,0] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(0)*k+(7)*n ∧ 12*j=(0)*k+(5)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![0,0,1] : Fin 3 → ℤ) t*(12*k)+(![7,5,0] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(0)*k+(7)*n ∧ 12*j=(0)*k+(11)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![0,0,1] : Fin 3 → ℤ) t*(12*k)+(![7,11,0] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(0)*k+(11)*n ∧ 12*j=(0)*k+(1)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![0,0,1] : Fin 3 → ℤ) t*(12*k)+(![11,1,0] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(0)*k+(11)*n ∧ 12*j=(0)*k+(7)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![0,0,1] : Fin 3 → ℤ) t*(12*k)+(![11,7,0] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
end ThreeRays.Charts

namespace ThreeRays.Charts.Small

def integralCut (a b : ℤ) : Prop := a=0 ∨ a∣24*b
instance (a b : ℤ) : Decidable (integralCut a b) := by unfold integralCut;infer_instance

def chartCut (l p : Fin 120) (t : Fin 3) : Prop :=
  let c:=chart l
  let q:=chart p
  integralCut (12*(c.velocity t-q.velocity t*c.velocity q.anchor))
    (c.intercept t-q.velocity t*c.intercept q.anchor-q.intercept t)
instance (l p : Fin 120) (t : Fin 3) : Decidable (chartCut l p t) := by unfold chartCut;infer_instance

theorem chart_cuts : ∀ l p t, chartCut l p t := by decide +kernel

def pairCut (l : Fin 120) (s v : Fin 3) : Prop :=
  let c:=chart l
  let A:=12*(c.velocity v-c.velocity s)
  integralCut A (c.intercept v-c.intercept s+(4*v.val-4*(s.val:ℤ))) ∧ integralCut A 6
instance (l : Fin 120) (s v : Fin 3) : Decidable (pairCut l s v) := by unfold pairCut;infer_instance

theorem pair_cuts : ∀ l s v, pairCut l s v := by decide +kernel

end ThreeRays.Charts.Small

namespace ThreeRays

/-- A denominator-sixty point of the ray-index torus has a unique integer
coordinate in the range 0,...,59. -/
def grid60 {n : ℕ} (i : Fin n) : Fin 60 :=
  ⟨60*i.val/n, by
    have h:=i.isLt
    exact (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)⟩

theorem grid_exact {n : ℕ} (i : Fin n) (h : n∣60*i.val) :
    (grid60 i).val*n=60*i.val := Nat.div_mul_cancel h

theorem radial_grid {n : ℕ} (hn : 0<n) (i : Fin n) (h : n∣60*i.val) :
    radial i=ThreeRays.Model.turn (grid60 i).val 30 := by
  have e:=grid_exact i h
  have eq : (((grid60 i).val:ℕ):ℝ)*n=60*(i.val:ℝ) := by exact_mod_cast e
  have ne:(n:ℝ)≠0:=by exact_mod_cast hn.ne'
  open ThreeRays.Model in
  rw [radial,pow_two,←turn_add]
  unfold ThreeRays.Model.turn
  have ratio : (2*Real.pi*((i.val:ℝ)+i.val)/n) = 2*Real.pi*((grid60 i).val:ℝ)/30 := by
    field_simp
    linear_combination -eq
  simp only [Nat.cast_add]
  rw [ratio]
  norm_num

end ThreeRays

namespace ThreeRays.AngularGrid
open Polynomial ThreeRays.Model

abbrev fieldOrder := 65521
abbrev F := ZMod fieldOrder
abbrev g : F := 14778
noncomputable abbrev z : ℂ := turn 1 30

lemma gen_complex : IsPrimitiveRoot z 30 := turn_primitive (by decide)

instance primeField : Fact (Nat.Prime fieldOrder) := ⟨by norm_num [fieldOrder]⟩

lemma gen_finite : IsPrimitiveRoot g 30 := by
  apply IsPrimitiveRoot.mk_of_lt g (by decide) (by decide +kernel)
  have h : ∀ r : Fin 30, r.val≠0 → g^r.val≠1 := by decide +kernel
  intro r hr lt
  exact h ⟨r,lt⟩ hr.ne'

/-- An integral polynomial relation at the primitive complex root survives
specialization at the chosen primitive root in the finite field. -/
theorem specialize (p : ℤ[X]) (h : aeval z p=0) : aeval g p=0 := by
  have d:=minpoly.isIntegrallyClosed_dvd (gen_complex.isIntegral (by decide)) h
  rw [←cyclotomic_eq_minpoly gen_complex (by decide)] at d
  obtain ⟨q,eq⟩:=d
  rw [eq,map_mul]
  suffices aeval g (cyclotomic 30 ℤ)=0 by simp [this]
  rw [aeval_def,eval₂_eq_eval_map,map_cyclotomic]
  letI : NeZero (30 : F) := ⟨by decide +kernel⟩
  exact (isRoot_cyclotomic_iff).2 gen_finite

def six {K : Type*} [CommRing K] (x : K) (a b c : ℕ) : Prop :=
  x^a+x^b+x^c=x^a*x^b+x^b*x^c+x^c*x^a

theorem six_specialize (a b c : ℕ) (h : six z a b c) : six g a b c := by
  let p : ℤ[X] := X^a+X^b+X^c-(X^a*X^b+X^b*X^c+X^c*X^a)
  have hz : aeval z p=0 := by simpa [p,sub_eq_zero,six] using h
  have hf:=specialize p hz
  simpa [p,sub_eq_zero,six] using hf

lemma phi_zero : z^8+z^7-z^5-z^4-z^3+z+1=0 := by
  have p:=gen_complex
  have nz (k : ℕ) (hk : 0<2*k) (lt : 2*k<30) : z^k+1≠0 := by
    intro h
    apply p.pow_ne_one_of_pos_of_lt hk.ne' lt
    rw [Nat.mul_comm,pow_mul,show z^k=(-1:ℂ) by linear_combination h]
    norm_num
  have hs : (z^15-1)*(z^15+1)=0 := by linear_combination p.pow_eq_one
  have h15: z^15+1=0 := (mul_eq_zero.mp hs).resolve_left (sub_ne_zero.mpr (p.pow_ne_one_of_pos_of_lt (by decide) (by decide)))
  apply (mul_eq_zero.mp (show ((z^5+1)*(z^3+1))*(z^8+z^7-z^5-z^4-z^3+z+1)=0 by
    linear_combination (z+1)*h15)).resolve_left
  exact mul_ne_zero (nz 5 (by decide) (by decide)) (nz 3 (by decide) (by decide))

end ThreeRays.AngularGrid

namespace ThreeRays.AngularGrid
abbrev V := Fin 8 → ℤ

/-- Reduced coefficients of X^r modulo the thirtieth cyclotomic polynomial. -/
def coeff (r : ℕ) (k : Fin 8) : ℤ :=
  let tab : Array (Array ℤ) := #[
    #[1,0,0,0,0,0,0,0],
    #[0,1,0,0,0,0,0,0],
    #[0,0,1,0,0,0,0,0],
    #[0,0,0,1,0,0,0,0],
    #[0,0,0,0,1,0,0,0],
    #[0,0,0,0,0,1,0,0],
    #[0,0,0,0,0,0,1,0],
    #[0,0,0,0,0,0,0,1],
    #[-1,-1,0,1,1,1,0,-1],
    #[1,0,-1,-1,0,0,1,1],
    #[-1,0,0,0,0,1,0,0],
    #[0,-1,0,0,0,0,1,0],
    #[0,0,-1,0,0,0,0,1],
    #[-1,-1,0,0,1,1,0,-1],
    #[1,0,-1,-1,-1,0,1,1],
    #[-1,0,0,0,0,0,0,0],
    #[0,-1,0,0,0,0,0,0],
    #[0,0,-1,0,0,0,0,0],
    #[0,0,0,-1,0,0,0,0],
    #[0,0,0,0,-1,0,0,0],
    #[0,0,0,0,0,-1,0,0],
    #[0,0,0,0,0,0,-1,0],
    #[0,0,0,0,0,0,0,-1],
    #[1,1,0,-1,-1,-1,0,1],
    #[-1,0,1,1,0,0,-1,-1],
    #[1,0,0,0,0,-1,0,0],
    #[0,1,0,0,0,0,-1,0],
    #[0,0,1,0,0,0,0,-1],
    #[1,1,0,0,-1,-1,0,1],
    #[-1,0,1,1,1,0,-1,-1]]
  let entry:=tab[r%30]!
  entry[k.val]!

def shift (v : V) : V :=
  ![-v 7,v 0-v 7,v 1,v 2+v 7,v 3+v 7,v 4+v 7,v 5,v 6-v 7]

noncomputable def value (v : V) : ℂ :=
  (v 0:ℂ)+(v 1:ℂ)*z+(v 2:ℂ)*z^2+(v 3:ℂ)*z^3+(v 4:ℂ)*z^4+(v 5:ℂ)*z^5+(v 6:ℂ)*z^6+(v 7:ℂ)*z^7

lemma value_shift (v : V) : value (shift v)=value v*z := by
  simp [value,shift,Matrix.cons_val_succ]
  push_cast
  linear_combination -(v 7:ℂ)*phi_zero

lemma value_add (v w : V) : value (v+w)=value v+value w := by
  simp [value,Pi.add_apply]
  ring

lemma coeff_mod (r : ℕ) : coeff (r%30)=coeff r := by
  funext k
  simp [coeff,Nat.mod_mod]

lemma shift_coeff (r : ℕ) : shift (coeff r) = coeff (r+1) := by
  have finite : ∀ i : Fin 30, ∀ k : Fin 8, shift (coeff i.val) k=coeff (i.val+1) k := by decide +kernel
  have e:=funext (finite ⟨r%30,Nat.mod_lt r (by decide)⟩)
  change shift (coeff (r%30))=coeff (r%30+1) at e
  rw [coeff_mod] at e
  rw [e,←coeff_mod (r%30+1),←coeff_mod (r+1)]
  congr 1
  omega

lemma pow_value (r : ℕ) : z^r=value (coeff r) := by
  induction r with
  | zero => norm_num [value,coeff]
  | succ r ih => rw [pow_succ,ih,←shift_coeff,value_shift]

end ThreeRays.AngularGrid

namespace ThreeRays
open ThreeRays.Model

def gridDirections (a b c : Fin 60) : Prop :=
  Roots.sumEquation (turn a.val 30) (turn b.val 30) (turn c.val 30)

/-- Concurrency on arbitrary n is characterized by linear congruences and one
fixed grid of directions, independent of n. -/
theorem concurrency_iff_grid {n : ℕ} (hn : 0<n) (i j k : Fin n) :
    determinant (0,i) (1,j) (2,k)=0 ↔
    liftIndices n (24*i.val) (24*j.val) (24*k.val) ∨
    (n∣60*i.val ∧ n∣60*j.val ∧ n∣60*k.val ∧ gridDirections (grid60 i) (grid60 j) (grid60 k)) := by
  have equiv : parameter n (radial i) (radial j) (radial k) ↔ liftIndices n (24*i.val) (24*j.val) (24*k.val) := by
    rw [radial_sector hn i,radial_sector hn j,radial_sector hn k]
    exact angular_parameters hn _ _ _
  constructor
  · intro h
    rcases classified_directions hn i j k h with e | ⟨a,b,c⟩
    · exact Or.inl (equiv.1 (parameterized hn (radial_unit i) e))
    · right
      refine ⟨a,b,c,?_⟩
      rw [gridDirections,←radial_grid hn i a,←radial_grid hn j b,←radial_grid hn k c]
      exact (six_root_criterion i j k).1 h
  · intro h
    apply (six_root_criterion i j k).2
    rcases h with e | ⟨a,b,c,e⟩
    · exact parameter_equation hn (equiv.2 e)
    · change Roots.sumEquation _ _ _
      rwa [radial_grid hn i a,radial_grid hn j b,radial_grid hn k c]

end ThreeRays

namespace ThreeRays.AngularGrid

def fieldPower (i : Fin 30) : F :=
  ((#[1,14778,7791,15001,27235,48848,30887,28800,47505,36896,48847,16109,21009,32504,9661,65520,50743,57730,50520,38286,16673,34634,36721,18016,28625,16674,49412,44512,33017,55860] : Array ℕ)[i.val]! : ℕ)

lemma field_powers : ∀ i : Fin 30, g^i.val=fieldPower i := by decide +kernel

def gridTest (a b c : Fin 30) : Bool :=
  let x:=fieldPower a
  let y:=fieldPower b
  let w:=fieldPower c
  decide (x+y+w=x*y+y*w+w*x)

lemma test_coefficients : ∀ a b c : Fin 30, gridTest a b c=true → ∀ k : Fin 8,
    coeff a.val k+coeff b.val k+coeff c.val k=
      coeff (a.val+b.val) k+coeff (b.val+c.val) k+coeff (c.val+a.val) k := by decide +kernel

theorem test_iff (a b c : Fin 30) : gridTest a b c=true ↔ six z a.val b.val c.val := by
  constructor
  · intro h
    have eq : coeff a.val+coeff b.val+coeff c.val =
        coeff (a.val+b.val)+coeff (b.val+c.val)+coeff (c.val+a.val) :=
      funext (test_coefficients a b c h)
    unfold six
    rw [←pow_add,←pow_add,←pow_add]
    simp only [pow_value]
    simpa only [value_add] using congrArg value eq
  · intro h
    have hg:=six_specialize _ _ _ h
    simpa [gridTest,←field_powers,six] using hg

def residue (r : ℕ) : Fin 30 := ⟨r%30,Nat.mod_lt _ (by decide)⟩

lemma reduce_turn (a : ℕ) : ThreeRays.Model.turn a 30=z^(residue a).val := by
  rw [←powers_of_turn]
  change z^a=z^(a%30)
  conv_lhs => rw [←Nat.mod_add_div a 30,pow_add,pow_mul,gen_complex.pow_eq_one,one_pow,mul_one]

theorem grid_directions_iff (a b c : Fin 60) :
    ThreeRays.gridDirections a b c ↔ gridTest (residue a.val) (residue b.val) (residue c.val)=true := by
  rw [test_iff]
  unfold ThreeRays.gridDirections Roots.sumEquation six
  rw [reduce_turn a.val,reduce_turn b.val,reduce_turn c.val]

end ThreeRays.AngularGrid

namespace ThreeRays.AngularGrid
open PairCount

def hit (n s i v j : ℕ) : Prop :=
  let a : ℤ := 4*(n:ℤ)*s+12*i
  let b : ℤ := 4*(n:ℤ)*v+12*j
  let c : ℤ := 4*(n:ℤ)*s+(if v=(s+1)%3 then 5 else 7)*(n:ℤ)
  active n i ∧ active n j ∧ angSign n (b-a)≠0 ∧ angSign n (a-c)=angSign n (b-a) ∧
    angSign n (b-c)=angSign n (b-a)

def proper (n i j k : ℕ) : Prop := hit n 0 i 1 j ∧ hit n 0 i 2 k ∧ hit n 1 j 2 k
instance (n s i v j : ℕ) : Decidable (hit n s i v j) := by unfold hit active; infer_instance
instance (n i j k : ℕ) : Decidable (proper n i j k) := by unfold proper; infer_instance
instance (n a b c : ℕ) : Decidable (liftIndices n a b c) := by unfold liftIndices eqAngle; infer_instance

lemma rescale_sign (m n t : ℤ) (hm : 0 < m) :
    angSign (m*n) (m*t)=angSign n t := by
  simp only [angSign,show 12*(m*n)=m*(12*n) by ring,show 6*(m*n)=m*(6*n) by ring,
    Int.mul_emod_mul_of_pos _ _ hm,mul_eq_zero,ne_of_gt hm,false_or,
    mul_right_inj' hm.ne',mul_lt_mul_iff_right₀ hm]

lemma rescale_hit (m n s i v j : ℕ) (hm : 0 < m) :
    hit (m*n) s (m*i) v (m*j) ↔ hit n s i v j := by
  have hz : (0:ℤ) < m := by exact_mod_cast hm
  have flag (t : ℕ) : active (m*n) (m*t) ↔ active n t := by
    unfold active
    rw [show 12*(m*t)=m*(12*t) by ring,show 5*(m*n)=m*(5*n) by ring,show 7*(m*n)=m*(7*n) by ring]
    simp [hm.ne']
  unfold hit
  rw [flag,flag]
  push_cast
  generalize (if v=(s+1)%3 then (5:ℤ) else 7)=u
  have ang (a b : ℤ) : angSign ((m:ℤ)*n) (m*a-m*b)=angSign n (a-b) := by
    rw [←mul_sub,rescale_sign _ _ _ hz]
  rw [show 4*((m:ℤ)*n)*v+12*(m*j)=m*(4*(n:ℤ)*v+12*j) by ring,
    show 4*((m:ℤ)*n)*s+12*(m*i)=m*(4*(n:ℤ)*s+12*i) by ring,
    show 4*((m:ℤ)*n)*s+u*(m*n)=m*(4*(n:ℤ)*s+u*n) by ring]
  simp only [ang]

lemma rescale_proper (m n i j k : ℕ) (hm : 0 < m) :
    proper (m*n) (m*i) (m*j) (m*k) ↔ proper n i j k := by
  simp only [proper,rescale_hit _ _ _ _ _ _ hm]

lemma rescale_parameter (m n a b c : ℕ) (hm : 0 < m) :
    liftIndices (m*n) (m*a) (m*b) (m*c) ↔ liftIndices n a b c := by
  have E (x y : ℕ) : eqAngle (m*n) (m*x) (m*y) ↔ eqAngle n x y := by
    unfold eqAngle
    rw [show 12*(m*n)=m*(12*n) by ring,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left,Nat.mul_right_inj hm.ne']
  simp only [liftIndices,show 6*(m*n)=m*(6*n) by ring,show 4*(m*n)=m*(4*n) by ring,
    show 8*(m*n)=m*(8*n) by ring,show 2*(m*n)=m*(2*n) by ring,show 10*(m*n)=m*(10*n) by ring,
    ←Nat.mul_add,E,show ∀ t, eqAngle (m*n) (m*t) 0 ↔ eqAngle n t 0 by intro t; simpa using E t 0]

end ThreeRays.AngularGrid

namespace ThreeRays.Charts.Small
open PairCount

/-- Matching comparisons with every integer angular cut preserve the signs
used by the ray intersection predicate. -/
theorem sign_cuts {n m z w : ℤ} (hn : 0<n) (hm : 0 < m)
    (cuts : ∀ k : ℤ, 6∣k → (z<k*n ↔ w<k*m) ∧ (z=k*n ↔ w=k*m)) :
    angSign n z=angSign m w := by
  let q:=z/(12*n)
  have base:=Int.emod_add_ediv_mul z (12*n)
  have lo:=Int.emod_nonneg z (show 12*n≠0 by omega)
  have hi:=Int.emod_lt_of_pos z (show 0<12*n by omega)
  have eq : z%(12*n)=z-(12*q)*n := by dsimp [q];linear_combination base
  rw [eq] at lo hi
  have lower : (12*q)*m≤w := by
    apply le_of_not_gt
    intro h
    have h':=(cuts (12*q) (by omega)).1.2 h
    omega
  have upper : w<(12*q+12)*m := (cuts (12*q+12) (by omega)).1.1 (by nlinarith)
  have yw : w%(12*m)=w-(12*q)*m := by
    have r : (w-q*(12*m))%(12*m)=w%(12*m) := by simp
    rw [←r,Int.emod_eq_of_lt (by nlinarith) (by nlinarith)]
    ring
  have bottom: (z-(12*q)*n=0 ↔ w-(12*q)*m=0) := by simpa only [sub_eq_zero] using (cuts (12*q) (by omega)).2
  have mid0 :(z-(12*q)*n=6*n ↔ w-(12*q)*m=6*m) := by
    have h:=(cuts (12*q+6) (by omega)).2
    simp only [add_mul] at h
    omega
  have mid :(z-(12*q)*n<6*n ↔ w-(12*q)*m<6*m) := by
    have h:=(cuts (12*q+6) (by omega)).1
    simp only [add_mul] at h
    omega
  simp only [angSign,eq,yw,bottom,mid0,mid]

theorem sign_phase (n u a b : ℤ) (hn : 0<n) (ad : ∀ k : ℤ, 6∣k → integralCut a (b-k)) :
    angSign n (a*u+b*n)=angSign (2*density) (a*phase n u+b*(2*density)) := by
  apply sign_cuts hn (by decide)
  intro k hk
  have h:=affine_phase n u a (b-k) hn (ad k hk)
  rw [sub_mul,←add_sub_assoc,sub_mul,←add_sub_assoc,sub_neg,sub_neg,sub_eq_zero,sub_eq_zero] at h
  exact h

end ThreeRays.Charts.Small

namespace ThreeRays.Charts
open PairCount

def density : ℤ := 720
def phase (n u : ℤ) : ℤ :=
  let X:=density*u
  2*(X/n)+(if X%n=0 then 0 else 1)

/-- The half-step sample identifies both open intervals and their endpoints
for every rational cut with denominator 720. -/
lemma phase_cut (n u k : ℤ) (hn : 0<n) :
    (density*u<k*n ↔ phase n u<2*k) ∧ (density*u=k*n ↔ phase n u=2*k) := by
  let X:=density*u
  have hl:=Int.emod_nonneg X hn.ne'
  have hu:=Int.emod_lt_of_pos X hn
  have d:=Int.emod_add_ediv_mul X n
  change (X<k*n ↔ 2*(X/n)+(if X%n=0 then 0 else 1)<2*k) ∧
    (X=k*n ↔ 2*(X/n)+(if X%n=0 then 0 else 1)=2*k)
  have lt : X<k*n ↔ X/n<k := (Int.ediv_lt_iff_lt_mul hn).symm
  have eq : X=k*n ↔ X/n=k ∧ X%n=0 := by
    constructor
    · intro h
      simp [h,Int.mul_ediv_cancel _ hn.ne']
    · rintro ⟨e,r⟩
      rw [e,r,zero_add] at d
      exact d.symm
  rw [lt,eq]
  split_ifs <;> omega

/-- The sign and the zero set of an affine expression persist at the sampled
point whenever the slope's absolute value divides the subdivision density. -/
theorem affine_phase (n u a b : ℤ) (hn : 0<n) (hd : a=0 ∨ a∣density) :
    (a*u+b*n<0 ↔ a*phase n u+b*(2*density)<0) ∧
    (a*u+b*n=0 ↔ a*phase n u+b*(2*density)=0) := by
  rcases hd with rfl|⟨v,hv⟩
  · simp only [zero_mul,zero_add,density]
    constructor
    · rw [mul_neg_iff,mul_neg_iff]
      norm_num [hn,not_lt_of_ge hn.le]
    · simp [mul_eq_zero,hn.ne']
  · have nv : v≠0 := by intro h;rw [h,mul_zero] at hv;norm_num [density] at hv
    have cut:=phase_cut n u (-(b*v)) hn
    let A:=a*u+b*n
    let B:=a*phase n u+b*(2*density)
    have p : v*A=density*u-(-(b*v))*n := by dsimp [A];rw [hv];ring
    have q : v*B=density*(phase n u-2*(-(b*v))) := by dsimp [B];rw [hv];ring
    have pos : 0<density := by decide
    have zeq : v*A=0 ↔ v*B=0 := by
      rw [p,q,mul_eq_zero,or_iff_right pos.ne',sub_eq_zero,sub_eq_zero]
      exact cut.2
    have neg : v*A<0 ↔ v*B<0 := by
      rw [p,q,sub_neg,mul_neg_iff,sub_neg]
      simpa only [pos,not_lt_of_ge pos.le,true_and,false_and,or_false,false_or] using cut.1
    have zero : A=0 ↔ B=0 := by simpa only [mul_eq_zero,nv,false_or] using zeq
    refine ⟨?_,zero⟩
    change A<0 ↔ B<0
    by_cases up : 0<v
    · simpa only [mul_neg_iff,up,not_lt_of_ge up.le,true_and,false_and,or_false,false_or] using neg
    · have down : v<0 := by omega
      have posAB : 0<A ↔ 0<B := by
        simpa only [mul_neg_iff,down,up,true_and,false_and,or_false,false_or] using neg
      omega

end ThreeRays.Charts

namespace ThreeRays.Charts
open PairCount

/-- Matching comparisons with every integer angular cut preserve the signs
used by the ray intersection predicate. -/
theorem sign_cuts {n m z w : ℤ} (hn : 0<n) (hm : 0 < m)
    (cuts : ∀ k : ℤ, (z<k*n ↔ w<k*m) ∧ (z=k*n ↔ w=k*m)) :
    angSign n z=angSign m w := by
  let q:=z/(12*n)
  have base:=Int.emod_add_ediv_mul z (12*n)
  have lo:=Int.emod_nonneg z (show 12*n≠0 by omega)
  have hi:=Int.emod_lt_of_pos z (show 0<12*n by omega)
  have eq : z%(12*n)=z-(12*q)*n := by dsimp [q];linear_combination base
  rw [eq] at lo hi
  have lower : (12*q)*m≤w := by
    apply le_of_not_gt
    intro h
    have h':=(cuts (12*q)).1.2 h
    omega
  have upper : w<(12*q+12)*m := (cuts (12*q+12)).1.1 (by nlinarith)
  have yw : w%(12*m)=w-(12*q)*m := by
    have r : (w-q*(12*m))%(12*m)=w%(12*m) := by simp
    rw [←r,Int.emod_eq_of_lt (by nlinarith) (by nlinarith)]
    ring
  have bottom: (z-(12*q)*n=0 ↔ w-(12*q)*m=0) := by simpa only [sub_eq_zero] using (cuts (12*q)).2
  have mid0 :(z-(12*q)*n=6*n ↔ w-(12*q)*m=6*m) := by
    have h:=(cuts (12*q+6)).2
    simp only [add_mul] at h
    omega
  have mid :(z-(12*q)*n<6*n ↔ w-(12*q)*m<6*m) := by
    have h:=(cuts (12*q+6)).1
    simp only [add_mul] at h
    omega
  simp only [angSign,eq,yw,bottom,mid0,mid]

theorem sign_phase (n u a b : ℤ) (hn : 0<n) (ad : a=0 ∨ a∣density) :
    angSign n (a*u+b*n)=angSign (2*density) (a*phase n u+b*(2*density)) := by
  apply sign_cuts hn (by decide)
  intro k
  have h:=affine_phase n u a (b-k) hn ad
  rw [sub_mul,←add_sub_assoc,sub_mul,←add_sub_assoc,sub_neg,sub_neg,sub_eq_zero,sub_eq_zero] at h
  exact h

end ThreeRays.Charts

namespace ThreeRays.Charts
open PairCount

def lineValue (n u v b : ℤ) := 12*v*u+b*n
def world (c : Chart) (n u : ℤ) (t : Fin 3) := lineValue n u (c.velocity t) (c.intercept t)

lemma bounded_slope {a : ℤ} (lo : -6≤a) (hi : a≤6 := by omega) : 12*a=0 ∨ 12*a∣density := by
  interval_cases a <;> decide

lemma bounded_difference {a b c : ℤ} (ha : -2≤a ∧ a≤2) (hb : -2≤b ∧ b≤2) (hc : -2≤c ∧ c≤2) :
    -6≤a-b*c ∧ a-b*c≤6 := by
  have bound:=abs_mul b c
  have bb : |b|≤2:=abs_le.2 hb
  have bc : |c|≤2:=abs_le.2 hc
  have le : |b*c|≤4 := by rw [bound]; nlinarith [mul_nonneg (sub_nonneg.mpr bb) (abs_nonneg c)]
  have h:=abs_le.1 le
  omega

theorem lies_phase (l p : Fin 120) (n u : ℤ) (hn : 0<n) :
    lies (chart p) n (world (chart l) n u) ↔
      lies (chart p) (2*density) (world (chart l) (2*density) (phase n u)) := by
  apply forall_congr'
  intro t
  let q:=chart p
  let c:=chart l
  let a:=c.velocity t-q.velocity t*c.velocity q.anchor
  let b:=c.intercept t-q.velocity t*c.intercept q.anchor-q.intercept t
  have bounds:=bounded_difference (velocity_bounds l t) (velocity_bounds p t) (velocity_bounds l q.anchor)
  have H:=(affine_phase n u (12*a) b hn (bounded_slope bounds.1 bounds.2)).2
  have diff (n u : ℤ) : world c n u t-(q.velocity t*world c n u q.anchor+q.intercept t*n)=12*a*u+b*n := by
    dsimp [world,lineValue,a,b]
    ring
  change world c n u t=q.velocity t*world c n u q.anchor+q.intercept t*n ↔ _
  simpa only [←diff n u,←diff (2*density) (phase n u),sub_eq_zero] using H

def rayPair (n x y : ℤ) (s v : ℕ) : Prop :=
  let o : ℤ:=if v=(s+1)%3 then 5 else 7
  let delta : ℤ:=4*v-4*s
  let a:=x-o*n
  let b:=y+(delta-o)*n
  let d:=y-x+delta*n
  angSign n d≠0 ∧ angSign n a=angSign n d ∧ angSign n b=angSign n d

def goodWorld (n : ℤ) (x : Fin 3→ℤ) : Prop :=
  (∀ t, 0≤x t ∧ x t<12*n ∧ x t≠5*n ∧ x t≠7*n) ∧
    rayPair n (x 0) (x 1) 0 1 ∧ rayPair n (x 0) (x 2) 0 2 ∧ rayPair n (x 1) (x 2) 1 2

lemma bound_phase (l : Fin 120) (t : Fin 3) (n u k : ℤ) (hn : 0<n) :
    (world (chart l) n u t<k*n ↔ world (chart l) (2*density) (phase n u) t<k*(2*density)) ∧
    (world (chart l) n u t=k*n ↔ world (chart l) (2*density) (phase n u) t=k*(2*density)) := by
  have bounds:=velocity_bounds l t
  have H:=affine_phase n u (12*(chart l).velocity t) ((chart l).intercept t-k) hn (bounded_slope (by omega))
  unfold world lineValue
  rw [sub_mul,←add_sub_assoc,sub_mul,←add_sub_assoc,sub_neg,sub_neg,sub_eq_zero,sub_eq_zero] at H
  exact H

theorem pair_phase (l : Fin 120) (s v : Fin 3) (n u : ℤ) (hn : 0<n) :
    rayPair n (world (chart l) n u s) (world (chart l) n u v) s.val v.val ↔
      rayPair (2*density) (world (chart l) (2*density) (phase n u) s)
        (world (chart l) (2*density) (phase n u) v) s.val v.val := by
  let d : ℤ:=4*v.val-4*s.val
  let o : ℤ:=if v.val=(s.val+1)%3 then 5 else 7
  let c:=chart l
  let X:=fun n u=>world c n u s
  let Y:=fun n u=>world c n u v
  have e1 (n u : ℤ) : X n u-o*n=12*c.velocity s*u+(c.intercept s-o)*n := by dsimp [X,world,lineValue];ring
  have e2 (n u : ℤ) : Y n u+(d-o)*n=12*c.velocity v*u+(c.intercept v+d-o)*n := by dsimp [Y,world,lineValue];ring
  have e3 (n u : ℤ) : Y n u-X n u+d*n=12*(c.velocity v-c.velocity s)*u+(c.intercept v-c.intercept s+d)*n := by dsimp [X,Y,world,lineValue];ring
  let B (n u : ℤ) := angSign n (Y n u-X n u+d*n)≠0 ∧
    angSign n (X n u-o*n)=angSign n (Y n u-X n u+d*n) ∧
    angSign n (Y n u+(d-o)*n)=angSign n (Y n u-X n u+d*n)
  change B n u ↔ B (2*density) (phase n u)
  have vs : -2≤c.velocity s ∧ c.velocity s≤2:=velocity_bounds l s
  have vv : -2≤c.velocity v ∧ c.velocity v≤2:=velocity_bounds l v
  dsimp only [B]
  simp only [e1,e2,e3]
  rw [sign_phase _ _ _ _ hn (bounded_slope (by omega)),
      sign_phase _ _ _ _ hn (bounded_slope (by omega)),
      sign_phase _ _ _ _ hn (bounded_slope (by omega))]

theorem good_phase (l : Fin 120) (n u : ℤ) (hn : 0<n) :
    goodWorld n (world (chart l) n u) ↔
    goodWorld (2*density) (world (chart l) (2*density) (phase n u)) := by
  have bound (t : Fin 3) :=
    And.intro (bound_phase l t n u 0 hn).1
      (And.intro (bound_phase l t n u 12 hn).1 (And.intro (bound_phase l t n u 5 hn).2 (bound_phase l t n u 7 hn).2))
  unfold goodWorld
  refine and_congr ?_ (and_congr (pair_phase l 0 1 n u hn) (and_congr (pair_phase l 0 2 n u hn) (pair_phase l 1 2 n u hn)))
  apply forall_congr'
  intro t
  have h:=bound t
  simp only [zero_mul] at h
  omega

end ThreeRays.Charts

namespace ThreeRays.Charts

structure Arc where
  id : ℕ
  divisor : ℕ
  lo : ℤ
  lowAdjustment : ℤ
  hi : ℤ
  highAdjustment : ℤ
deriving DecidableEq, Inhabited

def arcs : List Arc := [
  ⟨4,1,14,0,16,1⟩,
  ⟨5,2,4,0,10,1⟩,
  ⟨5,2,10,0,14,1⟩,
  ⟨10,1,8,0,10,1⟩,
  ⟨14,2,10,0,12,1⟩,
  ⟨14,2,12,0,14,1⟩,
  ⟨14,2,14,0,20,1⟩,
  ⟨33,6,14,0,16,1⟩,
  ⟨33,6,16,0,18,1⟩,
  ⟨34,6,10,0,14,1⟩,
  ⟨41,6,6,0,8,1⟩,
  ⟨41,6,8,0,10,1⟩,
  ⟨52,4,15,0,16,1⟩,
  ⟨52,4,16,0,18,1⟩,
  ⟨52,4,18,0,20,1⟩,
  ⟨54,4,10,0,14,1⟩,
  ⟨54,4,14,0,15,1⟩,
  ⟨58,4,8,0,9,1⟩,
  ⟨58,4,9,0,10,1⟩,
  ⟨70,4,14,0,15,1⟩,
  ⟨70,4,15,0,16,1⟩,
  ⟨71,4,9,0,10,1⟩,
  ⟨71,4,10,0,12,1⟩,
  ⟨71,4,12,0,14,1⟩,
  ⟨76,4,4,0,6,1⟩,
  ⟨76,4,6,0,8,1⟩,
  ⟨76,4,8,0,9,1⟩,
  ⟨82,1,14,0,16,1⟩,
  ⟨86,2,4,0,6,1⟩,
  ⟨86,2,6,0,8,1⟩,
  ⟨86,2,8,0,10,1⟩,
  ⟨86,2,10,0,12,1⟩,
  ⟨86,2,12,0,14,1⟩,
  ⟨99,4,15,0,16,1⟩,
  ⟨99,4,16,0,18,1⟩,
  ⟨99,4,18,0,20,1⟩,
  ⟨104,4,10,0,12,1⟩,
  ⟨104,4,12,0,14,1⟩,
  ⟨104,4,14,0,15,1⟩,
  ⟨105,4,8,0,9,1⟩,
  ⟨105,4,9,0,10,1⟩]

def countArc (r : Arc) (n : ℕ) : ℤ :=
  if n%r.divisor=0 then
    (r.hi*n-r.highAdjustment)/24-(r.lo*n-r.lowAdjustment)/24
  else 0

def increment (r : Arc) (n : ℕ) : ℤ :=
  if n%r.divisor=0 then 5*(r.hi-r.lo) else 0

def ordinaryCount (n : ℕ) := (arcs.map (fun r=>countArc r n)).sum
def slope (n : ℕ) := (arcs.map (fun r=>increment r n)).sum
def extraCount (n : ℕ) : ℤ := if n%60=0 then 48 else 0

def tripleRow (n : ℕ) : ℤ×ℤ :=
  match n%12 with
  | 1 => (1,-1)
  | 2 | 10 => (6,-8)
  | 3 => (1,-3)
  | 5 => (1,7)
  | 6 => (8,-32)
  | 7 => (1,-7)
  | 9 => (1,-9)
  | 11 => (1,1)
  | 4 | 8 => (12, if n%24=4 ∨ n%24=20 then -32 else -56)
  | _ => (14, match n%120 with
      | 0 => 28
      | 12 | 36 | 84 | 108 => -140
      | 60 => 52
      | _ => -164)

lemma divisors : ∀ r ∈ arcs, r.divisor∣120 := by decide +kernel

lemma shifted_div (x e k n : ℤ) :
    (x*(120*k+n)-e)/24=(x*n-e)/24+5*x*k := by
  rw [show x*(120*k+n)-e=x*n-e+5*x*k*24 by ring,Int.add_mul_ediv_right _ _ (by decide)]

lemma shift_arc (r : Arc) (hd : r.divisor∣120) (k n : ℕ) :
    countArc r (120*k+n) = countArc r n+increment r n*k := by
  have e : (120*k+n)%r.divisor=n%r.divisor := by
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hd _),Nat.zero_add,Nat.mod_mod]
  simp only [countArc,increment,e,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  split_ifs
  · rw [shifted_div,shifted_div];ring
  · ring

lemma sum_shift (ls : List Arc) (hs : ∀ r∈ls,r.divisor∣120) (k n : ℕ) :
    (ls.map (fun r=>countArc r (120*k+n))).sum =
    (ls.map (fun r=>countArc r n)).sum+(ls.map (fun r=>increment r n)).sum*k := by
  induction ls with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [shift_arc r (hs r (by simp)) k n,ih (by intro u hu;exact hs u (by simp [hu]))]
    ring

lemma base_rows : ∀ x : Fin 120,
    (4*(ordinaryCount x.val+extraCount x.val)=(tripleRow x.val).1*x.val+(tripleRow x.val).2) ∧
    (4*slope x.val=120*(tripleRow x.val).1) := by decide +kernel

lemma row_mod (n : ℕ) : tripleRow n=tripleRow (n%120) := by
  have a : n%12=(n%120)%12 := by omega
  have b : n%24=(n%120)%24 := by omega
  unfold tripleRow
  rw [←a,←b,Nat.mod_mod]

theorem arc_formula (n : ℕ) :
    4*(ordinaryCount n+extraCount n)=(tripleRow n).1*n+(tripleRow n).2 := by
  let r:=n%120
  let k:=n/120
  have decomp : 120*k+r=n := by dsimp [k,r];omega
  have base:=base_rows ⟨r,Nat.mod_lt n (by decide)⟩
  change (4*(ordinaryCount r+extraCount r)=(tripleRow r).1*r+(tripleRow r).2) ∧
    (4*slope r=120*(tripleRow r).1) at base
  have shift:=sum_shift arcs divisors k r
  change ordinaryCount (120*k+r)=ordinaryCount r+slope r*k at shift
  rw [decomp] at shift
  have extra : extraCount n=extraCount r := by
    have eq : n%60=r%60 := by dsimp [r];omega
    simp only [extraCount,eq]
  have row:=row_mod n
  change tripleRow n=tripleRow r at row
  have cast : (120:ℤ)*k+r=n := by exact_mod_cast decomp
  rw [shift,extra,row,←cast]
  linear_combination base.1+(k:ℤ)*base.2

end ThreeRays.Charts

namespace ThreeRays.Charts

instance (n x y : ℤ) (s v : ℕ) : Decidable (rayPair n x y s v) := by unfold rayPair;infer_instance
instance (n : ℤ) (x : Fin 3→ℤ) : Decidable (goodWorld n x) := by unfold goodWorld;infer_instance
instance (c : Chart) (n : ℤ) (x : Fin 3→ℤ) : Decidable (lies c n x) := by unfold lies;infer_instance

def chosen (l : Fin 120) (n u : ℤ) : Prop :=
  goodWorld n (world (chart l) n u) ∧
    ∀ p : Fin 120, p.val<l.val → ¬lies (chart p) n (world (chart l) n u)

instance (l : Fin 120) (n u : ℤ) : Decidable (chosen l n u) := by unfold chosen;infer_instance

lemma chosen_phase (l : Fin 120) (n u : ℤ) (hn : 0<n) :
    chosen l n u ↔ chosen l (2*density) (phase n u) := by
  unfold chosen
  rw [good_phase l n u hn]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro p
  rw [lies_phase l p n u hn]

def sampleRange (r : Arc) (s : ℤ) : Bool :=
  (if r.lowAdjustment=0 then 60*r.lo < s else 60*r.lo ≤ s) &&
  (if r.highAdjustment=0 then s ≤ 60*r.hi else s < 60*r.hi)

def inCatalog (l : Fin 120) (s : ℤ) : Bool :=
  arcs.any (fun r=>r.id==l.val && sampleRange r s)

end ThreeRays.Charts

namespace ThreeRays.Charts.Small
open PairCount

lemma small_cut {v : ℤ} (h : -2≤v ∧ v≤2) (b : ℤ) : integralCut (12*v) b := by
  have slope : 12*v=0 ∨ 12*v∣24 := by
    obtain ⟨lo,hi⟩:=h
    interval_cases v <;>decide
  rcases slope with z|d
  · exact Or.inl z
  · exact Or.inr (dvd_mul_of_dvd_left d _)

lemma all_cuts {a b : ℤ} (h : integralCut a b ∧ integralCut a 6) (k : ℤ) (hk : 6∣k) :
    integralCut a (b-k) := by
  rcases h.1 with z|b'
  · exact Or.inl z
  rcases h.2 with z|six
  · exact Or.inl z
  obtain ⟨v,rfl⟩:=hk
  right
  rw [mul_sub,←mul_assoc]
  exact dvd_sub b' (dvd_mul_of_dvd_left six v)

theorem lies_phase (l p : Fin 120) (n u : ℤ) (hn : 0<n) :
    lies (chart p) n (world (chart l) n u) ↔
      lies (chart p) (2*density) (world (chart l) (2*density) (phase n u)) := by
  apply forall_congr'
  intro t
  let q:=chart p
  let c:=chart l
  let a:=c.velocity t-q.velocity t*c.velocity q.anchor
  let b:=c.intercept t-q.velocity t*c.intercept q.anchor-q.intercept t
  have H:=(affine_phase n u (12*a) b hn (chart_cuts l p t)).2
  have diff (n u : ℤ) : world c n u t-(q.velocity t*world c n u q.anchor+q.intercept t*n)=12*a*u+b*n := by
    dsimp [world,lineValue,a,b]
    ring
  change world c n u t=q.velocity t*world c n u q.anchor+q.intercept t*n ↔ _
  simpa only [←diff n u,←diff (2*density) (phase n u),sub_eq_zero] using H

lemma bound_phase (l : Fin 120) (t : Fin 3) (n u k : ℤ) (hn : 0<n) :
    (world (chart l) n u t<k*n ↔ world (chart l) (2*density) (phase n u) t<k*(2*density)) ∧
    (world (chart l) n u t=k*n ↔ world (chart l) (2*density) (phase n u) t=k*(2*density)) := by
  have bounds:=velocity_bounds l t
  have H:=affine_phase n u (12*(chart l).velocity t) ((chart l).intercept t-k) hn (small_cut bounds _)
  unfold world lineValue
  rw [sub_mul,←add_sub_assoc,sub_mul,←add_sub_assoc,sub_neg,sub_neg,sub_eq_zero,sub_eq_zero] at H
  exact H

theorem pair_phase (l : Fin 120) (s v : Fin 3) (n u : ℤ) (hn : 0<n) :
    rayPair n (world (chart l) n u s) (world (chart l) n u v) s.val v.val ↔
      rayPair (2*density) (world (chart l) (2*density) (phase n u) s)
        (world (chart l) (2*density) (phase n u) v) s.val v.val := by
  let d : ℤ:=4*v.val-4*s.val
  let o : ℤ:=if v.val=(s.val+1)%3 then 5 else 7
  let c:=chart l
  let X:=fun n u=>world c n u s
  let Y:=fun n u=>world c n u v
  have e1 (n u : ℤ) : X n u-o*n=12*c.velocity s*u+(c.intercept s-o)*n := by dsimp [X,world,lineValue];ring
  have e2 (n u : ℤ) : Y n u+(d-o)*n=12*c.velocity v*u+(c.intercept v+d-o)*n := by dsimp [Y,world,lineValue];ring
  have e3 (n u : ℤ) : Y n u-X n u+d*n=12*(c.velocity v-c.velocity s)*u+(c.intercept v-c.intercept s+d)*n := by dsimp [X,Y,world,lineValue];ring
  let B (n u : ℤ) := angSign n (Y n u-X n u+d*n)≠0 ∧
    angSign n (X n u-o*n)=angSign n (Y n u-X n u+d*n) ∧
    angSign n (Y n u+(d-o)*n)=angSign n (Y n u-X n u+d*n)
  change B n u ↔ B (2*density) (phase n u)
  have vs : -2≤c.velocity s ∧ c.velocity s≤2:=velocity_bounds l s
  have vv : -2≤c.velocity v ∧ c.velocity v≤2:=velocity_bounds l v
  dsimp only [B]
  simp only [e1,e2,e3]
  rw [sign_phase _ _ _ _ hn (fun k _=>small_cut vs _),
      sign_phase _ _ _ _ hn (all_cuts (pair_cuts l s v)),
      sign_phase _ _ _ _ hn (fun k _=>small_cut vv _)]

theorem good_phase (l : Fin 120) (n u : ℤ) (hn : 0<n) :
    goodWorld n (world (chart l) n u) ↔
    goodWorld (2*density) (world (chart l) (2*density) (phase n u)) := by
  have bound (t : Fin 3) :=
    And.intro (bound_phase l t n u 0 hn).1
      (And.intro (bound_phase l t n u 12 hn).1 (And.intro (bound_phase l t n u 5 hn).2 (bound_phase l t n u 7 hn).2))
  unfold goodWorld
  refine and_congr ?_ (and_congr (pair_phase l 0 1 n u hn) (and_congr (pair_phase l 0 2 n u hn) (pair_phase l 1 2 n u hn)))
  apply forall_congr'
  intro t
  have h:=bound t
  simp only [zero_mul] at h
  omega

lemma chosen_phase (l : Fin 120) (n u : ℤ) (hn : 0<n) :
    chosen l n u ↔ chosen l (2*density) (phase n u) := by
  unfold chosen
  rw [good_phase l n u hn]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro p
  rw [lies_phase l p n u hn]

end ThreeRays.Charts.Small

namespace ThreeRays.Charts.Small
private theorem p0 : ∀ s : Fin 48, decide (chosen 0 48 s.val)=inCatalog 0 (30*(s.val:ℤ)) := by decide +kernel
private theorem p1 : ∀ s : Fin 48, decide (chosen 1 48 s.val)=inCatalog 1 (30*(s.val:ℤ)) := by decide +kernel
private theorem p2 : ∀ s : Fin 48, decide (chosen 2 48 s.val)=inCatalog 2 (30*(s.val:ℤ)) := by decide +kernel
private theorem p3 : ∀ s : Fin 48, decide (chosen 3 48 s.val)=inCatalog 3 (30*(s.val:ℤ)) := by decide +kernel
private theorem p4 : ∀ s : Fin 48, decide (chosen 4 48 s.val)=inCatalog 4 (30*(s.val:ℤ)) := by decide +kernel
private theorem p5 : ∀ s : Fin 48, decide (chosen 5 48 s.val)=inCatalog 5 (30*(s.val:ℤ)) := by decide +kernel
private theorem p6 : ∀ s : Fin 48, decide (chosen 6 48 s.val)=inCatalog 6 (30*(s.val:ℤ)) := by decide +kernel
private theorem p7 : ∀ s : Fin 48, decide (chosen 7 48 s.val)=inCatalog 7 (30*(s.val:ℤ)) := by decide +kernel
private theorem p8 : ∀ s : Fin 48, decide (chosen 8 48 s.val)=inCatalog 8 (30*(s.val:ℤ)) := by decide +kernel
private theorem p9 : ∀ s : Fin 48, decide (chosen 9 48 s.val)=inCatalog 9 (30*(s.val:ℤ)) := by decide +kernel
private theorem p10 : ∀ s : Fin 48, decide (chosen 10 48 s.val)=inCatalog 10 (30*(s.val:ℤ)) := by decide +kernel
private theorem p11 : ∀ s : Fin 48, decide (chosen 11 48 s.val)=inCatalog 11 (30*(s.val:ℤ)) := by decide +kernel
private theorem p12 : ∀ s : Fin 48, decide (chosen 12 48 s.val)=inCatalog 12 (30*(s.val:ℤ)) := by decide +kernel
private theorem p13 : ∀ s : Fin 48, decide (chosen 13 48 s.val)=inCatalog 13 (30*(s.val:ℤ)) := by decide +kernel
private theorem p14 : ∀ s : Fin 48, decide (chosen 14 48 s.val)=inCatalog 14 (30*(s.val:ℤ)) := by decide +kernel
private theorem p15 : ∀ s : Fin 48, decide (chosen 15 48 s.val)=inCatalog 15 (30*(s.val:ℤ)) := by decide +kernel
private theorem p16 : ∀ s : Fin 48, decide (chosen 16 48 s.val)=inCatalog 16 (30*(s.val:ℤ)) := by decide +kernel
private theorem p17 : ∀ s : Fin 48, decide (chosen 17 48 s.val)=inCatalog 17 (30*(s.val:ℤ)) := by decide +kernel
private theorem p18 : ∀ s : Fin 48, decide (chosen 18 48 s.val)=inCatalog 18 (30*(s.val:ℤ)) := by decide +kernel
private theorem p19 : ∀ s : Fin 48, decide (chosen 19 48 s.val)=inCatalog 19 (30*(s.val:ℤ)) := by decide +kernel
private theorem p20 : ∀ s : Fin 48, decide (chosen 20 48 s.val)=inCatalog 20 (30*(s.val:ℤ)) := by decide +kernel
private theorem p21 : ∀ s : Fin 48, decide (chosen 21 48 s.val)=inCatalog 21 (30*(s.val:ℤ)) := by decide +kernel
private theorem p22 : ∀ s : Fin 48, decide (chosen 22 48 s.val)=inCatalog 22 (30*(s.val:ℤ)) := by decide +kernel
private theorem p23 : ∀ s : Fin 48, decide (chosen 23 48 s.val)=inCatalog 23 (30*(s.val:ℤ)) := by decide +kernel
private theorem p24 : ∀ s : Fin 48, decide (chosen 24 48 s.val)=inCatalog 24 (30*(s.val:ℤ)) := by decide +kernel
private theorem p25 : ∀ s : Fin 48, decide (chosen 25 48 s.val)=inCatalog 25 (30*(s.val:ℤ)) := by decide +kernel
private theorem p26 : ∀ s : Fin 48, decide (chosen 26 48 s.val)=inCatalog 26 (30*(s.val:ℤ)) := by decide +kernel
private theorem p27 : ∀ s : Fin 48, decide (chosen 27 48 s.val)=inCatalog 27 (30*(s.val:ℤ)) := by decide +kernel
private theorem p28 : ∀ s : Fin 48, decide (chosen 28 48 s.val)=inCatalog 28 (30*(s.val:ℤ)) := by decide +kernel
private theorem p29 : ∀ s : Fin 48, decide (chosen 29 48 s.val)=inCatalog 29 (30*(s.val:ℤ)) := by decide +kernel
private theorem p30 : ∀ s : Fin 48, decide (chosen 30 48 s.val)=inCatalog 30 (30*(s.val:ℤ)) := by decide +kernel
private theorem p31 : ∀ s : Fin 48, decide (chosen 31 48 s.val)=inCatalog 31 (30*(s.val:ℤ)) := by decide +kernel
private theorem p32 : ∀ s : Fin 48, decide (chosen 32 48 s.val)=inCatalog 32 (30*(s.val:ℤ)) := by decide +kernel
private theorem p33 : ∀ s : Fin 48, decide (chosen 33 48 s.val)=inCatalog 33 (30*(s.val:ℤ)) := by decide +kernel
private theorem p34 : ∀ s : Fin 48, decide (chosen 34 48 s.val)=inCatalog 34 (30*(s.val:ℤ)) := by decide +kernel
private theorem p35 : ∀ s : Fin 48, decide (chosen 35 48 s.val)=inCatalog 35 (30*(s.val:ℤ)) := by decide +kernel
private theorem p36 : ∀ s : Fin 48, decide (chosen 36 48 s.val)=inCatalog 36 (30*(s.val:ℤ)) := by decide +kernel
private theorem p37 : ∀ s : Fin 48, decide (chosen 37 48 s.val)=inCatalog 37 (30*(s.val:ℤ)) := by decide +kernel
private theorem p38 : ∀ s : Fin 48, decide (chosen 38 48 s.val)=inCatalog 38 (30*(s.val:ℤ)) := by decide +kernel
private theorem p39 : ∀ s : Fin 48, decide (chosen 39 48 s.val)=inCatalog 39 (30*(s.val:ℤ)) := by decide +kernel
private theorem p40 : ∀ s : Fin 48, decide (chosen 40 48 s.val)=inCatalog 40 (30*(s.val:ℤ)) := by decide +kernel
private theorem p41 : ∀ s : Fin 48, decide (chosen 41 48 s.val)=inCatalog 41 (30*(s.val:ℤ)) := by decide +kernel
private theorem p42 : ∀ s : Fin 48, decide (chosen 42 48 s.val)=inCatalog 42 (30*(s.val:ℤ)) := by decide +kernel
private theorem p43 : ∀ s : Fin 48, decide (chosen 43 48 s.val)=inCatalog 43 (30*(s.val:ℤ)) := by decide +kernel
private theorem p44 : ∀ s : Fin 48, decide (chosen 44 48 s.val)=inCatalog 44 (30*(s.val:ℤ)) := by decide +kernel
private theorem p45 : ∀ s : Fin 48, decide (chosen 45 48 s.val)=inCatalog 45 (30*(s.val:ℤ)) := by decide +kernel
private theorem p46 : ∀ s : Fin 48, decide (chosen 46 48 s.val)=inCatalog 46 (30*(s.val:ℤ)) := by decide +kernel
private theorem p47 : ∀ s : Fin 48, decide (chosen 47 48 s.val)=inCatalog 47 (30*(s.val:ℤ)) := by decide +kernel
private theorem p48 : ∀ s : Fin 48, decide (chosen 48 48 s.val)=inCatalog 48 (30*(s.val:ℤ)) := by decide +kernel
private theorem p49 : ∀ s : Fin 48, decide (chosen 49 48 s.val)=inCatalog 49 (30*(s.val:ℤ)) := by decide +kernel
private theorem p50 : ∀ s : Fin 48, decide (chosen 50 48 s.val)=inCatalog 50 (30*(s.val:ℤ)) := by decide +kernel
private theorem p51 : ∀ s : Fin 48, decide (chosen 51 48 s.val)=inCatalog 51 (30*(s.val:ℤ)) := by decide +kernel
private theorem p52 : ∀ s : Fin 48, decide (chosen 52 48 s.val)=inCatalog 52 (30*(s.val:ℤ)) := by decide +kernel
private theorem p53 : ∀ s : Fin 48, decide (chosen 53 48 s.val)=inCatalog 53 (30*(s.val:ℤ)) := by decide +kernel
private theorem p54 : ∀ s : Fin 48, decide (chosen 54 48 s.val)=inCatalog 54 (30*(s.val:ℤ)) := by decide +kernel
private theorem p55 : ∀ s : Fin 48, decide (chosen 55 48 s.val)=inCatalog 55 (30*(s.val:ℤ)) := by decide +kernel
private theorem p56 : ∀ s : Fin 48, decide (chosen 56 48 s.val)=inCatalog 56 (30*(s.val:ℤ)) := by decide +kernel
private theorem p57 : ∀ s : Fin 48, decide (chosen 57 48 s.val)=inCatalog 57 (30*(s.val:ℤ)) := by decide +kernel
private theorem p58 : ∀ s : Fin 48, decide (chosen 58 48 s.val)=inCatalog 58 (30*(s.val:ℤ)) := by decide +kernel
private theorem p59 : ∀ s : Fin 48, decide (chosen 59 48 s.val)=inCatalog 59 (30*(s.val:ℤ)) := by decide +kernel
private theorem p60 : ∀ s : Fin 48, decide (chosen 60 48 s.val)=inCatalog 60 (30*(s.val:ℤ)) := by decide +kernel
private theorem p61 : ∀ s : Fin 48, decide (chosen 61 48 s.val)=inCatalog 61 (30*(s.val:ℤ)) := by decide +kernel
private theorem p62 : ∀ s : Fin 48, decide (chosen 62 48 s.val)=inCatalog 62 (30*(s.val:ℤ)) := by decide +kernel
private theorem p63 : ∀ s : Fin 48, decide (chosen 63 48 s.val)=inCatalog 63 (30*(s.val:ℤ)) := by decide +kernel
private theorem p64 : ∀ s : Fin 48, decide (chosen 64 48 s.val)=inCatalog 64 (30*(s.val:ℤ)) := by decide +kernel
private theorem p65 : ∀ s : Fin 48, decide (chosen 65 48 s.val)=inCatalog 65 (30*(s.val:ℤ)) := by decide +kernel
private theorem p66 : ∀ s : Fin 48, decide (chosen 66 48 s.val)=inCatalog 66 (30*(s.val:ℤ)) := by decide +kernel
private theorem p67 : ∀ s : Fin 48, decide (chosen 67 48 s.val)=inCatalog 67 (30*(s.val:ℤ)) := by decide +kernel
private theorem p68 : ∀ s : Fin 48, decide (chosen 68 48 s.val)=inCatalog 68 (30*(s.val:ℤ)) := by decide +kernel
private theorem p69 : ∀ s : Fin 48, decide (chosen 69 48 s.val)=inCatalog 69 (30*(s.val:ℤ)) := by decide +kernel
private theorem p70 : ∀ s : Fin 48, decide (chosen 70 48 s.val)=inCatalog 70 (30*(s.val:ℤ)) := by decide +kernel
private theorem p71 : ∀ s : Fin 48, decide (chosen 71 48 s.val)=inCatalog 71 (30*(s.val:ℤ)) := by decide +kernel
private theorem p72 : ∀ s : Fin 48, decide (chosen 72 48 s.val)=inCatalog 72 (30*(s.val:ℤ)) := by decide +kernel
private theorem p73 : ∀ s : Fin 48, decide (chosen 73 48 s.val)=inCatalog 73 (30*(s.val:ℤ)) := by decide +kernel
private theorem p74 : ∀ s : Fin 48, decide (chosen 74 48 s.val)=inCatalog 74 (30*(s.val:ℤ)) := by decide +kernel
private theorem p75 : ∀ s : Fin 48, decide (chosen 75 48 s.val)=inCatalog 75 (30*(s.val:ℤ)) := by decide +kernel
private theorem p76 : ∀ s : Fin 48, decide (chosen 76 48 s.val)=inCatalog 76 (30*(s.val:ℤ)) := by decide +kernel
private theorem p77 : ∀ s : Fin 48, decide (chosen 77 48 s.val)=inCatalog 77 (30*(s.val:ℤ)) := by decide +kernel
private theorem p78 : ∀ s : Fin 48, decide (chosen 78 48 s.val)=inCatalog 78 (30*(s.val:ℤ)) := by decide +kernel
private theorem p79 : ∀ s : Fin 48, decide (chosen 79 48 s.val)=inCatalog 79 (30*(s.val:ℤ)) := by decide +kernel
private theorem p80 : ∀ s : Fin 48, decide (chosen 80 48 s.val)=inCatalog 80 (30*(s.val:ℤ)) := by decide +kernel
private theorem p81 : ∀ s : Fin 48, decide (chosen 81 48 s.val)=inCatalog 81 (30*(s.val:ℤ)) := by decide +kernel
private theorem p82 : ∀ s : Fin 48, decide (chosen 82 48 s.val)=inCatalog 82 (30*(s.val:ℤ)) := by decide +kernel
private theorem p83 : ∀ s : Fin 48, decide (chosen 83 48 s.val)=inCatalog 83 (30*(s.val:ℤ)) := by decide +kernel
private theorem p84 : ∀ s : Fin 48, decide (chosen 84 48 s.val)=inCatalog 84 (30*(s.val:ℤ)) := by decide +kernel
private theorem p85 : ∀ s : Fin 48, decide (chosen 85 48 s.val)=inCatalog 85 (30*(s.val:ℤ)) := by decide +kernel
private theorem p86 : ∀ s : Fin 48, decide (chosen 86 48 s.val)=inCatalog 86 (30*(s.val:ℤ)) := by decide +kernel
private theorem p87 : ∀ s : Fin 48, decide (chosen 87 48 s.val)=inCatalog 87 (30*(s.val:ℤ)) := by decide +kernel
private theorem p88 : ∀ s : Fin 48, decide (chosen 88 48 s.val)=inCatalog 88 (30*(s.val:ℤ)) := by decide +kernel
private theorem p89 : ∀ s : Fin 48, decide (chosen 89 48 s.val)=inCatalog 89 (30*(s.val:ℤ)) := by decide +kernel
private theorem p90 : ∀ s : Fin 48, decide (chosen 90 48 s.val)=inCatalog 90 (30*(s.val:ℤ)) := by decide +kernel
private theorem p91 : ∀ s : Fin 48, decide (chosen 91 48 s.val)=inCatalog 91 (30*(s.val:ℤ)) := by decide +kernel
private theorem p92 : ∀ s : Fin 48, decide (chosen 92 48 s.val)=inCatalog 92 (30*(s.val:ℤ)) := by decide +kernel
private theorem p93 : ∀ s : Fin 48, decide (chosen 93 48 s.val)=inCatalog 93 (30*(s.val:ℤ)) := by decide +kernel
private theorem p94 : ∀ s : Fin 48, decide (chosen 94 48 s.val)=inCatalog 94 (30*(s.val:ℤ)) := by decide +kernel
private theorem p95 : ∀ s : Fin 48, decide (chosen 95 48 s.val)=inCatalog 95 (30*(s.val:ℤ)) := by decide +kernel
private theorem p96 : ∀ s : Fin 48, decide (chosen 96 48 s.val)=inCatalog 96 (30*(s.val:ℤ)) := by decide +kernel
private theorem p97 : ∀ s : Fin 48, decide (chosen 97 48 s.val)=inCatalog 97 (30*(s.val:ℤ)) := by decide +kernel
private theorem p98 : ∀ s : Fin 48, decide (chosen 98 48 s.val)=inCatalog 98 (30*(s.val:ℤ)) := by decide +kernel
private theorem p99 : ∀ s : Fin 48, decide (chosen 99 48 s.val)=inCatalog 99 (30*(s.val:ℤ)) := by decide +kernel
private theorem p100 : ∀ s : Fin 48, decide (chosen 100 48 s.val)=inCatalog 100 (30*(s.val:ℤ)) := by decide +kernel
private theorem p101 : ∀ s : Fin 48, decide (chosen 101 48 s.val)=inCatalog 101 (30*(s.val:ℤ)) := by decide +kernel
private theorem p102 : ∀ s : Fin 48, decide (chosen 102 48 s.val)=inCatalog 102 (30*(s.val:ℤ)) := by decide +kernel
private theorem p103 : ∀ s : Fin 48, decide (chosen 103 48 s.val)=inCatalog 103 (30*(s.val:ℤ)) := by decide +kernel
private theorem p104 : ∀ s : Fin 48, decide (chosen 104 48 s.val)=inCatalog 104 (30*(s.val:ℤ)) := by decide +kernel
private theorem p105 : ∀ s : Fin 48, decide (chosen 105 48 s.val)=inCatalog 105 (30*(s.val:ℤ)) := by decide +kernel
private theorem p106 : ∀ s : Fin 48, decide (chosen 106 48 s.val)=inCatalog 106 (30*(s.val:ℤ)) := by decide +kernel
private theorem p107 : ∀ s : Fin 48, decide (chosen 107 48 s.val)=inCatalog 107 (30*(s.val:ℤ)) := by decide +kernel
private theorem p108 : ∀ s : Fin 48, decide (chosen 108 48 s.val)=inCatalog 108 (30*(s.val:ℤ)) := by decide +kernel
private theorem p109 : ∀ s : Fin 48, decide (chosen 109 48 s.val)=inCatalog 109 (30*(s.val:ℤ)) := by decide +kernel
private theorem p110 : ∀ s : Fin 48, decide (chosen 110 48 s.val)=inCatalog 110 (30*(s.val:ℤ)) := by decide +kernel
private theorem p111 : ∀ s : Fin 48, decide (chosen 111 48 s.val)=inCatalog 111 (30*(s.val:ℤ)) := by decide +kernel
private theorem p112 : ∀ s : Fin 48, decide (chosen 112 48 s.val)=inCatalog 112 (30*(s.val:ℤ)) := by decide +kernel
private theorem p113 : ∀ s : Fin 48, decide (chosen 113 48 s.val)=inCatalog 113 (30*(s.val:ℤ)) := by decide +kernel
private theorem p114 : ∀ s : Fin 48, decide (chosen 114 48 s.val)=inCatalog 114 (30*(s.val:ℤ)) := by decide +kernel
private theorem p115 : ∀ s : Fin 48, decide (chosen 115 48 s.val)=inCatalog 115 (30*(s.val:ℤ)) := by decide +kernel
private theorem p116 : ∀ s : Fin 48, decide (chosen 116 48 s.val)=inCatalog 116 (30*(s.val:ℤ)) := by decide +kernel
private theorem p117 : ∀ s : Fin 48, decide (chosen 117 48 s.val)=inCatalog 117 (30*(s.val:ℤ)) := by decide +kernel
private theorem p118 : ∀ s : Fin 48, decide (chosen 118 48 s.val)=inCatalog 118 (30*(s.val:ℤ)) := by decide +kernel
private theorem p119 : ∀ s : Fin 48, decide (chosen 119 48 s.val)=inCatalog 119 (30*(s.val:ℤ)) := by decide +kernel
theorem sample48 (l : Fin 120) (s : Fin 48) : decide (chosen l 48 s.val)=inCatalog l (30*(s.val:ℤ)) := by
  obtain ⟨l,hl⟩:=l
  interval_cases l
  · exact p0 s
  · exact p1 s
  · exact p2 s
  · exact p3 s
  · exact p4 s
  · exact p5 s
  · exact p6 s
  · exact p7 s
  · exact p8 s
  · exact p9 s
  · exact p10 s
  · exact p11 s
  · exact p12 s
  · exact p13 s
  · exact p14 s
  · exact p15 s
  · exact p16 s
  · exact p17 s
  · exact p18 s
  · exact p19 s
  · exact p20 s
  · exact p21 s
  · exact p22 s
  · exact p23 s
  · exact p24 s
  · exact p25 s
  · exact p26 s
  · exact p27 s
  · exact p28 s
  · exact p29 s
  · exact p30 s
  · exact p31 s
  · exact p32 s
  · exact p33 s
  · exact p34 s
  · exact p35 s
  · exact p36 s
  · exact p37 s
  · exact p38 s
  · exact p39 s
  · exact p40 s
  · exact p41 s
  · exact p42 s
  · exact p43 s
  · exact p44 s
  · exact p45 s
  · exact p46 s
  · exact p47 s
  · exact p48 s
  · exact p49 s
  · exact p50 s
  · exact p51 s
  · exact p52 s
  · exact p53 s
  · exact p54 s
  · exact p55 s
  · exact p56 s
  · exact p57 s
  · exact p58 s
  · exact p59 s
  · exact p60 s
  · exact p61 s
  · exact p62 s
  · exact p63 s
  · exact p64 s
  · exact p65 s
  · exact p66 s
  · exact p67 s
  · exact p68 s
  · exact p69 s
  · exact p70 s
  · exact p71 s
  · exact p72 s
  · exact p73 s
  · exact p74 s
  · exact p75 s
  · exact p76 s
  · exact p77 s
  · exact p78 s
  · exact p79 s
  · exact p80 s
  · exact p81 s
  · exact p82 s
  · exact p83 s
  · exact p84 s
  · exact p85 s
  · exact p86 s
  · exact p87 s
  · exact p88 s
  · exact p89 s
  · exact p90 s
  · exact p91 s
  · exact p92 s
  · exact p93 s
  · exact p94 s
  · exact p95 s
  · exact p96 s
  · exact p97 s
  · exact p98 s
  · exact p99 s
  · exact p100 s
  · exact p101 s
  · exact p102 s
  · exact p103 s
  · exact p104 s
  · exact p105 s
  · exact p106 s
  · exact p107 s
  · exact p108 s
  · exact p109 s
  · exact p110 s
  · exact p111 s
  · exact p112 s
  · exact p113 s
  · exact p114 s
  · exact p115 s
  · exact p116 s
  · exact p117 s
  · exact p118 s
  · exact p119 s
end ThreeRays.Charts.Small

namespace ThreeRays.Charts

abbrev Grid (n : ℕ) := Fin 3 → Fin n
def position {n : ℕ} (p : Grid n) (t : Fin 3) : ℤ := 12*((p t).val:ℤ)
def lattice (c : Chart) (n : ℕ) : Prop := ∀ t, (12:ℤ)∣c.intercept t*n

theorem anchor_world (l : Fin 120) (n u : ℤ) :
    world (chart l) n u (chart l).anchor=12*u := by
  obtain ⟨v,b⟩:=anchor_data l
  simp only [world,lineValue,v,b,mul_one,zero_mul,add_zero]

theorem world_lies (l : Fin 120) (n u : ℤ) : lies (chart l) n (world (chart l) n u) := by
  intro t
  rw [anchor_world]
  unfold world lineValue
  ring

theorem position_world {n : ℕ} (p : Grid n) (l : Fin 120) (h : lies (chart l) n (position p)) :
    position p=world (chart l) n ((p (chart l).anchor).val:ℤ) := by
  funext t
  have e:=h t
  unfold world lineValue
  rw [e]
  unfold position
  ring

theorem lattice_of_position {n : ℕ} (p : Grid n) (l : Fin 120) (h : lies (chart l) n (position p)) :
    lattice (chart l) n := by
  intro t
  use (p t).val-(chart l).velocity t*((p (chart l).anchor).val:ℤ)
  have e:=h t
  unfold position at e
  linear_combination -e

theorem divides_world {n : ℕ} (c : Chart) (u : ℤ) (h : lattice c n) (t : Fin 3) :
    (12:ℤ)∣world c n u t := by
  unfold world lineValue
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (h t)

def unscale {n : ℕ} (x : Fin 3→ℤ) (good : goodWorld n x) : Grid n :=
  fun t=>⟨(x t/12).toNat,by have h:=good.1 t;omega⟩

lemma unscale_eq {n : ℕ} (x : Fin 3→ℤ) (good : goodWorld n x) (hd : ∀t, (12:ℤ)∣x t) :
    position (unscale x good)=x := by
  funext t
  have lo:= (good.1 t).1
  change 12*((x t/12).toNat:ℤ)=x t
  rw [Int.toNat_of_nonneg (Int.ediv_nonneg lo (by decide))]
  exact Int.mul_ediv_cancel_of_dvd (hd t)

theorem position_injective {n : ℕ} : Function.Injective (position (n:=n)) := by
  intro p q h
  funext t
  apply Fin.ext
  have e:=congrFun h t
  unfold position at e
  omega

lemma pair_condition (n s i v j : ℕ) : AngularGrid.hit n s i v j ↔
    PairCount.active n i ∧ PairCount.active n j ∧ rayPair n (12*(i:ℤ)) (12*(j:ℤ)) s v := by
  unfold AngularGrid.hit rayPair
  dsimp only
  set o : ℤ:=if v=(s+1)%3 then 5 else 7
  rw [show 4*(n:ℤ)*v+12*j-(4*n*s+12*i)=12*j-12*i+(4*v-4*(s:ℤ))*n by ring,
      show 4*(n:ℤ)*s+12*i-(4*n*s+o*n)=12*i-o*n by ring,
      show 4*(n:ℤ)*v+12*j-(4*n*s+o*n)=12*j+(4*v-4*(s:ℤ)-o)*n by ring]

theorem geometric_conditions {n : ℕ} (p : Grid n) :
    goodWorld n (position p) ↔ AngularGrid.proper n (p 0).val (p 1).val (p 2).val := by
  have active (t : Fin 3) : (0≤position p t ∧ position p t<12*n ∧ position p t≠5*n ∧ position p t≠7*n) ↔
      PairCount.active n (p t).val := by
    have bound:=(p t).isLt
    unfold position PairCount.active
    omega
  have all : (∀ t, PairCount.active n (p t).val) ↔
      PairCount.active n (p 0).val ∧ PairCount.active n (p 1).val ∧ PairCount.active n (p 2).val := by
    constructor
    · intro h;exact ⟨h 0,h 1,h 2⟩
    · intro h t;fin_cases t <;> tauto
  unfold goodWorld AngularGrid.proper
  rw [forall_congr' active,all]
  simp only [pair_condition,position]
  tauto

end ThreeRays.Charts

namespace ThreeRays.Charts

abbrev ArcIndex := Fin arcs.length
def arc (j : ArcIndex) := arcs.get j

lemma arc_mem (i : ArcIndex) : arc i∈arcs := List.get_mem _ _

lemma id_bounds : ∀ i : ArcIndex, (arc i).id<120 := by decide +kernel
def arcChart (i : ArcIndex) : Fin 120 := ⟨(arc i).id,id_bounds i⟩

def separate (a b : Arc) : Prop :=
  a.hi<b.lo ∨ (a.hi=b.lo ∧ (a.highAdjustment≠0 ∨ b.lowAdjustment=0))
instance (a b : Arc) : Decidable (separate a b) := by unfold separate;infer_instance

lemma ordered_arcs : ∀ i j : ArcIndex, i.val<j.val → (arc i).id=(arc j).id → separate (arc i) (arc j) := by decide +kernel

lemma separate_excludes (a b : Arc) (s : ℤ) (h : separate a b) :
    sampleRange a s=true → sampleRange b s=true → False := by
  unfold separate at h
  unfold sampleRange
  split_ifs <;> simp <;> omega

lemma unique_arc {i j : ArcIndex} {s : ℤ} (id : (arc i).id=(arc j).id)
    (hi : sampleRange (arc i) s=true) (hj : sampleRange (arc j) s=true) : i=j := by
  by_contra neq
  rcases lt_or_gt_of_ne neq with lt|gt
  · exact separate_excludes _ _ _ (ordered_arcs _ _ lt id) hi hj
  · exact separate_excludes _ _ _ (ordered_arcs _ _ gt id.symm) hj hi

lemma catalog_iff (l : Fin 120) (s : ℤ) : inCatalog l s=true ↔
    ∃ i : ArcIndex, arcChart i=l ∧ sampleRange (arc i) s=true := by
  simp only [inCatalog,List.any_eq_true,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨r,mem,h,e⟩
    obtain ⟨i,rfl⟩:=List.mem_iff_get.mp mem
    exact ⟨i,Fin.ext h,e⟩
  · rintro ⟨i,eq,e⟩
    exact ⟨arc i,arc_mem i,congrArg Fin.val eq,e⟩

instance (c : Chart) (n : ℕ) : Decidable (lattice c n) := by unfold lattice;infer_instance

lemma lattice_period (c : Chart) (n : ℕ) : lattice c n ↔ lattice c (n%12) := by
  apply forall_congr'
  intro t
  have e : (12:ℤ)∣(n:ℤ)-(n%12:ℕ) := by
    use (n/12:ℕ)
    have h:=Nat.mod_add_div n 12
    omega
  have d : (12:ℤ)∣c.intercept t*(n:ℤ)-c.intercept t*(n%12:ℕ) := by
    rw [←mul_sub]
    exact dvd_mul_of_dvd_right e _
  exact (dvd_iff_dvd_of_dvd_sub d)

lemma lattice_residue : ∀ i : ArcIndex, ∀ r : Fin 12, lattice (chart (arcChart i)) r.val ↔ (arc i).divisor∣r.val := by decide +kernel

lemma div12 : ∀ i : ArcIndex, (arc i).divisor∣12 := by decide +kernel

lemma lattice_arc (i : ArcIndex) (n : ℕ) : lattice (chart (arcChart i)) n ↔ (arc i).divisor∣n := by
  rw [lattice_period]
  have h:=lattice_residue i ⟨n%12,Nat.mod_lt n (by decide)⟩
  change lattice (chart (arcChart i)) (n%12) ↔ (arc i).divisor∣n%12 at h
  rw [h]
  exact Nat.dvd_mod_iff (div12 i)

end ThreeRays.Charts

namespace ThreeRays.Charts

def lowerCut (r : Arc) (n : ℕ) := (r.lo*n-r.lowAdjustment)/24
def upperCut (r : Arc) (n : ℕ) := (r.hi*n-r.highAdjustment)/24
def window (r : Arc) (n : ℕ) (i : ℤ) := lowerCut r n < i ∧ i≤upperCut r n

def wellFormed (r : Arc) : Prop :=
  0<r.lo ∧ r.lo<r.hi ∧ r.hi<24 ∧ (r.lowAdjustment=0 ∨ r.lowAdjustment=1) ∧
  (r.highAdjustment=0 ∨ r.highAdjustment=1)
instance (r : Arc) : Decidable (wellFormed r) := by unfold wellFormed;infer_instance
lemma arc_bounds : ∀ r∈arcs, wellFormed r := by decide +kernel

lemma phase24 (n u k : ℤ) (hn : 0<n := by omega) :
    (24*u < k*n ↔ phase n u<60*k) ∧ (24*u=k*n ↔ phase n u=60*k) := by
  have h:=phase_cut n u (30*k) hn
  change (720*u < 30*k*n ↔ phase n u<2*(30*k)) ∧
    (720*u=30*k*n ↔ phase n u=2*(30*k)) at h
  rw [show 720*u=30*(24*u) by ring,show 30*k*n=30*(k*n) by ring,
    mul_lt_mul_iff_right₀ (show (0:ℤ)<30 by decide),mul_right_inj' (show (30:ℤ)≠0 by decide),
    show 2*(30*k)=60*k by ring] at h
  exact h

lemma phase_bounded (n : ℕ) (hn : 0<n) (i : Fin n) :
    0≤phase n i.val ∧ phase n i.val<1440 := by
  have a:=phase_cut n i.val 0 (show (0:ℤ)<n by omega)
  have b:=phase_cut n i.val 720 (show (0:ℤ)<n by omega)
  have hi:=i.isLt
  norm_num [density] at a b
  omega

lemma window_sample (r : Arc) (wr : wellFormed r) (n : ℕ) (hn : 0<n) (i : ℤ) :
    window r n i ↔ sampleRange r (phase n i)=true := by
  have lo:=phase24 n i r.lo
  have hi:=phase24 n i r.hi
  rcases wr with ⟨_,_,_,a,b⟩
  unfold window lowerCut upperCut sampleRange
  rcases a with a|a <;> rcases b with b|b <;> simp [a,b] <;> omega

lemma endpoints (r : Arc) (wr : wellFormed r) (n : ℕ) (hn : 0<n) :
    -1≤lowerCut r n ∧ lowerCut r n≤upperCut r n ∧ upperCut r n<(n:ℤ) := by
  rcases wr with ⟨a,b,c,d,e⟩
  have nh : (0:ℤ)<n := by exact_mod_cast hn
  have left : 0≤r.lo*n := by positivity
  have mid : r.lo*n+1≤r.hi*n := by nlinarith [mul_nonneg (show 0≤r.hi-r.lo-1 by omega) nh.le]
  have right : r.hi*n<24*(n:ℤ) := by nlinarith [mul_nonneg (show 0≤24-r.hi-1 by omega) nh.le]
  unfold lowerCut upperCut
  omega

abbrev Window (r : Arc) (n : ℕ) := {u : Fin n // window r n u.val}

def windowEquiv (r : Arc) (wr : wellFormed r) (n : ℕ) (hn : 0<n) :
    Window r n ≃ ↥(Finset.Ioc (lowerCut r n) (upperCut r n)) where
  toFun u:=⟨u.val.val,Finset.mem_Ioc.mpr u.property⟩
  invFun k:=by
    have h:=Finset.mem_Ioc.mp k.property
    have bound:=endpoints r wr n hn
    refine ⟨⟨k.val.toNat,by omega⟩,?_⟩
    change lowerCut r n < (k.val.toNat:ℤ) ∧ (k.val.toNat:ℤ)≤upperCut r n
    omega
  left_inv x:=by apply Subtype.ext;apply Fin.ext; simp
  right_inv x:=by
    apply Subtype.ext
    have b:=endpoints r wr n hn
    have h:=Finset.mem_Ioc.mp x.property
    change (x.val.toNat:ℤ)=x.val
    omega

theorem window_card (r : Arc) (wr : wellFormed r) (n : ℕ) (hn : 0<n) :
    (Nat.card (Window r n):ℤ)=upperCut r n-lowerCut r n := by
  rw [Nat.card_congr (windowEquiv r wr n hn),Nat.card_eq_finsetCard,Int.card_Ioc]
  have h:=endpoints r wr n hn
  omega

end ThreeRays.Charts

namespace ThreeRays.Charts

abbrev Ordinary (n : ℕ) := {p : Grid n //
  goodWorld n (position p) ∧ ∃ l : Fin 120, lies (chart l) n (position p)}

abbrev Allowed (n : ℕ) (l : Fin 120) := {u : Fin n //
  lattice (chart l) n ∧ chosen l n u.val}

abbrev Tagged (n : ℕ) := (l : Fin 120) × Allowed n l

def fromParameter {n : ℕ} (t : Tagged n) : Ordinary n :=
  let l:=t.1
  let u:ℤ:=t.2.val.val
  let x:=world (chart l) n u
  let good:=t.2.property.2.1
  let hd:=divides_world (chart l) u t.2.property.1
  ⟨unscale x good, by
    rw [unscale_eq x good hd]
    exact ⟨good,l,world_lies l _ _⟩⟩

lemma read_parameter {n : ℕ} (t : Tagged n) :
    position (fromParameter t).val=world (chart t.1) n t.2.val.val :=
  unscale_eq _ t.2.property.2.1 (divides_world _ _ t.2.property.1)

lemma first_unique {n : ℕ} (s t : Tagged n) (e : fromParameter s=fromParameter t) : s.1=t.1 := by
  have h:=congrArg (fun p : Ordinary n=>position p.val) e
  change position (fromParameter s).val=position (fromParameter t).val at h
  rw [read_parameter,read_parameter] at h
  apply le_antisymm
  · apply le_of_not_gt
    intro lt
    apply s.2.property.2.2 t.1 lt
    rw [h]
    exact world_lies _ _ _
  · apply le_of_not_gt
    intro lt
    apply t.2.property.2.2 s.1 lt
    rw [←h]
    exact world_lies _ _ _

theorem fromParameter_injective (n : ℕ) : Function.Injective (fromParameter (n:=n)) := by
  intro s t e
  have id:=first_unique s t e
  have h:=congrArg (fun p : Ordinary n=>position p.val) e
  change position (fromParameter s).val=position (fromParameter t).val at h
  rw [read_parameter,read_parameter] at h
  obtain ⟨l,u⟩:=s
  obtain ⟨q,v⟩:=t
  change l=q at id
  subst q
  have h':=congrFun h (chart l).anchor
  change world (chart l) n u.val.val (chart l).anchor=world (chart l) n v.val.val (chart l).anchor at h'
  rw [anchor_world,anchor_world] at h'
  have same : u=v := by apply Subtype.ext;apply Fin.ext;omega
  rw [same]

theorem fromParameter_surjective (n : ℕ) : Function.Surjective (fromParameter (n:=n)) := by
  classical
  intro p
  let S:=Finset.univ.filter (fun l : Fin 120=>lies (chart l) n (position p.val))
  have nonempty : S.Nonempty := by
    obtain ⟨l,hl⟩:=p.property.2
    exact ⟨l,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩⟩
  let l:=S.min' nonempty
  have member : l∈S:=Finset.min'_mem _ _
  have lives:lies (chart l) n (position p.val):=(Finset.mem_filter.mp member).2
  let u:=p.val (chart l).anchor
  have e : position p.val=world (chart l) n u.val:=position_world p.val l lives
  have ch : chosen l n u.val := by
    refine ⟨e ▸ p.property.1,?_⟩
    intro q hq eq
    have mem : q∈S:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,e ▸ eq⟩
    exact (not_le_of_gt hq) (Finset.min'_le _ _ mem)
  let t : Tagged n:=⟨l,⟨u,lattice_of_position p.val l lives,ch⟩⟩
  refine ⟨t,Subtype.ext (position_injective ?_)⟩
  rw [read_parameter]
  exact e.symm

noncomputable def ordinaryEquiv (n : ℕ) : Tagged n ≃ Ordinary n :=
  Equiv.ofBijective fromParameter ⟨fromParameter_injective n,fromParameter_surjective n⟩

end ThreeRays.Charts

namespace ThreeRays.Charts

def SampleCertificate : Prop :=
  ∀ l : Fin 120, ∀ s : Fin 1440, decide (chosen l (2*density) s.val)=inCatalog l s.val

theorem chosen_ranges (cert : SampleCertificate) {n : ℕ} (hn : 0<n) (l : Fin 120) (u : Fin n) :
    chosen l n u.val ↔ ∃ i : ArcIndex, arcChart i=l ∧ window (arc i) n u.val := by
  have bound:=phase_bounded n hn u
  let s : Fin 1440:=⟨(phase n u.val).toNat,by omega⟩
  have e:=(cert l s)
  have cast : (s.val:ℤ)=phase n u.val := by dsimp [s];omega
  rw [cast] at e
  rw [chosen_phase l n u.val (by omega)]
  have d : chosen l (2*density) (phase n u.val) ↔ inCatalog l (phase n u.val)=true := by
    rw [←e,decide_eq_true_eq]
  rw [d,catalog_iff]
  apply exists_congr
  intro i
  rw [window_sample _ (arc_bounds _ (arc_mem i)) _ hn]

abbrev IntervalParam (n : ℕ) (i : ArcIndex) := {u : Fin n // (arc i).divisor∣n ∧ window (arc i) n u.val}
abbrev IntervalTags (n : ℕ) := (i : ArcIndex) × IntervalParam n i

def toChart (cert : SampleCertificate) {n : ℕ} (hn : 0<n) (k : IntervalTags n) : Tagged n :=
  ⟨arcChart k.1,k.2.val,(lattice_arc k.1 n).2 k.2.property.1,
    (chosen_ranges cert hn _ _).2 ⟨k.1,rfl,k.2.property.2⟩⟩

theorem byRange_inj (cert : SampleCertificate) {n : ℕ} (hn : 0<n) : Function.Injective (toChart cert hn) := by
  intro k j h
  have same:=congrArg (fun t : Tagged n=>t.1.val) h
  have point:=congrArg (fun t : Tagged n=>t.2.val) h
  change (arc k.1).id=(arc j.1).id at same
  change k.2.val=j.2.val at point
  have a:=(window_sample _ (arc_bounds _ (arc_mem k.1)) n hn _).1 k.2.property.2
  have b:=(window_sample _ (arc_bounds _ (arc_mem j.1)) n hn _).1 j.2.property.2
  rw [point] at a
  have id:=unique_arc same a b
  obtain ⟨ki,u⟩:=k
  obtain ⟨ji,v⟩:=j
  change ki=ji at id
  subst ji
  have uv : u=v:=Subtype.ext point
  rw [uv]

theorem byRange_surj (cert : SampleCertificate) {n : ℕ} (hn : 0<n) : Function.Surjective (toChart cert hn) := by
  rintro ⟨l,⟨u,ad,ch⟩⟩
  obtain ⟨i,h,w⟩:=(chosen_ranges cert hn l u).1 ch
  subst l
  exact ⟨⟨i,u,(lattice_arc i n).1 ad,w⟩,rfl⟩

noncomputable def byRange (cert : SampleCertificate) {n : ℕ} (hn : 0<n) : IntervalTags n ≃ Ordinary n :=
  (Equiv.ofBijective (toChart cert hn) ⟨byRange_inj cert hn,byRange_surj cert hn⟩).trans (ordinaryEquiv n)

lemma interval_card (n : ℕ) (hn : 0<n) (i : ArcIndex) :
    (Nat.card (IntervalParam n i):ℤ)=countArc (arc i) n := by
  by_cases h : (arc i).divisor∣n
  · let e : IntervalParam n i ≃ Window (arc i) n :=
      Equiv.subtypeEquivRight (fun _=>and_iff_right h)
    rw [Nat.card_congr e,window_card _ (arc_bounds _ (arc_mem i)) n hn]
    simp [countArc,upperCut,lowerCut,Nat.mod_eq_zero_of_dvd h]
  · letI : IsEmpty (IntervalParam n i) := ⟨fun u=>h u.property.1⟩
    rw [Nat.card_of_isEmpty]
    simp [countArc,show n%(arc i).divisor≠0 from fun e=>h (Nat.dvd_of_mod_eq_zero e)]

theorem ordinary_card (cert : SampleCertificate) (n : ℕ) (hn : 0<n) :
    (Nat.card (Ordinary n):ℤ)=ordinaryCount n := by
  rw [←Nat.card_congr (byRange cert hn)]
  change (Nat.card ((i : ArcIndex) × IntervalParam n i):ℤ)=_
  rw [Nat.card_sigma,Nat.cast_sum]
  simp_rw [interval_card n hn]
  unfold ordinaryCount
  rw [←List.sum_ofFn]
  congr 1

end ThreeRays.Charts

namespace ThreeRays.AngularGrid

/-- For a fixed pair of thirtieth roots the six-root test is linear in the
third root. Codes thirty and thirty-one denote every root and no root. -/
def solutionRows : Array ℕ := #[0x22190a63a12a5b1ae7c2329d2b6be33adf3a0,0x1fffcbf47d7fffe11fffffafff7fff3fffffd,0x3e0f8cbffb1df8fe7ffd7f6ffffffff3fd7ffc,0x3ff008a96c25ffd7f6ffefffff1ffff3ffebfb,0x3fbe00ae9d6dfbfffffe3ffffffffff3fffffa,0x339ce7d9ce739ce739ce739ce739ce739ce739,0x3ffac0a0fff7fffffafffffffffffff3fffff8,0x2df8acbf077fffff7ffffffd7ffffff3fffff7,0x3f2724bf083ffff3fffeffffff5ffff3fffef6,0x270620a3ffc1fefffcffffbffffafff3fc7ff5,0x3ffffcbffffe0ffffffffffffffffff3fffff4,0x3edf9cbfffc3f07ffffff9ffffffd7f3fffeb3,0x3ff4fcbff8bfff83ffffffffff7ffff3ffdbf2,0x1cbffcbf1ffffffc1fff7ffe7ffffff3fbfff1,0x1bf47ca4ffc5ffffe0fffbfffffbfff38fd7f0,0x3ffffcbfffffffffff07fffffffffff3ffffef,0x3e9f98bff8fffffc3ff83fffff9ffeb3fb7e2e,0x3ff3fcbffffff17fe1ffc1ffffffdff3ffce0d,0x3e8ffcbfffc7fffffffffe0ffffcfff3faffec,0x13fffcbf27fffffc5ffffff07fbffff37fc7eb,0x3ffffcbfffffffffffffffff83fffff3ffffea,0x3ff37cbff93fff8ffff8bff0fc1ffef3693969,0xffffcbfffc9ffffe3fffe2fffe0eff35833e8,0x3ffffcbffffff27fffffc7ffffe107f336fd07,0x3ffffcbffffffffffff93ffffc7ff832e4ffe6,0xa5294a5294a5294a5294a5294a5297c5294a5,0x3ffffcbfffffffffe6fffff3fd095c32010fe4,0x3e4ffcbfffcdfffcfffa3e9ffd8e8d73c07fe3,0x3ff27cbfffffffa3e9ffd7f6fe12fff3bf83e2,0x3ffffcbff9fff4fffffb5dfffe7fb7f3fffc01]
def fastGrid (a b c : Fin 30) : Bool :=
  let k:=(solutionRows[a.val]! >>> (5*b.val))%32
  k==30 || k==c.val

theorem fast_grid_exact : ∀ a b c : Fin 30, gridTest a b c=fastGrid a b c := by decide +kernel

end ThreeRays.AngularGrid

namespace ThreeRays.AngularGrid

def listed (a b c : ℕ) : Bool :=
  match a with
  | 8 => (b==39 && c==26) || (b==44 && c==27)
  | 9 => (b==38 && c==26) || (b==46 && c==28)
  | 14 => (b==38 && c==27) || (b==51 && c==32)
  | 16 => (b==39 && c==28) || (b==52 && c==33)
  | 21 => (b==44 && c==32) || (b==52 && c==34)
  | 22 => (b==46 && c==33) || (b==51 && c==34)
  | 26 => (b==8 && c==39) || (b==9 && c==38) || (b==32 && c==33) || (b==33 && c==32)
  | 27 => (b==8 && c==44) || (b==14 && c==38) || (b==28 && c==34) || (b==34 && c==28)
  | 28 => (b==9 && c==46) || (b==16 && c==39) || (b==27 && c==34) || (b==34 && c==27)
  | 32 => (b==14 && c==51) || (b==21 && c==44) || (b==26 && c==33) || (b==33 && c==26)
  | 33 => (b==16 && c==52) || (b==22 && c==46) || (b==26 && c==32) || (b==32 && c==26)
  | 34 => (b==21 && c==52) || (b==22 && c==51) || (b==27 && c==28) || (b==28 && c==27)
  | 38 => (b==26 && c==9) || (b==27 && c==14)
  | 39 => (b==26 && c==8) || (b==28 && c==16)
  | 44 => (b==27 && c==8) || (b==32 && c==21)
  | 46 => (b==28 && c==9) || (b==33 && c==22)
  | 51 => (b==32 && c==14) || (b==34 && c==22)
  | 52 => (b==33 && c==16) || (b==34 && c==21)
  | _ => false

def exceptional (a b c : Fin 60) : Bool :=
  gridTest (residue a.val) (residue b.val) (residue c.val) &&
    !decide (liftIndices 60 (24*a.val) (24*b.val) (24*c.val)) &&
    decide (proper 60 a.val b.val c.val)

/-- Every exceptional proper intersection on the sixty-grid, including the
ordering imposed by the three different vertices. -/
def points : List (Fin 60 × Fin 60 × Fin 60) := [(8,39,26),(8,44,27),(9,38,26),(9,46,28),(14,38,27),(14,51,32),(16,39,28),(16,52,33),(21,44,32),(21,52,34),(22,46,33),(22,51,34),(26,8,39),(26,9,38),(26,32,33),(26,33,32),(27,8,44),(27,14,38),(27,28,34),(27,34,28),(28,9,46),(28,16,39),(28,27,34),(28,34,27),(32,14,51),(32,21,44),(32,26,33),(32,33,26),(33,16,52),(33,22,46),(33,26,32),(33,32,26),(34,21,52),(34,22,51),(34,27,28),(34,28,27),(38,26,9),(38,27,14),(39,26,8),(39,28,16),(44,27,8),(44,32,21),(46,28,9),(46,33,22),(51,32,14),(51,34,22),(52,33,16),(52,34,21)]

lemma points_card : points.length=48 ∧ points.Nodup := by decide +kernel

lemma point_membership (a b c : Fin 60) :
    listed a.val b.val c.val=true ↔ (a,b,c)∈points := by
  obtain ⟨a,ha⟩:=a
  interval_cases a <;> norm_num [listed,points,Prod.mk.injEq,Fin.ext_iff] <;> tauto

/-- There is a single possible residue modulo thirty, except when every
choice or no choice solves the linear equation for the third direction. -/
def bucket (a b : Fin 60) : ℕ :=
  (solutionRows[(residue a.val).val]! >>> (5*(residue b.val).val))%32

def possible (a b : Fin 60) : List (Fin 60) :=
  let k:=bucket a b
  if k=30 then List.finRange 60
  else if hk : k<30 then [⟨k,by omega⟩,⟨k+30,by omega⟩] else []

lemma possible_iff (a b c : Fin 60) :
    fastGrid (residue a.val) (residue b.val) (residue c.val)=true ↔ c∈possible a b := by
  change ((bucket a b==30) || (bucket a b==c.val%30))=true ↔ _
  unfold possible
  by_cases all : bucket a b=30
  · simp [all]
  by_cases small : bucket a b<30
  · simp [all,small,Fin.ext_iff]
    have h:=c.isLt
    omega
  · simp [all,small]
    omega

def testPossible (a b : Fin 60) : Bool :=
  (possible a b).all (fun c=>decide (exceptional a b c=true → listed a.val b.val c.val=true))

lemma checked_possible : ∀ a b, testPossible a b=true := by decide +kernel

def primitivePoint (p : Fin 60 × Fin 60 × Fin 60) : Bool :=
  exceptional p.1 p.2.1 p.2.2 && decide (Nat.gcd 60 (Nat.gcd p.1.val (Nat.gcd p.2.1.val p.2.2.val))=1)

lemma primitive_table : points.all primitivePoint=true := by decide +kernel

lemma checked_points (p : Fin 60 × Fin 60 × Fin 60) (hp : p∈points) :
    exceptional p.1 p.2.1 p.2.2=true ∧ Nat.gcd 60 (Nat.gcd p.1.val (Nat.gcd p.2.1.val p.2.2.val))=1 := by
  have e:=List.all_eq_true.mp primitive_table p hp
  simpa only [primitivePoint,Bool.and_eq_true,decide_eq_true_eq] using e

lemma full_grid (a b c : Fin 60) : exceptional a b c=listed a.val b.val c.val := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    have g : gridTest (residue a.val) (residue b.val) (residue c.val)=true := by
      have hh:=h
      simp only [exceptional,Bool.and_eq_true] at hh
      exact hh.1.1
    rw [fast_grid_exact] at g
    have e:=checked_possible a b
    unfold testPossible at e
    have p:=List.all_eq_true.mp e c ((possible_iff a b c).1 g)
    exact (of_decide_eq_true p) h
  · intro h
    exact (checked_points _ ((point_membership _ _ _).1 h)).1

lemma full_coordinates (a b c : Fin 60) :
    listed a.val b.val c.val=true → Nat.gcd 60 (Nat.gcd a.val (Nat.gcd b.val c.val))=1 :=
  fun h=>(checked_points _ ((point_membership _ _ _).1 h)).2

end ThreeRays.AngularGrid

namespace ThreeRays.AngularGrid

lemma exact_scale {n : ℕ} (i : Fin n) (h : n∣60*i.val) :
    60*i.val=n*(grid60 i).val := by rw [Nat.mul_comm n,grid_exact i h]

lemma exact_scale24 {n : ℕ} (i : Fin n) (h : n∣60*i.val) :
    60*(24*i.val)=n*(24*(grid60 i).val) := by
  calc 60*(24*i.val)=24*(60*i.val) := by ring
       _=24*(n*(grid60 i).val) := by rw [exact_scale i h]
       _=_ := by ring

theorem proper_transfer {n : ℕ} (hn : 0<n) (i j k : Fin n)
    (hi : n∣60*i.val) (hj : n∣60*j.val) (hk : n∣60*k.val) :
    proper n i.val j.val k.val ↔ proper 60 (grid60 i).val (grid60 j).val (grid60 k).val := by
  rw [←rescale_proper 60 n _ _ _ (by decide),←rescale_proper n 60 _ _ _ hn,
    exact_scale i hi,exact_scale j hj,exact_scale k hk,Nat.mul_comm 60 n]

theorem family_transfer {n : ℕ} (hn : 0<n) (i j k : Fin n)
    (hi : n∣60*i.val) (hj : n∣60*j.val) (hk : n∣60*k.val) :
    liftIndices n (24*i.val) (24*j.val) (24*k.val) ↔
      liftIndices 60 (24*(grid60 i).val) (24*(grid60 j).val) (24*(grid60 k).val) := by
  rw [←rescale_parameter 60 n _ _ _ (by decide),←rescale_parameter n 60 _ _ _ hn,
    exact_scale24 i hi,exact_scale24 j hj,exact_scale24 k hk,Nat.mul_comm 60 n]

theorem full_denominator {n a b c : ℕ} (primitive : Nat.gcd 60 (Nat.gcd a (Nat.gcd b c))=1)
    (ha : 60∣n*a) (hb : 60∣n*b) (hc : 60∣n*c) : 60∣n := by
  have d:=Nat.dvd_gcd (show 60∣n*60 from dvd_mul_left _ _) (Nat.dvd_gcd ha (Nat.dvd_gcd hb hc))
  simpa only [Nat.gcd_mul_left,primitive,Nat.mul_one] using d

def lift60 {n : ℕ} (hn : 0<n) (hd : 60∣n) (i : Fin 60) : Fin n :=
  ⟨(n/60)*i.val,by
    have bound:=Nat.mul_lt_mul_of_pos_left i.isLt (show 0<n/60 by omega)
    rwa [Nat.div_mul_cancel hd] at bound⟩

lemma lift_exact {n : ℕ} (hn : 0<n) (hd : 60∣n) (i : Fin 60) :
    60*(lift60 hn hd i).val=n*i.val := by
  change 60*((n/60)*i.val)=n*i.val
  rw [←Nat.mul_assoc,Nat.mul_comm 60,Nat.div_mul_cancel hd]

lemma lift_divides {n : ℕ} (hn : 0<n) (hd : 60∣n) (i : Fin 60) :
    n∣60*(lift60 hn hd i).val := ⟨i.val,lift_exact hn hd i⟩

lemma grid_lift {n : ℕ} (hn : 0<n) (hd : 60∣n) (i : Fin 60) :
    grid60 (lift60 hn hd i)=i := by
  apply Fin.ext
  change 60*(lift60 hn hd i).val/n=i.val
  rw [lift_exact,Nat.mul_div_cancel_left _ hn]

lemma lift_grid {n : ℕ} (hn : 0<n) (hd : 60∣n) (i : Fin n) (h : n∣60*i.val) :
    lift60 hn hd (grid60 i)=i := by
  apply Fin.ext
  apply Nat.eq_of_mul_eq_mul_left (show 0<60 by decide)
  rw [lift_exact,exact_scale i h]

end ThreeRays.AngularGrid

namespace ThreeRays.AngularGrid
open ThreeRays.Model

def independent {n : ℕ} (i j k : Fin n) : Prop :=
  proper n i.val j.val k.val ∧ ¬liftIndices n (24*i.val) (24*j.val) (24*k.val) ∧
    determinant (0,i) (1,j) (2,k)=0

theorem independent_iff {n : ℕ} (hn : 0<n) (i j k : Fin n) :
    independent i j k ↔ (n∣60*i.val ∧ n∣60*j.val ∧ n∣60*k.val ∧
      listed (grid60 i).val (grid60 j).val (grid60 k).val=true) := by
  rw [independent,concurrency_iff_grid hn]
  constructor
  · rintro ⟨pr,np,h⟩
    obtain ⟨a,b,c,g⟩:=h.resolve_left np
    refine ⟨a,b,c,?_⟩
    rw [←full_grid,exceptional,Bool.and_eq_true,Bool.and_eq_true]
    exact ⟨⟨(grid_directions_iff _ _ _).1 g,by simpa using np ∘ (family_transfer hn i j k a b c).2⟩,
      by simpa using (proper_transfer hn i j k a b c).1 pr⟩
  · rintro ⟨a,b,c,h⟩
    rw [←full_grid,exceptional,Bool.and_eq_true,Bool.and_eq_true] at h
    obtain ⟨⟨g,np⟩,pr⟩:=h
    exact ⟨(proper_transfer hn i j k a b c).2 (by simpa using pr),
      fun e=> (show ¬_ from by simpa using np) ((family_transfer hn i j k a b c).1 e),
      Or.inr ⟨a,b,c,(grid_directions_iff _ _ _).2 g⟩⟩

abbrev T (n : ℕ) := Fin n × Fin n × Fin n
abbrev Exceptional (n : ℕ) := {t : T n // independent t.1 t.2.1 t.2.2}
abbrev OnList := {t : T 60 // listed t.1.val t.2.1.val t.2.2.val=true}

theorem forces_sixty {n : ℕ} (hn : 0<n) (p : Exceptional n) : 60∣n := by
  obtain ⟨a,b,c,h⟩:=(independent_iff hn _ _ _).1 p.property
  exact full_denominator (full_coordinates _ _ _ h)
    (by rw [←exact_scale _ a];exact dvd_mul_right _ _)
    (by rw [←exact_scale _ b];exact dvd_mul_right _ _)
    (by rw [←exact_scale _ c];exact dvd_mul_right _ _)

noncomputable def listedEquiv (n : ℕ) (hn : 0<n) (hd : 60∣n) : Exceptional n ≃ OnList where
  toFun p:=⟨(grid60 p.val.1,grid60 p.val.2.1,grid60 p.val.2.2),
      ((independent_iff hn _ _ _).1 p.property).2.2.2⟩
  invFun p:=⟨(lift60 hn hd p.val.1,lift60 hn hd p.val.2.1,lift60 hn hd p.val.2.2),
    (independent_iff hn _ _ _).2 ⟨lift_divides hn hd _,lift_divides hn hd _,lift_divides hn hd _,
      by simpa only [grid_lift] using p.property⟩⟩
  left_inv p:=by
    obtain ⟨⟨i,j,k⟩,pr⟩:=p
    obtain ⟨a,b,c,_⟩:=(independent_iff hn i j k).1 pr
    apply Subtype.ext
    change (lift60 hn hd (grid60 i),lift60 hn hd (grid60 j),lift60 hn hd (grid60 k))=(i,j,k)
    rw [lift_grid hn hd i a,lift_grid hn hd j b,lift_grid hn hd k c]
  right_inv p:=by
    obtain ⟨⟨i,j,k⟩,pr⟩:=p
    apply Subtype.ext
    change (grid60 (lift60 hn hd i),grid60 (lift60 hn hd j),grid60 (lift60 hn hd k))=(i,j,k)
    rw [grid_lift,grid_lift,grid_lift]

lemma listed_membership (a b c : Fin 60) :
    listed a.val b.val c.val=true ↔ (a,b,c)∈points := point_membership a b c

theorem listed_card : Nat.card OnList=48 := by
  let U : Finset (T 60):=points.toFinset
  have eqv : OnList ≃ ↥U := Equiv.subtypeEquivRight (fun p=>by
    simp only [U,List.mem_toFinset]
    exact listed_membership _ _ _)
  rw [Nat.card_congr eqv,Nat.card_eq_finsetCard]
  exact (List.toFinset_card_of_nodup points_card.2).trans points_card.1

/-- The exceptional proper triples contribute exactly forty-eight when the
ray order is divisible by sixty and zero at every other order. -/
theorem exceptional_card (n : ℕ) (hn : 0<n) : Nat.card (Exceptional n)=(if 60∣n then 48 else 0) := by
  split_ifs with h
  · exact (Nat.card_congr (listedEquiv n hn h)).trans listed_card
  · letI : IsEmpty (Exceptional n) := ⟨fun p=>h (forces_sixty hn p)⟩
    exact Nat.card_of_isEmpty

end ThreeRays.AngularGrid

namespace ThreeRays.Charts
open ThreeRays.Model AngularGrid

def productGrid (n : ℕ) : T n ≃ Grid n where
  toFun p:=![p.1,p.2.1,p.2.2]
  invFun p:=(p 0,p 1,p 2)
  left_inv p:=rfl
  right_inv p:=by funext t;fin_cases t <;>rfl

def aligned {n : ℕ} (p : T n) : Prop := liftIndices n (24*p.1.val) (24*p.2.1.val) (24*p.2.2.val)

abbrev FamilyTriples (n : ℕ) := {p : T n // proper n p.1.val p.2.1.val p.2.2.val ∧ aligned p}
abbrev Crossings (n : ℕ) := {p : T n // proper n p.1.val p.2.1.val p.2.2.val ∧
  determinant (0,p.1) (1,p.2.1) (2,p.2.2)=0}

lemma product_position {n : ℕ} (p : T n) :
    position (productGrid n p)=coordinates p.1.val p.2.1.val p.2.2.val := by
  funext t;fin_cases t <;>rfl

def familyChart (n : ℕ) (hn : 0<n) : FamilyTriples n ≃ Ordinary n := by
  apply Equiv.subtypeEquiv (productGrid n)
  intro p
  rw [geometric_conditions,product_position]
  change (_ ∧ liftIndices n _ _ _) ↔ (_ ∧ ∃ l : Fin 120, _)
  rw [indexed_coverage hn p.1 p.2.1 p.2.2]
  apply and_congr_right
  intro _
  apply exists_congr
  intro l
  exact param_chart _ _ _ _ _

lemma concurrent_of_aligned {n : ℕ} (hn : 0<n) {p : T n} (h : aligned p) :
    determinant (0,p.1) (1,p.2.1) (2,p.2.2)=0 :=
  (concurrency_iff_grid hn _ _ _).2 (Or.inl h)

noncomputable def splitCrossings (n : ℕ) (hn : 0<n) :
    Crossings n ≃ FamilyTriples n ⊕ Exceptional n := by
  classical
  exact {
    toFun := fun p=>if h : aligned p.val
      then Sum.inl ⟨p.val,p.property.1,h⟩
      else Sum.inr ⟨p.val,p.property.1,h,p.property.2⟩
    invFun := fun x=>match x with
      | Sum.inl p=>⟨p.val,p.property.1,concurrent_of_aligned hn p.property.2⟩
      | Sum.inr p=>⟨p.val,p.property.1,p.property.2.2⟩
    left_inv := by
      intro p
      by_cases h : aligned p.val <;> simp [h]
    right_inv := by
      intro x
      rcases x with p|p
      · exact dif_pos p.property.2
      · exact dif_neg p.property.2.1
  }

theorem crossings_count (cert : SampleCertificate) (n : ℕ) (hn : 0<n) :
    4*(Nat.card (Crossings n):ℤ)=(tripleRow n).1*n+(tripleRow n).2 := by
  letI : Finite (FamilyTriples n) := Finite.of_injective _ Subtype.val_injective
  letI : Finite (Exceptional n) := Finite.of_injective _ Subtype.val_injective
  have e:=Nat.card_congr (splitCrossings n hn)
  rw [Nat.card_sum,Nat.card_congr (familyChart n hn),exceptional_card n hn] at e
  rw [e,Nat.cast_add,ordinary_card cert n hn]
  have c : ((if 60∣n then 48 else 0 : ℕ):ℤ)=extraCount n := by
    unfold extraCount
    by_cases h : n%60=0
    · simp [h,Nat.dvd_of_mod_eq_zero h]
    · simp [h,show ¬60∣n from fun d=>h (Nat.mod_eq_zero_of_dvd d)]
  rw [c]
  exact arc_formula n

theorem triple_from_certificate (cert : SampleCertificate) : ThreeRays.Reduction.H3 := by
  intro n hn
  dsimp only [ThreeRays.Reduction.H3]
  trans 4*(Nat.card (Crossings n):ℤ)
  · apply congrArg (fun v : ℕ=>4*(v:ℤ))
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    rintro ⟨i,j,k⟩
    change (_ ∧ _ ∧ _ ∧ _) ↔ proper n i.val j.val k.val ∧ _
    rw [six_root_criterion,proper]
    change (AngularGrid.hit n 0 i.val 1 j.val ∧ AngularGrid.hit n 0 i.val 2 k.val ∧ AngularGrid.hit n 1 j.val 2 k.val ∧ _) ↔ _
    tauto
  · rw [crossings_count cert n (by omega)]
    unfold tripleRow
    have a : n%12=(n%120)%12 := by omega
    have b : n%24=(n%120)%24 := by omega
    rw [a,b]
    generalize h : n%120=r
    have hr : r<120 := h ▸ Nat.mod_lt n (by decide)
    interval_cases r <;> norm_num [sub_eq_add_neg]

end ThreeRays.Charts

namespace ThreeRays.Charts.Small

lemma scaled_range (r : Arc) (u : ℤ) : sampleRange r u=sampleRange r (30*phase 1440 u) := by
  have lo:=phase_cut 1440 u r.lo (by decide)
  have hi:=phase_cut 1440 u r.hi (by decide)
  change (24*u<r.lo*1440 ↔ phase 1440 u<2*r.lo) ∧ (24*u=r.lo*1440 ↔ phase 1440 u=2*r.lo) at lo
  change (24*u<r.hi*1440 ↔ phase 1440 u<2*r.hi) ∧ (24*u=r.hi*1440 ↔ phase 1440 u=2*r.hi) at hi
  apply Bool.eq_iff_iff.mpr
  unfold sampleRange
  split_ifs <;> simp <;> omega

lemma scaled_catalog (l : Fin 120) (u : ℤ) : inCatalog l u=inCatalog l (30*phase 1440 u) := by
  unfold inCatalog
  congr 1
  funext r
  rw [scaled_range r u]

lemma complete_short : SampleCertificate := by
  intro l s
  have lower:=phase_cut 1440 s.val 0 (by decide)
  have upper:=phase_cut 1440 s.val 24 (by decide)
  have bound:=s.isLt
  norm_num [density] at lower upper
  let j : Fin 48:=⟨(phase 1440 s.val).toNat,by omega⟩
  have val : (j.val:ℤ)=phase 1440 s.val := by dsimp [j];omega
  have sam:= sample48 l j
  rw [val] at sam
  have eq : decide (chosen l 1440 s.val)=decide (chosen l 48 (phase 1440 s.val)) :=
    Bool.decide_congr (chosen_phase l 1440 s.val (by decide))
  change decide (chosen l 1440 s.val)=inCatalog l s.val
  exact eq.trans (sam.trans (scaled_catalog l s.val).symm)

/-- After cancellation, every chart boundary has denominator dividing twenty-four. -/
theorem triple_count : ThreeRays.Reduction.H3 := triple_from_certificate complete_short

end ThreeRays.Charts.Small
namespace A338124Bridge
open Polynomial ThreeRays.Model

private def redSign (n : ℕ) (t : ℤ) : ℤ :=
  let x := t % (12 * (n : ℤ))
  if x = 0 ∨ x = 6 * (n : ℤ) then 0 else if x < 6 * (n : ℤ) then 1 else -1

private def redHit (n s i v j : ℕ) : Prop :=
  let a : ℤ := 4 * (n : ℤ) * s + 12 * i
  let b : ℤ := 4 * (n : ℤ) * v + 12 * j
  let c : ℤ := 4 * (n : ℤ) * s + (if v = (s + 1) % 3 then 5 else 7) * (n : ℤ)
  (12 * i ≠ 5 * n ∧ 12 * i ≠ 7 * n) ∧ (12 * j ≠ 5 * n ∧ 12 * j ≠ 7 * n) ∧
    redSign n (b - a) ≠ 0 ∧ redSign n (a - c) = redSign n (b - a) ∧
    redSign n (b - c) = redSign n (b - a)

private def r1Meet (n a b : ℕ) : Prop :=
  let x := (12 * a + 7 * n) % (12 * n)
  let y := (12 * b + 11 * n) % (12 * n)
  (12 * a ≠ 5 * n ∧ 12 * a ≠ 7 * n) ∧ (12 * b ≠ 5 * n ∧ 12 * b ≠ 7 * n) ∧
    ((0 < x ∧ x < y ∧ y < 6 * n) ∨ (6 * n < y ∧ y < x))

private lemma redSign_mod_eq (n : ℕ) (t u : ℤ) (h : t % (12 * (n : ℤ)) = u % (12 * (n : ℤ))) :
    redSign n t = redSign n u := by
  simp only [redSign, h]

private lemma redSign_of_lt {n : ℕ} {z : ℤ} (hz0 : 0 ≤ z) (hz1 : z < 12 * (n : ℤ) := by omega) :
    redSign n z = if z = 0 ∨ z = 6 * (n : ℤ) then 0 else if z < 6 * (n : ℤ) then 1 else -1 := by
  unfold redSign
  dsimp only
  rw [Int.emod_eq_of_lt hz0 hz1]

private lemma redSign_add_six (n : ℕ) (hn : 0 < n) (t : ℤ) :
    redSign n (t + 6 * (n : ℤ)) = -redSign n t := by
  have hm : (0 : ℤ) < 12 * (n : ℤ) := by omega
  set r := t % (12 * (n : ℤ))
  have hr0 : 0 ≤ r := Int.emod_nonneg t hm.ne'
  have hr1 : r < 12 * (n : ℤ) := Int.emod_lt_of_pos t hm
  have hmod : (t + 6 * (n : ℤ)) % (12 * (n : ℤ)) =
      if r < 6 * (n : ℤ) then r + 6 * (n : ℤ) else r - 6 * (n : ℤ) := by
    have h1 : (t + 6 * (n : ℤ)) % (12 * (n : ℤ)) = (r + 6 * (n : ℤ)) % (12 * (n : ℤ)) := by
      simp only [Int.add_emod, Int.emod_emod, r]
    rw [h1]
    split_ifs with hlt
    · exact Int.emod_eq_of_lt (by omega) (by omega)
    · have : r + 6 * (n : ℤ) = (r - 6 * (n : ℤ)) + 12 * (n : ℤ) := by ring
      rw [this, Int.add_emod_right]
      exact Int.emod_eq_of_lt (by omega) (by omega)
  have ht_eq : redSign n t = redSign n r := redSign_mod_eq n t r (Int.emod_eq_of_lt hr0 hr1).symm
  rw [ht_eq, redSign_of_lt hr0 hr1]
  split_ifs at hmod with hlt
  · rw [redSign_mod_eq n (t + 6 * (n : ℤ)) (r + 6 * (n : ℤ)) (hmod.trans (Int.emod_eq_of_lt (by omega) (by omega)).symm),
        redSign_of_lt (by omega)]
    split_ifs <;> omega
  · rw [redSign_mod_eq n (t + 6 * (n : ℤ)) (r - 6 * (n : ℤ)) (hmod.trans (Int.emod_eq_of_lt (by omega) (by omega)).symm),
        redSign_of_lt (by omega)]
    split_ifs <;> omega

private lemma redSign_neg (n : ℕ) (hn : 0 < n) (t : ℤ) :
    redSign n (-t) = -redSign n t := by
  have hm : (0 : ℤ) < 12 * (n : ℤ) := by omega
  set r := t % (12 * (n : ℤ))
  have hr0 : 0 ≤ r := Int.emod_nonneg t hm.ne'
  have hr1 : r < 12 * (n : ℤ) := Int.emod_lt_of_pos t hm
  have hq : 12 * (n : ℤ) * (t / (12 * (n : ℤ))) + r = t := Int.mul_ediv_add_emod t (12 * (n : ℤ))
  have ht_eq : redSign n t = redSign n r := redSign_mod_eq n t r (Int.emod_eq_of_lt hr0 hr1).symm
  rw [ht_eq, redSign_of_lt hr0 hr1]
  by_cases hr : r = 0
  · have hnt : (-t) % (12 * (n : ℤ)) = 0 := by
      have : -t = (12 * (n : ℤ)) * (-(t / (12 * (n : ℤ)))) := by linear_combination hq - hr
      rw [this, Int.mul_emod_right]
    rw [redSign_mod_eq n (-t) 0 (hnt.trans (Int.emod_eq_of_lt le_rfl hm).symm),
        redSign_of_lt le_rfl hm]
    simp [hr]
  · have hnt : (-t) % (12 * (n : ℤ)) = (12 * (n : ℤ) - r) % (12 * (n : ℤ)) := by
      have : -t = (12 * (n : ℤ) - r) + (12 * (n : ℤ)) * (-(t / (12 * (n : ℤ))) - 1) := by
        linear_combination hq
      rw [this, Int.add_mul_emod_self_left]
    rw [redSign_mod_eq n (-t) (12 * (n : ℤ) - r) hnt, redSign_of_lt (by omega)]
    split_ifs <;> omega

private lemma redSign_eq_one_iff {n : ℕ} {z : ℤ} (hz0 : 0 ≤ z) (hz1 : z < 12 * (n : ℤ)) :
    redSign n z = 1 ↔ 0 < z ∧ z < 6 * (n : ℤ) := by
  rw [redSign_of_lt hz0 hz1]
  split_ifs with h1 h2
  · constructor
    · intro h; norm_num at h
    · intro ⟨h3, h4⟩; rcases h1 with rfl | rfl <;> omega
  · constructor
    · intro _; exact ⟨by omega, h2⟩
    · intro _; rfl
  · constructor
    · intro h; norm_num at h
    · intro ⟨_, h4⟩; omega

private lemma redSign_eq_neg_one_iff {n : ℕ} {z : ℤ} (hz0 : 0 ≤ z) (hz1 : z < 12 * (n : ℤ)) :
    redSign n z = -1 ↔ 6 * (n : ℤ) < z ∧ z < 12 * (n : ℤ) := by
  rw [redSign_of_lt hz0 hz1]
  split_ifs with h1 h2
  · constructor
    · intro h; norm_num at h
    · intro ⟨h3, _⟩; rcases h1 with rfl | rfl <;> omega
  · constructor
    · intro h; norm_num at h
    · intro ⟨h3, _⟩; omega
  · constructor
    · intro _; exact ⟨by omega, hz1⟩
    · intro _; rfl

private lemma redSign_ne_zero_iff {n : ℕ} {z : ℤ} (hz0 : 0 ≤ z) (hz1 : z < 12 * (n : ℤ)) :
    redSign n z ≠ 0 ↔ redSign n z = 1 ∨ redSign n z = -1 := by
  rw [redSign_of_lt hz0 hz1]
  split_ifs <;> simp

private lemma sign_triple_iff (n : ℕ) (hn : 0 < n) (x y : ℕ)
    (hx : x < 12 * n) (hy : y < 12 * n) :
    (redSign n ((y : ℤ) - (x : ℤ)) ≠ 0 ∧
      redSign n (x : ℤ) = redSign n ((y : ℤ) - (x : ℤ)) ∧
      redSign n (y : ℤ) = redSign n ((y : ℤ) - (x : ℤ))) ↔
    ((0 < x ∧ x < y ∧ y < 6 * n) ∨ (6 * n < y ∧ y < x)) := by
  have hx0 : (0 : ℤ) ≤ (x : ℤ) := by omega
  have hx1 : (x : ℤ) < 12 * (n : ℤ) := by omega
  have hy0 : (0 : ℤ) ≤ (y : ℤ) := by omega
  have hy1 : (y : ℤ) < 12 * (n : ℤ) := by omega
  by_cases hle : x ≤ y
  · have hd0 : (0 : ℤ) ≤ (y : ℤ) - (x : ℤ) := by omega
    have hd1 : (y : ℤ) - (x : ℤ) < 12 * (n : ℤ) := by omega
    constructor
    · rintro ⟨hne, hrx, hry⟩
      rcases (redSign_ne_zero_iff hd0 hd1).mp hne with h1 | hm1
      · rw [h1] at hrx hry
        have := (redSign_eq_one_iff hd0 hd1).mp h1
        have := (redSign_eq_one_iff hx0 hx1).mp hrx
        have := (redSign_eq_one_iff hy0 hy1).mp hry
        left; omega
      · rw [hm1] at hrx hry
        have := (redSign_eq_neg_one_iff hd0 hd1).mp hm1
        have := (redSign_eq_neg_one_iff hx0 hx1).mp hrx
        have := (redSign_eq_neg_one_iff hy0 hy1).mp hry
        omega
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
      · have hdx : redSign n ((y : ℤ) - (x : ℤ)) = 1 := (redSign_eq_one_iff hd0 hd1).mpr (by omega)
        have hrx : redSign n (x : ℤ) = 1 := (redSign_eq_one_iff hx0 hx1).mpr (by omega)
        have hry : redSign n (y : ℤ) = 1 := (redSign_eq_one_iff hy0 hy1).mpr (by omega)
        rw [hdx, hrx, hry]; decide
      · omega
  · set d := (y : ℤ) - (x : ℤ) + 12 * (n : ℤ)
    have hdeq : redSign n ((y : ℤ) - (x : ℤ)) = redSign n d :=
      redSign_mod_eq n _ d (Int.add_emod_right _ _).symm
    have hd0 : (0 : ℤ) ≤ d := by omega
    have hd1 : d < 12 * (n : ℤ) := by omega
    rw [hdeq]
    constructor
    · rintro ⟨hne, hrx, hry⟩
      rcases (redSign_ne_zero_iff hd0 hd1).mp hne with h1 | hm1
      · rw [h1] at hrx hry
        have := (redSign_eq_one_iff hd0 hd1).mp h1
        have := (redSign_eq_one_iff hx0 hx1).mp hrx
        have := (redSign_eq_one_iff hy0 hy1).mp hry
        omega
      · rw [hm1] at hrx hry
        have := (redSign_eq_neg_one_iff hd0 hd1).mp hm1
        have := (redSign_eq_neg_one_iff hx0 hx1).mp hrx
        have := (redSign_eq_neg_one_iff hy0 hy1).mp hry
        right; omega
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
      · omega
      · have hdx : redSign n d = -1 := (redSign_eq_neg_one_iff hd0 hd1).mpr (by omega)
        have hrx : redSign n (x : ℤ) = -1 := (redSign_eq_neg_one_iff hx0 hx1).mpr (by omega)
        have hry : redSign n (y : ℤ) = -1 := (redSign_eq_neg_one_iff hy0 hy1).mpr (by omega)
        rw [hdx, hrx, hry]; decide

private lemma hit01_iff_meet (n : ℕ) (hn : 0 < n) (a b : ℕ) :
    redHit n 0 a 1 b ↔ r1Meet n a b := by
  unfold redHit r1Meet
  dsimp only
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  set x := (12 * a + 7 * n) % (12 * n)
  set y := (12 * b + 11 * n) % (12 * n)
  have hx : x < 12 * n := Nat.mod_lt _ (by omega)
  have hy : y < 12 * n := Nat.mod_lt _ (by omega)
  have h1 : ((4 * (n : ℤ) * (0 : ℕ) + 12 * (a : ℤ)) -
      (4 * (n : ℤ) * (0 : ℕ) + (if (1 : ℕ) = (0 + 1) % 3 then 5 else 7) * (n : ℤ))) % (12 * (n : ℤ)) =
      (x : ℤ) % (12 * (n : ℤ)) := by
    have heq : (4 * (n : ℤ) * (0 : ℕ) + 12 * (a : ℤ)) -
        (4 * (n : ℤ) * (0 : ℕ) + (if (1 : ℕ) = (0 + 1) % 3 then 5 else 7) * (n : ℤ)) =
        (12 * (a : ℤ) + 7 * (n : ℤ)) + (-1) * (12 * (n : ℤ)) := by norm_num; ring
    rw [heq, Int.add_mul_emod_self_right]
    have hcast : ((x : ℤ) % (12 * (n : ℤ))) = (((12 * a + 7 * n : ℕ) : ℤ) % (12 * (n : ℤ))) := by
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
      exact_mod_cast (rfl : x = (12 * a + 7 * n) % (12 * n))
    rw [hcast]; push_cast; rfl
  have h2 : ((4 * (n : ℤ) * (1 : ℕ) + 12 * (b : ℤ)) -
      (4 * (n : ℤ) * (0 : ℕ) + (if (1 : ℕ) = (0 + 1) % 3 then 5 else 7) * (n : ℤ))) % (12 * (n : ℤ)) =
      (y : ℤ) % (12 * (n : ℤ)) := by
    have heq : (4 * (n : ℤ) * (1 : ℕ) + 12 * (b : ℤ)) -
        (4 * (n : ℤ) * (0 : ℕ) + (if (1 : ℕ) = (0 + 1) % 3 then 5 else 7) * (n : ℤ)) =
        (12 * (b : ℤ) + 11 * (n : ℤ)) + (-1) * (12 * (n : ℤ)) := by norm_num; ring
    rw [heq, Int.add_mul_emod_self_right]
    have hcast : ((y : ℤ) % (12 * (n : ℤ))) = (((12 * b + 11 * n : ℕ) : ℤ) % (12 * (n : ℤ))) := by
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
      exact_mod_cast (rfl : y = (12 * b + 11 * n) % (12 * n))
    rw [hcast]; push_cast; rfl
  have h3 : ((4 * (n : ℤ) * (1 : ℕ) + 12 * (b : ℤ)) - (4 * (n : ℤ) * (0 : ℕ) + 12 * (a : ℤ))) % (12 * (n : ℤ)) =
      ((y : ℤ) - (x : ℤ)) % (12 * (n : ℤ)) := by
    have hsub : (4 * (n : ℤ) * (1 : ℕ) + 12 * (b : ℤ)) - (4 * (n : ℤ) * (0 : ℕ) + 12 * (a : ℤ)) =
        ((4 * (n : ℤ) * (1 : ℕ) + 12 * (b : ℤ)) -
          (4 * (n : ℤ) * (0 : ℕ) + (if (1 : ℕ) = (0 + 1) % 3 then 5 else 7) * (n : ℤ))) -
        ((4 * (n : ℤ) * (0 : ℕ) + 12 * (a : ℤ)) -
          (4 * (n : ℤ) * (0 : ℕ) + (if (1 : ℕ) = (0 + 1) % 3 then 5 else 7) * (n : ℤ))) := by ring
    rw [hsub, Int.sub_emod, h1, h2, ← Int.sub_emod]
  rw [redSign_mod_eq n _ _ h1, redSign_mod_eq n _ _ h2, redSign_mod_eq n _ _ h3]
  exact sign_triple_iff n hn x y hx hy

private lemma hit12_iff_meet (n : ℕ) (hn : 0 < n) (b c : ℕ) :
    redHit n 1 b 2 c ↔ r1Meet n b c := by
  rw [← hit01_iff_meet n hn b c]
  unfold redHit
  dsimp only
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  have e1 : (4 * (n : ℤ) * (2 : ℕ) + 12 * (c : ℤ)) - (4 * (n : ℤ) * (1 : ℕ) + 12 * (b : ℤ)) =
      (4 * (n : ℤ) * (1 : ℕ) + 12 * (c : ℤ)) - (4 * (n : ℤ) * (0 : ℕ) + 12 * (b : ℤ)) := by
    norm_num; try ring
  have e2 : (4 * (n : ℤ) * (1 : ℕ) + 12 * (b : ℤ)) -
      (4 * (n : ℤ) * (1 : ℕ) + (if (2 : ℕ) = (1 + 1) % 3 then 5 else 7) * (n : ℤ)) =
      (4 * (n : ℤ) * (0 : ℕ) + 12 * (b : ℤ)) -
      (4 * (n : ℤ) * (0 : ℕ) + (if (1 : ℕ) = (0 + 1) % 3 then 5 else 7) * (n : ℤ)) := by
    norm_num; try ring
  have e3 : (4 * (n : ℤ) * (2 : ℕ) + 12 * (c : ℤ)) -
      (4 * (n : ℤ) * (1 : ℕ) + (if (2 : ℕ) = (1 + 1) % 3 then 5 else 7) * (n : ℤ)) =
      (4 * (n : ℤ) * (1 : ℕ) + 12 * (c : ℤ)) -
      (4 * (n : ℤ) * (0 : ℕ) + (if (1 : ℕ) = (0 + 1) % 3 then 5 else 7) * (n : ℤ)) := by
    norm_num; try ring
  rw [e1, e2, e3]

private lemma hit02_iff_meet (n : ℕ) (hn : 0 < n) (a c : ℕ) :
    redHit n 0 a 2 c ↔ r1Meet n c a := by
  rw [← hit01_iff_meet n hn c a]
  unfold redHit
  dsimp only
  have hcomm : ((12 * a ≠ 5 * n ∧ 12 * a ≠ 7 * n) ∧ (12 * c ≠ 5 * n ∧ 12 * c ≠ 7 * n)) ↔
      ((12 * c ≠ 5 * n ∧ 12 * c ≠ 7 * n) ∧ (12 * a ≠ 5 * n ∧ 12 * a ≠ 7 * n)) := and_comm
  conv_lhs => rw [← and_assoc]
  conv_rhs => rw [← and_assoc]
  rw [hcomm]
  apply and_congr_right; intro _
  have ha : ((4 * (n : ℤ) * (0 : ℕ) + 12 * (a : ℤ)) -
      (4 * (n : ℤ) * (0 : ℕ) + (if (2 : ℕ) = (0 + 1) % 3 then 5 else 7) * (n : ℤ))) % (12 * (n : ℤ)) =
      (((4 * (n : ℤ) * (1 : ℕ) + 12 * (a : ℤ)) -
        (4 * (n : ℤ) * (0 : ℕ) + (if (1 : ℕ) = (0 + 1) % 3 then 5 else 7) * (n : ℤ))) + 6 * (n : ℤ)) % (12 * (n : ℤ)) := by
    have heq : (4 * (n : ℤ) * (0 : ℕ) + 12 * (a : ℤ)) -
        (4 * (n : ℤ) * (0 : ℕ) + (if (2 : ℕ) = (0 + 1) % 3 then 5 else 7) * (n : ℤ)) =
        (((4 * (n : ℤ) * (1 : ℕ) + 12 * (a : ℤ)) -
          (4 * (n : ℤ) * (0 : ℕ) + (if (1 : ℕ) = (0 + 1) % 3 then 5 else 7) * (n : ℤ))) + 6 * (n : ℤ)) +
        (-1) * (12 * (n : ℤ)) := by norm_num; try ring
    rw [heq, Int.add_mul_emod_self_right]
  have hb : ((4 * (n : ℤ) * (2 : ℕ) + 12 * (c : ℤ)) -
      (4 * (n : ℤ) * (0 : ℕ) + (if (2 : ℕ) = (0 + 1) % 3 then 5 else 7) * (n : ℤ))) % (12 * (n : ℤ)) =
      (((4 * (n : ℤ) * (0 : ℕ) + 12 * (c : ℤ)) -
        (4 * (n : ℤ) * (0 : ℕ) + (if (1 : ℕ) = (0 + 1) % 3 then 5 else 7) * (n : ℤ))) + 6 * (n : ℤ)) % (12 * (n : ℤ)) := by
    have heq : (4 * (n : ℤ) * (2 : ℕ) + 12 * (c : ℤ)) -
        (4 * (n : ℤ) * (0 : ℕ) + (if (2 : ℕ) = (0 + 1) % 3 then 5 else 7) * (n : ℤ)) =
        (((4 * (n : ℤ) * (0 : ℕ) + 12 * (c : ℤ)) -
          (4 * (n : ℤ) * (0 : ℕ) + (if (1 : ℕ) = (0 + 1) % 3 then 5 else 7) * (n : ℤ))) + 6 * (n : ℤ)) := by
      norm_num; try ring
    rw [heq]
  have hd : ((4 * (n : ℤ) * (2 : ℕ) + 12 * (c : ℤ)) - (4 * (n : ℤ) * (0 : ℕ) + 12 * (a : ℤ))) % (12 * (n : ℤ)) =
      (-((4 * (n : ℤ) * (1 : ℕ) + 12 * (a : ℤ)) - (4 * (n : ℤ) * (0 : ℕ) + 12 * (c : ℤ)))) % (12 * (n : ℤ)) := by
    have heq : (4 * (n : ℤ) * (2 : ℕ) + 12 * (c : ℤ)) - (4 * (n : ℤ) * (0 : ℕ) + 12 * (a : ℤ)) =
        -((4 * (n : ℤ) * (1 : ℕ) + 12 * (a : ℤ)) - (4 * (n : ℤ) * (0 : ℕ) + 12 * (c : ℤ))) +
        1 * (12 * (n : ℤ)) := by norm_num; try ring
    rw [heq, Int.add_mul_emod_self_right]
  rw [redSign_mod_eq n _ _ ha, redSign_mod_eq n _ _ hb, redSign_mod_eq n _ _ hd,
      redSign_add_six n hn, redSign_add_six n hn, redSign_neg n hn]
  omega

private lemma turn_pow_eq (n j : ℕ) : turn j n = (turn 1 n) ^ j := by
  unfold turn
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma turn_isPrimitiveRoot {n : ℕ} (hn : 0 < n) : IsPrimitiveRoot (turn 1 n) n := by
  have h := Complex.isPrimitiveRoot_exp n hn.ne'
  convert h using 1
  unfold turn
  congr 1
  push_cast
  ring

private lemma six_iff_cyclotomic {n : ℕ} (hn : 0 < n) (a b c : ℕ) :
    (turn a n ^ 2 + turn b n ^ 2 + turn c n ^ 2 =
      turn a n ^ 2 * turn b n ^ 2 + turn b n ^ 2 * turn c n ^ 2 + turn c n ^ 2 * turn a n ^ 2) ↔
    cyclotomic n ℚ ∣
      (X ^ (2 * a) + X ^ (2 * b) + X ^ (2 * c) -
        (X ^ (2 * (a + b)) + X ^ (2 * (b + c)) + X ^ (2 * (c + a)))) := by
  have hprim := turn_isPrimitiveRoot hn
  rw [cyclotomic_eq_minpoly_rat hprim hn, minpoly.dvd_iff]
  simp only [map_sub, map_add, map_pow, aeval_X, sub_eq_zero]
  have h1 : ∀ k : ℕ, turn k n ^ 2 = (turn 1 n) ^ (2 * k) := fun k => by
    rw [turn_pow_eq, ← pow_mul, mul_comm]
  rw [h1 a, h1 b, h1 c]
  have hm : ∀ x y : ℕ, (turn 1 n) ^ (2 * x) * (turn 1 n) ^ (2 * y) = (turn 1 n) ^ (2 * (x + y)) := by
    intro x y; rw [← pow_add, mul_add]
  rw [hm a b, hm b c, hm c a]

end A338124Bridge

open Polynomial ThreeRays.Model ThreeRays.Charts.Small A338124Bridge in
theorem OMA.solution : OMA.R_oeis_a338124_R1.H2 := by
  intro n hn _
  have hpos : 0 < n := by omega
  have ht := triple_count n hn
  dsimp only [ThreeRays.Reduction.H3] at ht
  have hT_eq : Nat.card {p : Fin n × Fin n × Fin n //
        r1Meet n p.1.val p.2.1.val ∧ r1Meet n p.2.1.val p.2.2.val ∧ r1Meet n p.2.2.val p.1.val ∧
        cyclotomic n ℚ ∣ (X ^ (2 * p.1.val) + X ^ (2 * p.2.1.val) + X ^ (2 * p.2.2.val) -
          (X ^ (2 * (p.1.val + p.2.1.val)) + X ^ (2 * (p.2.1.val + p.2.2.val)) + X ^ (2 * (p.2.2.val + p.1.val))))} =
      Nat.card {ijk : Fin n × Fin n × Fin n //
        redHit n 0 ijk.1.val 1 ijk.2.1.val ∧ redHit n 0 ijk.1.val 2 ijk.2.2.val ∧
        redHit n 1 ijk.2.1.val 2 ijk.2.2.val ∧
        turn ijk.1.val n ^ 2 + turn ijk.2.1.val n ^ 2 + turn ijk.2.2.val n ^ 2 =
          turn ijk.1.val n ^ 2 * turn ijk.2.1.val n ^ 2 +
          turn ijk.2.1.val n ^ 2 * turn ijk.2.2.val n ^ 2 +
          turn ijk.2.2.val n ^ 2 * turn ijk.1.val n ^ 2} := by
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    rintro ⟨a, b, c⟩
    rw [hit01_iff_meet n hpos a.val b.val, hit02_iff_meet n hpos a.val c.val,
        hit12_iff_meet n hpos b.val c.val, six_iff_cyclotomic hpos a.val b.val c.val]
    tauto
  change 4 * (Nat.card {p : Fin n × Fin n × Fin n //
      r1Meet n p.1.val p.2.1.val ∧ r1Meet n p.2.1.val p.2.2.val ∧ r1Meet n p.2.2.val p.1.val ∧
      cyclotomic n ℚ ∣ (X ^ (2 * p.1.val) + X ^ (2 * p.2.1.val) + X ^ (2 * p.2.2.val) -
        (X ^ (2 * (p.1.val + p.2.1.val)) + X ^ (2 * (p.2.1.val + p.2.2.val)) + X ^ (2 * (p.2.2.val + p.1.val))))} : ℤ) = _
  rw [hT_eq]
  change 4 * (Nat.card {ijk : Fin n × Fin n × Fin n //
      redHit n 0 ijk.1.val 1 ijk.2.1.val ∧ redHit n 0 ijk.1.val 2 ijk.2.2.val ∧
      redHit n 1 ijk.2.1.val 2 ijk.2.2.val ∧
      turn ijk.1.val n ^ 2 + turn ijk.2.1.val n ^ 2 + turn ijk.2.2.val n ^ 2 =
        turn ijk.1.val n ^ 2 * turn ijk.2.1.val n ^ 2 +
        turn ijk.2.1.val n ^ 2 * turn ijk.2.2.val n ^ 2 +
        turn ijk.2.2.val n ^ 2 * turn ijk.1.val n ^ 2} : ℤ) = _ at ht
  rw [ht]
  have h12 : n % 12 = (n % 120) % 12 := by omega
  have h24 : n % 24 = (n % 120) % 24 := by omega
  rw [h12, h24]
  generalize hr : n % 120 = r
  have hrlt : r < 120 := hr ▸ Nat.mod_lt n (by decide)
  interval_cases r <;> (norm_num; try ring)
