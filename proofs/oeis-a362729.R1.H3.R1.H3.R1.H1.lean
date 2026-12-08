import OMAReductions.R_oeis_a362729_R1_H3_R1_H3_R1

/-!
Selected certificate lemmas from jiyongparkphysics's A362728 PR #196794,
head f6ed20d8a64557d68f19d4c0cf516f9fbe1314bf.
Source: https://github.com/lefttosolve2/open-math-agents/pull/196794
The upstream repository is licensed under Apache-2.0.
The selected sections are used to derive the separate A362729 residue identity.
-/

open Finset

namespace A362729Attempt

def aperyZetaTwo (n : ℕ) : ℕ :=
  ∑ k ∈ range (n + 1), (n.choose k)^2 * (n + k).choose k

theorem apery_match (n : ℕ) :
    (aperyZetaTwo n : ℤ) = Classical.choose OMA.SisterRank1.bb_ex n := by
  simp only [aperyZetaTwo, OMA.SisterRank1.bb_def, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]

end A362729Attempt

open A362729Attempt

/- moment.Interior -/
section


open Finset
namespace A362728.Deform
namespace FilePrivate_moment_Interior
end FilePrivate_moment_Interior
open FilePrivate_moment_Interior

variable {R : Type*} [CommRing R]

def down (x t : R) (k : ℕ) : R := ∏ j ∈ range k, ((x-j)^2-t)
def up (x : R) (k : ℕ) : R := ∏ j ∈ range k, (x+j+1)
def term (x t : R) (u : ℕ → R) (k : ℕ) : R := u k * down x t k * up x k

private theorem FilePrivate_moment_Interior.down_head (x t : R) (k : ℕ) :
    down x t (k+1) = (x^2-t)*down (x-1) t k := by
  unfold down
  rw [prod_range_succ']
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero, sub_zero]
  have h (i : ℕ) : x-(i+1) = x-1-i := by ring
  simp_rw [h]
  ring

private theorem FilePrivate_moment_Interior.up_head (x : R) (k : ℕ) : up x (k+1) = (x+1)*up (x+1) k := by
  unfold up
  rw [prod_range_succ']
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_zero]
  have h (i : ℕ) : x+((i : R)+1)+1=x+1+i+1 := by ring
  simp_rw [h]
  ring

private theorem FilePrivate_moment_Interior.down_tail (x t : R) (k : ℕ) :
    down x t (k+1)=down x t k*((x-k)^2-t) := prod_range_succ _ _
private theorem FilePrivate_moment_Interior.up_tail (x : R) (k : ℕ) : up x (k+1)=up x k*(x+k+1) := prod_range_succ _ _

def ca (x t : R) := x^2*(x+1)*((x+1)^4+4*t^2)
def cb (x t : R) := (11*x*(x+1)+3)*x^2*(x+1)^3+2*t^2*((x+1)^3+x^2*(x+1))
def cc (x t : R) := (x+1)^3*(x^4-t^2)

private def FilePrivate_moment_Interior.cert (x t k : R) :=
  (x^2+t)*(x+1)^3*k^2+
    x*(6*x^5+21*x^4-7*x^3*t+27*x^3-16*x^2*t+15*x^2+2*x*t^2-11*x*t+3*x-2*t)*k+
    (x+1)*(-11*x^6-31*x^5-31*x^4-13*x^3+x^2*t^2-2*x^2-2*x*t^2-t^2)

private def FilePrivate_moment_Interior.lhs (x t : R) (u : ℕ → R) (k : ℕ) :=
  ca x t * term (x+1) t u k - cb x t * term x t u k - cc x t * term (x-1) t u k

set_option maxHeartbeats 4000000 in
private theorem FilePrivate_moment_Interior.step (x t : R) (u : ℕ → R) (j : ℕ)
    (hu : u (j+1)*((j:R)+1)*(((j:R)+1)^2+t)=u j) :
    lhs x t u (j+1) =
      cert x t (j+1)*term x t u (j+1) - cert x t j * term x t u j := by
  cases j with
  | zero =>
    simp only [Nat.cast_zero,Nat.zero_add] at hu ⊢
    simp only [lhs,term,down,up,cert,ca,cb,cc,prod_range_succ,prod_range_zero,
      Nat.cast_zero,sub_zero,add_zero,one_mul]
    rw [←hu]
    ring
  | succ k =>
    simp only [Nat.cast_add,Nat.cast_one] at hu ⊢
    have dxu : down (x+1) t (k+1+1) = ((x+1)^2-t)*(x^2-t)*down (x-1) t k := by
      rw [down_head,add_sub_cancel_right,down_head]; ring
    have dxm : down x t (k+1+1) = (x^2-t)*down (x-1) t k*((x-1-k)^2-t) := by
      rw [down_head,down_tail]; ring
    have dxd : down (x-1) t (k+1+1) = down (x-1) t k*((x-1-k)^2-t)*((x-1-k-1)^2-t) := by
      rw [down_tail,down_tail,Nat.cast_add,Nat.cast_one]; ring
    have uxu : up (x+1) (k+1+1) = up (x+1) k*(x+k+2)*(x+k+3) := by
      rw [up_tail,up_tail,Nat.cast_add,Nat.cast_one]; ring
    have uxm : up x (k+1+1) = (x+1)*up (x+1) k*(x+k+2) := by
      rw [up_head,up_tail]; ring
    have uxd : up (x-1) (k+1+1) = x*(x+1)*up (x+1) k := by
      rw [up_head,sub_add_cancel,up_head]; ring
    simp only [lhs,term,dxu,dxm,dxd,uxu,uxm,uxd,down_head x t k,up_head x k]
    rw [←hu]
    unfold ca cb cc cert
    ring

set_option maxHeartbeats 1000000 in
private theorem FilePrivate_moment_Interior.step_zero (x t : R) (u : ℕ → R) :
    lhs x t u 0 = cert x t 0 * term x t u 0 := by
  simp only [lhs,term,down,up,prod_range_zero,mul_one,ca,cb,cc,cert]
  ring

/-- Polynomial summation certificate for the fourth-order deformation.
The row is multiplied by x²(x+1)³, so the coefficient identities are
valid in any commutative ring, including a ring of truncated series. -/
theorem recurrence (x t : R) (u : ℕ → R) (N : ℕ)
    (hu : ∀ j < N, u (j+1)*((j:R)+1)*(((j:R)+1)^2+t)=u j)
    (hend : term x t u N=0) :
    ca x t * (∑ k ∈ range (N+1), term (x+1) t u k) =
    cb x t * (∑ k ∈ range (N+1), term x t u k) +
    cc x t * (∑ k ∈ range (N+1), term (x-1) t u k) := by
  let g (k : ℕ) := cert x t (k:R)*term x t u k
  have hrec : (∑ k ∈ range (N+1), lhs x t u k) = 0 := by
    rw [sum_range_succ',step_zero]
    have hh : (∑ k ∈ range N, lhs x t u (k+1)) =
        ∑ k ∈ range N, (g (k+1)-g k) := by
      apply sum_congr rfl
      intro k hk
      simpa [g] using step x t u k (hu k (mem_range.mp hk))
    rw [hh,sum_range_sub]
    simp [g,hend]
  simp only [lhs,sum_sub_distrib,←mul_sum] at hrec
  linear_combination hrec

/-- The summand at the top of the first prime block vanishes for every
interior row, including the row immediately before the upper endpoint. -/
theorem last_zero {p n : ℕ} [CharP R p] (hn : 0<n) (hlt : n<p) (t : R) (u : ℕ → R) :
    term (n:R) t u (p-1) = 0 := by
  have hx : up (n:R) (p-1) = 0 := by
    unfold up
    apply prod_eq_zero (i:=p-1-n) (mem_range.mpr (by omega))
    rw [← Nat.cast_one (R:=R),← Nat.cast_add,← Nat.cast_add,
      show n+(p-1-n)+1=p by omega,CharP.cast_eq_zero]
  rw [term,hx,mul_zero]

end A362728.Deform

end

/- finitefield.MidRec -/
section


open Finset

namespace A362728.MidRec
namespace FilePrivate_finitefield_MidRec
end FilePrivate_finitefield_MidRec
open FilePrivate_finitefield_MidRec

private def FilePrivate_finitefield_MidRec.f (n k : ℕ) : ℚ :=
  (n.choose k : ℚ)^2 * ((n+k).choose k : ℚ)

private theorem FilePrivate_finitefield_MidRec.van {n k : ℕ} (h : n<k) : f n k = 0 := by
  simp [f,Nat.choose_eq_zero_of_lt h]

private theorem FilePrivate_finitefield_MidRec.up (n k : ℕ) :
    f (n+1) k * ((n:ℚ)+1-k)^2 = f n k * ((n:ℚ)+1)*(n+k+1) := by
  by_cases h : k≤n+1
  · have h1 := congrArg (fun t : ℕ => (t:ℚ)) (Nat.choose_mul_succ_eq n k)
    have h2 := congrArg (fun t : ℕ => (t:ℚ)) (Nat.choose_mul_succ_eq (n+k) k)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h] at h1
    rw [show n+k+1-k = n+1 by omega] at h2
    push_cast at h1 h2
    unfold f
    rw [show n+1+k=n+k+1 by omega]
    calc
      _ = (((n+1).choose k:ℚ)*((n:ℚ)+1-k))^2*((n+k+1).choose k:ℚ) := by ring
      _ = (n.choose k:ℚ)^2*((n:ℚ)+1)*(((n+k+1).choose k:ℚ)*(n+1)) := by
        rw [←h1]; ring
      _ = _ := by rw [←h2]; ring
  · rw [van (show n+1<k by omega),van (show n<k by omega)]; ring

private theorem FilePrivate_finitefield_MidRec.diagonal (n j : ℕ) :
    f (n+1) (j+1) * ((j:ℚ)+1)^3 =
      f n j * ((n:ℚ)+1)^2 * (n+j+2) * (n+j+1) / (n+1) := by
  have h1 := congrArg (fun t : ℕ => (t:ℚ)) (Nat.add_one_mul_choose_eq n j)
  have h2 := congrArg (fun t : ℕ => (t:ℚ)) (Nat.add_one_mul_choose_eq (n+j+1) j)
  have h3 := congrArg (fun t : ℕ => (t:ℚ)) (Nat.choose_mul_succ_eq (n+j) j)
  rw [show n+j+1-j=n+1 by omega] at h3
  push_cast at h1 h2 h3
  unfold f
  rw [show n+1+(j+1)=n+j+1+1 by omega]
  apply (eq_div_iff (by positivity)).mpr
  calc
    _ = (((n+1).choose (j+1):ℚ)*(j+1))^2*(((n+j+1+1).choose (j+1):ℚ)*(j+1))*(n+1) := by ring
    _ = _ := by rw [←h1,←h2]; linear_combination (n.choose j:ℚ)^2 * (n+1)^2 * (n+j+2) * -h3

private def FilePrivate_finitefield_MidRec.sigma (n k : ℚ) := k^2 + 3*(2*n+1)*k - 11*n^2 - 9*n - 2

private theorem FilePrivate_finitefield_MidRec.step (n j : ℕ) :
    ((n:ℚ)+2)^2*f (n+2) (j+1) -
      (11*((n:ℚ)+1)^2+11*(n+1)+3)*f (n+1) (j+1) -
      ((n:ℚ)+1)^2*f n (j+1) =
      sigma (n+1) (j+1)*f (n+1) (j+1) - sigma (n+1) j*f (n+1) j := by
  have ha := up (n+1) (j+1)
  have hb := up n (j+1)
  have hc := diagonal (n+1) j
  push_cast at ha hb hc
  have hA : f (n+1) (j+1) = f (n+2) (j+1) * ((n:ℚ)+1+1-(j+1))^2 /
      (((n:ℚ)+1+1)*(n+1+(j+1)+1)) := by
    apply (eq_div_iff (by positivity)).mpr
    linear_combination -ha
  have hB : f n (j+1) = f (n+1) (j+1) * ((n:ℚ)+1-(j+1))^2 /
      (((n:ℚ)+1)*(n+(j+1)+1)) := by
    apply (eq_div_iff (by positivity)).mpr
    linear_combination -hb
  have hC : f (n+1) j = f (n+2) (j+1) * ((j:ℚ)+1)^3/
      (((n:ℚ)+2)*(n+1+j+2)*(n+1+j+1)) := by
    apply (eq_div_iff (by positivity)).mpr
    field_simp at hc
    linear_combination -hc
  rw [hB,hA,hC]
  unfold sigma
  field_simp
  ring

theorem apery_recurrence (n : ℕ) :
    (n+2)^2 * aperyZetaTwo (n+2) =
      (11*(n+1)^2 + 11*(n+1) + 3)*aperyZetaTwo (n+1) + (n+1)^2*aperyZetaTwo n := by
  let g (k : ℕ) : ℚ := sigma (n+1) k * f (n+1) k
  let u (k : ℕ) : ℚ := ((n:ℚ)+2)^2*f (n+2) k -
    (11*((n:ℚ)+1)^2+11*(n+1)+3)*f (n+1) k - ((n:ℚ)+1)^2*f n k
  have h0 : u 0 = g 0 := by simp [u,g,sigma,f]; ring
  have h1 (j : ℕ) : u (j+1) = g (j+1) - g j := by simpa [u,g] using step n j
  have hz : ∑ i ∈ range (n+2+1), u i = 0 := by
    rw [sum_range_succ',h0]
    simp_rw [h1]
    rw [sum_range_sub]
    simp [g,van (show n+1<n+2 by omega)]
  have hs (a b : ℕ) (hab : a≤b) :
      (∑ i ∈ range (b+1), f a i) = (aperyZetaTwo a : ℚ) := by
    unfold aperyZetaTwo
    push_cast
    symm
    exact sum_subset (range_mono (Nat.succ_le_succ hab)) (fun i hi hni => van (by
      simp at hni; omega))
  simp only [u,sum_sub_distrib,←mul_sum,hs _ _ (by omega : n+2≤n+2),
    hs _ _ (by omega : n+1≤n+2), hs _ _ (by omega : n≤n+2)] at hz
  exact_mod_cast (show ((n:ℚ)+2)^2*(aperyZetaTwo (n+2):ℚ) =
    (11*((n:ℚ)+1)^2+11*(n+1)+3)*(aperyZetaTwo (n+1):ℚ) +
    ((n:ℚ)+1)^2*(aperyZetaTwo n:ℚ) by linarith only [hz])

/-- At the center of the first residue block the three-term recurrence
has all three coefficients equal after multiplication by four. -/
theorem midpoint {p h : ℕ} (hh : 0 < h) (hp : 2*h+1=p) :
    (aperyZetaTwo (h+1):ZMod p) = (aperyZetaTwo h:ZMod p) + (aperyZetaTwo (h-1):ZMod p) := by
  have eq0 : 2*(h:ZMod p)+1=0 := by
    simpa only [Nat.cast_add, Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,ZMod.natCast_self] using
      congrArg (fun t : ℕ => (t : ZMod p)) hp
  have e1 : 4*((h:ZMod p)+1)^2=1 := by linear_combination (2*(h:ZMod p)+3)*eq0
  have e2 : 4*(11*(h:ZMod p)^2+11*h+3)=1 := by linear_combination 11*(2*(h:ZMod p)+1)*eq0
  have e3 : 4*(h:ZMod p)^2=1 := by linear_combination (2*(h:ZMod p)-1)*eq0
  have he := congrArg (fun t : ℕ => (t : ZMod p)) (apery_recurrence (h-1))
  rw [show h-1+2=h+1 by omega, show h-1+1=h by omega] at he
  push_cast at he
  linear_combination 4*he - (aperyZetaTwo (h+1):ZMod p)*e1 +
    (aperyZetaTwo h:ZMod p)*e2 + (aperyZetaTwo (h-1):ZMod p)*e3

end A362728.MidRec

end

/- heighttwo.HarmonicAlgebra -/
section


open Finset
namespace A362728.HeightTwo.HarmonicLift
namespace FilePrivate_heighttwo_HarmonicAlgebra
end FilePrivate_heighttwo_HarmonicAlgebra
open FilePrivate_heighttwo_HarmonicAlgebra
variable {R : Type*} [CommRing R]

def S (u : ℕ → R) (d n : ℕ) : R := ∑ i ∈ range n, (u i)^d
def h (u : ℕ → R) (n : ℕ) : R := ∑ i ∈ range n, u i
def e2 (u : ℕ → R) (n : ℕ) : R := ∑ i ∈ range n, u i * h u i
def e3 (u : ℕ → R) (n : ℕ) : R := ∑ i ∈ range n, u i * e2 u i
def b (u : ℕ → R) (n : ℕ) : R := ∑ i ∈ range n, (u i)^2 * h u i

theorem newton (u : ℕ → R) (n : ℕ) :
    (h u n)^2 = S u 2 n + 2*e2 u n ∧
    (h u n)^3 - 3*h u n*S u 2 n + 2*S u 3 n = 6*e3 u n := by
  induction n with
  | zero => simp [S,h,e2,e3]
  | succ n ih =>
    obtain ⟨a,b'⟩ := ih
    simp only [show ∀ d, S u d (n+1)=S u d n+(u n)^d from fun d => sum_range_succ _ _,
      show h u (n+1)=h u n+u n from sum_range_succ _ _,
      show e2 u (n+1)=e2 u n+u n*h u n from sum_range_succ _ _,
      show e3 u (n+1)=e3 u n+u n*e2 u n from sum_range_succ _ _]
    constructor
    · linear_combination a
    · linear_combination b' + 3*u n*a

private theorem FilePrivate_heighttwo_HarmonicAlgebra.binom_change (u : ℕ → R) (n : ℕ) (hu : ∀ i<n+1, ((i:R)+1)*u i=1) :
    (∑ i ∈ range (n+1), (-1:R)^i*(n.choose i:R)*u i) = u n := by
  have altZ := Int.alternating_sum_range_choose_of_ne (Nat.succ_ne_zero n)
  rw [sum_range_succ'] at altZ
  have alt := congrArg (fun x : ℤ => (x:R)) altZ
  push_cast at alt
  have a : (∑ i ∈ range (n+1), (-1:R)^i*((n+1).choose (i+1):R))=1 := by
    simp only [pow_succ, mul_neg_one, neg_mul, sum_neg_distrib, Nat.choose_zero_right,
      Nat.cast_one, one_mul] at alt
    linear_combination -alt
  have w (i : ℕ) (hi : i<n+1) :
      ((n:R)+1)*((-1:R)^i*(n.choose i:R)*u i) = (-1:R)^i*((n+1).choose (i+1):R) := by
    have eqn := congrArg (fun z : ℕ => (z:R)) (Nat.add_one_mul_choose_eq n i)
    push_cast at eqn
    linear_combination (-1:R)^i*u i*eqn + (-1:R)^i*((n+1).choose (i+1):R)*hu i hi
  have e : ((n:R)+1)*(∑ i ∈ range (n+1), (-1:R)^i*(n.choose i:R)*u i)=1 := by
    rw [mul_sum]
    apply Eq.trans (b := ∑ i ∈ range (n+1), (-1:R)^i*((n+1).choose (i+1):R)) _ a
    exact sum_congr rfl (fun i hi => w i (mem_range.mp hi))
  linear_combination u n*e - (∑ i ∈ range (n+1), (-1:R)^i*(n.choose i:R)*u i)*hu n (by omega)

/-- Alternating binomial transform of the reciprocal sequence. -/
theorem harmonic_transform (u : ℕ → R) (n : ℕ) (hu : ∀ i<n, ((i:R)+1)*u i=1) :
    (∑ i ∈ range n, (-1:R)^i*(n.choose (i+1):R)*u i) = h u n := by
  induction n with
  | zero => simp [h]
  | succ n ih =>
    have hu' (i : ℕ) (hi : i<n) := hu i (by omega)
    have base : (∑ i ∈ range (n+1), (-1:R)^i*(n.choose (i+1):R)*u i)=h u n := by
      rw [sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : n<n+1)]
      simpa using ih hu'
    have diff := binom_change u n hu
    have eqt (i : ℕ) : (-1:R)^i*((n+1).choose (i+1):R)*u i =
        (-1:R)^i*(n.choose (i+1):R)*u i+(-1:R)^i*(n.choose i:R)*u i := by
      rw [Nat.choose_succ_succ]; push_cast; ring
    simp_rw [eqt]
    rw [sum_add_distrib,base,diff]
    exact (sum_range_succ _ _).symm

theorem signed_prefix (z : R) (hz : z^4=0) (u P : ℕ → R) (n : ℕ) (h0 : P 0=1)
    (hr : ∀ i<n, P (i+1)=P i*(1-z*u i)) :
    z*P n = z-z^2*h u n+z^3*e2 u n := by
  induction n with
  | zero => simp [h0,h,e2]
  | succ n ih =>
    rw [hr n (by omega),←mul_assoc,ih (fun i hi => hr i (by omega))]
    rw [show h u (n+1)=h u n+u n from sum_range_succ _ _,
      show e2 u (n+1)=e2 u n+u n*h u n from sum_range_succ _ _]
    linear_combination -u n*e2 u n*hz

theorem expanded_transform (z : R) (hz : z^4=0) (u P : ℕ → R) (n : ℕ)
    (h0 : P 0=1) (hr : ∀ i<n, P (i+1)=P i*(1-z*u i))
    (ht : (∑ i ∈ range n, -P (i+1)*u i)=h u n) :
    2*z*h u n=z^2*(e2 u n+S u 2 n)-z^3*(e3 u n+b u n) := by
  have t (i : ℕ) (hi : i<n) : z*(-P (i+1)*u i) =
      -z*u i + z^2*(u i*h u i+(u i)^2) - z^3*(u i*e2 u i+(u i)^2*h u i) := by
    have e := signed_prefix z hz u P (i+1) h0 (fun j hj => hr j (by omega))
    rw [show h u (i+1)=h u i+u i from sum_range_succ _ _,
      show e2 u (i+1)=e2 u i+u i*h u i from sum_range_succ _ _] at e
    linear_combination -u i*e
  have eqn := sum_congr rfl (fun i hi => t i (mem_range.mp hi))
  rw [←mul_sum,ht,sum_sub_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,
    sum_add_distrib,sum_add_distrib] at eqn
  change z*h u n = -z*h u n + z^2*(e2 u n+S u 2 n)-z^3*(e3 u n+b u n) at eqn
  linear_combination eqn

end A362728.HeightTwo.HarmonicLift

end

/- heighttwo.HarmonicLift -/
section


open Finset
namespace A362728.HeightTwo.HarmonicLift
namespace FilePrivate_heighttwo_HarmonicLift
end FilePrivate_heighttwo_HarmonicLift
open FilePrivate_heighttwo_HarmonicLift

abbrev R4 (p : ℕ) := ZMod (p^4)
def U (p i : ℕ) : R4 p := ((i:R4 p)+1)⁻¹

theorem nat_unit {p : ℕ} (hp : p.Prime) {j : ℕ} (hj : 0<j) (hlt : j<p) :
    IsUnit (j:R4 p) := (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0<4)).mpr
      (Nat.not_dvd_of_pos_of_lt hj hlt)

theorem U_inv {p : ℕ} (hp : p.Prime) (i : ℕ) (hi : i<p-1) :
    ((i:R4 p)+1)*U p i=1 := by
  have hu := nat_unit hp (Nat.succ_pos i) (show i+1<p by omega)
  simpa only [Nat.cast_succ,U] using ZMod.mul_inv_of_unit _ hu

private theorem FilePrivate_heighttwo_HarmonicLift.pairing {R : Type*} [CommRing R] (z u v : R) (hz : z^4=0)
    (e : u+v=z*u*v) : z*v = -z*u-z^2*u^2-z^3*u^3 ∧ z^3*v^3 = -z^3*u^3 := by
  constructor
  · linear_combination (z+z^2*u+z^3*u^2)*e + u^3*v*hz
  · linear_combination z^3*(u^2-u*v+v^2)*e + u*v*(u^2-u*v+v^2)*hz

theorem harmonic_data {p : ℕ} [Fact p.Prime] (hp7 : 7≤p) :
    (p:R4 p)^3*S (U p) 3 (p-1)=0 ∧
    3*(p:R4 p)^2*S (U p) 2 (p-1)=2*(p:R4 p)^3*b (U p) (p-1) ∧
    3*(p:R4 p)*h (U p) (p-1) = -(p:R4 p)^3*b (U p) (p-1) ∧
    2*(p:R4 p)^2*e2 (U p) (p-1)= -(p:R4 p)^2*S (U p) 2 (p-1) ∧
    (p:R4 p)^3*e3 (U p) (p-1)=0 := by
  let z : R4 p := p
  let n := p-1
  let u := U p
  have hz : z^4=0 := by dsimp [z]; rw [←Nat.cast_pow]; exact ZMod.natCast_self _
  have hu (i : ℕ) (hi : i<n) := U_inv (Fact.out : p.Prime) i hi
  have hu2 : IsUnit (2:R4 p) := nat_unit (Fact.out : p.Prime) (by decide : 0<2) (by omega : 2<p)
  have hu6 : IsUnit (6:R4 p) := nat_unit (Fact.out : p.Prime) (by decide : 0<6) (by omega : 6<p)
  have pairs (i : ℕ) (hi : i<n) :
      z*u (n-1-i)= -z*u i-z^2*(u i)^2-z^3*(u i)^3 ∧
      z^3*(u (n-1-i))^3= -z^3*(u i)^3 := by
    have a : ((i:R4 p)+1)*u i=1 := hu i hi
    have b' := hu (n-1-i) (by dsimp [n] at *; omega)
    have cx : ((n-1-i:ℕ):R4 p)+1 = z-((i:R4 p)+1) := by
      dsimp only [n,z]; dsimp only [n] at hi
      rw [Nat.cast_sub (by omega : i≤p-1-1),Nat.cast_sub (by omega : 1≤p-1),
        Nat.cast_sub (by omega : 1≤p),Nat.cast_one]
      ring
    rw [cx] at b'
    apply pairing z _ _ hz
    change (z-((i:R4 p)+1))*u (n-1-i)=1 at b'
    linear_combination -u i*b' - u (n-1-i)*a
  have sr := sum_congr rfl (fun i hi => (pairs i (mem_range.mp hi)).2)
  have pr := sum_congr rfl (fun i hi => (pairs i (mem_range.mp hi)).1)
  simp only [←mul_sum, sum_sub_distrib] at sr pr
  rw [sum_range_reflect (fun i => (u i)^3) n] at sr
  rw [sum_range_reflect u n] at pr
  change z^3*S u 3 n= -z^3*S u 3 n at sr
  change z*h u n= -z*h u n-z^2*S u 2 n-z^3*S u 3 n at pr
  have s3 : z^3*S u 3 n=0 := by
    apply hu2.mul_left_cancel
    rw [mul_zero]
    linear_combination sr
  have pr' : 2*z*h u n = -z^2*S u 2 n := by linear_combination pr-s3
  let P (i : ℕ) : R4 p := (-1)^i*(n.choose i:R4 p)
  have step (i : ℕ) (hi : i<n) : P (i+1)=P i*(1-z*u i) := by
    have a := congrArg (fun j : ℕ => (j:R4 p)) (Nat.choose_succ_right_eq n i)
    push_cast [Nat.cast_sub (Nat.le_of_lt hi)] at a
    have hn : (n:R4 p)=z-1 := by simp [n,z,Nat.cast_sub (by omega : 1≤p)]
    rw [hn] at a
    have un : ((i:R4 p)+1)*u i=1 := hu i hi
    simp only [P,pow_succ]
    linear_combination -(-1:R4 p)^i*u i*a + (-1:R4 p)^i*(((n.choose i:R4 p))+((n.choose (i+1):R4 p)))*un
  have tr := harmonic_transform u n (fun i hi => hu i hi)
  have ht : (∑ i ∈ range n, -P (i+1)*u i)=h u n := by
    simpa only [P,pow_succ,mul_neg_one,neg_mul,neg_neg] using tr
  have tx := expanded_transform z hz u P n (by simp [P]) step ht
  obtain ⟨n2,n3⟩ := newton u n
  have prod0 : z^3*h u n*S u 2 n = 0 := by
    apply hu2.mul_left_cancel
    rw [mul_zero]
    linear_combination z^2*S u 2 n*pr' - (S u 2 n)^2*hz
  have square0 : z^2*(h u n)^2 = 0 := by
    apply hu2.mul_left_cancel
    rw [mul_zero]
    linear_combination z*h u n*pr' - prod0
  have en3 : z^3*e3 u n=0 := by
    apply hu6.mul_left_cancel
    rw [mul_zero]
    linear_combination -z^3*n3 + z*h u n*square0 - 3*prod0 + 2*s3
  have en2 : 2*z^2*e2 u n = -z^2*S u 2 n := by
    linear_combination square0-z^2*n2
  have res : 3*z^2*S u 2 n=2*z^3*b u n := by
    linear_combination -2*tx+2*pr'-en2+2*en3
  refine ⟨s3,res,?_,en2,en3⟩
  change 3*z*h u n = -z^3*b u n
  apply hu2.mul_left_cancel
  linear_combination 3*pr'-res

end A362728.HeightTwo.HarmonicLift

end

/- heighttwo.AdjacentBoundary -/
section


open Finset
namespace A362728.HeightTwo.HarmonicLift
namespace FilePrivate_heighttwo_AdjacentBoundary
end FilePrivate_heighttwo_AdjacentBoundary
open FilePrivate_heighttwo_AdjacentBoundary

private theorem FilePrivate_heighttwo_AdjacentBoundary.boundary_algebra {R : Type*} [CommRing R] (z : R) (u C V : ℕ → R)
    (n : ℕ) (hz : z^4=0) (hc0 : C 0=1) (hv0 : V 0=1)
    (hc : ∀ i<n, C (i+1)=C i*(1+z*u i))
    (hv : ∀ i<n, V (i+1)=V i*(1-z*u i)^2*(1+z*u i))
    (hend : V n=C n) :
    2*C n-2 + (∑ i ∈ range n, V i*((z*u i)^2*(1+z*u i)+(z*u i)*(1-z*u i)^2)) =
      z*h u n+z^2*e2 u n+z^3*e3 u n - 2*z^2*S u 2 n + 2*z^3*b u n+3*z^3*S u 3 n := by
  have cp (i : ℕ) (hi : i≤n) :
      C i=1+z*h u i+z^2*e2 u i+z^3*e3 u i := by
    induction i with
    | zero => simp [hc0,h,e2,e3]
    | succ i ih =>
      rw [hc i (by omega),ih (by omega),show h u (i+1)=h u i+u i from sum_range_succ _ _,
        show e2 u (i+1)=e2 u i+u i*h u i from sum_range_succ _ _,
        show e3 u (i+1)=e3 u i+u i*e2 u i from sum_range_succ _ _]
      linear_combination u i*e3 u i*hz
  have vp (i : ℕ) (hi : i≤n) : z^2*V i=z^2-z^3*h u i := by
    induction i with
    | zero => simp [hv0,h]
    | succ i ih =>
      have eqn := ih (by omega)
      rw [hv i (by omega),show h u (i+1)=h u i+u i from sum_range_succ _ _]
      linear_combination ((1-z*u i)^2*(1+z*u i))*eqn +
        (-(u i)^2 + h u i*u i + z*(u i)^3 + z*h u i*(u i)^2-z^2*h u i*(u i)^3)*hz
  have row (i : ℕ) (hi : i<n) :
      V i*((z*u i)^2*(1+z*u i)+(z*u i)*(1-z*u i)^2) =
        (V i - V (i+1)) - 2*z^2*(u i)^2 + 2*z^3*((u i)^2*h u i)+3*z^3*(u i)^3 := by
    rw [hv i hi]
    linear_combination (-2*(u i)^2+3*z*(u i)^3)*vp i (by omega) -
      3*(u i)^3*h u i*hz
  have sums := sum_congr rfl (fun i hi => row i (mem_range.mp hi))
  have tel : (∑ i ∈ range n, (V i-V (i+1)))=V 0-V n := by
    have t := sum_range_sub V n
    rw [sum_sub_distrib] at t ⊢
    linear_combination -t
  rw [sums,sum_add_distrib,sum_add_distrib,sum_sub_distrib,tel,hv0,hend,
    ←mul_sum,←mul_sum,←mul_sum,cp n le_rfl]
  unfold S b
  ring

private lemma FilePrivate_heighttwo_AdjacentBoundary.kup {R : Type*} [CommRing R] (p i : ℕ) (v : R) (hv : ((i:R)+1)*v=1) :
    ((p+(i+1)).choose (i+1) : R)=((p+i).choose i:R)*(1+(p:R)*v) := by
  have a := congrArg (fun n : ℕ => (n:R)) (Nat.add_one_mul_choose_eq (p+i) i)
  push_cast at a
  rw [show p+(i+1)=p+i+1 by omega]
  linear_combination -v*a + (((p+i).choose i:R)-((p+i+1).choose (i+1):R))*hv

theorem sum_adjacent {p : ℕ} [Fact p.Prime] (hp7 : 7≤p) :
    (aperyZetaTwo p:R4 p)+(aperyZetaTwo (p-1):R4 p)=4 := by
  let n := p-1
  let z : R4 p := p
  let u := U p
  let A (i : ℕ) : R4 p := n.choose i
  let C (i : ℕ) : R4 p := (p+i).choose i
  let V (i : ℕ) := (A i)^2*C i
  have nz : n+1=p := by dsimp [n]; omega
  have cz : (n:R4 p)=z-1 := by simp [n,z,Nat.cast_sub (by omega : 1≤p)]
  have hz : z^4=0 := by dsimp [z]; rw [←Nat.cast_pow]; exact ZMod.natCast_self _
  have hu (i : ℕ) (hi : i<n) : ((i:R4 p)+1)*u i=1 := U_inv Fact.out i hi
  have hc (i : ℕ) (hi : i<n) : C (i+1)=C i*(1+z*u i) := kup p i _ (hu i hi)
  have ha (i : ℕ) (hi : i<n) : A (i+1)= A i*(z*u i-1) := by
    have a := congrArg (fun j : ℕ => (j:R4 p)) (Nat.choose_succ_right_eq n i)
    push_cast [Nat.cast_sub (Nat.le_of_lt hi)] at a
    rw [cz] at a
    dsimp only [A]
    linear_combination u i*a - ((n.choose i:R4 p)+ (n.choose (i+1):R4 p))*hu i hi
  have hv (i : ℕ) (hi : i<n) : V (i+1)=V i*(1-z*u i)^2*(1+z*u i) := by
    simp only [V,hc i hi,ha i hi]; ring
  have vz : V n=C n := by simp [V,A]
  have iz : V 0=1 := by simp [V,A,C]
  have terms (i : ℕ) (hi : i<n) :
      (p.choose (i+1):R4 p)^2 * ((p+(i+1)).choose (i+1):R4 p) +
      (n.choose (i+1):R4 p)^2 * ((n+(i+1)).choose (i+1):R4 p) =
      V i*((z*u i)^2*(1+z*u i)+(z*u i)*(1-z*u i)^2) := by
    have s : (p.choose (i+1):R4 p)=z*u i*A i := by
      have eqn := congrArg (fun j : ℕ => (j:R4 p)) (Nat.add_one_mul_choose_eq n i)
      rw [nz] at eqn
      push_cast at eqn
      dsimp only [A,z]
      linear_combination -u i*eqn - (p.choose (i+1):R4 p)*hu i hi
    have t : ((n+(i+1)).choose (i+1):R4 p) = z*u i*C i := by
      have eqn := congrArg (fun j : ℕ => (j:R4 p)) (Nat.choose_succ_right_eq (p+i) i)
      rw [show p+i-i=p by omega] at eqn
      push_cast at eqn
      rw [show n+(i+1)=p+i by omega]
      dsimp only [C,z]
      linear_combination u i*eqn - ((p+i).choose (i+1):R4 p)*hu i hi
    change _^2*C (i+1) + (A (i+1))^2*_ = _
    rw [s,t,hc i hi,ha i hi]
    dsimp [V]; ring
  have last : ((p+p).choose p:R4 p) = 2*C n := by
    have eqn := Nat.choose_succ_succ (p+n) n
    change (p+n+1).choose (n+1)=(p+n).choose n + (p+n).choose (n+1) at eqn
    rw [nz,show p+n+1=p+p by omega] at eqn
    have sym : (p+n).choose p=(p+n).choose n := by
      have e := Nat.choose_symm (Nat.le_add_right p n)
      simpa only [Nat.add_sub_cancel_left] using e.symm
    rw [sym] at eqn
    dsimp [C]
    have v := congrArg (fun r : ℕ => (r:R4 p)) (show (p+p).choose p=2*(p+n).choose n by omega)
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using v
  let F (m i : ℕ) := (m.choose i:R4 p)^2*((m+i).choose i:R4 p)
  have row (m : ℕ) : (aperyZetaTwo m:R4 p)=1+∑ i ∈ range m, F m (i+1) := by
    simp only [aperyZetaTwo,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow]
    rw [sum_range_succ']
    simp [F,add_comm]
  have sum : (aperyZetaTwo p:R4 p)+(aperyZetaTwo n:R4 p) =
      2 + 2*C n + ∑ i ∈ range n, V i*((z*u i)^2*(1+z*u i)+(z*u i)*(1-z*u i)^2) := by
    rw [row,row,show range p=range (n+1) from congrArg range nz.symm,sum_range_succ]
    have v : F p (n+1)=2*C n := by rw [nz]; simp only [F,Nat.choose_self,Nat.cast_one,one_pow,one_mul,last]
    rw [v,←sum_congr rfl (fun i hi => terms i (mem_range.mp hi)),sum_add_distrib]
    dsimp only [F]; ring
  have bound := boundary_algebra z u C V n hz (by simp [C]) iz hc hv vz
  obtain ⟨h3,h2,h1,he2,he3⟩ := harmonic_data hp7
  change z^3*S u 3 n=0 at h3
  change 3*z^2*S u 2 n=2*z^3*b u n at h2
  change 3*z*h u n= -z^3*b u n at h1
  change 2*z^2*e2 u n= -z^2*S u 2 n at he2
  change z^3*e3 u n=0 at he3
  change (aperyZetaTwo p:R4 p)+(aperyZetaTwo n:R4 p)=4
  apply (nat_unit (Fact.out : p.Prime) (by decide : 0<6) (by omega : 6<p) : IsUnit (6:R4 p)).mul_left_cancel
  linear_combination 6*sum + 6*bound + 2*h1 + 3*he2 + 6*he3 - 5*h2 + 18*h3

end A362728.HeightTwo.HarmonicLift

end

/- heighttwo.structural.Terminating -/
section


open Finset

namespace A362728.HeightTwo.Terminating
namespace FilePrivate_heighttwo_structural_Terminating
end FilePrivate_heighttwo_structural_Terminating
open FilePrivate_heighttwo_structural_Terminating

variable {R : Type*} [CommRing R]

abbrev B (R : Type*) [NatCast R] (n : ℕ) : R := (aperyZetaTwo n : R)

theorem apery_rec (n : ℕ) :
    ((n:R)+1)^2 * B R (n+1) =
    (11*(n:R)*((n:R)+1)+3)*B R n + (n:R)^2*B R (n-1) := by
  cases n with
  | zero => norm_num [B,aperyZetaTwo,sum_range_succ]
  | succ n =>
    have h := congrArg (fun m : ℕ => (m:R)) (MidRec.apery_recurrence n)
    push_cast at h
    unfold B
    simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    linear_combination h

def weighted (G d : ℕ → R) (i : ℕ) : R :=
  (-1:R)^(i-1)*(2*B R i-B R (i-1))*(G i+2*G (i-1))*d i

private def FilePrivate_heighttwo_structural_Terminating.wronskian (δ : R) (G d : ℕ → R) (i : ℕ) : R :=
  (-1:R)^i * (i:R)^2 * (B R (i-1)*G i-B R i*G (i-1)) +
    δ*(-1:R)^(i-1)*B R (i-1)*(G i+2*G (i-1))*d i

def adjoint (δ : R) (G d : ℕ → R) (n : ℕ) : Prop :=
  ((n:R)+1)^2*G (n+1) - (11*(n:R)*((n:R)+1)+3)*G n - (n:R)^2*G (n-1) =
    δ*(G (n+1)*d (n+1)+2*G n*(d (n+1)+d n)+4*G (n-1)*d n)

private theorem FilePrivate_heighttwo_structural_Terminating.green_step (δ : R) (G d : ℕ → R) (k : ℕ)
    (hg : adjoint δ G d (k+1)) :
    δ * weighted G d (k+1) = wronskian δ G d (k+2) - wronskian δ G d (k+1) := by
  have hb := apery_rec (R:=R) (k+1)
  unfold adjoint at hg
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at hb hg
  unfold weighted wronskian
  simp only [show k+2=k+1+1 by omega, Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,
    pow_succ (-1:R)]
  linear_combination -((-1:R)^k)*(B R (k+1)*hg-G (k+1)*hb)

theorem green_sum (N : ℕ) (hN : 2 ≤ N) (δ : R) (G d : ℕ → R)
    (hg : ∀ i, 0 < i → i+1 < N → adjoint δ G d i) :
    δ * (∑ j ∈ range (N-1), weighted G d (j+1)) =
      wronskian δ G d (N-1) - wronskian δ G d 1 + δ*weighted G d (N-1) := by
  have hbulk : δ * (∑ j ∈ range (N-2), weighted G d (j+1)) =
      wronskian δ G d (N-1) - wronskian δ G d 1 := by
    rw [mul_sum]
    calc
      _ = ∑ j ∈ range (N-2), (wronskian δ G d (j+1+1)-wronskian δ G d (j+1)) := by
        apply sum_congr rfl
        intro j hj
        exact green_step δ G d j (hg _ (by omega) (by have := mem_range.mp hj; omega))
      _ = _ := by
        rw [sum_range_sub (fun j => wronskian δ G d (j+1))]
        simp only [show N-2+1=N-1 by omega,zero_add]
  conv_lhs => rw [show N-1=N-2+1 by omega,sum_range_succ]
  rw [mul_add,hbulk,show N-2+1=N-1 by omega]

/-- Algebraic simplification after evaluating the four endpoint rows. -/
private theorem FilePrivate_heighttwo_structural_Terminating.endpoint (n q d g h K H P : R)
    (hq : (1+n^2)*q=1) (hd : (n-1)^2*d=1)
    (hg : g=(3-2*n^2)*q) (hh : h=-(3-5*n+3*n^2)*q)
    (hrec : (n-1)^2*K=n^2*P-(11*n*(n-1)+3)*H) :
    (n-1)^2*(K-h*H)-(3-g)
      + n^4*(-2*H*(1+2*h)*d-(g+2)) = n^2*(P+2*H-5) := by
  rw [hg,hh]
  have hh' : 1+2*(-(3-5*n+3*n^2)*q) = -5*(n-1)^2*q := by
    linear_combination -hq
  rw [hh']
  linear_combination hrec + 10*n^4*H*q*hd +
    ((13*n^2-11*n+3)*H+2*n^4-5*n^2+3)*hq

def row (N : ℕ) (u : ℕ → R) (x : R) : R :=
  ∑ k ∈ range N, Deform.term x ((N:R)^2) u k

def mirror (N : ℕ) (u : ℕ → R) (i : ℕ) : R :=
  (-1:R)^i * row N u (-(i:R)-1)

private lemma FilePrivate_heighttwo_structural_Terminating.up_zero (x : R) {k j : ℕ} (hj : j < k) (hz : x+j+1=0) :
    Deform.up x k=0 := by
  exact prod_eq_zero (mem_range.mpr hj) hz

private lemma FilePrivate_heighttwo_structural_Terminating.down_zero (x t : R) {k j : ℕ} (hj : j < k) (hz : (x-j)^2-t=0) :
    Deform.down x t k=0 := by
  exact prod_eq_zero (mem_range.mpr hj) hz

private lemma FilePrivate_heighttwo_structural_Terminating.row_pair (N : ℕ) (hN : 2 ≤ N) (u : ℕ → R) (x : R) (hu : u 0=1)
    (hz : ∀ k, 2 ≤ k → k < N → Deform.term x ((N:R)^2) u k=0) :
    row N u x=1+u 1*(x^2-(N:R)^2)*(x+1) := by
  unfold row
  have h := sum_range_add (Deform.term x ((N:R)^2) u) 2 (N-2)
  rw [show 2+(N-2)=N by omega] at h
  rw [h,Finset.sum_eq_zero (f:=fun j => Deform.term x ((N:R)^2) u (2+j)) (by
    intro j hj
    exact hz _ (by omega) (by have := mem_range.mp hj; omega)),add_zero]
  simp [Deform.term,Deform.down,Deform.up,sum_range_succ,hu]

theorem mirror_endpoints (N : ℕ) (hN : 3 ≤ N) (ho : Odd N) (u : ℕ → R) (hu : u 0=1)
    (h1 : u 1*(1+(N:R)^2)=1) :
    mirror N u 0=1 ∧ mirror N u 1=(3-2*(N:R)^2)*u 1 ∧
    mirror N u (N-2)=-(3-5*(N:R)+3*(N:R)^2)*u 1 ∧ mirror N u (N-1)=1 := by
  have hs : (-1:R)^(N-1)=1 := (show Even (N-1) by obtain ⟨j,hj⟩:=ho; exact ⟨j,by omega⟩).neg_one_pow
  have ht : (-1:R)^(N-2) = -1 :=
    (show Odd (N-2) by obtain ⟨j,hj⟩:=ho; exact ⟨j-1,by omega⟩).neg_one_pow
  have lo (i : ℕ) (hi : i ≤ 1) : row N u (-(i:R)-1)=
      1+u 1*((-(i:R)-1)^2-(N:R)^2)*((-(i:R)-1)+1) := by
    apply row_pair N (by omega) u _ hu
    intro k hk _
    simp only [Deform.term,up_zero (-(i:R)-1) (j:=i) (by omega : i < k) (by ring),mul_zero]
  have high (i : ℕ) (hi : i ≤ 1) : row N u ((i:R)-(N:R))=
      1+u 1*(((i:R)-(N:R))^2-(N:R)^2)*(((i:R)-(N:R))+1) := by
    apply row_pair N (by omega) u _ hu
    intro k hk _
    simp only [Deform.term,down_zero ((i:R)-(N:R)) ((N:R)^2) (j:=i) (by omega : i < k)
      (by ring),mul_zero,zero_mul]
  unfold mirror
  rw [hs,ht,lo 0 (by decide),lo 1 (by decide)]
  have hc : -((N-2:ℕ):R)-1 = (1:ℕ)-(N:R) := by rw [Nat.cast_sub (by omega : 2 ≤ N)]; push_cast; ring
  have hc' : -((N-1:ℕ):R)-1 = (0:ℕ)-(N:R) := by rw [Nat.cast_sub (by omega : 1 ≤ N)]; push_cast; ring
  rw [hc,hc',high 1 (by decide),high 0 (by decide)]
  push_cast
  constructor
  · ring
  constructor
  · linear_combination h1
  constructor
  · linear_combination h1
  · ring

private theorem FilePrivate_heighttwo_structural_Terminating.normalize (x t a b c d e : R) (hd : x^2*d=1) (he : (x+1)^2*e=1)
    (hr : Deform.ca (-x-1) t*c + Deform.cb (-x-1) t*b - Deform.cc (-x-1) t*a=0) :
    (x+1)^2*a-(11*x*(x+1)+3)*b-x^2*c =
      t^2*(a*e+2*b*(e+d)+4*c*d) := by
  have hx : IsUnit x := isUnit_iff_exists_inv.mpr ⟨x*d,by linear_combination hd⟩
  have hy : IsUnit (x+1) := isUnit_iff_exists_inv.mpr ⟨(x+1)*e,by linear_combination he⟩
  apply ((hx.pow 3).mul (hy.pow 2)).mul_left_inj.mp
  unfold Deform.ca Deform.cb Deform.cc at hr
  linear_combination hr - x*(x+1)^2*t^2*(2*b+4*c)*hd - x^3*t^2*(a+2*b)*he

theorem mirror_adjoint (N : ℕ) (u d : ℕ → R)
    (hu : ∀ k, k < N-1 → u (k+1)*((k:R)+1)*(((k:R)+1)^2+(N:R)^2)=u k)
    (hd : ∀ k, 0 < k → k < N → (k:R)^2*d k=1) (i : ℕ) (hi : 0 < i) (hiN : i+1 < N) :
    adjoint ((N:R)^4) (mirror N u) d i := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  let x : R := (k:R)+1
  have wz := Deform.recurrence (-x-1) ((N:R)^2) u (N-1) hu (by
    unfold Deform.term
    rw [up_zero (-x-1) (j:=k+1) (by omega : k+1 < N-1)
      (by dsimp [x]; push_cast; ring),mul_zero])
  rw [show N-1+1=N by omega] at wz
  change Deform.ca (-x-1) ((N:R)^2) * row N u (-x-1+1) =
    Deform.cb (-x-1) ((N:R)^2) * row N u (-x-1) +
    Deform.cc (-x-1) ((N:R)^2) * row N u (-x-1-1) at wz
  have hr : Deform.ca (-x-1) ((N:R)^2)*mirror N u k +
      Deform.cb (-x-1) ((N:R)^2)*mirror N u (k+1) -
      Deform.cc (-x-1) ((N:R)^2)*mirror N u (k+2)=0 := by
    unfold mirror
    simp only [show k+2=k+1+1 by omega, Nat.cast_add,Nat.cast_one,pow_succ (-1:R)]
    rw [show -(k:R)-1=(-x-1+1) by dsimp [x]; ring,
      show -((k:R)+1)-1=-x-1 by rfl,
      show -((k:R)+1+1)-1=-x-1-1 by dsimp [x]; ring]
    linear_combination ((-1:R)^k)*wz
  have h0 := hd (k+1) (by omega) (by omega)
  have h1 := hd (k+2) (by omega) (by omega)
  simp only [show k+2=k+1+1 by omega,Nat.cast_add,Nat.cast_one] at h0 h1
  simpa only [adjoint,Nat.succ_eq_add_one,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,x,← pow_mul,
    show 2*2=4 by decide] using normalize x ((N:R)^2) _ _ _ _ _ h0 h1 hr

theorem finite_identity (N : ℕ) (hN : 3 ≤ N) (ho : Odd N) (u d : ℕ → R)
    (hu0 : u 0=1)
    (hu : ∀ k, k < N-1 → u (k+1)*((k:R)+1)*(((k:R)+1)^2+(N:R)^2)=u k)
    (hd : ∀ k, 0 < k → k < N → (k:R)^2*d k=1) :
    (N:R)^4*(∑ j ∈ range (N-1), weighted (mirror N u) d (j+1)) =
      (N:R)^2*(B R N+2*B R (N-1)-5) := by
  have h1 := hu 0 (by omega)
  simp only [Nat.cast_zero,zero_add,one_pow,mul_one,hu0] at h1
  obtain ⟨e0,e1,eh,ee⟩ := mirror_endpoints N hN ho u hu0 h1
  have hsum := green_sum N (by omega) ((N:R)^4) (mirror N u) d (mirror_adjoint N u d hu hd)
  have b0 : B R 0=1 := by norm_num [B,aperyZetaTwo]
  have b1 : B R 1=3 := by norm_num [B,aperyZetaTwo,sum_range_succ]
  have d1 := hd 1 (by decide) (by omega)
  simp only [Nat.cast_one,one_pow,one_mul] at d1
  have hm : ((N-1:ℕ):R)=(N:R)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ N),Nat.cast_one]
  have dh := hd (N-1) (by omega) (by omega)
  rw [hm] at dh
  have hrecB := apery_rec (R:=R) (N-1)
  rw [hm,show N-1+1=N by omega,show N-1-1=N-2 by omega] at hrecB
  have hb : ((N:R)-1)^2*B R (N-2)=(N:R)^2*B R N-(11*(N:R)*((N:R)-1)+3)*B R (N-1) := by
    linear_combination -hrecB
  have hs : (-1:R)^(N-1)=1 :=
    (show Even (N-1) by obtain ⟨j,hj⟩:=ho; exact ⟨j,by omega⟩).neg_one_pow
  have ht : (-1:R)^(N-2) = -1 :=
    (show Odd (N-2) by obtain ⟨j,hj⟩:=ho; exact ⟨j-1,by omega⟩).neg_one_pow
  rw [hsum]
  unfold weighted wronskian
  simp only [show N-1-1=N-2 by omega,hs,ht,ee,eh,hm,one_mul,neg_one_mul,
    Nat.sub_self,pow_zero,pow_one,Nat.cast_one,one_pow,e0,e1,b0,b1,d1,mul_one]
  have hend := endpoint (R:=R) (N:R) (u 1) (d (N-1))
    ((3-2*(N:R)^2)*u 1) (-(3-5*(N:R)+3*(N:R)^2)*u 1)
    (B R (N-2)) (B R (N-1)) (B R N) (by simpa [mul_comm] using h1) dh rfl rfl hb
  linear_combination hend

theorem nilpotent_identity (N : ℕ) (hN : 3 ≤ N) (ho : Odd N) (u d : ℕ → R)
    (hu0 : u 0=1) (hnil : (N:R)^6=0)
    (hu : ∀ k, k < N-1 → u (k+1)*((k:R)+1)*(((k:R)+1)^2+(N:R)^2)=u k)
    (hd : ∀ k, 0 < k → k < N → (k:R)^2*d k=1) :
    (N:R)^4*(∑ j ∈ range (N-1), weighted (B R) d (j+1)) =
      (N:R)^2*(B R N+2*B R (N-1)-5) := by
  let G := mirror N u
  have h1 := hu 0 (by omega)
  simp only [Nat.cast_zero,zero_add,one_pow,mul_one,hu0] at h1
  obtain ⟨g0,g1,_,_⟩ := mirror_endpoints N hN ho u hu0 h1
  have hz8 : (N:R)^8=0 := by rw [show 8=6+2 by decide,pow_add,hnil,zero_mul]
  have hG (j : ℕ) (hj : j < N) : (N:R)^4*G j=(N:R)^4*B R j := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      obtain _|j := j
      · simp [G,g0,B,aperyZetaTwo]
      obtain _|j := j
      · change (N:R)^4*mirror N u 1=_
        rw [g1]
        have b1 : B R 1=3 := by norm_num [B,aperyZetaTwo,sum_range_succ]
        rw [b1]
        linear_combination 3*(N:R)^4*h1-5*(u 1)*hnil
      have hrec := mirror_adjoint N u d hu hd (j+1) (by omega) hj
      have hb := apery_rec (R:=R) (j+1)
      have hd' := hd (j+2) (by omega) hj
      have hprev := ih j (by omega) (by omega)
      have hcur := ih (j+1) (by omega) (by omega)
      change adjoint ((N:R)^4) G d (j+1) at hrec
      unfold adjoint at hrec
      simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at hrec hb
      rw [show j+2=j+1+1 by omega,Nat.cast_add,Nat.cast_add,Nat.cast_one] at hd'
      have hxy : IsUnit (((j:R)+1+1)^2) := isUnit_iff_exists_inv.mpr ⟨_, hd'⟩
      apply hxy.mul_left_inj.mp
      linear_combination (N:R)^4*(hrec-hb) + (11*((j:R)+1)*((j:R)+1+1)+3)*hcur +
        ((j:R)+1)^2*hprev +
        (G (j+1+1)*d (j+1+1)+2*G (j+1)*(d (j+1+1)+d (j+1))+4*G j*d (j+1))*hz8
  have htot := finite_identity N hN ho u d hu0 hu hd
  rw [←htot,mul_sum,mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  have a := hG j (by omega)
  have b := hG (j+1) (by omega)
  unfold weighted
  simp only [Nat.add_sub_cancel]
  change _ = (N:R)^4 * ((-1:R)^j*(2*B R (j+1)-B R j)*(G (j+1)+2*G j)*d (j+1))
  linear_combination -((-1:R)^j)*(2*B R (j+1)-B R j)*d (j+1)*(b+2*a)

end A362728.HeightTwo.Terminating


namespace A362728.HeightTwo.Terminating

def primeWeight (e p i : ℕ) : ZMod (p^e) :=
  weighted (B (ZMod (p^e))) (fun j => ((j:ZMod (p^e))⁻¹)^2) i

theorem signed_six {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) :
    (p:ZMod (p^6))^4*(∑ j ∈ range (p-1), primeWeight 6 p (j+1)) =
      (p:ZMod (p^6))^2*(B (ZMod (p^6)) p+2*B (ZMod (p^6)) (p-1)-5) := by
  let R := ZMod (p^6)
  have pn : (p:R)^6=0 := by rw [←Nat.cast_pow,ZMod.natCast_self]
  have ni : IsNilpotent ((p:R)^2) := ⟨3,by simpa only [←pow_mul] using pn⟩
  have uk (k : ℕ) (h0 : 0 < k) (hk : k < p) : IsUnit (k:R) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 6)).mpr
      (Nat.not_dvd_of_pos_of_lt h0 hk)
  let v (k : ℕ) : R := (k:R)*((k:R)^2+(p:R)^2)
  let u (k : ℕ) : R := ∏ j ∈ range k, (v (j+1))⁻¹
  apply nilpotent_identity p (by omega) (hp.odd_of_ne_two (by omega)) u _
    (by simp [u]) pn
  · intro k hk
    have w := uk (k+1) (by omega) (by omega)
    have vunit : IsUnit (v (k+1)) :=
      w.mul (ni.isUnit_add_left_of_commute (w.pow 2) (Commute.all _ _))
    have hv := ZMod.inv_mul_of_unit _ vunit
    have hv' : u (k+1)*v (k+1)=u k := by
      simp only [u,prod_range_succ,mul_assoc,hv,mul_one]
    simpa only [v,Nat.cast_add,Nat.cast_one,mul_assoc] using hv'
  · intro k hk hkp
    rw [←mul_pow,ZMod.mul_inv_of_unit _ (uk k hk hkp),one_pow]

end A362728.HeightTwo.Terminating


namespace A362728.HeightTwo.Terminating
namespace FilePrivate_heighttwo_structural_Terminating
end FilePrivate_heighttwo_structural_Terminating
open FilePrivate_heighttwo_structural_Terminating

def reduceSix (p : ℕ) : ZMod (p^6) →+* ZMod (p^2) :=
  ZMod.castHom (pow_dvd_pow p (by decide : 2 ≤ 6)) _

private theorem FilePrivate_heighttwo_structural_Terminating.division_four {p : ℕ} (hp : p.Prime) (z : ZMod (p^6))
    (hz : (p:ZMod (p^6))^4*z=0) : reduceSix p z=0 := by
  have : NeZero (p^6) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have ha : p^6 ∣ p^4*z.val := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa only [Nat.cast_mul,Nat.cast_pow,ZMod.natCast_zmod_val] using hz
  have hb : p^4*p^2 ∣ p^4*z.val := by calc
    p^4*p^2 = p^6 := by ring
    _ ∣ _ := ha
  have hh := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos 4) hb
  rw [←ZMod.natCast_zmod_val z,map_natCast,ZMod.natCast_eq_zero_iff]
  exact hh

theorem signed_residue {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (z : ZMod (p^6))
    (hz : (p:ZMod (p^6))^2*(B (ZMod (p^6)) p+2*B (ZMod (p^6)) (p-1)-5) =
      (p:ZMod (p^6))^4*z) :
    (∑ j ∈ range (p-1), primeWeight 2 p (j+1)) = reduceSix p z := by
  let f := reduceSix p
  have hzero := division_four hp ((∑ j ∈ range (p-1), primeWeight 6 p (j+1))-z)
    (by rw [mul_sub,signed_six hp h7,hz,sub_self])
  rw [map_sub,sub_eq_zero,map_sum] at hzero
  rw [←hzero]
  refine sum_congr rfl fun j hj => ?_
  have hlt := mem_range.mp hj
  have ku : IsUnit ((j+1:ℕ):ZMod (p^6)) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 6)).mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have inv : (((j+1:ℕ):ZMod (p^2))⁻¹) = f (((j+1:ℕ):ZMod (p^6))⁻¹) := by
    apply ZMod.inv_eq_of_mul_eq_one
    have h := congrArg f (ZMod.mul_inv_of_unit _ ku)
    simpa only [map_mul,map_natCast,map_one] using h
  unfold primeWeight weighted B
  simp only [map_mul,map_sub,map_add,map_pow,map_neg,map_one,map_natCast,map_ofNat]
  rw [inv]

end A362728.HeightTwo.Terminating


namespace A362728.HeightTwo.Terminating

theorem signed_residue_integer {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (z : ℤ)
    (hz : (p:ℤ)^4 ∣ B ℤ p+2*B ℤ (p-1)-5-(p:ℤ)^2*z) :
    (∑ j ∈ range (p-1), primeWeight 2 p (j+1)) = (z:ZMod (p^2)) := by
  obtain ⟨w,hw⟩ := hz
  let S := ZMod (p^6)
  have hw' := congrArg (fun i : ℤ => (i:S)) hw
  dsimp only [S,B] at hw'
  push_cast at hw'
  have hnil : (p:S)^6=0 := by rw [←Nat.cast_pow,ZMod.natCast_self]
  have hz' : (p:S)^2*(B S p+2*B S (p-1)-5)=(p:S)^4*(z:S) := by
    unfold B
    linear_combination (p:S)^2*hw'+(w:S)*hnil
  simpa only [map_intCast] using signed_residue hp h7 (z:S) hz'

end A362728.HeightTwo.Terminating

end

open Finset

namespace A362729Attempt

noncomputable abbrev apery (p n : ℕ) : ZMod p :=
  (Classical.choose OMA.SisterRank1.bb_ex n : ℤ)

/-- The contiguous relation used to replace the registered coefficients. -/
theorem five_coeff (p n : ℕ) :
    5 * (OMA.S_oeis_a362729.c n : ZMod p) = 2 * apery p (n + 1) - apery p n := by
  have h := congrArg (fun z : ℤ => (z : ZMod p)) (OMA.SisterH3d.five_a n)
  simpa only [Int.cast_mul, Int.cast_sub, Int.cast_ofNat, Int.cast_natCast] using h

/-- Over a prime field with p ≥ 7, vanishing of the registered sum is
equivalent to vanishing of a sum involving only Apéry numbers. -/
theorem residue_rewrite (p : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) :
    (∑ s ∈ Ico 1 p, ((OMA.S_oeis_a362729.c (s - 1) *
        OMA.S_oeis_a362729.c (p - s - 1) : ℕ) : ZMod p) *
        ((s : ZMod p) ^ 2)⁻¹) = 0 ↔
    (∑ s ∈ Ico 1 p, (2 * apery p s - apery p (s - 1)) *
        (2 * apery p (p - s) - apery p (p - s - 1)) *
        ((s : ZMod p) ^ 2)⁻¹) = 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h5 : (5 : ZMod p) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff 5 p).mp (show ((5 : ℕ) : ZMod p) = 0 from hz)
    exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 5) (by omega : 5 < p) hd
  have h25 : (25 : ZMod p) ≠ 0 := by
    change ((25 : ℕ) : ZMod p) ≠ 0
    rw [show (25 : ℕ) = 5 * 5 by decide, Nat.cast_mul]
    exact mul_ne_zero h5 h5
  have hmul : (25 : ZMod p) *
      (∑ s ∈ Ico 1 p, ((OMA.S_oeis_a362729.c (s - 1) *
        OMA.S_oeis_a362729.c (p - s - 1) : ℕ) : ZMod p) *
        ((s : ZMod p) ^ 2)⁻¹) =
      ∑ s ∈ Ico 1 p, (2 * apery p s - apery p (s - 1)) *
        (2 * apery p (p - s) - apery p (p - s - 1)) *
        ((s : ZMod p) ^ 2)⁻¹ := by
    rw [mul_sum]
    refine sum_congr rfl ?_
    intro s hs
    have hsm := mem_Ico.mp hs
    have hs₁ : s - 1 + 1 = s := by omega
    have hs₂ : p - s - 1 + 1 = p - s := by omega
    rw [Nat.cast_mul]
    have e₁ := five_coeff p (s - 1)
    have e₂ := five_coeff p (p - s - 1)
    rw [hs₁] at e₁
    rw [hs₂] at e₂
    rw [← e₁, ← e₂]
    ring
  rw [← hmul, mul_eq_zero]
  simp [h25]

end A362729Attempt



open Finset

namespace A362729Attempt

noncomputable abbrev b (p n : ℕ) : ZMod p :=
  (Classical.choose OMA.SisterRank1.bb_ex n : ℤ)

private theorem choose_wrap (p n k : ℕ) [Fact p.Prime]
    (hn : n < p) (hk : k < p) (hwrap : p ≤ n + k) :
    ((n + k).choose k : ZMod p) = 0 := by
  rw [OMA.SisterKappa.lucas_cast p, Nat.mod_eq_of_lt hk,
    Nat.mod_eq_sub_mod hwrap, Nat.mod_eq_of_lt (by omega : n + k - p < p),
    Nat.choose_eq_zero_of_lt (by omega : n + k - p < k), Nat.cast_zero, zero_mul]

private theorem bend₀ (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) :
    b p (p - 1) = 1 := by
  unfold b
  rw [OMA.SisterKappa.bb_cast, sum_range_succ']
  have h : ∑ k ∈ range (p - 1), (((p - 1).choose (k + 1) *
      (p - 1).choose (k + 1) * (p - 1 + (k + 1)).choose (k + 1) : ℕ) : ZMod p) = 0 := by
    apply sum_eq_zero
    intro k hk
    have hk' := mem_range.mp hk
    simp only [Nat.cast_mul]
    rw [choose_wrap p (p - 1) (k + 1) (by omega) (by omega) (by omega), mul_zero]
  rw [h]
  simp

private theorem bend₁ (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) :
    b p (p - 2) = -3 := by
  unfold b
  rw [OMA.SisterKappa.bb_cast, sum_range_succ',
    show range (p - 2) = range ((p - 3) + 1) by congr 1 <;> omega, sum_range_succ']
  have h : ∑ k ∈ range (p - 3), (((p - 2).choose (k + 1 + 1) *
      (p - 2).choose (k + 1 + 1) * (p - 2 + (k + 1 + 1)).choose (k + 1 + 1) : ℕ) : ZMod p) = 0 := by
    apply sum_eq_zero
    intro k hk
    have hk' := mem_range.mp hk
    simp only [Nat.cast_mul]
    rw [choose_wrap p (p - 2) (k + 1 + 1) (by omega) (by omega) (by omega), mul_zero]
  simp only [Nat.cast_mul] at h
  simp only [Nat.zero_add, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_mul, Nat.cast_one]
  rw [h, zero_add]
  rw [show p - 2 + 1 = p - 1 by omega, Nat.cast_sub (by omega : 2 ≤ p),
    Nat.cast_sub (by omega : 1 ≤ p), ZMod.natCast_self]
  norm_num

private theorem b_rec (p n : ℕ) :
    ((n : ZMod p) + 2) ^ 2 * b p (n + 2) =
      (11 * ((n : ZMod p) + 1)^2 + 11 * ((n : ZMod p) + 1) + 3) *
        b p (n + 1) + ((n : ZMod p) + 1)^2 * b p n := by
  have h := congrArg (fun x : ℤ => (x : ZMod p)) (OMA.SisterRank1.apery_rec n)
  simpa only [Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_ofNat, Int.cast_one,
    Int.cast_natCast] using h

/-- Reversal of the Apéry sequence modulo a prime. -/
theorem apery_reflect (p : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (n : ℕ) (hn : n < p) :
    b p (p - 1 - n) = (-1 : ZMod p)^n * b p n := by
  haveI : Fact p.Prime := ⟨hp⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | (_ | k)
    · simpa [b, OMA.SisterRank1.bb_zero] using bend₀ p hp7
    · simpa [b, OMA.SisterRank1.bb_one, show p - 1 - 1 = p - 2 by omega] using bend₁ p hp7
    · have hk := ih k (by omega) (by omega)
      have hks := ih (k + 1) (by omega) (by omega)
      let m := p - 3 - k
      have hm : m + (k + 3) = p := by dsimp [m]; omega
      have hmcast : (m : ZMod p) = -((k : ZMod p) + 3) := by
        have h := congrArg (fun n : ℕ => (n : ZMod p)) hm
        push_cast at h
        rw [ZMod.natCast_self] at h
        linear_combination h
      have h₀ := b_rec p m
      have h₁ := b_rec p k
      rw [hmcast, show m + 2 = p - 1 - k by dsimp [m]; omega,
        show m + 1 = p - 1 - (k+1) by dsimp [m]; omega, hk, hks] at h₀
      have hsign : ((-1 : ZMod p)^k) * ((k : ZMod p) + 1)^2 * b p k -
          (-1 : ZMod p)^k *
            (11 * ((k : ZMod p) + 1)^2 + 11 * ((k : ZMod p) + 1) + 3) *
            (-b p (k + 1)) =
          ((k : ZMod p) + 2)^2 * b p m := by
        rw [pow_succ] at h₀
        linear_combination h₀
      have hne : ((k : ZMod p) + 2)^2 ≠ 0 := by
        apply pow_ne_zero
        intro h
        have hd := (ZMod.natCast_eq_zero_iff (k+2) p).mp (by push_cast; exact h)
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hd
      apply (mul_left_cancel₀ hne)
      change ((k : ZMod p) + 2)^2 * b p (p - 1 - (k + 2)) =
        ((k : ZMod p) + 2)^2 * ((-1 : ZMod p)^(k+2) * b p (k+2))
      rw [show p - 1 - (k+2) = m by dsimp [m]; omega, ← hsign, pow_add]
      norm_num
      linear_combination -((-1 : ZMod p)^k) * h₁

end A362729Attempt


open Finset

namespace A362729Attempt

private theorem apery_cast (q n : ℕ) :
    (aperyZetaTwo n : ZMod q) = apery q n := by
  rw [← Int.cast_natCast, apery_match]

private theorem seed_mod (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) :
    (OMA.S_oeis_a362729.c (p - 1) : ZMod (p ^ 3)) = 1 := by
  have h := OMA.Seed729.seed_full p hp (by omega) 1 1 (by decide) (by decide)
  simp only [if_pos h7, Nat.mul_one, pow_one, Nat.sub_self, pow_zero, one_mul] at h
  have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ 3)).mpr h
  simpa [OMA.S_oeis_a362729.c, sub_eq_zero] using hh

private theorem endpoint_dvd (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) :
    (p : ℤ)^3 ∣ (aperyZetaTwo p : ℤ) + 2 * (aperyZetaTwo (p - 1) : ℤ) - 5 := by
  haveI : Fact p.Prime := ⟨hp⟩
  let φ := ZMod.castHom (pow_dvd_pow p (by decide : 3 ≤ 4)) (ZMod (p ^ 3))
  have adj₀ := congrArg φ (A362728.HeightTwo.HarmonicLift.sum_adjacent (p:=p) h7)
  have adj : (aperyZetaTwo p : ZMod (p ^ 3)) + (aperyZetaTwo (p-1) : ZMod (p ^ 3)) = 4 := by
    simpa only [φ, map_add, map_ofNat, map_natCast] using adj₀
  have hc := five_coeff (p^3) (p-1)
  rw [show p - 1 + 1 = p by omega, ← apery_cast, ← apery_cast, seed_mod p hp h7] at hc
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ 3)).mp
  push_cast
  have u3 : IsUnit (3 : ZMod (p^3)) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 3)).mpr
      (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega : 3 < p))
  apply u3.mul_left_cancel
  rw [mul_zero]
  linear_combination 5 * adj + hc

private def reduceToPrime (p : ℕ) : ZMod (p^2) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)

private theorem weight_bridge (p s : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hs : 0 < s) (hsp : s < p) :
    reduceToPrime p (A362728.HeightTwo.Terminating.primeWeight 2 p s) =
      (2 * apery p s - apery p (s-1)) *
        (2 * apery p (p-s) - apery p (p-s-1)) *
        ((s : ZMod p)^2)⁻¹ := by
  let ψ := reduceToPrime p
  change ψ _ = _
  haveI : Fact p.Prime := ⟨hp⟩
  have u : IsUnit (s : ZMod (p ^ 2)) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 2)).mpr
      (Nat.not_dvd_of_pos_of_lt hs hsp)
  have hinv : (s : ZMod p)⁻¹ = ψ ((s : ZMod (p^2))⁻¹) := by
    apply ZMod.inv_eq_of_mul_eq_one
    simpa only [map_mul, map_natCast, map_one] using
      congrArg ψ (ZMod.mul_inv_of_unit _ u)
  have hr₀ := apery_reflect p hp hp7 (s-1) (by omega)
  have hr₁ := apery_reflect p hp hp7 s hsp
  rw [show p-1-(s-1)=p-s by omega] at hr₀
  rw [show p-1-s=p-s-1 by omega] at hr₁
  have hpows : (-1 : ZMod p)^s = -((-1 : ZMod p)^(s-1)) := by
    conv_lhs => rw [show s=(s-1)+1 by omega]
    rw [pow_succ, mul_neg_one]
  rw [hpows] at hr₁
  have hmap (n : ℕ) : ψ (apery (p^2) n) = apery p n := map_intCast ψ _
  unfold A362728.HeightTwo.Terminating.primeWeight A362728.HeightTwo.Terminating.weighted
    A362728.HeightTwo.Terminating.B
  simp only [map_mul, map_sub, map_add, map_pow, map_neg, map_one, map_natCast, map_ofNat,
    ← hinv, apery_cast, hmap, inv_pow]
  rw [show apery p (p-s) = (-1 : ZMod p)^(s-1)*apery p (s-1) from hr₀,
    show apery p (p-s-1) = -((-1 : ZMod p)^(s-1))*apery p s from hr₁]
  ring

theorem residue_sum_proved : OMA.R_oeis_a362729_R1_H3_R1_H3_R1.H1 := by
  intro p hp hp7
  apply (residue_rewrite p hp hp7).2
  obtain ⟨w, hw⟩ := endpoint_dvd p hp hp7
  have hd : (p:ℤ)^4 ∣ (aperyZetaTwo p:ℤ)+2*(aperyZetaTwo (p-1):ℤ)-5 -
      (p:ℤ)^2*((p:ℤ)*w) := by
    rw [hw]
    have h : (p:ℤ)^3*w - (p:ℤ)^2*((p:ℤ)*w) = 0 := by ring
    rw [h]
    exact dvd_zero _
  have hs := A362728.HeightTwo.Terminating.signed_residue_integer hp hp7 ((p:ℤ)*w) hd
  let φ := reduceToPrime p
  have hzero : (∑ j ∈ range (p-1), φ (A362728.HeightTwo.Terminating.primeWeight 2 p (j+1))) = 0 := by
    have hh := congrArg φ hs
    simpa only [map_sum, map_intCast, map_mul, map_natCast, Int.cast_mul, Int.cast_natCast,
      ZMod.natCast_self, zero_mul] using hh
  have he := sum_congr (rfl : range (p-1) = range (p-1)) (fun j hj =>
    weight_bridge p (j+1) hp hp7 (by omega) (by have := mem_range.mp hj; omega))
  rw [sum_Ico_eq_sum_range]
  rw [he] at hzero
  simpa [Nat.add_comm] using hzero

end A362729Attempt

theorem OMA.solution : OMA.R_oeis_a362729_R1_H3_R1_H3_R1.H1 :=
  A362729Attempt.residue_sum_proved
