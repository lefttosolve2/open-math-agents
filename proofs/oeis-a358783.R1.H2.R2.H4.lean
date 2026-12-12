import OMAReductions.R_oeis_a358783_R1_H2_R2
import Mathlib

-- Credit: @DoyeonKim3604
-- Source: https://oeis.org/A358783
-- A358783.R1.H2.R2.H4. A necessary relation for a vanishing trace.
namespace OddGeometry
open scoped ComplexConjugate

noncomputable def L (z : ℂ) : ℂ := z + conj z

noncomputable def F (x y u v : ℂ) : ℝ :=
  4 + 2*(x.re^2 - x.im^2) - 2*(y.re^2 - y.im^2) +
    4*(u.re*v.re + u.im*v.im) - 4*x.re*(u.re+v.re) - 4*y.im*(u.im+v.im)

theorem unit_eq {n : ℕ} (hn : Odd n) {z : ℂ} (hz : z^n = 1) :
    z * conj z = 1 := by
  have hpow : (Complex.normSq z)^n = (1:ℝ)^n := by
    rw [← map_pow, hz, map_one, one_pow]
  have hs : Complex.normSq z = 1 :=
    (pow_left_inj₀ (Complex.normSq_nonneg z) zero_le_one hn.pos.ne').mp hpow
  rw [Complex.mul_conj, hs, Complex.ofReal_one]

variable {n : ℕ} {x y u v : ℂ}

/-- Clear the three denominators without any division in the final equation. -/
theorem cleared (hn : Odd n) (xx : x^n=1) (yy : y^n=1) (uu : u^n=1) (vv : v^n=1)
    (van : F x y u v = 0) :
    (L x - L y) * (L x + L y - L u - L v) * (y*u*v) =
      2*(y-u)*(y-v)*(u+v) := by
  have h : 4 + (x*x + conj x*conj x) - (y*y + conj y*conj y) +
      2*(u*conj v + conj u*v) - (x+conj x)*(u+conj u+v+conj v) +
      (y-conj y)*(u-conj u+v-conj v) = 0 := by
    unfold F at van
    apply Complex.ext <;>
      simp [Complex.mul_re, Complex.mul_im]
    · linear_combination van
    · ring
  have cx := unit_eq hn xx
  have cy := unit_eq hn yy
  have cu := unit_eq hn uu
  have cv := unit_eq hn vv
  have eq : (L x - L y) * (L x + L y - L u - L v) +
      2*((u+v-y)*(conj u+conj v) - conj y*(u+v)) = 0 := by
    unfold L
    linear_combination h + 2*cx - 2*cy + 2*cu + 2*cv
  linear_combination (y*u*v)*eq -
    (2*y*(u+v-y))*(v*cu+u*cv) + (2*u*v*(u+v))*cy

/-- In particular the pair-sum traces cannot coincide. -/
theorem distinct (hn : Odd n) (xx : x^n=1) (yy : y^n=1) (uu : u^n=1) (vv : v^n=1)
    (hu : y ≠ u) (hv : y ≠ v) (van : F x y u v = 0) :
    L x + L y ≠ L u + L v := by
  have nz : u+v ≠ 0 := by
    intro h
    have e : u = -v := eq_neg_of_add_eq_zero_left h
    have t := congrArg (fun z : ℂ => z^n) e
    simp [hn.neg_pow, uu, vv] at t
    norm_num at t
  intro he
  have h := cleared hn xx yy uu vv van
  rw [he, add_sub_cancel_left, sub_self, mul_zero, zero_mul] at h
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0)
    (sub_ne_zero.mpr hu)) (sub_ne_zero.mpr hv)) nz) h.symm

end OddGeometry




/- The obstruction at the prime two for a common endpoint.
   The variables are powers of a primitive root, so that reducing
   coefficients need not choose an ideal in the full ring of integers. -/
namespace OddReduction
open Polynomial
open scoped ComplexConjugate

variable {K : Type} [Field K] {n : ℕ}

private theorem transport {z : ℂ} {w : K} (hn : 0 < n)
    (hz : IsPrimitiveRoot z n) (hw : IsPrimitiveRoot w n)
    (P : ℤ[X]) (h : aeval z P = 0) : aeval w P = 0 := by
  have hd := minpoly.isIntegrallyClosed_dvd (hz.isIntegral hn) h
  rw [← cyclotomic_eq_minpoly hz hn] at hd
  obtain ⟨Q,rfl⟩ := hd
  have ht : aeval w (cyclotomic n ℤ) = 0 := by
    rw [aeval_def,eval₂_eq_eval_map,map_cyclotomic]
    exact hw.isRoot_cyclotomic hn
  rw [map_mul,ht,zero_mul]

def trc (m : ℕ) (z : K) (i : ℕ) : K := z^i + z^(m-i)

private theorem canc {z : K} (hz : IsPrimitiveRoot z n) {i : ℕ} (hi : i < n) :
    z^i * z^(n-i) = 1 := by
  rw [← pow_add, Nat.add_sub_of_le hi.le, hz.pow_eq_one]

private theorem sameTrace {x y a b : K} (hx : x*a=1) (hy : y*b=1)
    (eq : x+a=y+b) : x=y ∨ x*y=1 := by
  have h : (x-y)*(x*y-1)=0 := by linear_combination x*y*eq - y*hx + x*hy
  simpa only [mul_eq_zero,sub_eq_zero] using h

private theorem liftTrace {z : ℂ} {w : K} {i j : ℕ}
    (hz : IsPrimitiveRoot z n) (hw : IsPrimitiveRoot w n) (hi : i<n) (hj : j<n)
    (eq : trc n w i = trc n w j) :
    z^i=z^j ∨ z^i=z^(n-j) := by
  rcases sameTrace (canc hw hi) (canc hw hj) eq with h|h
  · left
    rw [hw.pow_inj hi hj h]
  · right
    have t : z^i*z^j=1 := by
      rw [← pow_add, hz.pow_eq_one_iff_dvd]
      rw [← pow_add, hw.pow_eq_one_iff_dvd] at h
      exact h
    apply mul_right_cancel₀ (pow_ne_zero j (hz.ne_zero (by omega)))
    rw [t,mul_comm,canc hz hj]

private theorem restore {z : ℂ} {w : K} {i j : ℕ}
    (hz : IsPrimitiveRoot z n) (hw : IsPrimitiveRoot w n) (hi : i<n) (hj : j<n)
    (eq : trc n w i = trc n w j) :
    trc n z i = trc n z j := by
  have nz := hz.ne_zero (by omega)
  rcases liftTrace hz hw hi hj eq with h|h
  · unfold trc
    have e := canc hz hi
    rw [h] at e ⊢
    rw [mul_left_cancel₀ (pow_ne_zero j nz) (e.trans (canc hz hj).symm)]
  · unfold trc
    have e := canc hz hi
    rw [h] at e ⊢
    rw [mul_comm] at e
    rw [mul_right_cancel₀ (pow_ne_zero (n-j) nz) (e.trans (canc hz hj).symm),add_comm]

private theorem cube {z : K} {i : ℕ} (hz : IsPrimitiveRoot z n) (hi : i<n) :
    trc n (z^3) i = trc n z i ^ 3 - 3 * trc n z i := by
  unfold trc
  rw [← pow_mul, ← pow_mul, Nat.mul_comm 3 i, Nat.mul_comm 3 (n-i),pow_mul,pow_mul]
  linear_combination -3*(z^i+z^(n-i)) * canc hz hi

private theorem pair [CharP K 2] (a b c d : K) (h : a+b=c+d)
    (h' : (a^3-3*a)+(b^3-3*b)=(c^3-3*c)+(d^3-3*d)) :
    a=c ∧ b=d ∨ a=d ∧ b=c ∨ a=b := by
  have h2 : (2:K) = 0 := by simpa using CharP.cast_eq_zero K 2
  have ht : 3*(a-c)*(b-c)*(a+b)=0 := by
    rw [show d=a+b-c by linear_combination -h] at h'
    linear_combination -h'
  have h3 : (3:K) ≠ 0 := by rw [show (3:K) = 2+1 by ring,h2,zero_add];exact one_ne_zero
  rw [mul_eq_zero, mul_eq_zero, mul_eq_zero] at ht
  rcases ht with ((ht|ht)|ht)|ht
  · exact (h3 ht).elim
  · exact Or.inl ⟨sub_eq_zero.mp ht,by linear_combination h-ht⟩
  · exact Or.inr (Or.inl ⟨by linear_combination h-ht,sub_eq_zero.mp ht⟩)
  · exact Or.inr (Or.inr (sub_eq_zero.mp (by rw [CharTwo.sub_eq_add];exact ht)))

private theorem prim (hn : Odd n) : ∃ z : AlgebraicClosure (ZMod 2), IsPrimitiveRoot z n := by
  let A := AlgebraicClosure (ZMod 2)
  have h2 : (2:A) = 0 := by simpa using CharP.cast_eq_zero A 2
  have : NeZero (n : A) := by
    obtain ⟨k,h⟩ := hn
    constructor
    rw [h]
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,h2,zero_mul,zero_add]
    exact one_ne_zero
  exact HasEnoughRootsOfUnity.exists_primitiveRoot A n

private theorem conjugate {z : ℂ} (hz : IsPrimitiveRoot z n) (hn : Odd n)
    {i : ℕ} (hi : i<n) : z^(n-i) = conj (z^i) := by
  have m : (z^i)^n=1 := by rw [← pow_mul,Nat.mul_comm,pow_mul,hz.pow_eq_one,one_pow]
  apply mul_left_cancel₀ (pow_ne_zero i (hz.ne_zero hn.pos.ne'))
  rw [canc hz hi,OddGeometry.unit_eq hn m]

private theorem trcC {z : ℂ} (hz : IsPrimitiveRoot z n) (hn : Odd n)
    {i : ℕ} (hi : i<n) : trc n z i = OddGeometry.L (z^i) := by
  unfold trc OddGeometry.L
  rw [conjugate hz hn hi]

private theorem relation [CharP K 2] {z : ℂ} {w : K} {i j k l : ℕ}
    (hz : IsPrimitiveRoot z n) (hw : IsPrimitiveRoot w n) (hn : Odd n)
    (hi : i<n) (hj : j<n) (_hk : k<n) (_hl : l<n)
    (ne : trc n z i ≠ trc n z j)
    (h : (trc n z i - trc n z j)*(trc n z i + trc n z j - trc n z k - trc n z l)*
      (z^j*z^k*z^l) = 2*(z^j-z^k)*(z^j-z^l)*(z^k+z^l)) :
    trc n w i + trc n w j = trc n w k + trc n w l := by
  let A (m : ℕ) : ℤ[X] := X^m + X^(n-m)
  let P : ℤ[X] := (A i - A j)*(A i + A j - A k - A l)*(X^j*X^k*X^l) -
      2*(X^j-X^k)*(X^j-X^l)*(X^k+X^l)
  have he : aeval z P = 0 := by
    simp only [P,A,map_sub,map_add,map_mul,map_pow,map_ofNat,aeval_X]
    exact sub_eq_zero.mpr h
  have hw' := transport hn.pos hz hw P he
  have h2 : (2:K) = 0 := by simpa using CharP.cast_eq_zero K 2
  simp only [P,A,map_sub,map_add,map_mul,map_pow,map_ofNat,aeval_X,h2,zero_mul,sub_zero] at hw'
  have nw := hw.ne_zero hn.pos.ne'
  have h1 : trc n w i - trc n w j ≠ 0 :=
    sub_ne_zero.mpr (fun eq => ne (restore hz hw hi hj eq))
  have h₂ := (mul_eq_zero.mp hw').resolve_right
    (mul_ne_zero (mul_ne_zero (pow_ne_zero j nw) (pow_ne_zero k nw)) (pow_ne_zero l nw))
  have h₃ := (mul_eq_zero.mp h₂).resolve_left h1
  exact sub_eq_zero.mp (by rw [← sub_sub]; exact h₃)

theorem obstruction (hn : Odd n) (h3 : ¬ 3 ∣ n)
    {x y u v : ℂ} (xx : x^n=1) (yy : y^n=1) (uu : u^n=1) (vv : v^n=1)
    (hy : y ≠ x) (hy' : y ≠ conj x) (hu : y ≠ u) (hv : y ≠ v) :
    OddGeometry.F x y u v ≠ 0 := by
  intro van
  let z := Complex.exp (2 * Real.pi * Complex.I / n)
  have hz : IsPrimitiveRoot z n := Complex.isPrimitiveRoot_exp n hn.pos.ne'
  have : NeZero n := ⟨hn.pos.ne'⟩
  obtain ⟨i,hi,rfl⟩ := hz.eq_pow_of_pow_eq_one xx
  obtain ⟨j,hj,rfl⟩ := hz.eq_pow_of_pow_eq_one yy
  obtain ⟨k,hk,rfl⟩ := hz.eq_pow_of_pow_eq_one uu
  obtain ⟨l,hl,rfl⟩ := hz.eq_pow_of_pow_eq_one vv
  have e := OddGeometry.cleared hn xx yy uu vv van
  have s := OddGeometry.distinct hn xx yy uu vv hu hv van
  rw [← trcC hz hn hi, ← trcC hz hn hj, ← trcC hz hn hk, ← trcC hz hn hl] at e s
  obtain ⟨w,hw⟩ := prim hn
  have ne : trc n z j ≠ trc n z i := by
    intro h
    rcases liftTrace hz hz hj hi h with he|he
    · exact hy he
    · rw [conjugate hz hn hi] at he
      exact hy' he
  have h := relation hz hw hn hi hj hk hl ne.symm e
  have cop : Nat.Coprime 3 n := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr h3
  have g := relation hz (hw.pow_of_coprime 3 cop) hn hi hj hk hl ne.symm e
  rw [cube hw hi,cube hw hj,cube hw hk,cube hw hl] at g
  rcases pair _ _ _ _ h g with ⟨ha,hb⟩|⟨ha,hb⟩|ha
  · exact s (congrArg₂ (· + ·) (restore hz hw hi hk ha) (restore hz hw hj hl hb))
  · apply s
    rw [restore hz hw hi hl ha,restore hz hw hj hk hb,add_comm]
  · exact ne.symm (restore hz hw hi hj ha)

end OddReduction


theorem OMA.solution : OMA.R_oeis_a358783_R1_H2_R2.H4 := by
  intro n hn _ h3 x y u v xx yy uu vv _ hy hy' hu hv _
  exact OddReduction.obstruction hn h3 xx yy uu vv hy hy' hu hv
