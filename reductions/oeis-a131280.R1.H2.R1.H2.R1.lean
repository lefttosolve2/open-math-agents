import OMAReductions.R_oeis_a131280_R1_H2_R1
import Mathlib

-- Credit: @thehalvo

/-
The first input is a restricted representation statement. The second is a
finite exceptional set estimate for five summands. It allows exceptions and
does not require any estimates for sums of seven. Both must still be supplied in Lean.

For the first input see Z. E. Brady, Sums of seven octahedral numbers,
https://arxiv.org/abs/1509.04316, Theorem 4. The transfer to seven summands
uses the centers in Section 5. We choose the scale by two integer moves
and use a separate argument with exact gaps and cardinalities below the
resulting threshold.
-/
namespace OMA.R_oeis_a131280_R1_H2_R1_H2_R1

/-- The two arguments may be required to agree modulo five and there
is no primitivity requirement on the representation. -/
def H1 : Prop :=
  ∀ m m' : ℕ, 9521789 ≤ Nat.log 2 m → 9521789 ≤ Nat.log 2 m' →
    m%4 = 3 → m'%4 = 2 → m%5 = m'%5 → (m%5 = 2 ∨ m%5 = 3) →
    ∃ x y z : ℕ, 83*x^2 + 91*y^2 + 99*z^2 = m ∨
                  83*x^2 + 91*y^2 + 99*z^2 = m'

/-- At each scale Y choose a reserve of L shifts. Below the end of
the corresponding interval there must be fewer than L exceptions to
representation by five terms, starting beyond the certified block. -/
def H2 : Prop :=
  ∀ Y : ℕ, 0 < Y → Nat.log 2 Y ≤ 3173932 →
    ∃ L : ℕ, L ≤ Y ∧ ∀ E : Finset ℕ,
      (∀ v ∈ E, 66011580 ≤ v ∧
        v + (Y-L)*(2*(Y-L)^2+1)/3 < 11580 + Y*(2*Y^2+1)/3 ∧
        ¬ ∃ a b c d e : ℕ, a*(2*a^2+1)/3 + b*(2*b^2+1)/3 +
          c*(2*c^2+1)/3 + d*(2*d^2+1)/3 + e*(2*e^2+1)/3 = v) →
        E.card < L

section


/-
A short scale selection for sums of seven octahedral numbers

The coefficients for the interval come from Section 5 of
Z. E. Brady, Sums of seven octahedral numbers, arXiv 1509.04316.
Switching between two ratios allows us to start with 2^334. Neither
the number of steps nor the exponents of three need to be estimated.
-/
namespace PollockSeven

private lemma grow (v t u : ℕ) (hv : 0 < v) (ht : t < u)
    (hs : 5088448*u^3 ≤ 5348024*t^3) (hm : u%5 = t%5) :
    v*t < v*u ∧ 5088448*(v*u)^3 ≤ 5348024*(v*t)^3 ∧ (v*u)%5 = (v*t)%5 := by
  refine ⟨Nat.mul_lt_mul_of_pos_left ht hv, ?_, ?_⟩
  · rw [mul_pow,mul_pow,mul_left_comm 5088448,mul_left_comm 5348024]
    exact Nat.mul_le_mul_left _ hs
  · rw [Nat.mul_mod v u,hm,← Nat.mul_mod]

/-- If the power of three is small there are enough twos to take
the other step. Either move gives the same residue at the next scale. -/
theorem next_scale (a b : ℕ) (h : 2^334 ≤ 2^a*3^b) :
    ∃ i j : ℕ, let T := 2^a*3^b
               let U := 2^i*3^j
               T < U ∧ 5088448*U^3 ≤ 5348024*T^3 ∧ U%5 = T%5 := by
  by_cases hb : 147 ≤ b
  · refine ⟨a+233,b-147,?_⟩
    have eq : 2^a*3^b = (2^a*3^(b-147))*3^147 := by
      rw [mul_assoc,← pow_add,Nat.sub_add_cancel hb]
    have eq' : 2^(a+233)*3^(b-147) = (2^a*3^(b-147))*2^233 := by
      rw [pow_add,mul_right_comm]
    dsimp only
    rw [eq,eq']
    exact grow _ _ _ (by positivity) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have ha : 103 ≤ a := by
    by_contra! hn
    have : 2^a*3^b ≤ 2^102*3^146 := by
      gcongr <;> omega
    exact (by decide +kernel : ¬ (2:ℕ)^334 ≤ 2^102*3^146) (h.trans this)
  refine ⟨a-103,b+65,?_⟩
  have eq : 2^a*3^b = (2^(a-103)*3^b)*2^103 := by
    rw [mul_right_comm (2^(a-103)) (3^b),← pow_add,Nat.sub_add_cancel ha]
  have eq' : 2^(a-103)*3^(b+65) = (2^(a-103)*3^b)*3^65 := by
    rw [pow_add,mul_assoc]
  dsimp only
  rw [eq,eq']
  exact grow _ _ _ (by positivity) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Once a scale fits below the desired interval we can advance into it,
decreasing a natural number distance at each step. -/
private lemma advance (n r d : ℕ) :
    ∀ a b : ℕ, 2^334 ≤ 2^a*3^b → (2^a*3^b)%5 = r →
      5088448*(2^a*3^b)^3 ≤ n → n - 2^a*3^b < d →
      ∃ t : ℕ, (∃ i j : ℕ, t = 2^i*3^j) ∧ t%5 = r ∧
        5088448*t^3 ≤ n ∧ n < 5348024*t^3 := by
  induction d with
  | zero => intro a b _ _ _ h; omega
  | succ d ih =>
    intro a b hb hr ht hd
    by_cases small : n < 5348024*(2^a*3^b)^3
    · exact ⟨_,⟨a,b,rfl⟩,hr,ht,small⟩
    obtain ⟨i,j,hg,hs,hm⟩ := next_scale a b hb
    have h₁ : 2^a*3^b ≤ (2^a*3^b)^3 := by
      exact Nat.le_self_pow (by decide +kernel) _
    refine ih i j (hb.trans hg.le) (hm.trans hr) ?_ (by omega)
    exact hs.trans (le_of_not_gt small)

theorem scale {n r : ℕ} (h : 5088448*(2^336)^3 ≤ n) (hr : r = 1 ∨ r = 4) :
    ∃ t : ℕ, (∃ i j : ℕ, t = 2^i*3^j) ∧ t%5 = r ∧
      5088448*t^3 ≤ n ∧ n < 5348024*t^3 := by
  rcases hr with rfl | rfl
  · exact advance n 1 (n+1) 336 0 (by decide +kernel) (by decide +kernel)
      (le_trans (by decide +kernel) h) (by omega)
  · exact advance n 4 (n+1) 334 0 (by decide +kernel) (by decide +kernel)
      (le_trans (by decide +kernel) h) (by omega)

end PollockSeven

namespace PollockSeven

lemma raw_congr {x y d : ℕ} (h : x ≡ y [MOD d]) :
    x*(2*x^2+1) ≡ y*(2*y^2+1) [MOD d] :=
  h.mul (((h.pow 2).mul_left 2).add_right 1)

lemma octahedral (x : ℕ) : 3*(x*(2*x^2+1)/3) = x*(2*x^2+1) := by
  have h : ∀ i : Fin 3, i.val*(2*i.val^2+1) ≡ 0 [MOD 3] := by decide
  exact Nat.mul_div_cancel' (Nat.modEq_zero_iff_dvd.mp
    ((raw_congr (Nat.mod_modEq x 3)).symm.trans (h ⟨x%3,by omega⟩)))

/-- We keep a nonnegative quotient. Adding a multiple of it to the old
root removes one more factor of the prime from the error. -/
lemma lift_two (r d : ℕ) (h : ∃ x k : ℕ, x*(2*x^2+1) = 3*r + 3*d*k) :
    ∃ x k : ℕ, x*(2*x^2+1) = 3*r + 3*(d*2)*k := by
  obtain ⟨x,k,hx⟩ := h
  refine ⟨x + 3*d*k,k*(1+3*x^2+9*d*k*x+9*d^2*k^2),?_⟩
  calc
    _ = x*(2*x^2+1) + 3*d*k*(1+6*x^2+18*d*k*x+18*d^2*k^2) := by ring
    _ = _ := by rw [hx]; ring

lemma lift_three (r d : ℕ) (h : ∃ x k : ℕ, x*(2*x^2+1) = 3*r + 3*d*k) :
    ∃ x k : ℕ, x*(2*x^2+1) = 3*r + 3*(d*3)*k := by
  obtain ⟨x,k,hx⟩ := h
  refine ⟨x + 6*d*k,k*(1+4*x^2+24*d*k*x+48*d^2*k^2),?_⟩
  calc
    _ = x*(2*x^2+1) + 6*d*k*(1+6*x^2+36*d*k*x+72*d^2*k^2) := by ring
    _ = _ := by rw [hx]; ring

lemma lift_smooth (a b r : ℕ) :
    ∃ x k : ℕ, x*(2*x^2+1) = 3*r + 3*(2^a*3^b)*k := by
  induction b with
  | zero =>
    rw [pow_zero,mul_one]
    induction a with
    | zero => exact ⟨3*r,18*r^3,by ring⟩
    | succ a ih =>
      rw [pow_succ]
      exact lift_two r _ ih
  | succ b ih =>
    rw [pow_succ,← mul_assoc (2^a) (3^b) 3]
    exact lift_three r _ ih

lemma modular (a b r : ℕ) :
    ∃ x : ℕ, x*(2*x^2+1)/3 ≡ r [MOD 2^a*3^b] := by
  obtain ⟨x,k,hx⟩ := lift_smooth a b r
  refine ⟨x,?_⟩
  have h : x*(2*x^2+1)/3 = r + (2^a*3^b)*k := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 3 by decide)
    rw [octahedral,hx]
    ring
  rw [h]
  exact (Nat.modEq_add_modulus_mul_iff.mpr Nat.ModEq.rfl).symm

section

variable {f : ℕ → ℕ} (hf : ∀ x, 3*f x = x*(2*x^2+1))
include hf

lemma congr_oct {x y d : ℕ} (h : x ≡ y [MOD 3*d]) :
    f x ≡ f y [MOD d] := by
  apply Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ 0)
  rw [hf,hf]
  exact raw_congr h

lemma pair_identity (m x : ℕ) (h : x ≤ m) :
    f (m+x) + f (m-x) = 2*f m + 4*m*x^2 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 3 by decide)
  rw [mul_add,hf,hf,mul_add 3 (2*f (x+j)),mul_left_comm 3 2,hf]
  ring

end

end PollockSeven

namespace PollockSeven

/-- Pick a sign for the scale, a sign for the seventh value, and the
resulting residue of the quadratic form. Only five rows are needed. -/
lemma classes (n : ℕ) :
    ∃ r s v : ℕ, (r = 1 ∨ r = 4) ∧ (s = 1 ∨ s = 4) ∧ (v = 2 ∨ v = 3) ∧
      ∀ t : ℕ, t%5 = r → n ≡ 3060876*t^3 + 182*t + s + 4*t*v [MOD 5] := by
  have check : ∀ i : Fin 5, ∃ r s v : Fin 5,
      (r.val = 1 ∨ r.val = 4) ∧ (s.val = 1 ∨ s.val = 4) ∧
      (v.val = 2 ∨ v.val = 3) ∧
      i.val ≡ 3060876*r.val^3 + 182*r.val + s.val + 4*r.val*v.val [MOD 5] := by
    decide
  obtain ⟨r,s,v,hr,hs,hv,h⟩ := check ⟨n%5,by omega⟩
  refine ⟨r.val,s.val,v.val,hr,hs,hv,?_⟩
  intro t ht
  have u : r.val ≡ t [MOD 5] := by rw [← ht]; exact Nat.mod_modEq _ _
  refine ((Nat.mod_modEq n 5).symm.trans h).trans ?_
  exact ((((u.pow 3).mul_left 3060876).add (u.mul_left 182)).add_right s.val).add
    ((u.mul_left 4).mul_right v.val)

section

variable {f : ℕ → ℕ} (hf : ∀ x, 3*f x = x*(2*x^2+1))
include hf

private lemma jump (x t s : ℕ) (ht : t%5 = 1 ∨ t%5 = 4) (hs : s = 1 ∨ s = 4) :
    ∃ j : ℕ, j ≤ 2 ∧ f (x+j*(48*t)) ≡ s [MOD 5] := by
  have check : ∀ i q r : Fin 5, (q.val = 1 ∨ q.val = 4) →
      (r.val = 1 ∨ r.val = 4) → ∃ j : Fin 3,
        let y := i.val+j.val*(48*q.val)
        y*(2*y^2+1) ≡ 3*r.val [MOD 5] := by
    decide
  obtain ⟨j,h⟩ := check ⟨x%5,by omega⟩ ⟨t%5,by omega⟩ ⟨s,by omega⟩ ht hs
  refine ⟨j.val,by omega,?_⟩
  apply Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 5 3 = 1)
  rw [hf]
  exact (raw_congr ((Nat.mod_modEq x 5).add
    (((Nat.mod_modEq t 5).mul_left 48).mul_left j.val))).symm.trans h

/-- The first inverse image can be reduced modulo 48t. One of that
residue and its next two translates also has the required sign. -/
theorem short_root (t r s : ℕ) (hp : 0 < t) (ht : t%5 = 1 ∨ t%5 = 4)
    (hs : s = 1 ∨ s = 4) (hsm : ∃ i j : ℕ, t = 2^i*3^j) :
    ∃ u : ℕ, u < 144*t ∧ f u ≡ r [MOD 16*t] ∧ f u ≡ s [MOD 5] := by
  have inverse : ∃ x : ℕ, f x ≡ r [MOD 16*t] := by
    obtain ⟨i,j,hij⟩ := hsm
    obtain ⟨x,k,hx⟩ := lift_smooth (4+i) j r
    rw [show 2^(4+i)*3^j = 16*t by rw [hij,pow_add,mul_assoc,show (2:ℕ)^4=16 by decide]] at hx
    have eq : f x = r + 16*t*k := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 3 by decide)
      rw [hf,hx]
      ring
    refine ⟨x,?_⟩
    rw [eq]
    exact (Nat.modEq_add_modulus_mul_iff.mpr Nat.ModEq.rfl).symm
  obtain ⟨x,hx⟩ := inverse
  obtain ⟨j,hj,hs'⟩ := jump hf (x%(48*t)) t s ht hs
  refine ⟨_,?_,?_,hs'⟩
  · have upper := Nat.mod_lt x (show 0 < 48*t by omega)
    have hprod := Nat.mul_le_mul_right (48*t) hj
    omega
  refine (congr_oct hf ?_).trans hx
  rw [show 3*(16*t)=48*t by ring]
  exact Nat.add_mul_modulus_modEq_iff.mpr (Nat.mod_modEq _ _)

end

end PollockSeven

namespace PollockSeven

section
variable {f : ℕ → ℕ} (hf : ∀ x, 3*f x = x*(2*x^2+1))
include hf

lemma room (t u : ℕ) (hu : u ≤ 144*t) :
    3060876*t^3 + 182*t + f u + 4*t*(8192*t^2) ≤ 5088448*t^3 := by
  have fu : 3*f u ≤ 144*t*(2*(144*t)^2+1) := by
    rw [hf]
    gcongr
  have ht : t ≤ t^3 := Nat.le_self_pow (by decide) _
  linarith [Nat.zero_le t]

/-- For each choice of the class modulo four we obtain a seventh
summand and an integer in the range needed for the ternary form. -/
theorem residual (n t s v w : ℕ)
    (hp : 0 < t) (ht : t%5 = 1 ∨ t%5 = 4) (hs : s = 1 ∨ s = 4)
    (hv : v = 2 ∨ v = 3) (hw : w = 2 ∨ w = 3)
    (hsm : ∃ i j : ℕ, t = 2^i*3^j)
    (hl : 5088448*t^3 ≤ n) (hu : n < 5348024*t^3)
    (hc : n ≡ 3060876*t^3 + 182*t + s + 4*t*v [MOD 5]) :
    ∃ u m : ℕ, 8192*t^2 ≤ m ∧ m < 83^3*t^2 ∧ m%4 = w ∧ m%5 = v ∧
      n = 3060876*t^3 + 182*t + f u + 4*t*m := by
  let p := 3060876*t^3 + 182*t
  obtain ⟨u,bu,hur,hus⟩ :=
    short_root hf t (n - (p + 4*t*w)) s hp ht hs hsm
  have capacity : p + f u + 4*t*(8192*t^2) ≤ n := (room hf _ _ bu.le).trans hl
  have hwt : w ≤ 8192*t^2 := by
    have : 0 < t^2 := by positivity
    omega
  have hsum : p + 4*t*w + f u ≤ n := by
    have hw' := Nat.mul_le_mul_left (4*t) hwt
    omega
  have hin : p + 4*t*w + f u ≡ n [MOD 16*t] := by
    have h' := hur.add_left (p + 4*t*w)
    rwa [Nat.add_sub_of_le (by omega : p + 4*t*w ≤ n)] at h'
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' hsum).mp hin
  let m := w + 4*k
  have eq : n = p + f u + 4*t*m := by
    calc
      n = p + 4*t*w + f u + 16*t*k := by omega
      _ = _ := by unfold m; ring
  refine ⟨u,m,?_,?_,?_,?_,eq⟩
  · apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 4*t)
    exact Nat.add_le_add_iff_left.mp (capacity.trans_eq eq)
  · apply Nat.lt_of_mul_lt_mul_left (a := 4*t)
    unfold p at eq
    linarith [Nat.zero_le (f u),Nat.zero_le t]
  · unfold m
    omega
  · have hcp : Nat.Coprime 5 (4*t) := by
      refine Nat.Coprime.mul_right (by decide) ?_
      apply (show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr
      intro hd
      have hz := Nat.dvd_iff_mod_eq_zero.mp hd
      omega
    have hx : p + f u + 4*t*m ≡ p + f u + 4*t*v [MOD 5] := by
      rw [← eq]
      exact hc.trans ((hus.symm.add_left p).add_right (4*t*v))
    have hy := Nat.ModEq.cancel_left_of_coprime hcp
      (Nat.ModEq.add_left_cancel' (p + f u) hx)
    exact (show m%5 = v%5 from hy).trans (Nat.mod_eq_of_lt (by omega : v < 5))

end
end PollockSeven

namespace PollockSeven

private lemma coordinates {t m x : ℕ} (hx : 83*x^2 ≤ m) (hm : m < 83^3*t^2) :
    x ≤ 83*t := by
  by_contra! h
  have he := Nat.mul_le_mul_left 83 (Nat.pow_le_pow_left h.le 2)
  linarith

section
variable {f : ℕ → ℕ} (hf : ∀ x, 3*f x = x*(2*x^2+1))
include hf

private lemma centers (t : ℕ) :
    2*f (83*t) + 2*f (91*t) + 2*f (99*t) = 3060876*t^3 + 182*t := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 3 by decide +kernel)
  rw [mul_add,mul_add,mul_left_comm 3 2,hf,mul_left_comm 3 2,hf,mul_left_comm 3 2,hf]
  ring

/-- A representation below the upper bound gives six nonnegative
arguments in three symmetric pairs. -/
lemma assemble {n t m u x y z : ℕ}
    (hn : n = 3060876*t^3 + 182*t + f u + 4*t*m)
    (hm : m < 83^3*t^2)
    (hq : 83*x^2 + 91*y^2 + 99*z^2 = m) :
    ∃ a : Fin 7 → ℕ, ∑ i, f (a i) = n := by
  have hx : x ≤ 83*t := coordinates (by omega) hm
  have hy : y ≤ 91*t := by
    have : y ≤ 83*t := coordinates (by omega) hm
    omega
  have hz : z ≤ 99*t := by
    have : z ≤ 83*t := coordinates (by omega) hm
    omega
  refine ⟨![83*t+x,83*t-x,91*t+y,91*t-y,99*t+z,99*t-z,u],?_⟩
  rw [Fin.sum_univ_seven]
  change f (83*t+x) + f (83*t-x) + f (91*t+y) + f (91*t-y) +
    f (99*t+z) + f (99*t-z) + f u = n
  rw [add_assoc _ (f (91*t+y)) (f (91*t-y)),add_assoc _ (f (99*t+z)) (f (99*t-z)),
    pair_identity hf _ _ hx,pair_identity hf _ _ hy,pair_identity hf _ _ hz,
    hn,← centers hf,← hq]
  ring

end

lemma scaled {n k r : ℕ} (hpos : 0 < n) (hk : 336 ≤ k)
    (hn : k*3+23 ≤ Nat.log 2 n) (hr : r = 1 ∨ r = 4) :
    ∃ t : ℕ, (∃ i j : ℕ, t = 2^i*3^j) ∧ t%5 = r ∧ 2^k ≤ t ∧
      5088448*t^3 ≤ n ∧ n < 5348024*t^3 := by
  have h := Nat.pow_le_of_le_log hpos.ne' hn
  rw [pow_add,pow_mul,mul_comm] at h
  have h₀ : 5088448*(2^336)^3 ≤ n := by
    apply le_trans _ h
    have growPow (i j : ℕ) (hij : i ≤ j) :
        5088448*(2^i)^3 ≤ 2^23*(2^j)^3 :=
      Nat.mul_le_mul (by decide +kernel)
        (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hij) 3)
    exact growPow _ _ hk
  obtain ⟨t,hs,ht,hl,hu⟩ := scale h₀ hr
  refine ⟨t,hs,ht,?_,hl,hu⟩
  by_contra! hsmall
  have bad : 5348024*t^3 ≤ 2^23*(2^k)^3 :=
    Nat.mul_le_mul (by decide +kernel) (Nat.pow_le_pow_left hsmall.le 3)
  exact (lt_irrefl n) (hu.trans_le (bad.trans h))

lemma residual_log {t m k : ℕ} (ht : 2^k ≤ t) (hm : 8192*t^2 ≤ m) :
    k*2+13 ≤ Nat.log 2 m := by
  apply Nat.le_log_of_pow_le (by decide +kernel)
  rw [pow_add,pow_mul,mul_comm]
  exact (Nat.mul_le_mul (by decide +kernel : 2^13 ≤ 8192) (Nat.pow_le_pow_left ht 2)).trans hm

end PollockSeven

namespace PollockSeven

/-- For every sufficiently long binary input we can exhibit two integers
that are large on the quadratic scale, in the two residue classes required
by Brady. Representing either proves Pollock for the input in question. -/
theorem alternatives {n k : ℕ} (hp : 0 < n) (hk : 336 ≤ k)
    (hn : k*3+23 ≤ Nat.log 2 n) :
    ∃ m m' : ℕ, k*2+13 ≤ Nat.log 2 m ∧ k*2+13 ≤ Nat.log 2 m' ∧
      m%4 = 3 ∧ m'%4 = 2 ∧ m%5 = m'%5 ∧ (m%5 = 2 ∨ m%5 = 3) ∧
      ∀ x y z : ℕ, (83*x^2 + 91*y^2 + 99*z^2 = m ∨
        83*x^2 + 91*y^2 + 99*z^2 = m') →
        ∃ a : Fin 7 → ℕ, ∑ i, a i * (2 * a i ^ 2 + 1) / 3 = n := by
  obtain ⟨r,s,v,hr,hs,hv,hc⟩ := classes n
  obtain ⟨t,hsm,ht,hk',hl,hu⟩ := scaled hp hk hn hr
  have htpos : 0 < t := lt_of_lt_of_le (by positivity) hk'
  have ht' : t%5 = 1 ∨ t%5 = 4 := by rw [ht]; exact hr
  let f := fun x : ℕ => x * (2*x^2+1) / 3
  have hf : ∀ x, 3*f x = x*(2*x^2+1) := octahedral
  obtain ⟨u,m,hm,hm',h₄,h₅,he⟩ :=
    residual hf n t s v 3 htpos ht' hs hv (Or.inr rfl) hsm hl hu (hc t ht)
  obtain ⟨w,m',hw,hw',h₄',h₅',he'⟩ :=
    residual hf n t s v 2 htpos ht' hs hv (Or.inl rfl) hsm hl hu (hc t ht)
  refine ⟨m,m',residual_log hk' hm,residual_log hk' hw,h₄,h₄',
    h₅.trans h₅'.symm,by rw [h₅]; exact hv,?_⟩
  intro x y z h
  rcases h with h|h
  · exact assemble hf he hm' h
  · exact assemble hf he' hw' h

/-- A bound for the ternary form transfers to a bound for sums of seven
octahedral numbers. The two inputs to the form have the same residue
modulo five, so no information on pairs with different residues is needed. -/
theorem tail {n k : ℕ} (hp : 0 < n) (hk : 336 ≤ k)
    (hn : k*3+23 ≤ Nat.log 2 n)
    (form : ∀ m m' : ℕ, k*2+13 ≤ Nat.log 2 m → k*2+13 ≤ Nat.log 2 m' →
      m%4 = 3 → m'%4 = 2 → m%5 = m'%5 → (m%5 = 2 ∨ m%5 = 3) →
      ∃ x y z : ℕ, 83*x^2 + 91*y^2 + 99*z^2 = m ∨
                    83*x^2 + 91*y^2 + 99*z^2 = m') :
    ∃ a : Fin 7 → ℕ, ∑ i, a i * (2 * a i ^ 2 + 1) / 3 = n := by
  obtain ⟨m,m',hl,hl',h₄,h₄',he,h₅,assemble'⟩ := alternatives hp hk hn
  obtain ⟨x,y,z,h⟩ := form m m' hl hl' h₄ h₄' he h₅
  exact assemble' x y z h

end PollockSeven

namespace PollockSeven

/-- A block of w consecutive representations can be translated by
every octahedral number up to f k without opening gaps. -/
lemma widen {f : ℕ → ℕ} (hf : ∀ x, 3*f x = x*(2*x^2+1))
    (b w k n : ℕ) (hgap : 2*k^2 ≤ w) (lo : b ≤ n) (hi : n < b+w+f k) :
    ∃ x r : ℕ, b ≤ r ∧ r < b+w ∧ f x + r = n := by
  induction k with
  | zero =>
    have h₀ := hf 0
    norm_num at h₀
    exact ⟨0,n,lo,by omega,by omega⟩
  | succ k ih =>
    by_cases h : n < b+w+f k
    · exact ih ((Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.le_succ k) 2)).trans hgap) h
    have hstep : f (k+1) ≤ f k + w := by
      nlinarith [hf k,hf (k+1)]
    exact ⟨k+1,n-f (k+1),by omega,by omega,by omega⟩

/-- Read a single summand and the previous represented residual from
one pass of the bit mask calculation. -/
lemma split_bit {f : ℕ → ℕ} (hzero : f 0 = 0) (s k j : ℕ)
    (h : (Nat.rec (motive := fun _ => ℕ) s
      (fun i z => z ||| (s <<< f (i+1))) k).testBit j = true) :
    ∃ x y : ℕ, s.testBit y = true ∧ f x + y = j := by
  induction k with
  | zero => exact ⟨0,j,h,by rw [hzero,zero_add]⟩
  | succ k ih =>
    change ((Nat.rec (motive := fun _ => ℕ) s
      (fun i z => z ||| (s <<< f (i+1))) k) ||| (s <<< f (k+1))).testBit j = true at h
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · exact ih h
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨k+1,_,h.2,Nat.add_sub_of_le h.1⟩

lemma read_block (s b w i : ℕ) (lo : b ≤ i) (hi : i < b+w)
    (cert : s &&& ((((1 : ℕ) <<< w) - 1) <<< b) = ((((1 : ℕ) <<< w) - 1) <<< b)) :
    s.testBit i = true := by
  have h := congrArg (fun a : ℕ => a.testBit i) cert
  have hit : ((((1 : ℕ) <<< w) - 1) <<< b).testBit i = true := by
    rw [Nat.testBit_shiftLeft,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,
      Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
    exact ⟨lo,by omega⟩
  simpa only [Nat.testBit_and,hit,Bool.and_true] using h

end PollockSeven

namespace PollockSeven

/- The final pass can use a sparse set of indices. All indices up to
31 are included, followed by steps of 8. The kernel checks a single
mask. The proof then reads each summand back from its bit. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem five_interval {n : ℕ} (lo : 11580 ≤ n) (hi : n < 66011580) :
    ∃ a b c d e : ℕ, a*(2*a^2+1)/3 + b*(2*b^2+1)/3 + c*(2*c^2+1)/3 + d*(2*d^2+1)/3 + e*(2*e^2+1)/3 = n := by
  let f := fun x : ℕ => x*(2*x^2+1)/3
  let pass := fun (s k : ℕ) =>
    Nat.rec (motive := fun _ => ℕ) s (fun i z => z ||| (s <<< f (i+1))) k
  let stride := fun i : ℕ => i + 7*(i-31)
  let sparse := fun (s k : ℕ) =>
    Nat.rec (motive := fun _ => ℕ) s (fun i z => z ||| (s <<< f (stride (i+1)))) k
  let mask := (((1 : ℕ) <<< 66000000) - 1) <<< 11580
  let word := (sparse (pass (pass (pass (pass 1 105) 126) 159) 205) 84)
  have cert : word &&& mask = mask := by
    unfold word sparse stride pass f mask
    decide +kernel
  have hit := read_block word 11580 66000000 n lo hi cert
  have peel (s k j : ℕ) (h : (pass s k).testBit j = true) :
      ∃ x y : ℕ, s.testBit y = true ∧ f x + y = j :=
    split_bit (f := f) rfl s k j h
  obtain ⟨a,y0,h0,e0⟩ :=
    split_bit (f := fun i => f (stride i)) (by norm_num [stride, f]) _ 84 n hit
  obtain ⟨b,y1,h1,e1⟩ := peel _ 205 y0 h0
  obtain ⟨c,y2,h2,e2⟩ := peel _ 159 y1 h1
  obtain ⟨d,y3,h3,e3⟩ := peel _ 126 y2 h2
  obtain ⟨e,y4,h4,e4⟩ := peel _ 105 y3 h3
  have eq := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h4
  refine ⟨stride a,b,c,d,e,?_⟩
  change f (stride a) + f b + f c + f d + f e = n
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem initial_cases {n : ℕ} (lo : 0 ≤ n) (hi : n < 11580) :
    ∃ a b c d e g r : ℕ, a*(2*a^2+1)/3 + b*(2*b^2+1)/3 + c*(2*c^2+1)/3 + d*(2*d^2+1)/3 + e*(2*e^2+1)/3 + g*(2*g^2+1)/3 + r*(2*r^2+1)/3 = n := by
  let f := fun x : ℕ => x*(2*x^2+1)/3
  let pass := fun (s k : ℕ) =>
    Nat.rec (motive := fun _ => ℕ) s (fun i z => z ||| (s <<< f (i+1))) k
  let mask := (((1 : ℕ) <<< 11580) - 1) <<< 0
  let word := (pass (pass (pass (pass (pass (pass (pass 1 17) 17) 17) 17) 17) 17) 17)
  have cert : word &&& mask = mask := by
    unfold word pass f mask
    decide +kernel
  have hit := read_block word 0 11580 n lo hi cert
  have peel (s k j : ℕ) (h : (pass s k).testBit j = true) :
      ∃ x y : ℕ, s.testBit y = true ∧ f x + y = j :=
    split_bit (f := f) rfl s k j h
  obtain ⟨a,y0,h0,e0⟩ := peel _ 17 n hit
  obtain ⟨b,y1,h1,e1⟩ := peel _ 17 y0 h0
  obtain ⟨c,y2,h2,e2⟩ := peel _ 17 y1 h1
  obtain ⟨d,y3,h3,e3⟩ := peel _ 17 y2 h2
  obtain ⟨e,y4,h4,e4⟩ := peel _ 17 y3 h3
  obtain ⟨g,y5,h5,e5⟩ := peel _ 17 y4 h4
  obtain ⟨r,y6,h6,e6⟩ := peel _ 17 y5 h5
  have eq := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h6
  refine ⟨a,b,c,d,e,g,r,?_⟩
  change f a + f b + f c + f d + f e + f g + f r = n
  omega

set_option maxRecDepth 8192 in
/- Two applications of the exact gap estimate extend the block obtained
with five summands. Large inputs never require a large bit mask. -/
theorem finite_range {n : ℕ} (hn : n < 10593406937514569) :
    ∃ a : Fin 7 → ℕ, ∑ i, a i * (2*a i^2+1) / 3 = n := by
  let f := fun x : ℕ => x*(2*x^2+1)/3
  have hf : ∀ x, 3*f x = x*(2*x^2+1) := octahedral
  by_cases hs : n < 11580
  · obtain ⟨a,b,c,d,e,g,r,eq⟩ := initial_cases (Nat.zero_le n) hs
    refine ⟨![a,b,c,d,e,g,r],?_⟩
    rw [Fin.sum_univ_seven]
    exact eq
  obtain ⟨x,u,hu,hu',hxu⟩ := widen hf 11580 126409249104 251405 n
    (by decide) (by omega) (by norm_num [f]; exact hn)
  obtain ⟨y,v,hv,hv',hyv⟩ := widen hf 11580 66000000 5744 u
    (by decide) hu (by norm_num [f] at hu' ⊢; exact hu')
  obtain ⟨a,b,c,d,e,eq⟩ := five_interval hv hv'
  refine ⟨![a,b,c,d,e,y,x],?_⟩
  rw [Fin.sum_univ_seven]
  change f a + f b + f c + f d + f e + f y + f x = n
  change f a + f b + f c + f d + f e = v at eq
  rw [eq,add_comm v,hyv,add_comm,hxu]

end PollockSeven

namespace PollockSeven

section

variable {f : ℕ → ℕ} (hf : ∀ x, 3*f x = x*(2*x^2+1))
include hf

private lemma increasing : StrictMono f := by
  intro x y h
  have hh : x*(2*x^2+1) < y*(2*y^2+1) :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h (by positivity))
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.le 2)) _))
  rw [← hf,← hf] at hh
  exact Nat.lt_of_mul_lt_mul_left hh

/-- Among the last L available shifts use the one missing from the
exceptional set. This needs only an upper bound for its cardinality.
The size L can be chosen independently at every gap. -/
lemma reserve (b w Y L u : ℕ) (P : ℕ → Prop)
    (hu : u < b + f Y) (hm : ∀ i < Y, b + f i ≤ u)
    (hLY : L ≤ Y)
    (base : ∀ v : ℕ, b ≤ v → v < b+w → P v)
    (count : ∀ E : Finset ℕ, (∀ v ∈ E, b+w ≤ v ∧ v + f (Y-L) < b+f Y ∧ ¬ P v) →
      E.card < L) :
    ∃ y v : ℕ, f y + v = u ∧ P v := by
  by_contra h
  let r := fun i : ℕ => u - f (Y-L+i)
  have locate (i : ℕ) (hi : i < L) :
      b ≤ r i ∧ f (Y-L+i) + r i = u := by
    have := hm (Y-L+i) (by omega)
    dsimp [r]
    omega
  have inj : Set.InjOn r (↑(Finset.range L) : Set ℕ) := by
    intro i hi j hj e
    have h₁ := (locate i (Finset.mem_range.mp hi)).2
    have h₂ := (locate j (Finset.mem_range.mp hj)).2
    have : Y-L+i = Y-L+j := (increasing hf).injective (by omega)
    omega
  have bad : ((Finset.range L).image r).card < L := by
    apply count
    intro v hv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hl,he⟩ := locate i (Finset.mem_range.mp hi)
    have hp : ¬ P (r i) := fun hp => h ⟨_,_,he,hp⟩
    have h' := (increasing hf).monotone (Nat.le_add_right (Y-L) i)
    exact ⟨le_of_not_gt fun hs => hp (base _ hl hs),by omega,hp⟩
  rw [Finset.card_image_of_injOn inj,Finset.card_range] at bad
  exact lt_irrefl _ bad

private lemma cube_lower (i d : ℕ) (h : d+1 ≤ i*3) : 2^d ≤ f (2^i) := by
  have h₁ : 2^d*2 ≤ ((2:ℕ)^i)^3 := by
    rw [← pow_succ,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) h
  have h₂ : ((2:ℕ)^i)^3 ≤ f (2^i)*2 := by
    have := hf (2^i)
    nlinarith [Nat.zero_le ((2:ℕ)^i), Nat.zero_le (f (2^i))]
  exact Nat.le_of_mul_le_mul_right (h₁.trans h₂) (by decide)

/-- The first subtraction reduces the logarithm of the input bound
by a factor close to two thirds. A second shift is then chosen from
the available reserve. -/
lemma middle {n b w t p q : ℕ} (P : ℕ → Prop) (hb : b ≤ n)
    (hn : Nat.log 2 n < t) (hp : t+1 ≤ p*3) (hq : p*2+2 ≤ q*3)
    (base : ∀ v : ℕ, b ≤ v → v < b+w → P v)
    (density : ∀ Y : ℕ, 0 < Y → Nat.log 2 Y ≤ q →
      ∃ L : ℕ, L ≤ Y ∧ ∀ E : Finset ℕ,
        (∀ v ∈ E, b+w ≤ v ∧ v + f (Y-L) < b+f Y ∧ ¬ P v) →
          E.card < L) :
    ∃ x y v : ℕ, f x + (f y + v) = n ∧ P v := by
  have big : n < f (2^p) := (Nat.lt_pow_of_log_lt (by decide) hn).trans_le
    (cube_lower hf _ _ hp)
  have gap : 2*(2^p)^2 ≤ f (2^q) := by
    rw [← pow_mul,mul_comm,← pow_succ]
    exact cube_lower hf _ _ hq
  obtain ⟨x,u,lo,hi,hxu⟩ := widen hf b _ _ n gap hb (by omega)
  have hex : ∃ i : ℕ, u < b + f i := ⟨_,hi⟩
  let Y := Nat.find hex
  have hu : u < b+f Y := Nat.find_spec hex
  have hY : 0 < Y := by
    by_contra! h
    rw [show Y = 0 by omega] at hu
    have : f 0 = 0 := by have := hf 0; omega
    omega
  have small : Nat.log 2 Y ≤ q := (Nat.log_mono_right
    (show Y ≤ 2^q from Nat.find_min' hex hi)).trans_eq (Nat.log_pow (by decide) _)
  obtain ⟨L,hL,hc⟩ := density Y hY small
  obtain ⟨y,v,hv,hp'⟩ := reserve hf b w Y L u P hu
    (fun i h => le_of_not_gt (Nat.find_min hex h)) hL base hc
  exact ⟨x,y,v,by rw [hv,hxu],hp'⟩

end

end PollockSeven

end

theorem main : H1 → H2 → OMA.R_oeis_a131280_R1_H2_R1.H2 := by
  intro hform holes n hn
  by_cases small : n < 10593406937514569
  · exact PollockSeven.finite_range small
  rcases lt_or_ge (Nat.log 2 n) 14282687 with h|h
  · let f := fun x : ℕ => x*(2*x^2+1)/3
    let P := fun v : ℕ => ∃ a b c d e : ℕ, f a + f b + f c + f d + f e = v
    have hf : ∀ x, 3*f x = x*(2*x^2+1) := PollockSeven.octahedral
    obtain ⟨x,y,v,hv,a,b,c,d,e,he⟩ :=
      PollockSeven.middle hf (b := 11580) (w := 66000000)
        (p := 4760896) (q := 3173932) P (by omega) h (by decide) (by decide)
        (fun _ lo hi => PollockSeven.five_interval lo hi) holes
    refine ⟨![a,b,c,d,e,y,x],?_⟩
    rw [Fin.sum_univ_seven]
    change f a + f b + f c + f d + f e + f y + f x = n
    change f a + f b + f c + f d + f e = v at he
    rw [he,add_comm v,add_comm _ (f x),hv]
  exact PollockSeven.tail (k := 4760888) (n := n) (by omega) (by decide) h hform

end OMA.R_oeis_a131280_R1_H2_R1_H2_R1
