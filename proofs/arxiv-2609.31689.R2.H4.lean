import OMAReductions.R_arxiv_2609_31689_R2
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Sphere4Projection
section
open scoped BigOperators

namespace Sphere4Projection

noncomputable section

variable {ι : Type*} [Fintype ι]

def R (d : ℝ) (G : ι → ι → ℝ) (i j : ι) : ℝ :=
  d / 2 * ((d+2)*(G i j)^2 + 2*G i j - 1)

def H (d : ℝ) (G : ι → ι → ℝ) (i j : ι) : ℝ := (d+2)*G i j+1

def E [DecidableEq ι] (n : ℝ) (i j : ι) : ℝ := if i=j then n else 0

def C [DecidableEq ι] (n d : ℝ) (G : ι → ι → ℝ) (i j : ι) : ℝ :=
  (E n i j - R d G i j)/2

structure PairedMoments (n d : ℝ) (G : ι → ι → ℝ) : Prop where
  symm : ∀ i j, G i j = G j i
  diag : ∀ i, G i i = 1
  row : ∀ i, ∑ j, G i j = 0
  second : ∀ i k, ∑ j, G i j * G k j = n/d * G i k
  third : ∀ i k, ∑ j, (G i j)^2 * G k j = 0
  fourth : ∀ i k, ∑ j, (G i j)^2 * (G k j)^2 = n/(d*(d+2))*(1+2*(G i k)^2)

structure Identities [DecidableEq ι] (n d : ℝ) (G : ι → ι → ℝ) : Prop where
  rSymm : ∀ i k, R d G i k = R d G k i
  rSum : ∀ i, ∑ j, R d G i j = n
  rSq : ∀ i k, ∑ j, R d G i j * R d G k j = n*R d G i k
  rH : ∀ i k, ∑ j, R d G i j * H d G k j = n * H d G k i
  hSymm : ∀ i k, H d G i k = H d G k i
  hDiag : ∀ i, H d G i i = d+3
  hSum : ∀ i, ∑ j, H d G i j = n
  hSq : ∀ i k, ∑ j, H d G i j * H d G k j = n+(d+2)^2*(n/d)*G i k
  cSymm : ∀ i k, C n d G i k = C n d G k i
  cDiag : ∀ i, C n d G i i = 1
  cSum : ∀ i, ∑ j, C n d G i j = 0
  cSq : ∀ i k, ∑ j, C n d G i j * C n d G k j = (n/2)*C n d G i k
  cRowSq : ∀ i, ∑ j, (C n d G i j)^2 = n/2
  cH : ∀ i k, ∑ j, C n d G i j * H d G k j = 0
  cBound : ∀ i k, -1 ≤ C n d G i k ∧ C n d G i k ≤ 1
  entrySq : ∀ i k, i ≠ k → (H d G i k)^2 = d+3 - (4*(d+2)/d)*C n d G i k
  entryNeZero : ∀ i k, i ≠ k → H d G i k ≠ 0

theorem project_of_paired_moments [DecidableEq ι] {n d : ℝ} (G : ι → ι → ℝ)
    (hn : (Fintype.card ι : ℝ) = n) (hs : n = d*(d+3)/2+2)
    (hd : 4 ≤ d) (m : PairedMoments n d G) : Identities n d G := by
  have dn : d ≠ 0 := by linarith
  have dp : 0 < d := by linarith
  have d2 : d+2 ≠ 0 := by linarith
  have np : 0 < n := by rw [hs]; positivity
  have ss i : ∑ j, (G i j)^2 = n/d := by simpa [pow_two,m.diag] using m.second i i
  have st i k : ∑ j, G i j * (G k j)^2 = 0 := by
    simpa only [mul_comm (G i _)] using m.third k i
  have rs i k : R d G i k = R d G k i := by simp only [R,m.symm i k]
  have hs' i k : H d G i k = H d G k i := by simp only [H,m.symm i k]
  have rr i : ∑ j, R d G i j = n := by
    have he (j : ι) : R d G i j = (d*(d+2)/2)*(G i j)^2+d*G i j-d/2 := by
      unfold R; ring
    simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      m.row, ss, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn]
    field_simp
    <;> ring
  have r2 i k : ∑ j, R d G i j * R d G k j = n*R d G i k := by
    have he (j : ι) : R d G i j * R d G k j =
        ((d/2)^2*(d+2)^2)*((G i j)^2*(G k j)^2) +
        ((d/2)^2*2*(d+2))*((G i j)^2*G k j) +
        ((d/2)^2*2*(d+2))*(G i j*(G k j)^2) + ((d/2)^2*4)*(G i j*G k j) -
        ((d/2)^2*(d+2))*(G i j)^2 - ((d/2)^2*(d+2))*(G k j)^2 -
        ((d/2)^2*2)*G i j - ((d/2)^2*2)*G k j + (d/2)^2 := by unfold R; ring
    simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      m.row, m.second, m.third, m.fourth, st, ss, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hn]
    unfold R
    field_simp
    <;> ring
  have rh i k : ∑ j, R d G i j * H d G k j = n*H d G k i := by
    have he (j : ι) : R d G i j * H d G k j =
        (d/2*(d+2)^2)*((G i j)^2*G k j) + (d*(d+2))*(G i j*G k j) -
        (d/2*(d+2))*G k j + (d/2*(d+2))*(G i j)^2 + d*G i j - d/2 := by
      unfold R H; ring
    simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      m.row, m.second, m.third, ss, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hn]
    simp only [H,m.symm k i]
    field_simp
    <;> ring
  have hhs i : ∑ j, H d G i j = n := by
    simp [H, Finset.sum_add_distrib, ← Finset.mul_sum, m.row, hn]
  have hh2 i k : ∑ j, H d G i j * H d G k j = n+(d+2)^2*(n/d)*G i k := by
    have he (j : ι) : H d G i j * H d G k j =
        (d+2)^2 * (G i j * G k j) + (d+2)*G i j + (d+2)*G k j + 1 := by unfold H; ring
    simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum, m.row, m.second,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn]
    ring
  have ef (i : ι) (f : ι → ℝ) : ∑ j, E n i j * f j = n*f i := by
    simp [E, ite_mul, eq_comm (a := i)]
  have cs i k : C n d G i k = C n d G k i := by
    unfold C E
    rw [rs i k]
    simp [eq_comm]
  have cd i : C n d G i i = 1 := by
    simp only [C,E,if_true,R,m.diag,one_pow,mul_one]
    rw [hs]
    ring
  have c2 i k : ∑ j, C n d G i j * C n d G k j = (n/2)*C n d G i k := by
    have he (j : ι) : C n d G i j * C n d G k j =
        (E n i j * E n k j - E n i j * R d G k j - E n k j * R d G i j +
          R d G i j * R d G k j)/4 := by unfold C; ring
    simp only [he, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [ef,ef,ef,r2,rs k i]
    simp only [C,E]
    by_cases h : i = k <;> simp [h,eq_comm (a := k)] <;> ring
  have csum i : ∑ j, C n d G i j = 0 := by
    have he : ∑ j, E n i j = n := by simpa using ef i (fun _ => 1)
    simp only [C,div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, he, rr, sub_self,zero_mul]
  have ch i k : ∑ j, C n d G i j * H d G k j = 0 := by
    have he (j : ι) : C n d G i j * H d G k j =
        (E n i j * H d G k j - R d G i j * H d G k j)/2 := by unfold C; ring
    simp only [he,div_eq_mul_inv, ← Finset.sum_mul,Finset.sum_sub_distrib,ef,rh,sub_self,zero_mul]
  have cu i : ∑ j, (C n d G i j)^2 = n/2 := by simpa [pow_two,cd] using c2 i i
  have cb i k : -1 ≤ C n d G i k ∧ C n d G i k ≤ 1 := by
    have pp : 0 ≤ ∑ j, (C n d G i j + C n d G k j)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have pm : 0 ≤ ∑ j, (C n d G i j - C n d G k j)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have ep (j : ι) : (C n d G i j + C n d G k j)^2 =
        (C n d G i j)^2+(C n d G k j)^2+2*(C n d G i j*C n d G k j) := by ring
    have em (j : ι) : (C n d G i j - C n d G k j)^2 =
        (C n d G i j)^2+(C n d G k j)^2-2*(C n d G i j*C n d G k j) := by ring
    simp only [ep,Finset.sum_add_distrib, ← Finset.mul_sum,cu,c2] at pp
    simp only [em,Finset.sum_add_distrib,Finset.sum_sub_distrib, ← Finset.mul_sum,cu,c2] at pm
    constructor
    · by_contra! hh
      have hh' := mul_pos np (show 0 < -1-C n d G i k by linarith)
      nlinarith only [pp,hh']
    · by_contra! hh
      have hh' := mul_pos np (show 0 < C n d G i k-1 by linarith)
      nlinarith only [pm,hh']
  have es i k (hk : i ≠ k) : (H d G i k)^2 = d+3 - (4*(d+2)/d)*C n d G i k := by
    simp only [H,C,E,if_neg hk,R]
    field_simp
    <;> ring
  refine ⟨rs,rr,r2,rh,hs',?_,hhs,hh2,cs,cd,csum,c2,cu,ch,cb,es,?_⟩
  · intro i; simp [H,m.diag]; ring
  · intro i k hk hz
    have ee := es i k hk
    rw [hz] at ee
    have hp : 0 ≤ 4*(d+2)/d := by positivity
    have hb := mul_le_mul_of_nonneg_left (cb i k).2 hp
    have ha : 4*(d+2)/d ≤ 6 := (div_le_iff₀ dp).2 (by linarith)
    nlinarith only [ee,hb,ha,hd]

variable {ν : Type*} [Fintype ν] [DecidableEq ν]

abbrev dot (a b : ν → ℝ) : ℝ := ∑ u, a u * b u
abbrev delta (u v : ν) : ℝ := if u = v then 1 else 0

omit [DecidableEq ν] in
private theorem exchange1 (X : ι → ν → ℝ)
    (f : ι → ℝ) (a : ν → ℝ) :
    (∑ j, dot a (X j) * f j) = ∑ u, a u * (∑ j, X j u * f j) := by
  unfold dot
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]

omit [DecidableEq ν] in
private theorem exchange_tail (X : ι → ν → ℝ)
    (f : ι → ℝ) (a : ν → ℝ) :
    (∑ j, f j * dot a (X j)) = ∑ u, a u * (∑ j, f j * X j u) := by
  unfold dot
  simp_rw [Finset.mul_sum, ← mul_assoc]
  have hh (j : ι) (u : ν) : f j * a u * X j u = a u * (f j * X j u) := by ring
  simp only [hh]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

omit [DecidableEq ν] in
private theorem exchange_middle (X : ι → ν → ℝ)
    (f g : ι → ℝ) (a : ν → ℝ) :
    (∑ j, (f j * dot a (X j)) * g j) = ∑ u, a u * (∑ j, (f j * X j u) * g j) := by
  unfold dot
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  have hh (j : ι) (u : ν) :
      f j * (a u * X j u) * g j = a u * (f j * X j u * g j) := by ring
  simp only [hh]
  rw [Finset.sum_comm]
  try simp_rw [Finset.mul_sum]

theorem paired_of_coordinate_moments {n d : ℝ} (X : ι → ν → ℝ)
    (hn : ∀ j, ∑ a, (X j a)^2 = 1)
    (h1 : ∀ a, ∑ j, X j a = 0)
    (h2 : ∀ a b, ∑ j, X j a * X j b = (n/d)*delta a b)
    (h3 : ∀ a b c, ∑ j, X j a * X j b * X j c = 0)
    (h4 : ∀ a b c e, ∑ j, X j a * X j b * X j c * X j e =
      (n/(d*(d+2)))*(delta a b * delta c e + delta a c * delta b e +
        delta a e * delta b c)) : PairedMoments n d (fun i j => dot (X i) (X j)) := by
  let G i j := dot (X i) (X j)
  change PairedMoments n d G
  constructor
  · intro i k
    simp only [G,dot]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  · intro i
    simpa only [G,dot,pow_two] using hn i
  · intro i
    have h := exchange1 X (fun _ => 1) (X i)
    simpa only [mul_one,h1,mul_zero,Finset.sum_const_zero] using h
  · intro i k
    change (∑ j, dot (X i) (X j) * dot (X k) (X j)) = _
    rw [exchange1 X (fun j => dot (X k) (X j)) (X i)]
    simp_rw [exchange_tail X (fun j => X j _) (X k), h2]
    simp [delta, mul_ite, eq_comm]
    simp only [G,dot,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · intro i k
    change (∑ j, (dot (X i) (X j))^2 * dot (X k) (X j)) = _
    simp only [pow_two,mul_assoc]
    rw [exchange1 X (fun j => dot (X i) (X j) * dot (X k) (X j)) (X i)]
    simp_rw [← mul_assoc (X _ _) (dot (X i) _) _, exchange_middle X]
    simp_rw [exchange_tail X]
    simp only [h3,mul_zero,Finset.sum_const_zero]
  · intro i k
    change (∑ j, (dot (X i) (X j))^2 * (dot (X k) (X j))^2) = _
    calc
      _ = ∑ a, X i a * ∑ b, X i b * ∑ c, X k c * ∑ d, X k d *
          (∑ j, X j a * X j b * X j c * X j d) := by
        simp only [pow_two,mul_assoc]
        rw [exchange1 X (fun j => dot (X i) (X j) * (dot (X k) (X j) * dot (X k) (X j))) (X i)]
        simp_rw [← mul_assoc (X _ _) (dot (X i) _) _, exchange_middle X]
        simp_rw [← mul_assoc (X _ _ * X _ _) (dot (X k) _) _, exchange_middle X]
        simp_rw [exchange_tail X]
        simp only [← mul_assoc]
      _ = _ := by
        simp_rw [h4, mul_add, Finset.sum_add_distrib]
        simp only [delta, mul_ite, mul_one, mul_zero]

        simp [eq_comm, Finset.sum_add_distrib, mul_add, mul_ite]
        let l : ℝ := n/(d*(d+2))
        have ha : (∑ a, X i a * (X i a * ∑ b, X k b * (X k b * (n/(d*(d+2)))))) = l := by
          have he (a : ν) : X k a * (X k a * (n/(d*(d+2)))) = (X k a)^2*l := by dsimp [l]; ring
          simp only [he, ← Finset.sum_mul, hn, one_mul]
          have hi (a : ν) : X i a * (X i a*l) = (X i a)^2*l := by ring
          simp only [hi, ← Finset.sum_mul, hn, one_mul]
        have hb : (∑ a, X i a * ∑ b, X i b * (X k a * (X k b * (n/(d*(d+2)))))) = l*(G i k)^2 := by
          simp only [G,dot,pow_two, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          dsimp [l]; ring
        have hc : (∑ a, X i a * ∑ b, X i b * (X k b * (X k a * (n/(d*(d+2)))))) = l*(G i k)^2 := by
          simp only [G,dot,pow_two, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          dsimp [l]; ring
        simp only [mul_add] at ha hb hc
        rw [ha,hb,hc]
        dsimp [l]
        simp only [mul_add]
        ring

theorem linear_in_kernel [DecidableEq ι] {n d : ℝ} (d0 : d ≠ 0)
    (X : ι → ν → ℝ)
    (h1 : ∀ a, ∑ j, X j a = 0)
    (h2 : ∀ a b, ∑ j, X j a * X j b = (n/d)*delta a b)
    (h3 : ∀ a b c, ∑ j, X j a * X j b * X j c = 0)
    (i : ι) (a : ν) :
    ∑ j, C n d (fun i j => dot (X i) (X j)) i j * X j a = 0 := by
  let G i j := dot (X i) (X j)
  let f (j : ι) := X j a
  change ∑ j, C n d G i j*f j = 0
  have t1 : ∑ j, G i j*f j = n/d*f i := by
    change (∑ j, dot (X i) (X j)*f j) = _
    rw [exchange1 X f (X i)]
    simp only [f,h2,delta]
    simp [eq_comm,mul_ite,mul_comm]
  have t2 : ∑ j, (G i j)^2*f j = 0 := by
    change (∑ j, (dot (X i) (X j))^2*f j) = _
    simp only [pow_two,mul_assoc]
    rw [exchange1 X (fun j => dot (X i) (X j)*f j) (X i)]
    simp_rw [← mul_assoc (X _ _) (dot (X i) _) _, exchange_middle X]
    simp only [f,h3,mul_zero,Finset.sum_const_zero]
  have ef : ∑ j, E n i j*f j = n*f i := by simp [E,ite_mul,eq_comm (a := i)]
  have rt : ∑ j, R d G i j*f j = n*f i := by
    have he (j : ι) : R d G i j*f j =
        (d/2*(d+2))*((G i j)^2*f j) + d*(G i j*f j) - (d/2)*f j := by unfold R; ring
    have ht : ∑ j, f j = 0 := h1 a
    simp only [he,Finset.sum_sub_distrib,Finset.sum_add_distrib, ← Finset.mul_sum,t1,t2,ht]
    field_simp
    <;> ring
  have he (j : ι) : C n d G i j*f j = (E n i j*f j - R d G i j*f j)/2 := by unfold C; ring
  simp only [he,div_eq_mul_inv, ← Finset.sum_mul,Finset.sum_sub_distrib,ef,rt,sub_self,zero_mul]

theorem quad_in_kernel [DecidableEq ι] {n d : ℝ} (d0 : d ≠ 0) (d2 : d+2 ≠ 0)
    (X : ι → ν → ℝ)
    (hNorm : ∀ j, ∑ a, (X j a)^2 = 1)
    (h2 : ∀ a b, ∑ j, X j a * X j b = (n/d)*delta a b)
    (h3 : ∀ a b c, ∑ j, X j a * X j b * X j c = 0)
    (h4 : ∀ a b c e, ∑ j, X j a * X j b * X j c * X j e =
      (n/(d*(d+2)))*(delta a b * delta c e + delta a c * delta b e +
        delta a e * delta b c))
    (i : ι) (a b : ν) :
    ∑ j, C n d (fun i j => dot (X i) (X j)) i j * (X j a*X j b) = 0 := by
  let G i j := dot (X i) (X j)
  let f (j : ι) := X j a * X j b
  change ∑ j, C n d G i j*f j = 0
  have t1 : ∑ j, G i j*f j = 0 := by
    change (∑ j, dot (X i) (X j)*f j) = _
    rw [exchange1 X f (X i)]
    simp only [f, ← mul_assoc,h3,mul_zero,Finset.sum_const_zero]
  have t2 : ∑ j, (G i j)^2*f j =
      (n/(d*(d+2)))*(delta a b+2*(X i a*X i b)) := by
    change (∑ j, (dot (X i) (X j))^2*f j) = _
    simp only [pow_two,mul_assoc]
    rw [exchange1 X (fun j => dot (X i) (X j)*f j) (X i)]
    simp_rw [← mul_assoc (X _ _) (dot (X i) _) _, exchange_middle X]
    simp only [f, ← mul_assoc]
    let l : ℝ := n/(d*(d+2))
    have hh (u v : ν) : ∑ j, X j u*X j v*X j a*X j b =
        l*(delta u v * delta a b + delta u a * delta v b + delta u b * delta v a) :=
      h4 u v a b
    simp_rw [hh, mul_add, Finset.sum_add_distrib]
    simp only [delta,mul_ite,mul_one,mul_zero]
    simp [eq_comm,Finset.sum_add_distrib,mul_add,mul_ite]
    have he (u : ν) : X i u * (X i u * l) = (X i u)^2 * l := by ring
    simp only [he, ← Finset.sum_mul,hNorm,one_mul]
    dsimp [l]
    simp only [mul_add]
    ring
  have ef : ∑ j, E n i j*f j = n*f i := by simp [E,ite_mul,eq_comm (a := i)]
  have rt : ∑ j, R d G i j*f j = n*f i := by
    have he (j : ι) : R d G i j*f j =
        (d/2*(d+2))*((G i j)^2*f j) + d*(G i j*f j) - (d/2)*f j := by
      unfold R; ring
    have tt : ∑ j, f j = n/d * delta a b := h2 a b
    simp only [he, Finset.sum_sub_distrib,Finset.sum_add_distrib, ← Finset.mul_sum,t1,t2,tt,f]
    field_simp
    <;> ring
  have he (j : ι) : C n d G i j*f j = (E n i j*f j - R d G i j*f j)/2 := by unfold C; ring
  simp only [he,div_eq_mul_inv, ← Finset.sum_mul,Finset.sum_sub_distrib,ef,rt,sub_self,zero_mul]

theorem project_of_finset {d : ℕ} [DecidableEq (Fin d → ℝ)]
    (s : Finset (Fin d → ℝ)) (hd : 4 ≤ d)
    (hsize : s.card = d*(d+3)/2+2)
    (hNorm : ∀ x ∈ s, ∑ a, (x a)^2 = 1)
    (h1 : ∀ a, ∑ x ∈ s, x a = 0)
    (h2 : ∀ a b, ∑ x ∈ s, x a*x b = (s.card : ℝ)/d * delta a b)
    (h3 : ∀ a b c, ∑ x ∈ s, x a*x b*x c = 0)
    (h4 : ∀ a b c e, ∑ x ∈ s, x a*x b*x c*x e =
      (s.card : ℝ)/((d : ℝ)*(d+2)) * (delta a b*delta c e +
        delta a c*delta b e + delta a e*delta b c)) :
    Identities (s.card : ℝ) (d : ℝ) (fun i j : s => dot i.val j.val) := by
  have heven : 2 ∣ d*(d+3) := by
    have he := (Nat.even_mul_succ_self d).two_dvd
    have hv : d*(d+3)=d*(d+1)+2*d := by ring
    rw [hv]
    exact dvd_add he (dvd_mul_right 2 d)
  have hs : (s.card : ℝ) = (d : ℝ)*((d : ℝ)+3)/2+2 := by
    rw [hsize, Nat.cast_add, Nat.cast_div heven (by norm_num : (2 : ℝ) ≠ 0)]
    push_cast
    rfl
  apply project_of_paired_moments _ (by rw [Fintype.card_coe]) hs (by exact_mod_cast hd)
  apply paired_of_coordinate_moments (fun i : s => i.val)
  · exact fun i => hNorm i.val i.property
  · exact fun a => (Finset.sum_coe_sort s (fun x => x a)).trans (h1 a)
  · exact fun a b => (Finset.sum_coe_sort s (fun x => x a*x b)).trans (h2 a b)
  · exact fun a b c => (Finset.sum_coe_sort s (fun x => x a*x b*x c)).trans (h3 a b c)
  · exact fun a b c e => (Finset.sum_coe_sort s (fun x => x a*x b*x c*x e)).trans (h4 a b c e)

theorem rank_two_frame (A : ι → ι → ℝ) (n : ℝ)
    (hc : (Fintype.card ι : ℝ) = n) (hp : 0 < n)
    (hs : ∀ i j, A i j = A j i) (hd : ∀ i, A i i = 1)
    (hprod : ∀ i j, ∑ k, A i k*A j k = (n/2)*A i j)
    (hrow : ∀ i, ∑ j, A i j = 0) :
    ∃ u v : ι → ℝ,
      (∀ i j, A i j = u i*u j + v i*v j) ∧
      (∀ i, (u i)^2+(v i)^2 = 1) ∧
      (∑ i, (u i)^2)=n/2 ∧ (∑ i, (v i)^2)=n/2 ∧
      (∑ i, u i*v i)=0 ∧ (∑ i, u i)=0 ∧ (∑ i, v i)=0 := by
  classical
  have hn : Fintype.card ι ≠ 0 := by
    intro h
    rw [h, Nat.cast_zero] at hc
    linarith
  have hi : Nonempty ι := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hn)
  let a := Classical.choice hi
  let u := A a
  have us : ∑ i, u i = 0 := hrow a
  have uu : ∑ i, (u i)^2 = n/2 := by simpa [u,pow_two,hd] using hprod a a
  have ub : ∃ b : ι, 0 < 1-(u b)^2 := by
    by_contra! hz
    have hh : (∑ j : ι, (1 : ℝ)) ≤ ∑ j, (u j)^2 :=
      Finset.sum_le_sum fun j _ => by linarith only [hz j]
    simp [hc, uu] at hh
    linarith
  obtain ⟨b,hb⟩ := ub
  let r := Real.sqrt (1-(u b)^2)
  have rp : 0 < r := Real.sqrt_pos.2 hb
  have ri : r ≠ 0 := ne_of_gt rp
  have rr : r^2 = 1-(u b)^2 := Real.sq_sqrt hb.le
  let v (j : ι) := (A b j - u b*u j)/r
  have au i : ∑ j, A i j*u j = (n/2)*u i := by
    simpa only [u,hs i a] using hprod i a
  have uv : ∑ j, u j*v j = 0 := by
    have he (j : ι) : u j*v j = ((A a j*A b j)-u b*(u j)^2)/r := by
      dsimp [v,u]; ring
    simp only [he, div_eq_mul_inv, ← Finset.sum_mul,Finset.sum_sub_distrib, ← Finset.mul_sum,
      hprod,uu]
    change ((n/2)*u b-u b*(n/2))*r⁻¹ = 0
    ring
  have av i : ∑ j, A i j*v j = (n/2)*v i := by
    have he (j : ι) : A i j*v j = (A i j*A b j-u b*(A i j*u j))/r := by dsimp [v]; ring
    simp only [he,div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,hprod,au]
    rw [hs i b]
    dsimp [v]
    ring
  have vs : ∑ j, v j = 0 := by
    simp only [v,div_eq_mul_inv, ← Finset.sum_mul,Finset.sum_sub_distrib, ← Finset.mul_sum,
      hrow,us,mul_zero,sub_self,zero_mul]
  have vv : ∑ j, (v j)^2 = n/2 := by
    have he (j : ι) : (v j)^2 = (A b j*v j-u b*(u j*v j))/r := by dsimp [v]; ring
    simp only [he,div_eq_mul_inv, ← Finset.sum_mul,Finset.sum_sub_distrib, ← Finset.mul_sum,av,uv,mul_zero,sub_zero]
    have hvr : v b = r := by
      unfold v
      rw [hd b, ← pow_two, ← rr, div_eq_iff ri]
      ring
    rw [hvr, mul_assoc, mul_inv_cancel₀ ri, mul_one]
  let F (i j : ι) := A i j - u i*u j - v i*v j
  have fr i : ∑ j, (F i j)^2 = (n/2)*(1-(u i)^2-(v i)^2) := by
    have he (j : ι) : (F i j)^2 = (A i j)^2 + (u i)^2*(u j)^2 + (v i)^2*(v j)^2 -
        (2*u i)*(A i j*u j) - (2*v i)*(A i j*v j) + (2*u i*v i)*(u j*v j) := by
      unfold F; ring
    have ad : ∑ j, (A i j)^2 = n/2 := by simpa [pow_two, hd] using hprod i i
    simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib, ← Finset.mul_sum,ad,uu,vv,au,av,uv]
    ring
  have ft : ∑ i, ∑ j, (F i j)^2 = 0 := by
    simp only [fr, ← Finset.mul_sum,Finset.sum_sub_distrib, uu,vv,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hc]
    ring
  have nf i : 0 ≤ ∑ j, (F i j)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have fz i : ∑ j, (F i j)^2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => nf i)).mp ft i (Finset.mem_univ _)
  have fe i j : F i j = 0 := by
    have z := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (F i j))).mp (fz i) j (Finset.mem_univ _)
    rw [pow_two] at z
    exact (mul_eq_zero.mp z).elim id id
  refine ⟨u,v,?_,?_,uu,vv,uv,us,vs⟩
  · intro i j
    have h := fe i j
    dsimp [F] at h
    linarith only [h]
  · intro i
    have h := fe i i
    dsimp [F] at h
    rw [hd i] at h
    simpa only [pow_two] using (show u i*u i+v i*v i=1 by linarith only [h])

theorem frame_orthogonal_to_kernel (A : ι → ι → ℝ) (u v f : ι → ℝ)
    (ha : ∀ i j, A i j = u i*u j+v i*v j)
    (hf : ∀ i, ∑ j, A i j*f j = 0) :
    (∑ i, u i*f i)=0 ∧ (∑ i, v i*f i)=0 := by
  let U := ∑ i, u i*f i
  let V := ∑ i, v i*f i
  have hz i : u i*U+v i*V=0 := by
    have he (j : ι) : A i j*f j = u i*(u j*f j)+v i*(v j*f j) := by rw [ha]; ring
    simpa only [he,Finset.sum_add_distrib, ← Finset.mul_sum,U,V] using hf i
  have hh : U^2+V^2=0 := by
    have h : (∑ i, f i * (u i*U+v i*V)) = 0 := by simp only [hz,mul_zero,Finset.sum_const_zero]
    have he (i : ι) : f i * (u i*U+v i*V) = (u i*f i)*U+(v i*f i)*V := by ring
    simp only [he,Finset.sum_add_distrib, ← Finset.sum_mul] at h
    change U*U+V*V=0 at h
    simpa only [pow_two] using h
  have hu : U^2=0 := by nlinarith only [hh,sq_nonneg U,sq_nonneg V]
  have hv : V^2=0 := by nlinarith only [hh,sq_nonneg U,sq_nonneg V]
  rw [pow_two] at hu hv
  exact ⟨(mul_eq_zero.mp hu).elim id id,(mul_eq_zero.mp hv).elim id id⟩

theorem angle_of_unit_pair {u v : ℝ} (h : u^2+v^2=1) :
    ∃ t : ℝ, Real.cos t = u ∧ Real.sin t = v := by
  have hu₀ : -1 ≤ u := by nlinarith [sq_nonneg v]
  have hu₁ : u ≤ 1 := by nlinarith [sq_nonneg v]
  have hv : 1-u^2 = v^2 := by linarith only [h]
  by_cases hs : 0 ≤ v
  · exact ⟨Real.arccos u,Real.cos_arccos hu₀ hu₁,
      by rw [Real.sin_arccos,hv,Real.sqrt_sq hs]⟩
  · exact ⟨-Real.arccos u,by rw [Real.cos_neg,Real.cos_arccos hu₀ hu₁],
      by rw [Real.sin_neg,Real.sin_arccos,hv,Real.sqrt_sq_eq_abs,abs_of_nonpos (le_of_not_ge hs),neg_neg]⟩

omit [Fintype ι] in
theorem angles_of_unit_frame (A : ι → ι → ℝ) (u v : ι → ℝ)
    (hA : ∀ i j, A i j = u i*u j+v i*v j)
    (hu : ∀ i, (u i)^2+(v i)^2=1) :
    ∃ t : ι → ℝ, (∀ i j, A i j = Real.cos (t i-t j)) ∧
      (∀ i, Real.cos (t i)=u i ∧ Real.sin (t i)=v i) := by
  choose t ht using fun i => angle_of_unit_pair (hu i)
  refine ⟨t,?_,ht⟩
  intro i j
  rw [Real.cos_sub,(ht i).1,(ht j).1,(ht i).2,(ht j).2,hA]

structure PhaseData [DecidableEq ι] (n d : ℝ) (X : ι → ν → ℝ) (θ : ι → ℝ) : Prop where
  gram : ∀ i j, C n d (fun i j => dot (X i) (X j)) i j = Real.cos (θ i-θ j)
  cosSum : ∑ j, Real.cos (θ j) = 0
  sinSum : ∑ j, Real.sin (θ j) = 0
  cosDouble : ∑ j, Real.cos (2*θ j) = 0
  sinDouble : ∑ j, Real.sin (2*θ j) = 0
  cosLinear : ∀ a, ∑ j, Real.cos (θ j)*X j a = 0
  sinLinear : ∀ a, ∑ j, Real.sin (θ j)*X j a = 0
  cosQuad : ∀ a b, ∑ j, Real.cos (θ j)*(X j a*X j b) = 0
  sinQuad : ∀ a b, ∑ j, Real.sin (θ j)*(X j a*X j b) = 0

theorem phase_of_coordinate_moments [DecidableEq ι] {n d : ℝ}
    (hc : (Fintype.card ι : ℝ)=n) (hn : n=d*(d+3)/2+2) (hd : 4 ≤ d)
    (X : ι → ν → ℝ)
    (hNorm : ∀ j, ∑ a, (X j a)^2=1)
    (h1 : ∀ a, ∑ j, X j a=0)
    (h2 : ∀ a b, ∑ j, X j a*X j b=(n/d)*delta a b)
    (h3 : ∀ a b c, ∑ j, X j a*X j b*X j c=0)
    (h4 : ∀ a b c e, ∑ j, X j a*X j b*X j c*X j e =
      (n/(d*(d+2)))*(delta a b*delta c e+delta a c*delta b e+delta a e*delta b c)) :
    ∃ θ, PhaseData n d X θ := by
  let G i j := dot (X i) (X j)
  let A := C n d G
  have I : Identities n d G :=
    project_of_paired_moments G hc hn hd (paired_of_coordinate_moments X hNorm h1 h2 h3 h4)
  have hp : 0 < n := by
    have : 0 < d := by linarith
    rw [hn]; positivity
  obtain ⟨u,v,hA,hu,uu,vv,uv,us,vs⟩ :=
    rank_two_frame A n hc hp I.cSymm I.cDiag I.cSq I.cSum
  obtain ⟨θ,hθ,ht⟩ := angles_of_unit_frame A u v hA hu
  have d0 : d≠0 := by linarith
  have d2 : d+2≠0 := by linarith
  have hl a := frame_orthogonal_to_kernel A u v (fun j => X j a) hA
    (fun i => linear_in_kernel d0 X h1 h2 h3 i a)
  have hq a b := frame_orthogonal_to_kernel A u v (fun j => X j a*X j b) hA
    (fun i => quad_in_kernel d0 d2 X hNorm h2 h3 h4 i a b)
  refine ⟨θ,hθ,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [fun j => (ht j).1] using us
  · simpa only [fun j => (ht j).2] using vs
  · have e j : Real.cos (2*θ j) = (u j)^2-(v j)^2 := by
      rw [Real.cos_two_mul,(ht j).1]
      linarith only [hu j]
    simp only [e,Finset.sum_sub_distrib,uu,vv,sub_self]
  · simp only [Real.sin_two_mul,fun j => (ht j).1,fun j => (ht j).2]
    have e j : 2*v j*u j = 2*(u j*v j) := by ring
    simp only [e,← Finset.mul_sum,uv,mul_zero]
  · intro a; simpa only [fun j => (ht j).1] using (hl a).1
  · intro a; simpa only [fun j => (ht j).2] using (hl a).2
  · intro a b; simpa only [fun j => (ht j).1] using (hq a b).1
  · intro a b; simpa only [fun j => (ht j).2] using (hq a b).2

omit [DecidableEq ν] in
theorem weighted_dot_pair (X : ι → ν → ℝ) (f : ι → ℝ) (a b : ν → ℝ) :
    (∑ j, f j * (dot a (X j)*dot b (X j))) =
      ∑ u, a u * ∑ v, b v * ∑ j, f j * (X j u*X j v) := by
  simp_rw [← mul_assoc (f _) (dot a _) _, exchange_middle X]
  simp_rw [exchange_tail X, mul_assoc]

omit [DecidableEq ν] in
theorem mixed_low_moments_of_orthogonality (X : ι → ν → ℝ) (f : ι → ℝ)
    (h0 : ∑ j, f j = 0) (h1 : ∀ a, ∑ j, f j*X j a = 0)
    (h2 : ∀ a b, ∑ j, f j*(X j a*X j b)=0)
    (a b : ν → ℝ) {r s : ℕ} (hs : r+s ≤ 2) :
    ∑ j, f j * (dot a (X j)^r * dot b (X j)^s) = 0 := by
  have one (c : ν → ℝ) : ∑ j, f j*dot c (X j)=0 := by
    simp only [exchange_tail X,h1,mul_zero,Finset.sum_const_zero]
  have two (c e : ν → ℝ) : ∑ j, f j*(dot c (X j)*dot e (X j))=0 := by
    simp only [weighted_dot_pair X,h2,mul_zero,Finset.sum_const_zero]
  have hCases : (r=0 ∧ s=0) ∨ (r=0 ∧ s=1) ∨ (r=1 ∧ s=0) ∨
      (r=1 ∧ s=1) ∨ (r=0 ∧ s=2) ∨ (r=2 ∧ s=0) := by omega
  rcases hCases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simpa only [pow_zero,one_mul,mul_one] using h0
  · simpa only [pow_zero,pow_one,one_mul] using one b
  · simpa only [pow_zero,pow_one,mul_one] using one a
  · simpa only [pow_one] using two a b
  · simpa only [pow_zero,pow_two,one_mul] using two b b
  · simpa only [pow_zero,pow_two,mul_one] using two a a

theorem PhaseData.cosMixed [DecidableEq ι] {n d : ℝ} {X : ι → ν → ℝ} {θ : ι → ℝ}
    (P : PhaseData n d X θ) (a b : ν → ℝ) {r s : ℕ} (hr : r+s ≤ 2) :
    ∑ j, Real.cos (θ j)*(dot a (X j)^r * dot b (X j)^s) = 0 :=
  mixed_low_moments_of_orthogonality X _ P.cosSum P.cosLinear P.cosQuad a b hr

theorem PhaseData.sinMixed [DecidableEq ι] {n d : ℝ} {X : ι → ν → ℝ} {θ : ι → ℝ}
    (P : PhaseData n d X θ) (a b : ν → ℝ) {r s : ℕ} (hr : r+s ≤ 2) :
    ∑ j, Real.sin (θ j)*(dot a (X j)^r * dot b (X j)^s) = 0 :=
  mixed_low_moments_of_orthogonality X _ P.sinSum P.sinLinear P.sinQuad a b hr

theorem phase_of_finset {d : ℕ} [DecidableEq (Fin d → ℝ)]
    (s : Finset (Fin d → ℝ)) (hd : 4 ≤ d)
    (hsize : s.card = d*(d+3)/2+2)
    (hNorm : ∀ x ∈ s, ∑ a, (x a)^2 = 1)
    (h1 : ∀ a, ∑ x ∈ s, x a = 0)
    (h2 : ∀ a b, ∑ x ∈ s, x a*x b = (s.card : ℝ)/d * delta a b)
    (h3 : ∀ a b c, ∑ x ∈ s, x a*x b*x c = 0)
    (h4 : ∀ a b c e, ∑ x ∈ s, x a*x b*x c*x e =
      (s.card : ℝ)/((d : ℝ)*(d+2)) * (delta a b*delta c e +
        delta a c*delta b e + delta a e*delta b c)) :
    ∃ θ : s → ℝ, PhaseData (s.card : ℝ) (d : ℝ) (fun i : s => i.val) θ := by
  have heven : 2 ∣ d*(d+3) := by
    have he := (Nat.even_mul_succ_self d).two_dvd
    have hv : d*(d+3)=d*(d+1)+2*d := by ring
    rw [hv]
    exact dvd_add he (dvd_mul_right 2 d)
  have hs : (s.card : ℝ) = (d : ℝ)*((d : ℝ)+3)/2+2 := by
    rw [hsize,Nat.cast_add,Nat.cast_div heven (by norm_num : (2 : ℝ) ≠ 0)]
    push_cast
    rfl
  apply phase_of_coordinate_moments (by rw [Fintype.card_coe]) hs (by exact_mod_cast hd)
  · exact fun i => hNorm i.val i.property
  · exact fun a => (Finset.sum_coe_sort s (fun x => x a)).trans (h1 a)
  · exact fun a b => (Finset.sum_coe_sort s (fun x => x a*x b)).trans (h2 a b)
  · exact fun a b c => (Finset.sum_coe_sort s (fun x => x a*x b*x c)).trans (h3 a b c)
  · exact fun a b c e => (Finset.sum_coe_sort s (fun x => x a*x b*x c*x e)).trans (h4 a b c e)

theorem erased_row_moments [DecidableEq ι] {n d : ℝ} (G : ι → ι → ℝ)
    (I : Identities n d G) (i : ι) :
    (∑ j ∈ Finset.univ.erase i, C n d G i j) = -1 ∧
    (∑ j ∈ Finset.univ.erase i, (C n d G i j)^2) = n/2-1 ∧
    (∑ j ∈ Finset.univ.erase i, H d G i j) = n-(d+3) ∧
    (∑ j ∈ Finset.univ.erase i, C n d G i j*H d G i j) = -(d+3) := by
  have hi : i ∈ (Finset.univ : Finset ι) := Finset.mem_univ i
  refine ⟨?_,?_,?_,?_⟩
  · have h := Finset.sum_erase_add _ (C n d G i) hi
    rw [I.cSum,I.cDiag] at h
    linarith only [h]
  · have h := Finset.sum_erase_add _ (fun j => (C n d G i j)^2) hi
    simp only [I.cRowSq,I.cDiag,one_pow] at h
    linarith only [h]
  · have h := Finset.sum_erase_add _ (H d G i) hi
    rw [I.hSum,I.hDiag] at h
    linarith only [h]
  · have h := Finset.sum_erase_add _ (fun j => C n d G i j*H d G i j) hi
    simp only [I.cH,I.cDiag,I.hDiag,one_mul] at h
    linarith only [h]

end

end Sphere4Projection
end

-- Sphere4Tight
section
open scoped BigOperators

namespace Sphere4Projection

noncomputable section

variable {ι : Type*} [Fintype ι]

def appK (A : ι → ι → ℝ) (v : ι → ℝ) (i : ι) : ℝ :=
  ∑ j, A i j * v j

def QBound (A : ι → ι → ℝ) (b : ℝ) : Prop :=
  ∀ v : ι → ℝ, (∑ i, (appK A v i)^2) ≤ b * ∑ i, v i * appK A v i

theorem QBound.nonneg {A : ι → ι → ℝ} {b : ℝ} (hA : QBound A b) (hb : 0 < b)
    (v : ι → ℝ) : 0 ≤ ∑ i, v i * appK A v i := by
  exact nonneg_of_mul_nonneg_right ((Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (hA v)) hb

theorem appK_dot (A B : ι → ι → ℝ) (v : ι → ℝ) :
    (∑ i, appK A v i * appK B v i) =
      ∑ j, v j * ∑ k, v k * ∑ i, A i j * B i k := by
  simp only [appK, Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem qbound_H [DecidableEq ι] {n d : ℝ} {G : ι → ι → ℝ}
    (hI : Identities n d G) (hn : 0 < n) (hd : 0 < d) :
    QBound (H d G) ((d+2)*(n/d)) := by
  let b := (d+2)*(n/d)
  have hpos : 0 ≤ b-n := by
    have he : b-n = 2*n/d := by dsimp [b]; field_simp; ring
    rw [he]; positivity
  have h0 (j k : ι) : ∑ i, H d G i j * H d G i k = b * H d G j k - (b-n) := by
    have he : ∑ i, H d G i j * H d G i k = ∑ i, H d G j i * H d G k i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hI.hSymm i j,hI.hSymm i k]
    rw [he,hI.hSq]
    unfold b H
    ring
  intro v
  have hQ : (∑ i, (appK (H d G) v i)^2) =
      b * (∑ i, v i * appK (H d G) v i) - (b-n) * (∑ i, v i)^2 := by
    simp only [pow_two]
    rw [appK_dot]
    simp only [h0,appK,Finset.mul_sum,Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hQ]
  exact sub_le_self _ (mul_nonneg hpos (sq_nonneg _))

theorem QBound.schur {A : ι → ι → ℝ} {b : ℝ}
    (hA : QBound A b) (M : ι → ι → ℝ)
    (u w : ι → ℝ) (hm : ∀ i j, M i j = u i*u j+w i*w j)
    (hu : ∀ i, (u i)^2+(w i)^2=1) :
    QBound (fun i j => A i j * M i j) b := by
  intro v
  let p i := u i*v i
  let q i := w i*v i
  have happ (i) : appK (fun i j => A i j * M i j) v i =
      u i*appK A p i + w i*appK A q i := by
    simp only [appK,p,q,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [hm]; ring
  have hsq (i : ι) :
      (u i*appK A p i + w i*appK A q i)^2 ≤ (appK A p i)^2+(appK A q i)^2 := by
    calc
      _ ≤ ((u i)^2+(w i)^2) * ((appK A p i)^2+(appK A q i)^2) := by
        nlinarith only [sq_nonneg (u i*appK A q i-w i*appK A p i)]
      _ = _ := by rw [hu,one_mul]
  have hsum (i : ι) : v i *(u i*appK A p i + w i*appK A q i) =
      p i * appK A p i + q i * appK A q i := by unfold p q; ring
  simp only [happ, hsum, Finset.sum_add_distrib, mul_add]
  exact (Finset.sum_le_sum (fun i _ => hsq i)).trans
    (by rw [Finset.sum_add_distrib]; exact add_le_add (hA p) (hA q))

theorem QBound.upper {A : ι → ι → ℝ} {b : ℝ} (hA : QBound A b) (hb : 0 < b)
    (v : ι → ℝ) : (∑ i, v i * appK A v i) ≤ b * ∑ i, (v i)^2 := by
  have h1 : 0 ≤ ∑ i, (b * v i - appK A v i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he (i : ι) : (b * v i - appK A v i)^2 =
      b^2 * (v i)^2 - (2*b) * (v i * appK A v i) + (appK A v i)^2 := by ring
  simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum] at h1
  apply le_of_mul_le_mul_left _ hb
  nlinarith only [hA v,h1]

theorem qbound_power [DecidableEq ι] {n d : ℝ} {G : ι → ι → ℝ}
    (hI : Identities n d G) (hcard : (Fintype.card ι : ℝ) = n) (hn : 0 < n) (hd : 0 < d)
    (m : ℕ) : QBound (fun i j => H d G i j * (C n d G i j)^m) ((d+2)*(n/d)) := by
  obtain ⟨u,v,hC,hu,_⟩ := rank_two_frame (C n d G) n hcard hn hI.cSymm hI.cDiag hI.cSq hI.cSum
  induction m with
  | zero => simpa using qbound_H hI hn hd
  | succ m ih =>
    simp only [pow_succ,← mul_assoc]
    exact ih.schur (C n d G) u v hC hu

theorem QBound.weighted {κ : Type*} {A : κ → ι → ι → ℝ} {b : ℝ}
    (hb : 0 < b) (S : Finset κ) (c : κ → ℝ) (hc : ∀ k ∈ S, 0 ≤ c k)
    (hA : ∀ k ∈ S, QBound (A k) b) (v : ι → ℝ) :
    let q := ∑ i, v i * appK (fun i j => ∑ k ∈ S, c k * A k i j) v i
    0 ≤ q ∧ q ≤ (∑ k ∈ S, c k) * b * ∑ i, (v i)^2 := by
  have he : (∑ i, v i * appK (fun i j => ∑ k ∈ S, c k * A k i j) v i) =
      ∑ k ∈ S, c k * ∑ i, v i * appK (A k) v i := by
    have hm (i : ι) : appK (fun i j => ∑ k ∈ S, c k * A k i j) v i =
        ∑ k ∈ S, c k * appK (A k) v i := by
      simp only [appK, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum,mul_assoc]
    simp only [hm, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro i _
    ring
  dsimp only
  rw [he]
  refine ⟨Finset.sum_nonneg (fun k hk => mul_nonneg (hc k hk)
      ((hA k hk).nonneg hb v)), ?_⟩
  rw [mul_assoc,Finset.sum_mul]
  exact Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
    ((hA k hk).upper hb v) (hc k hk)

end
end Sphere4Projection
end

-- Sphere4Cubic
section
open scoped BigOperators

namespace Sphere4Projection
noncomputable section

variable {ι : Type*} [Fintype ι]

theorem QBound.orthoAdd {A B : ι → ι → ℝ} {b c e : ℝ}
    (hA : QBound A b) (hB : QBound B b) (hb : 0 < b) (he : 0 ≤ e) (hec : e ≤ c)
    (ho : ∀ j k, ∑ i, A i j * B i k = 0) :
    QBound (fun i j => c*A i j+e*B i j) (c*b) := by
  intro v
  have happ (i) : appK (fun i j => c*A i j+e*B i j) v i =
      c*appK A v i+e*appK B v i := by
    simp only [appK,Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hv : ∑ i, appK A v i * appK B v i = 0 := by
    rw [appK_dot]
    simp [ho]
  have hnorm (i) : (c*appK A v i+e*appK B v i)^2 =
      c^2*(appK A v i)^2+(2*c*e)*(appK A v i*appK B v i)+e^2*(appK B v i)^2 := by ring
  have heq (i) : v i * (c*appK A v i+e*appK B v i) =
      c*(v i * appK A v i) + e*(v i * appK B v i) := by ring
  simp only [happ, hnorm, heq, Finset.sum_add_distrib, ← Finset.mul_sum,hv,mul_zero,add_zero]
  have h1 := mul_le_mul_of_nonneg_left (hA v) (sq_nonneg c)
  have h2 := mul_le_mul_of_nonneg_left (hB v) (sq_nonneg e)
  have h3 := mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hec) he) hb.le)
    (hB.nonneg hb v)
  linarith only [h1,h2,h3]

theorem QBound.chebTwo {A : ι → ι → ℝ} {b : ℝ}
    (hA : QBound A b) (M : ι → ι → ℝ)
    (u v : ι → ℝ) (hm : ∀ i j, M i j = u i*u j+v i*v j)
    (hu : ∀ i, (u i)^2+(v i)^2=1) :
    QBound (fun i j => A i j * (2*(M i j)^2-1)) b := by
  refine hA.schur (fun i j => 2*(M i j)^2-1)
    (fun i => (u i)^2-(v i)^2) (fun i => 2*u i*v i) ?_ ?_
  · intro i j
    rw [hm]
    have hp := congrArg₂ (· * ·) (hu i) (hu j)
    linarith only [hp]
  · intro i
    have hp := congrArg (fun x : ℝ => x^2) (hu i)
    linarith only [hp]

variable {ν : Type*} [Fintype ν]

theorem PhaseData.weighted_HH [DecidableEq ι] {n d : ℝ} {X : ι → ν → ℝ} {θ : ι → ℝ}
    (P : PhaseData n d X θ) (j k : ι) :
    let G := fun i l => dot (X i) (X l)
    ∑ i, H d G i j * (H d G i k * C n d G i k) = 0 := by
  let G := fun i l => dot (X i) (X l)
  have he (i) : H d G i j * (H d G i k * C n d G i k) =
      Real.cos (θ k) * (Real.cos (θ i) * (H d G i j * H d G i k)) +
      Real.sin (θ k) * (Real.sin (θ i) * (H d G i j * H d G i k)) := by
    unfold G
    rw [P.gram, Real.cos_sub]
    ring
  have hw (f : ι → ℝ) (h0 : ∑ i, f i = 0) (h1 : ∀ a, ∑ i, f i * X i a = 0)
      (h2 : ∀ a b, ∑ i, f i * (X i a * X i b) = 0) :
      ∑ i, f i * (H d G i j * H d G i k) = 0 := by
    have ht (i) : f i * (H d G i j * H d G i k) =
        (d+2)^2 * (f i * (dot (X j) (X i) * dot (X k) (X i))) +
        (d+2) * (f i * dot (X j) (X i)) + (d+2) * (f i * dot (X k) (X i)) + f i := by
      simp only [H,G]
      have sw (a b : ν → ℝ) : dot a b = dot b a := by
        unfold dot
        exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
      rw [sw (X i) (X j),sw (X i) (X k)]
      ring
    have ho (a : ν → ℝ) : ∑ i, f i * dot a (X i) = 0 := by
      simpa using mixed_low_moments_of_orthogonality X f h0 h1 h2 a a
        (r := 1) (s := 0) (by decide)
    simp only [ht, Finset.sum_add_distrib, ← Finset.mul_sum, h0,
      weighted_dot_pair X,ho,h2,mul_zero,Finset.sum_const_zero,add_zero]
  change (∑ i, H d G i j * (H d G i k * C n d G i k)) = 0
  simp only [he,Finset.sum_add_distrib,← Finset.mul_sum,
    hw _ P.cosSum P.cosLinear P.cosQuad,hw _ P.sinSum P.sinLinear P.sinQuad,mul_zero,add_zero]

def cubicVal (a b c e t : ℝ) := a+b*t+(c+e*t)*(2*t^2-1)
def cubicTail [DecidableEq ι] (n d : ℝ) (G : ι → ι → ℝ)
    (c e : ℝ) (i j : ι) :=
  (c * H d G i j + e * (H d G i j * C n d G i j)) * (2*(C n d G i j)^2-1)

theorem PhaseData.cubicBound [DecidableEq ι] {n d : ℝ} {X : ι → ν → ℝ} {θ : ι → ℝ}
    (P : PhaseData n d X θ) (hc : (Fintype.card ι : ℝ) = n)
    (hI : Identities n d (fun i j => dot (X i) (X j))) (hn : 0 < n) (hd : 0 < d)
    {c e : ℝ} (he : 0 ≤ e) (hec : e ≤ c) :
    QBound (cubicTail n d (fun i j => dot (X i) (X j)) c e) (c*((d+2)*(n/d))) := by
  let G := fun i j => dot (X i) (X j)
  obtain ⟨u,v,hC,hu,_⟩ := rank_two_frame (C n d G) n hc hn hI.cSymm hI.cDiag hI.cSq hI.cSum
  have hA := qbound_H hI hn hd
  have hB := hA.schur (C n d G) u v hC hu
  exact (hA.orthoAdd hB (by positivity) he hec P.weighted_HH).chebTwo (C n d G) u v hC hu

theorem QBound.rowBand {A : ι → ι → ℝ} {b : ℝ} [Nonempty ι] (hA : QBound A b) (hb : 0 ≤ b) :
    ∃ i, 0 ≤ ∑ j, A i j ∧ (∑ j, A i j) ≤ b := by
  by_contra! hp
  have hpos (i : ι) (_ : i ∈ Finset.univ) :
      b * (∑ j, A i j) < (∑ j, A i j)^2 := by
    by_cases hi : 0 ≤ ∑ j, A i j
    · have hh := hp i hi
      have hz := hb.trans_lt hh
      simpa [pow_two] using mul_lt_mul_of_pos_right hh hz
    · have hn := lt_of_not_ge hi
      exact (mul_nonpos_of_nonneg_of_nonpos hb hn.le).trans_lt (sq_pos_of_ne_zero hn.ne)
  have h := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty hpos
  rw [← Finset.mul_sum] at h
  exact (not_lt_of_ge (show (∑ i, (∑ j, A i j)^2) ≤ b * ∑ i, ∑ j, A i j from
    by simpa only [appK,mul_one,one_mul] using hA (fun _ => 1))) h

def cubicSign (x : ℝ) : ℝ := if x < 0 then -1 else 1

theorem cubic_parity {κ : Type*} (s : Finset κ) (f : κ → ℝ) :
    ∃ m : ℤ, (∑ j ∈ s, cubicSign (f j)) = (s.card : ℝ) - 2*(m : ℝ) := by
  refine ⟨∑ j ∈ s, if f j < 0 then 1 else 0, ?_⟩
  have he (j : κ) : cubicSign (f j) =
      1 - 2 * (((if f j < 0 then 1 else 0 : ℤ)) : ℝ) := by
    unfold cubicSign
    split <;> norm_num
  simp only [he, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul, mul_one, Int.cast_sum]

theorem cubic_sign_bound {a b c e t h D α ε : ℝ}
    (hh : h^2 = D-α*t) (he : 0 ≤ ε)
    (hf : 0 ≤ cubicVal a b c e t)
    (hl : (1-ε)^2 ≤ (cubicVal a b c e t)^2*(D-α*t))
    (hu : (cubicVal a b c e t)^2*(D-α*t) ≤ (1+ε)^2) :
    -(ε) ≤ cubicSign h - h*cubicVal a b c e t ∧
    cubicSign h - h*cubicVal a b c e t ≤ ε := by
  let p := cubicVal a b c e t
  have h0 : (1-ε)^2 ≤ (|h| * p)^2 := by
    rw [mul_pow,sq_abs,hh,mul_comm]
    exact hl
  have h1 : (|h| * p)^2 ≤ (1+ε)^2 := by
    rw [mul_pow,sq_abs,hh,mul_comm]
    exact hu
  have hh0 : 0 ≤ |h| * p := mul_nonneg (abs_nonneg _) hf
  have low : 1-ε ≤ |h| * p := by nlinarith only [h0,hh0]
  have upp : |h| * p ≤ 1+ε := by nlinarith only [h1,hh0,he]
  change -ε ≤ cubicSign h - h*p ∧ cubicSign h - h*p ≤ ε
  unfold cubicSign
  split
  · next hh => rw [abs_of_neg hh] at low upp
               constructor <;> linarith only [low,upp]
  · next hh => rw [abs_of_nonneg (le_of_not_gt hh)] at low upp
               constructor <;> linarith only [low,upp]

theorem cubic_row [DecidableEq ι] {n d : ℝ} {G : ι → ι → ℝ}
    (hI : Identities n d G) (a b c e : ℝ) (i : ι) :
    (∑ j ∈ Finset.univ.erase i, H d G i j * cubicVal a b c e (C n d G i j)) =
      n*a - (d+3)*cubicVal a b c e 1 + ∑ j, cubicTail n d G c e i j := by
  have he j : H d G i j * cubicVal a b c e (C n d G i j) =
      a * H d G i j + b * (C n d G i j * H d G i j) + cubicTail n d G c e i j := by
    unfold cubicVal cubicTail
    ring
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  simp only [he,Finset.sum_add_distrib, ← Finset.mul_sum,hI.hSum,hI.cH,hI.hDiag,hI.cDiag]
  ring

structure CubicCert (n d a b c e ε : ℝ) (m : ℤ) : Prop where
  nonneg : 0 ≤ e
  order : e ≤ c
  eps : 0 ≤ ε
  lower : n - 1 - 2*(m : ℝ) < n*a - (d+3)*cubicVal a b c e 1 - (n-1)*ε
  upper : n*a - (d+3)*cubicVal a b c e 1 + c*((d+2)*(n/d)) + (n-1)*ε <
      n - 1 - 2*((m : ℝ)-1)
  points : ∀ t : ℝ, -1 ≤ t → t ≤ 1 → 0 ≤ cubicVal a b c e t ∧
      (1-ε)^2 ≤ (cubicVal a b c e t)^2*(d+3 - 4*(d+2)/d*t) ∧
      (cubicVal a b c e t)^2*(d+3 - 4*(d+2)/d*t) ≤ (1+ε)^2

theorem CubicCert.impossible [DecidableEq ι] {n d : ℝ} {X : ι → ν → ℝ} {θ : ι → ℝ}
    {a b c e ε : ℝ} {m : ℤ} (hc : CubicCert n d a b c e ε m)
    (P : PhaseData n d X θ) (hcard : (Fintype.card ι : ℝ) = n)
    (hI : Identities n d (fun i j => dot (X i) (X j))) (hn : 0 < n) (hd : 0 < d) :
    False := by
  have hnn : Nonempty ι := Fintype.card_pos_iff.mp (by exact_mod_cast (hcard.symm ▸ hn :
      (0 : ℝ) < (Fintype.card ι : ℝ)))
  have hcp := hc.nonneg.trans hc.order
  have hB := P.cubicBound hcard hI hn hd hc.nonneg hc.order
  obtain ⟨i,hlo,hhi⟩ := hB.rowBand (by positivity)
  let G := fun i j => dot (X i) (X j)
  let s := Finset.univ.erase i
  have hs : (s.card : ℝ) = n-1 := by
    have hf : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr hnn
    simp only [s, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Nat.cast_sub hf, hcard, Nat.cast_one]
  let err j := cubicSign (H d G i j) - H d G i j*cubicVal a b c e (C n d G i j)
  have hedge (j) (hj : j ∈ s) : -ε ≤ err j ∧ err j ≤ ε := by
    have hne := (Finset.mem_erase.mp hj).1.symm
    have hw := hI.cBound i j
    obtain ⟨h1,h2,h3⟩ := hc.points _ hw.1 hw.2
    exact cubic_sign_bound (hI.entrySq i j hne) hc.eps h1 h2 h3
  have ht1 : (∑ _ ∈ s, -ε) ≤ ∑ j ∈ s, err j :=
    Finset.sum_le_sum fun j hj => (hedge j hj).1
  have ht2 : (∑ j ∈ s, err j) ≤ ∑ _ ∈ s, ε :=
    Finset.sum_le_sum fun j hj => (hedge j hj).2
  obtain ⟨k,hk⟩ := cubic_parity s (H d G i)
  rw [hs] at hk
  simp only [err, Finset.sum_const, nsmul_eq_mul, hs, Finset.sum_sub_distrib,hk] at ht1 ht2
  have hr : (∑ j ∈ s, H d G i j * cubicVal a b c e (C n d G i j)) =
      n*a - (d+3)*cubicVal a b c e 1 + ∑ j, cubicTail n d G c e i j :=
    cubic_row hI a b c e i
  change 0 ≤ ∑ j, cubicTail n d G c e i j at hlo
  change (∑ j, cubicTail n d G c e i j) ≤ c*((d+2)*(n/d)) at hhi
  by_cases hmk : m ≤ k
  · have hk' : (m : ℝ) ≤ k := by exact_mod_cast hmk
    linarith only [hc.lower,hlo,hr,ht1,hk']
  · have hk' : (k : ℝ) ≤ m - 1 := by exact_mod_cast (show k ≤ m - 1 by omega)
    linarith only [hc.upper,hhi,hr,ht2,hk']

def GoodCubic (d : ℕ) : Prop :=
  ∃ (a b c e ε : ℝ) (m : ℤ), CubicCert ((d*(d+3)/2+2 : ℕ) : ℝ) d a b c e ε m

theorem GoodCubic.no_design {d : ℕ} [DecidableEq (Fin d → ℝ)]
    (h : GoodCubic d) (s : Finset (Fin d → ℝ)) (hd : 4 ≤ d)
    (hsize : s.card = d*(d+3)/2+2)
    (hNorm : ∀ x ∈ s, ∑ a, (x a)^2 = 1)
    (h1 : ∀ a, ∑ x ∈ s, x a = 0)
    (h2 : ∀ a b, ∑ x ∈ s, x a*x b = (s.card : ℝ)/d * delta a b)
    (h3 : ∀ a b c, ∑ x ∈ s, x a*x b*x c = 0)
    (h4 : ∀ a b c e, ∑ x ∈ s, x a*x b*x c*x e =
      (s.card : ℝ)/((d : ℝ)*(d+2)) * (delta a b*delta c e +
        delta a c*delta b e + delta a e*delta b c)) :
    False := by
  obtain ⟨a,b,c,e,ε,m,hc⟩ := h
  have hI := project_of_finset s hd hsize hNorm h1 h2 h3 h4
  obtain ⟨θ,hθ⟩ := phase_of_finset s hd hsize hNorm h1 h2 h3 h4
  rw [← hsize] at hc
  have hn : 0 < s.card := by omega
  exact hc.impossible hθ (by rw [Fintype.card_coe]) hI
    (by exact_mod_cast hn) (by exact_mod_cast (show 0 < d by omega))

theorem cubicVal_nonneg {a b c e t : ℝ} (hb : 0 ≤ b) (he : 0 ≤ e)
    (hec : e ≤ c) (ha : b+c+e ≤ a) (hl : -1 ≤ t) (hu : t ≤ 1) :
    0 ≤ cubicVal a b c e t := by
  have htm : -e ≤ e*t := by nlinarith only [he,hl]
  have htp : e*t ≤ e := by nlinarith only [he,hu]
  have hp : 0 ≤ (c+e*t)*(2*t^2) :=
    mul_nonneg (by linarith only [htm,hec]) (by positivity)
  have hbl : -b ≤ b*t := by nlinarith only [hb,hl]
  unfold cubicVal
  linarith only [ha,htp,hp,hbl]

end
end Sphere4Projection
end

-- Sphere4Eight
section
namespace Sphere4Projection

set_option maxHeartbeats 0 in
private theorem cubic8 : GoodCubic 8 := by
  refine ⟨(196709/625000), (367389/5000000), (34439/2500000), (54987/10000000), (41/10000), 18, ?_⟩
  constructor
  · norm_num
  · norm_num
  · norm_num
  · norm_num [cubicVal]
  · norm_num [cubicVal]
  · intro t hl0 hu0
    refine ⟨cubicVal_nonneg (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hl0 hu0, ?_⟩
    have step0 : (-1) ≤ t → t ≤ 0 →
        (1-(41/10000))^2 ≤ (cubicVal (196709/625000) (367389/5000000) (34439/2500000) (54987/10000000) t)^2 * (8+3-4*(8+2)/8*t) ∧
        (cubicVal (196709/625000) (367389/5000000) (34439/2500000) (54987/10000000) t)^2 * (8+3-4*(8+2)/8*t) ≤ (1+(41/10000))^2 := by
      intro hl hu
      let x := t - (-1)
      let y := 0 - t
      have hx : 0 ≤ x := sub_nonneg.mpr hl
      have hy : 0 ≤ y := sub_nonneg.mpr hu
      constructor
      · apply sub_nonneg.mp
        apply le_trans (b := (445467195600*x^0*y^7 +
          8611433464155*x^1*y^6 +
          29889614423516*x^2*y^5 +
          44156526270750*x^3*y^4 +
          33534202077292*x^4*y^3 +
          14032183175571*x^5*y^2 +
          3443468844632*x^6*y^1 +
          452138227184*x^7*y^0)/100000000000000)
        · positivity
        · apply le_of_eq
          dsimp only [x,y,cubicVal]
          ring
      · apply sub_nonneg.mp
        apply le_trans (b := (1194532804400*x^0*y^7 +
          2868566535845*x^1*y^6 +
          4550385576484*x^2*y^5 +
          13243473729250*x^3*y^4 +
          23865797922708*x^4*y^3 +
          20407816824429*x^5*y^2 +
          8036531155368*x^6*y^1 +
          1187861772816*x^7*y^0)/100000000000000)
        · positivity
        · apply le_of_eq
          dsimp only [x,y,cubicVal]
          ring
    have step1 : 0 ≤ t → t ≤ 1 →
        (1-(41/10000))^2 ≤ (cubicVal (196709/625000) (367389/5000000) (34439/2500000) (54987/10000000) t)^2 * (8+3-4*(8+2)/8*t) ∧
        (cubicVal (196709/625000) (367389/5000000) (34439/2500000) (54987/10000000) t)^2 * (8+3-4*(8+2)/8*t) ≤ (1+(41/10000))^2 := by
      intro hl hu
      let x := t - 0
      let y := 1 - t
      have hx : 0 ≤ x := sub_nonneg.mpr hl
      have hy : 0 ≤ y := sub_nonneg.mpr hu
      constructor
      · apply sub_nonneg.mp
        apply le_trans (b := (452138227184*x^0*y^7 +
          2886466335944*x^1*y^6 +
          10690168123443*x^2*y^5 +
          26778202612018*x^3*y^4 +
          39412628757174*x^4*y^3 +
          30207713347624*x^5*y^2 +
          9823386200515*x^6*y^1 +
          445467609350*x^7*y^0)/100000000000000)
        · positivity
        · apply le_of_eq
          dsimp only [x,y,cubicVal]
          ring
      · apply sub_nonneg.mp
        apply le_trans (b := (1187861772816*x^0*y^7 +
          8593533664056*x^1*y^6 +
          23749831876557*x^2*y^5 +
          30621797387982*x^3*y^4 +
          17987371242826*x^4*y^3 +
          4232286652376*x^5*y^2 +
          1656613799485*x^6*y^1 +
          1194532390650*x^7*y^0)/100000000000000)
        · positivity
        · apply le_of_eq
          dsimp only [x,y,cubicVal]
          ring
    simp only [Nat.cast_ofNat]
    by_cases h0 : t ≤ 0
    · exact step0 (by linarith) h0
    exact step1 (by linarith) hu0

set_option maxHeartbeats 0 in
private theorem cubic9 : GoodCubic 9 := by
  refine ⟨(746453/2500000), (77673/1250000), (51157/5000000), (36203/10000000), (33/25000), 22, ?_⟩
  constructor
  · norm_num
  · norm_num
  · norm_num
  · norm_num [cubicVal]
  · norm_num [cubicVal]
  · intro t hl0 hu0
    refine ⟨cubicVal_nonneg (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hl0 hu0, ?_⟩
    have step0 : (-1) ≤ t → t ≤ (-2/3) →
        (1-(33/25000))^2 ≤ (cubicVal (746453/2500000) (77673/1250000) (51157/5000000) (36203/10000000) t)^2 * (9+3-4*(9+2)/9*t) ∧
        (cubicVal (746453/2500000) (77673/1250000) (51157/5000000) (36203/10000000) t)^2 * (9+3-4*(9+2)/9*t) ≤ (1+(33/25000))^2 := by
      intro hl hu
      let x := t - (-1)
      let y := (-2/3) - t
      have hx : 0 ≤ x := sub_nonneg.mpr hl
      have hy : 0 ≤ y := sub_nonneg.mpr hu
      constructor
      · apply sub_nonneg.mp
        apply le_trans (b := (173563643798226*x^0*y^7 +
          6783802615081791*x^1*y^6 +
          32811702472317744*x^2*y^5 +
          69345913735403910*x^3*y^4 +
          78824934321730110*x^4*y^3 +
          50397867097977447*x^5*y^2 +
          17134601819423592*x^6*y^1 +
          2417161139889328*x^7*y^0)/225000000000000)
        · positivity
        · apply le_of_eq
          dsimp only [x,y,cubicVal]
          ring
      · apply sub_nonneg.mp
        apply le_trans (b := (2424592356201774*x^0*y^7 +
          11403289384918209*x^1*y^6 +
          21749573527682256*x^2*y^5 +
          21589546264596090*x^3*y^4 +
          12110525678269890*x^4*y^3 +
          4163408902022553*x^5*y^2 +
          1052490180576408*x^6*y^1 +
          180994860110672*x^7*y^0)/225000000000000)
        · positivity
        · apply le_of_eq
          dsimp only [x,y,cubicVal]
          ring
    have step1 : (-2/3) ≤ t → t ≤ (-1/3) →
        (1-(33/25000))^2 ≤ (cubicVal (746453/2500000) (77673/1250000) (51157/5000000) (36203/10000000) t)^2 * (9+3-4*(9+2)/9*t) ∧
        (cubicVal (746453/2500000) (77673/1250000) (51157/5000000) (36203/10000000) t)^2 * (9+3-4*(9+2)/9*t) ≤ (1+(33/25000))^2 := by
      intro hl hu
      let x := t - (-2/3)
      let y := (-1/3) - t
      have hx : 0 ≤ x := sub_nonneg.mpr hl
      have hy : 0 ≤ y := sub_nonneg.mpr hu
      constructor
      · apply sub_nonneg.mp
        apply le_trans (b := (2417161139889328*x^0*y^7 +
          16705654139027000*x^1*y^6 +
          47824181015597895*x^2*y^5 +
          73882746661640680*x^3*y^4 +
          66735070310909870*x^4*y^3 +
          35322573400745172*x^5*y^2 +
          10164068434579255*x^6*y^1 +
          1229449030646300*x^7*y^0)/225000000000000)
        · positivity
        · apply le_of_eq
          dsimp only [x,y,cubicVal]
          ring
      · apply sub_nonneg.mp
        apply le_trans (b := (180994860110672*x^0*y^7 +
          1481437860973000*x^1*y^6 +
          6737094984402105*x^2*y^5 +
          17052713338359320*x^3*y^4 +
          24200389689090130*x^4*y^3 +
          19238702599254828*x^5*y^2 +
          8023023565420745*x^6*y^1 +
          1368706969353700*x^7*y^0)/225000000000000)
        · positivity
        · apply le_of_eq
          dsimp only [x,y,cubicVal]
          ring
    have step2 : (-1/3) ≤ t → t ≤ 0 →
        (1-(33/25000))^2 ≤ (cubicVal (746453/2500000) (77673/1250000) (51157/5000000) (36203/10000000) t)^2 * (9+3-4*(9+2)/9*t) ∧
        (cubicVal (746453/2500000) (77673/1250000) (51157/5000000) (36203/10000000) t)^2 * (9+3-4*(9+2)/9*t) ≤ (1+(33/25000))^2 := by
      intro hl hu
      let x := t - (-1/3)
      let y := 0 - t
      have hx : 0 ≤ x := sub_nonneg.mpr hl
      have hy : 0 ≤ y := sub_nonneg.mpr hu
      constructor
      · apply sub_nonneg.mp
        apply le_trans (b := (1229449030646300*x^0*y^7 +
          7048217994468945*x^1*y^6 +
          16627470760083312*x^2*y^5 +
          20892286202750550*x^3*y^4 +
          15145627833415800*x^4*y^3 +
          6449807847315465*x^5*y^2 +
          1577538417146940*x^6*y^1 +
          189716327840196*x^7*y^0)/225000000000000)
        · positivity
        · apply le_of_eq
          dsimp only [x,y,cubicVal]
          ring
      · apply sub_nonneg.mp
        apply le_trans (b := (1368706969353700*x^0*y^7 +
          11138874005531055*x^1*y^6 +
          37933805239916688*x^2*y^5 +
          70043173797249450*x^3*y^4 +
          75789832166584200*x^4*y^3 +
          48111468152684535*x^5*y^2 +
          16609553582853060*x^6*y^1 +
          2408439672159804*x^7*y^0)/225000000000000)
        · positivity
        · apply le_of_eq
          dsimp only [x,y,cubicVal]
          ring
    have step3 : 0 ≤ t → t ≤ (1/3) →
        (1-(33/25000))^2 ≤ (cubicVal (746453/2500000) (77673/1250000) (51157/5000000) (36203/10000000) t)^2 * (9+3-4*(9+2)/9*t) ∧
        (cubicVal (746453/2500000) (77673/1250000) (51157/5000000) (36203/10000000) t)^2 * (9+3-4*(9+2)/9*t) ≤ (1+(33/25000))^2 := by
      intro hl hu
      let x := t - 0
      let y := (1/3) - t
      have hx : 0 ≤ x := sub_nonneg.mpr hl
      have hy : 0 ≤ y := sub_nonneg.mpr hu
      constructor
      · apply sub_nonneg.mp
        apply le_trans (b := (189716327840196*x^0*y^7 +
          1078490172615804*x^1*y^6 +
          3455518380128649*x^2*y^5 +
          7820717406177330*x^3*y^4 +
          11554574275042110*x^4*y^3 +
          10095958433024100*x^5*y^2 +
          4675845283269225*x^6*y^1 +
          880430585545750*x^7*y^0)/225000000000000)
        · positivity
        · apply le_of_eq
          dsimp only [x,y,cubicVal]
          ring
      · apply sub_nonneg.mp
        apply le_trans (b := (2408439672159804*x^0*y^7 +
          17108601827384196*x^1*y^6 +
          51105757619871351*x^2*y^5 +
          83114742593822670*x^3*y^4 +
          79380885724957890*x^4*y^3 +
          44465317566975900*x^5*y^2 +
          13511246716730775*x^6*y^1 +
          1717725414454250*x^7*y^0)/225000000000000)
        · positivity
        · apply le_of_eq
          dsimp only [x,y,cubicVal]
          ring
    have step4 : (1/3) ≤ t → t ≤ (2/3) →
        (1-(33/25000))^2 ≤ (cubicVal (746453/2500000) (77673/1250000) (51157/5000000) (36203/10000000) t)^2 * (9+3-4*(9+2)/9*t) ∧
        (cubicVal (746453/2500000) (77673/1250000) (51157/5000000) (36203/10000000) t)^2 * (9+3-4*(9+2)/9*t) ≤ (1+(33/25000))^2 := by
      intro hl hu
      let x := t - (1/3)
      let y := (2/3) - t
      have hx : 0 ≤ x := sub_nonneg.mpr hl
      have hy : 0 ≤ y := sub_nonneg.mpr hu
      constructor
      · apply sub_nonneg.mp
        apply le_trans (b := (880430585545750*x^0*y^7 +
          7650182914371275*x^1*y^6 +
          27941984219636400*x^2*y^5 +
          55374857011855390*x^3*y^4 +
          64128343109348450*x^4*y^3 +
          43282163599982691*x^5*y^2 +
          15705931303614448*x^6*y^1 +
          2349428023018496*x^7*y^0)/225000000000000)
        · positivity
        · apply le_of_eq
          dsimp only [x,y,cubicVal]
          ring
      · apply sub_nonneg.mp
        apply le_trans (b := (1717725414454250*x^0*y^7 +
          10536909085628725*x^1*y^6 +
          26619291780363600*x^2*y^5 +
          35560602988144610*x^3*y^4 +
          26807116890651550*x^4*y^3 +
          11279112400017309*x^5*y^2 +
          2481160696385552*x^6*y^1 +
          248727976981504*x^7*y^0)/225000000000000)
        · positivity
        · apply le_of_eq
          dsimp only [x,y,cubicVal]
          ring
    have step5 : (2/3) ≤ t → t ≤ 1 →
        (1-(33/25000))^2 ≤ (cubicVal (746453/2500000) (77673/1250000) (51157/5000000) (36203/10000000) t)^2 * (9+3-4*(9+2)/9*t) ∧
        (cubicVal (746453/2500000) (77673/1250000) (51157/5000000) (36203/10000000) t)^2 * (9+3-4*(9+2)/9*t) ≤ (1+(33/25000))^2 := by
      intro hl hu
      let x := t - (2/3)
      let y := 1 - t
      have hx : 0 ≤ x := sub_nonneg.mpr hl
      have hy : 0 ≤ y := sub_nonneg.mpr hu
      constructor
      · apply sub_nonneg.mp
        apply le_trans (b := (2349428023018496*x^0*y^7 +
          17186061018644496*x^1*y^6 +
          52162941890162979*x^2*y^5 +
          84177261118790460*x^3*y^4 +
          76365340448421510*x^4*y^3 +
          37192129826710212*x^5*y^2 +
          7851582695867427*x^6*y^1 +
          173783424408048*x^7*y^0)/225000000000000)
        · positivity
        · apply le_of_eq
          dsimp only [x,y,cubicVal]
          ring
      · apply sub_nonneg.mp
        apply le_trans (b := (248727976981504*x^0*y^7 +
          1001030981355504*x^1*y^6 +
          2398334109837021*x^2*y^5 +
          6758198881209540*x^3*y^4 +
          14570119551578490*x^4*y^3 +
          17369146173289788*x^5*y^2 +
          10335509304132573*x^6*y^1 +
          2424372575591952*x^7*y^0)/225000000000000)
        · positivity
        · apply le_of_eq
          dsimp only [x,y,cubicVal]
          ring
    simp only [Nat.cast_ofNat]
    by_cases h0 : t ≤ (-2/3)
    · exact step0 (by linarith) h0
    by_cases h1 : t ≤ (-1/3)
    · exact step1 (by linarith) h1
    by_cases h2 : t ≤ 0
    · exact step2 (by linarith) h2
    by_cases h3 : t ≤ (1/3)
    · exact step3 (by linarith) h3
    by_cases h4 : t ≤ (2/3)
    · exact step4 (by linarith) h4
    exact step5 (by linarith) hu0

set_option maxHeartbeats 0 in
private theorem cubic10 : GoodCubic 10 := by
  refine ⟨(712559/2500000), (13387/250000), (39387/5000000), (5013/2000000), (11/2000), 26, ?_⟩
  constructor
  · norm_num
  · norm_num
  · norm_num
  · norm_num [cubicVal]
  · norm_num [cubicVal]
  · intro t hl0 hu0
    refine ⟨cubicVal_nonneg (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hl0 hu0, ?_⟩
    have step0 : (-1) ≤ t → t ≤ 1 →
        (1-(11/2000))^2 ≤ (cubicVal (712559/2500000) (13387/250000) (39387/5000000) (5013/2000000) t)^2 * (10+3-4*(10+2)/10*t) ∧
        (cubicVal (712559/2500000) (13387/250000) (39387/5000000) (5013/2000000) t)^2 * (10+3-4*(10+2)/10*t) ≤ (1+(11/2000))^2 := by
      intro hl hu
      let x := t - (-1)
      let y := 1 - t
      have hx : 0 ≤ x := sub_nonneg.mpr hl
      have hy : 0 ≤ y := sub_nonneg.mpr hu
      constructor
      · apply sub_nonneg.mp
        apply le_trans (b := (4741629604025*x^0*y^7 +
          55422018669235*x^1*y^6 +
          130366464440441*x^2*y^5 +
          129599087353451*x^3*y^4 +
          113558955747619*x^4*y^3 +
          110375995566929*x^5*y^2 +
          59191672733355*x^6*y^1 +
          4741633019025*x^7*y^0)/64000000000000000)
        · positivity
        · apply le_of_eq
          dsimp only [x,y,cubicVal]
          ring
      · apply sub_nonneg.mp
        apply le_trans (b := (6258370395975*x^0*y^7 +
          21577981330765*x^1*y^6 +
          100633535559559*x^2*y^5 +
          255400912646549*x^3*y^4 +
          271441044252381*x^4*y^3 +
          120624004433071*x^5*y^2 +
          17808327266645*x^6*y^1 +
          6258366980975*x^7*y^0)/64000000000000000)
        · positivity
        · apply le_of_eq
          dsimp only [x,y,cubicVal]
          ring
    simp only [Nat.cast_ofNat]
    exact step0 (by linarith) hu0

set_option maxHeartbeats 0 in
private theorem cubic11 : GoodCubic 11 := by
  refine ⟨(170851/625000), (46829/1000000), (62343/10000000), (18037/10000000), (39/10000), 31, ?_⟩
  constructor
  · norm_num
  · norm_num
  · norm_num
  · norm_num [cubicVal]
  · norm_num [cubicVal]
  · intro t hl0 hu0
    refine ⟨cubicVal_nonneg (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hl0 hu0, ?_⟩
    have step0 : (-1) ≤ t → t ≤ 1 →
        (1-(39/10000))^2 ≤ (cubicVal (170851/625000) (46829/1000000) (62343/10000000) (18037/10000000) t)^2 * (11+3-4*(11+2)/11*t) ∧
        (cubicVal (170851/625000) (46829/1000000) (62343/10000000) (18037/10000000) t)^2 * (11+3-4*(11+2)/11*t) ≤ (1+(39/10000))^2 := by
      intro hl hu
      let x := t - (-1)
      let y := 1 - t
      have hx : 0 ≤ x := sub_nonneg.mpr hl
      have hy : 0 ≤ y := sub_nonneg.mpr hu
      constructor
      · apply sub_nonneg.mp
        apply le_trans (b := (931207992168*x^0*y^7 +
          10704416814552*x^1*y^6 +
          25222007078607*x^2*y^5 +
          25636634553895*x^3*y^4 +
          22733680124670*x^4*y^3 +
          21874180343366*x^5*y^2 +
          11342322262299*x^6*y^1 +
          931276293899*x^7*y^0)/17600000000000000)
        · positivity
        · apply le_of_eq
          dsimp only [x,y,cubicVal]
          ring
      · apply sub_nonneg.mp
        apply le_trans (b := (1213792007832*x^0*y^7 +
          4310583185448*x^1*y^6 +
          19822992921393*x^2*y^5 +
          49438365446105*x^3*y^4 +
          52341319875330*x^4*y^3 +
          23170819656634*x^5*y^2 +
          3672677737701*x^6*y^1 +
          1213723706101*x^7*y^0)/17600000000000000)
        · positivity
        · apply le_of_eq
          dsimp only [x,y,cubicVal]
          ring
    simp only [Nat.cast_ofNat]
    exact step0 (by linarith) hu0

set_option maxHeartbeats 0 in
private theorem cubic12 : GoodCubic 12 := by
  refine ⟨(1315753/5000000), (20721/500000), (394/78125), (2677/2000000), (43/10000), 36, ?_⟩
  constructor
  · norm_num
  · norm_num
  · norm_num
  · norm_num [cubicVal]
  · norm_num [cubicVal]
  · intro t hl0 hu0
    refine ⟨cubicVal_nonneg (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hl0 hu0, ?_⟩
    have step0 : (-1) ≤ t → t ≤ 1 →
        (1-(43/10000))^2 ≤ (cubicVal (1315753/5000000) (20721/500000) (394/78125) (2677/2000000) t)^2 * (12+3-4*(12+2)/12*t) ∧
        (cubicVal (1315753/5000000) (20721/500000) (394/78125) (2677/2000000) t)^2 * (12+3-4*(12+2)/12*t) ≤ (1+(43/10000))^2 := by
      intro hl hu
      let x := t - (-1)
      let y := 1 - t
      have hx : 0 ≤ x := sub_nonneg.mpr hl
      have hy : 0 ≤ y := sub_nonneg.mpr hu
      constructor
      · apply sub_nonneg.mp
        apply le_trans (b := (2360272319651*x^0*y^7 +
          23000032016661*x^1*y^6 +
          58161817384971*x^2*y^5 +
          71672424952021*x^3*y^4 +
          67385285252289*x^4*y^3 +
          53486252856279*x^5*y^2 +
          23895541332369*x^6*y^1 +
          2360000307519*x^7*y^0)/38400000000000000)
        · positivity
        · apply le_of_eq
          dsimp only [x,y,cubicVal]
          ring
      · apply sub_nonneg.mp
        apply le_trans (b := (2799727680349*x^0*y^7 +
          13119967983339*x^1*y^6 +
          50198182615029*x^2*y^5 +
          108927575047979*x^3*y^4 +
          113214714747711*x^4*y^3 +
          54873747143721*x^5*y^2 +
          12224458667631*x^6*y^1 +
          2799999692481*x^7*y^0)/38400000000000000)
        · positivity
        · apply le_of_eq
          dsimp only [x,y,cubicVal]
          ring
    simp only [Nat.cast_ofNat]
    exact step0 (by linarith) hu0

set_option maxHeartbeats 0 in
private theorem cubic13 : GoodCubic 13 := by
  refine ⟨(317611/1250000), (370367/10000000), (41533/10000000), (5093/5000000), (23/10000), 42, ?_⟩
  constructor
  · norm_num
  · norm_num
  · norm_num
  · norm_num [cubicVal]
  · norm_num [cubicVal]
  · intro t hl0 hu0
    refine ⟨cubicVal_nonneg (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hl0 hu0, ?_⟩
    have step0 : (-1) ≤ t → t ≤ 1 →
        (1-(23/10000))^2 ≤ (cubicVal (317611/1250000) (370367/10000000) (41533/10000000) (5093/5000000) t)^2 * (13+3-4*(13+2)/13*t) ∧
        (cubicVal (317611/1250000) (370367/10000000) (41533/10000000) (5093/5000000) t)^2 * (13+3-4*(13+2)/13*t) ≤ (1+(23/10000))^2 := by
      intro hl hu
      let x := t - (-1)
      let y := 1 - t
      have hx : 0 ≤ x := sub_nonneg.mpr hl
      have hy : 0 ≤ y := sub_nonneg.mpr hu
      constructor
      · apply sub_nonneg.mp
        apply le_trans (b := (331050235352*x^0*y^7 +
          3598937907524*x^1*y^6 +
          8625052278627*x^2*y^5 +
          9397379085973*x^3*y^4 +
          8591484002942*x^4*y^3 +
          7782658486390*x^5*y^2 +
          3761656028039*x^6*y^1 +
          331058240753*x^7*y^0)/10400000000000000)
        · positivity
        · apply le_of_eq
          dsimp only [x,y,cubicVal]
          ring
      · apply sub_nonneg.mp
        apply le_trans (b := (416449764648*x^0*y^7 +
          1633562092476*x^1*y^6 +
          7072447721373*x^2*y^5 +
          16765120914027*x^3*y^4 +
          17571015997058*x^4*y^3 +
          7914841513610*x^5*y^2 +
          1470843971961*x^6*y^1 +
          416441759247*x^7*y^0)/10400000000000000)
        · positivity
        · apply le_of_eq
          dsimp only [x,y,cubicVal]
          ring
    simp only [Nat.cast_ofNat]
    exact step0 (by linarith) hu0

set_option maxHeartbeats 0 in
private theorem cubic14 : GoodCubic 14 := by
  refine ⟨(2459609/10000000), (83437/2500000), (217/62500), (7917/10000000), (33/10000), 48, ?_⟩
  constructor
  · norm_num
  · norm_num
  · norm_num
  · norm_num [cubicVal]
  · norm_num [cubicVal]
  · intro t hl0 hu0
    refine ⟨cubicVal_nonneg (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hl0 hu0, ?_⟩
    have step0 : (-1) ≤ t → t ≤ 1 →
        (1-(33/10000))^2 ≤ (cubicVal (2459609/10000000) (83437/2500000) (217/62500) (7917/10000000) t)^2 * (14+3-4*(14+2)/14*t) ∧
        (cubicVal (2459609/10000000) (83437/2500000) (217/62500) (7917/10000000) t)^2 * (14+3-4*(14+2)/14*t) ≤ (1+(33/10000))^2 := by
      intro hl hu
      let x := t - (-1)
      let y := 1 - t
      have hx : 0 ≤ x := sub_nonneg.mpr hl
      have hy : 0 ≤ y := sub_nonneg.mpr hu
      constructor
      · apply sub_nonneg.mp
        apply le_trans (b := (1085170957824*x^0*y^7 +
          9662278406024*x^1*y^6 +
          25446566948975*x^2*y^5 +
          34411000367243*x^3*y^4 +
          33175550185814*x^4*y^3 +
          24196049866462*x^5*y^2 +
          9904115331243*x^6*y^1 +
          1085342054783*x^7*y^0)/22400000000000000)
        · positivity
        · apply le_of_eq
          dsimp only [x,y,cubicVal]
          ring
      · apply sub_nonneg.mp
        apply le_trans (b := (1224829042176*x^0*y^7 +
          6507721593976*x^1*y^6 +
          23063433051025*x^2*y^5 +
          46438999632757*x^3*y^4 +
          47674449814186*x^4*y^3 +
          24313950133538*x^5*y^2 +
          6265884668757*x^6*y^1 +
          1224657945217*x^7*y^0)/22400000000000000)
        · positivity
        · apply le_of_eq
          dsimp only [x,y,cubicVal]
          ring
    simp only [Nat.cast_ofNat]
    exact step0 (by linarith) hu0

theorem no_design_eight_through_fourteen {d : ℕ} [DecidableEq (Fin d → ℝ)]
    (s : Finset (Fin d → ℝ)) (hl : 8 ≤ d) (hu : d ≤ 14)
    (hsize : s.card = d*(d+3)/2+2)
    (hNorm : ∀ x ∈ s, ∑ a, (x a)^2 = 1)
    (h1 : ∀ a, ∑ x ∈ s, x a = 0)
    (h2 : ∀ a b, ∑ x ∈ s, x a*x b = (s.card : ℝ)/d * delta a b)
    (h3 : ∀ a b c, ∑ x ∈ s, x a*x b*x c = 0)
    (h4 : ∀ a b c e, ∑ x ∈ s, x a*x b*x c*x e =
      (s.card : ℝ)/((d : ℝ)*(d+2)) * (delta a b*delta c e +
        delta a c*delta b e + delta a e*delta b c)) :
    False := by
  have hc : GoodCubic d := by
    interval_cases d
    · exact cubic8
    · exact cubic9
    · exact cubic10
    · exact cubic11
    · exact cubic12
    · exact cubic13
    · exact cubic14
  exact hc.no_design s (by omega) hsize hNorm h1 h2 h3 h4

end Sphere4Projection
end

-- Sphere4Medium
section
namespace Sphere4Medium

def N (d : ℕ) : ℕ := d * (d+3) / 2 + 2
def D (d : ℕ) : ℕ := d+3
def J (d : ℕ) : ℕ := if 21 ≤ d ∧ d ≤ 29 ∨ 45 ≤ d ∧ d ≤ 57 then 2 else 3
def M (d : ℕ) : ℕ := if d≤29 then 5 else if d≤57 then 7 else 9
def R (d l : ℕ) : ℕ := (2*l-1)*(d+1)

def core {K : Type*} [DivisionRing K] (k : K) (l : ℕ) : K :=
  let t := (63/256 : K) * k^5 / (1-k)
  if l=1 then (1/2 : K)*k + (3/16 : K)*k^2 + (5/16 : K)*k^3 + (175/1024 : K)*k^4+t
  else if l=2 then (3/16 : K)*k^2 + (5/64 : K)*k^3 + (175/1024 : K)*k^4+t
  else (5/64 : K)*k^3 + (35/1024 : K)*k^4+t

private def table : Array (Array ℕ) := #[
#[4905038,4242640,2680,79],
#[4989644,4358898,2666,33],
#[5075192,4472135,2654,38],
#[5161161,4582575,2644,81],
#[5247183,4690415,2636,124],
#[5332997,4795831,2628,167],
#[5418415,4898979,2621,210],
#[5503302,5000000,2615,252],
#[5587565,5099019,2610,294],
#[5671134,5196152,2605,336],
#[5753964,5291502,2601,377],
#[5836025,5385164,2597,419],
#[5917297,5477225,2593,459],
#[5997771,5567764,2590,499],
#[6077443,5656854,2587,539],
#[6156316,5744562,3584,431],
#[6234394,5830951,3581,392],
#[6311687,5916079,3579,352],
#[6388204,6000000,3576,314],
#[6463958,6082762,3574,276],
#[6538963,6164414,3572,238],
#[6613231,6244997,3570,200],
#[6686777,6324555,3569,163],
#[6759616,6403124,3567,127],
#[6831763,6480740,3566,90],
#[6903233,6557438,3564,54],
#[6974041,6633249,3563,19],
#[7044201,6708203,3561,23],
#[7113727,6782329,3560,57],
#[7182634,6855654,3559,92],
#[7250935,6928203,3558,126],
#[7318644,7000000,3557,160],
#[7385775,7071067,3556,193],
#[7452339,7141428,3555,227],
#[7518350,7211102,3554,260],
#[7583820,7280109,3553,292],
#[7648760,7348469,3552,325],
#[7713183,7416198,3551,357],
#[7777098,7483314,3550,389],
#[7840517,7549834,3550,421],
#[7903451,7615773,3549,452],
#[7965910,7681145,3548,483],
#[8027903,7745966,3548,514],
#[8089440,7810249,4547,459],
#[8150531,7874007,4546,428],
#[8211184,7937253,4546,398],
#[8271409,8000000,4545,368],
#[8331213,8062257,4545,338]]
private def val (d i : ℕ) : ℕ := (table[d-15]!)[i]!
private def aQ (d : ℕ) : ℚ := (val d 0 : ℚ)/1000000
private def aUpQ (d : ℕ) : ℚ := ((val d 0 + 1 : ℕ) : ℚ)/1000000
private def bQ (d : ℕ) : ℚ := (val d 1 : ℚ)/1000000
def cQ (d : ℕ) : ℚ := (val d 2 : ℚ)/1000
def xQ (d : ℕ) : ℚ := (val d 3 : ℚ)/1000

def kQ (d : ℕ) : ℚ := 4*((d:ℚ)+2)/((d:ℚ)*D d)
def hQ (d : ℕ) : ℚ := (N d : ℚ)*((d:ℚ)+2)/d
def loQ (d : ℕ) : ℚ := ((M d : ℚ)-aUpQ d)/2
def upQ (d l : ℕ) : ℚ := ((M d : ℚ)-aQ d+hQ d/bQ d*core (kQ d) l)/2
def topQ (d : ℕ) : ℚ := (7/10 : ℚ)*N d

private abbrev Raw (d : ℕ) : Prop :=
  (J d=2 ∨ J d=3) ∧ M d % 2=1 ∧ R d (J d)<N d ∧
  (0 < kQ d ∧ kQ d < 1) ∧
  (0 < bQ d ∧ bQ d^2 ≤ D d) ∧
  (0 ≤ aUpQ d ∧ aQ d^2 ≤ (D d : ℚ)/(1-kQ d) ∧ (D d : ℚ)/(1-kQ d) ≤ aUpQ d^2) ∧
  |loQ d| ≤ topQ d ∧ 1 ≤ topQ d ∧
  ((M d : ℚ)-aQ d+hQ d/(bQ d*(1-kQ d))+N d)/2 ≤ topQ d ∧
  (1 ≤ cQ d ∧ |loQ d| ≤ cQ d ∧ |upQ d 1| ≤ cQ d) ∧
  (|loQ d| ≤ 1 ∧ |upQ d 2| ≤ 1) ∧
  (0 < xQ d ∧ xQ d < 1 ∧ |loQ d| ≤ xQ d ∧ |upQ d (J d)| ≤ xQ d) ∧
  (0 < loQ d ∨ upQ d (J d) < 0) ∧
  topQ d^(d+1)*cQ d^(2*(d+1))*xQ d^(N d-R d (J d)) < 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem raw (d : ℕ) (hl : 15≤d) (hu : d≤62) : Raw d := by
  interval_cases d <;> decide +kernel

noncomputable def k (d : ℕ) : ℝ := (kQ d : ℝ)
noncomputable def h (d : ℕ) : ℝ := (hQ d : ℝ)
noncomputable def a (d : ℕ) : ℝ := Real.sqrt ((D d : ℝ)/(1-k d))
noncomputable def lo (d : ℕ) : ℝ := (loQ d : ℝ)
noncomputable def up (d l : ℕ) : ℝ := (upQ d l : ℝ)
noncomputable def top (d : ℕ) : ℝ := (topQ d : ℝ)
noncomputable def c (d : ℕ) : ℝ := (cQ d : ℝ)
noncomputable def x (d : ℕ) : ℝ := (xQ d : ℝ)
noncomputable def tail (d l : ℕ) : ℝ := h d / Real.sqrt (D d) * core (k d) l

theorem k_eq (d : ℕ) : k d = 4*((d:ℝ)+2)/((d:ℝ)*D d) := by
  simp [k,kQ]

theorem h_eq (d : ℕ) : h d = (N d : ℝ)*((d:ℝ)+2)/d := by
  simp [h,hQ]

theorem top_eq (d : ℕ) : top d = (7/10 : ℝ)*N d := by
  simp [top,topQ]

theorem a_eq (d : ℕ) : a d = Real.sqrt (D d) / Real.sqrt (1-k d) := by
  rw [a, Real.sqrt_div (by positivity)]

private theorem castCore (z : ℚ) (l : ℕ) : (↑(core z l) : ℝ) = core (z : ℝ) l := by
  simp only [core]
  split_ifs <;> push_cast <;> rfl

structure Numeric (d : ℕ) : Prop where
  j_ok : J d=2 ∨ J d=3
  m_odd : M d % 2=1
  rank_lt : R d (J d)<N d
  k_pos : 0 < k d
  k_lt : k d < 1
  lo_sound : lo d ≤ ((M d : ℝ)-a d)/2
  up_sound : ∀ l, ((M d : ℝ)-a d+tail d l)/2 ≤ up d l
  top_sound : ((M d : ℝ)-a d+h d/(Real.sqrt (D d)*Real.sqrt (1-k d))+N d)/2 ≤ top d
  top_ge_one : 1 ≤ top d
  top_lo : |lo d| ≤ top d
  c_ge_one : 1 ≤ c d
  early_lo : |lo d| ≤ c d
  early_up : |up d 1| ≤ c d
  second_lo : |lo d| ≤ 1
  second_up : |up d 2| ≤ 1
  end_pos : 0 < x d
  end_lt_one : x d < 1
  end_lo : |lo d| ≤ x d
  end_up : |up d (J d)| ≤ x d
  end_gap : 0 < lo d ∨ up d (J d) < 0
  product : top d^(d+1)*c d^(2*(d+1))*x d^(N d-R d (J d)) < 1
  top_strong : ((M d : ℝ)-a d+h d/(Real.sqrt (D d)*(1-k d))+N d)/2 ≤ top d

theorem certificate (d : ℕ) (hl : 15≤d) (hu : d≤62) : Numeric d := by
  obtain ⟨hj,hm,hr,⟨hkp,hkl⟩,⟨hbp,hbs⟩,⟨hAu,hAs,hAs'⟩,
    htopLo,htopOne,hTop,⟨hc,hcl,hcu⟩,⟨h2l,h2u⟩,⟨hxp,hx1,hxl,hxu⟩,hgap,hprod⟩ := raw d hl hu
  have kp : 0 < k d := by unfold k; exact_mod_cast hkp
  have kl : k d < 1 := by unfold k; exact_mod_cast hkl
  have bp : 0 < (bQ d : ℝ) := by exact_mod_cast hbp
  have br : (bQ d : ℝ) ≤ Real.sqrt ((D d : ℕ) : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast hbs
  have ar : (aQ d : ℝ) ≤ a d := by
    apply Real.le_sqrt_of_sq_le
    unfold k
    exact_mod_cast hAs
  have ar' : a d ≤ (aUpQ d : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · exact_mod_cast hAu
    · unfold k
      exact_mod_cast hAs'
  have hNon : 0 ≤ h d := by
    unfold h hQ; push_cast; positivity
  have ta (l : ℕ) : 0 ≤ core (k d) l := by
    have k0 := kp.le
    have kk := sub_pos.mpr kl
    simp only [core]
    split_ifs <;> positivity
  have rlo : lo d = ((M d : ℝ) - (aUpQ d : ℝ))/2 := by
    unfold lo loQ; push_cast; rfl
  have rup (l : ℕ) : up d l = ((M d : ℝ)-(aQ d : ℝ)+h d/(bQ d : ℝ)*core (k d) l)/2 := by
    unfold up upQ h k
    push_cast
    rw [castCore]
  have huv (l : ℕ) : tail d l ≤ h d/(bQ d : ℝ)*core (k d) l :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hNon bp br) (ta l)
  have hbTot : (bQ d : ℝ)*(1-k d) ≤ Real.sqrt (D d)*Real.sqrt (1-k d) := by
    have hs : 1-k d ≤ Real.sqrt (1-k d) :=
      Real.le_sqrt_self_iff.mpr (by linarith)
    exact mul_le_mul br hs (sub_nonneg.mpr kl.le) (Real.sqrt_nonneg _)
  have hTopR : ((M d : ℝ)-(aQ d : ℝ)+h d/((bQ d : ℝ)*(1-k d))+N d)/2 ≤ top d := by
    unfold k h top
    exact_mod_cast hTop
  have hTopDiv := div_le_div_of_nonneg_left hNon (mul_pos bp (sub_pos.mpr kl)) hbTot
  have hTopDivS := div_le_div_of_nonneg_left hNon (mul_pos bp (sub_pos.mpr kl))
    (mul_le_mul_of_nonneg_right br (sub_nonneg.mpr kl.le))
  refine ⟨hj,hm,hr,kp,kl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [rlo]; linarith
  · intro l; rw [rup]; linarith only [ar, huv l]
  · linarith only [ar,hTopR,hTopDiv]
  · unfold top; exact_mod_cast htopOne
  · unfold lo top; exact_mod_cast htopLo
  · unfold c; exact_mod_cast hc
  · unfold lo c; exact_mod_cast hcl
  · unfold up c; exact_mod_cast hcu
  · unfold lo; exact_mod_cast h2l
  · unfold up; exact_mod_cast h2u
  · unfold x; exact_mod_cast hxp
  · unfold x; exact_mod_cast hx1
  · unfold lo x; exact_mod_cast hxl
  · unfold up x; exact_mod_cast hxu
  · rcases hgap with hg|hg
    · left; unfold lo; exact_mod_cast hg
    · right; unfold up; exact_mod_cast hg
  · unfold top c x; exact_mod_cast hprod
  · linarith only [ar,hTopR,hTopDivS]

end Sphere4Medium
end

-- Sphere4Binom
section
namespace Sphere4Binom

noncomputable def b (n : ℕ) : ℝ := Ring.multichoose (1 / 2 : ℝ) n

@[simp] theorem b_zero : b 0 = 1 := Ring.multichoose_zero_right _
@[simp] theorem b_one : b 1 = 1 / 2 := Ring.multichoose_one_right _
private theorem mul_b_eq (n : ℕ) :
    (n.factorial : ℝ) * b n = (ascPochhammer ℕ n).smeval (1 / 2 : ℝ) := by
  simpa only [b, nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer (1 / 2 : ℝ) n

theorem b_succ_mul (n : ℕ) :
    ((n : ℝ) + 1) * b (n + 1) = ((n : ℝ) + 1 / 2) * b n := by
  apply mul_left_cancel₀ (show (n.factorial : ℝ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero n)
  calc
    _ = ((n + 1).factorial : ℝ) * b (n + 1) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring
    _ = (ascPochhammer ℕ (n + 1)).smeval (1 / 2 : ℝ) := mul_b_eq _
    _ = (ascPochhammer ℕ n).smeval (1 / 2 : ℝ) * (1 / 2 + (n : ℝ)) := by
      rw [ascPochhammer_succ_right]
      simp [Polynomial.smeval_mul, Polynomial.smeval_add, Polynomial.smeval_natCast]
    _ = _ := by rw [← mul_b_eq]; ring

theorem b_succ (n : ℕ) : b (n + 1) = ((n : ℝ) + 1 / 2) / ((n : ℝ) + 1) * b n := by
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
  rw [mul_comm (b (n + 1))]
  exact b_succ_mul n

@[simp] theorem b_two : b 2 = 3 / 8 := by
  change b (1 + 1) = 3 / 8
  rw [b_succ, b_one]
  norm_num

@[simp] theorem b_three : b 3 = 5 / 16 := by
  change b (2 + 1) = 5 / 16
  rw [b_succ, b_two]
  norm_num

theorem b_nonneg (n : ℕ) : 0 ≤ b n := by
  induction n with
  | zero => simp
  | succ n hn =>
    rw [b_succ]
    exact mul_nonneg (by positivity) hn

theorem b_antitone : Antitone b := by
  apply antitone_nat_of_succ_le
  intro n
  rw [b_succ]
  have h : ((n : ℝ) + 1 / 2) / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  exact mul_le_of_le_one_left (b_nonneg n) h

theorem hasSum_b (x : ℝ) (hx : |x| < 1) :
    HasSum (fun m => b m * x ^ m) (1 / Real.sqrt (1 - x)) := by
  have hx' : x ∈ Metric.eball (0 : ℝ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
    simpa [Metric.mem_ball, Real.dist_eq] using hx
  have h := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1 / 2)).hasSum_sub hx'
  simpa only [sub_zero, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
    ← Ring.multichoose_eq, ← Real.sqrt_eq_rpow, b] using h

end Sphere4Binom
end

-- Sphere4MediumFourier
section
namespace Sphere4Medium
open Sphere4Projection Sphere4Binom

noncomputable section

variable {ι : Type*} [Fintype ι]

theorem b_four : b 4 = 35/128 := by
  change b (3+1) = 35/128
  rw [b_succ,b_three]
  norm_num

theorem b_five : b 5 = 63/256 := by
  change b (4+1) = 63/256
  rw [b_succ,b_four]
  norm_num

def trigK (A : ι → ι → ℝ) (θ : ι → ℝ) (r : ℕ) (i j : ι) :=
  A i j * Real.cos ((r : ℝ)*(θ i-θ j))

theorem trigK_bound {A : ι → ι → ℝ} {h : ℝ} (hA : QBound A h)
    (θ : ι → ℝ) (r : ℕ) : QBound (trigK A θ r) h := by
  apply hA.schur (fun i j => Real.cos ((r : ℝ)*(θ i-θ j)))
    (fun i => Real.cos ((r : ℝ)*θ i)) (fun i => Real.sin ((r : ℝ)*θ i))
  · intro i j
    rw [mul_sub,Real.cos_sub]
  · intro i
    rw [add_comm,Real.sin_sq_add_cos_sq]

def fc (k : ℝ) : ℕ → ℝ
  | 0 => 1 + (3/16)*k^2 + (105/1024)*k^4
  | 1 => (1/2)*k + (15/64)*k^3
  | 2 => (3/16)*k^2 + (35/256)*k^4
  | 3 => (5/64)*k^3
  | _ => (35/1024)*k^4

theorem fc_nonneg {k : ℝ} (hk : 0 ≤ k) (r : ℕ) : 0 ≤ fc k r := by
  match r with
  | 0 | 1 | 2 | 3 | _+4 => simp only [fc]; positivity

theorem scalar_trig (t k : ℝ) :
    ∑ n ∈ Finset.range 5, b n * (k*Real.cos t)^n =
      ∑ r ∈ Finset.range 5, fc k r * Real.cos ((r : ℝ)*t) := by
  have h4 : Real.cos (4*t) = 2*(2*Real.cos t^2-1)^2-1 := by
    rw [show (4:ℝ)*t = 2*(2*t) by ring,Real.cos_two_mul,Real.cos_two_mul]
  norm_num [Finset.sum_range_succ,b_four,fc,Real.cos_two_mul,Real.cos_three_mul,h4]
  ring

theorem trigK_low (A : ι → ι → ℝ) (θ v : ι → ℝ) {l : ℕ} (hl : l ≤ 3)
    (hz : ∀ m < l, ∀ i, appK (fun i j => A i j * Real.cos (θ i-θ j)^m) v i = 0)
    (r : ℕ) (hr : r < l) (i : ι) : appK (trigK A θ r) v i = 0 := by
  rcases show r=0 ∨ r=1 ∨ r=2 by omega with rfl|rfl|rfl
  · simpa [appK,trigK] using hz 0 hr i
  · simpa [appK,trigK] using hz 1 hr i
  · calc
      _ = 2 * appK (fun i j => A i j * Real.cos (θ i-θ j)^2) v i -
            appK (fun i j => A i j * Real.cos (θ i-θ j)^0) v i := by
        simp only [appK,trigK,Nat.cast_ofNat,Real.cos_two_mul,Finset.mul_sum,
          ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = 0 := by rw [hz 2 hr i,hz 0 (by omega) i]; ring

def taylorK (A : ι → ι → ℝ) (θ : ι → ℝ) (k : ℝ) (i j : ι) :=
  A i j * ∑ n ∈ Finset.range 5, b n * (k*Real.cos (θ i-θ j))^n

theorem app_taylor (A : ι → ι → ℝ) (θ v : ι → ℝ) (k : ℝ) (i : ι) :
    appK (taylorK A θ k) v i =
      ∑ r ∈ Finset.range 5, fc k r * appK (trigK A θ r) v i := by
  simp only [appK,taylorK,scalar_trig,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro j _
  unfold trigK
  ring

theorem taylor_bound {A : ι → ι → ℝ} {h k : ℝ} (hA : QBound A h)
    (hh : 0 < h) (hk : 0 ≤ k) (θ v : ι → ℝ) {l : ℕ} (hl : l ≤ 3)
    (hz : ∀ m < l, ∀ i, appK (fun i j => A i j * Real.cos (θ i-θ j)^m) v i = 0) :
    ∑ i, v i * appK (taylorK A θ k) v i ≤
    h * (∑ r ∈ Finset.range 5, if r < l then 0 else fc k r) * ∑ i, (v i)^2 := by
  simp only [app_taylor,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro r _
  split_ifs with hr
  · simp [trigK_low A θ v hl hz r hr]
  · have hm := (trigK_bound hA θ r).upper hh v
    refine le_trans ?_ (le_of_eq (show fc k r * (h * ∑ i, (v i)^2) =
        ∑ i, h * fc k r * (v i)^2 from by simp only [← Finset.mul_sum]; ring))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (fc_nonneg hk r))
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => le_of_eq (by ring)

theorem fc_core (k : ℝ) {l : ℕ} (hp : 1 ≤ l) (hl : l ≤ 3) :
    (∑ r ∈ Finset.range 5, if r < l then 0 else fc k r) + b 5 * k^5 / (1-k) =
      core k l := by
  interval_cases l <;> norm_num [Finset.sum_range_succ,core,fc,b_five] <;> ring

def weightedK (A : ι → ι → ℝ) (θ : ι → ℝ) (k : ℝ) (i j : ι) :=
  A i j * (1 / Real.sqrt (1-k*Real.cos (θ i-θ j)))

def remainderK (A : ι → ι → ℝ) (θ : ι → ℝ) (k : ℝ) (i j : ι) :=
  A i j * (1 / Real.sqrt (1-k*Real.cos (θ i-θ j)) -
    ∑ m ∈ Finset.range 5, b m * (k * Real.cos (θ i-θ j))^m)

theorem weightedK_bound {A : ι → ι → ℝ} {h k : ℝ} (hA : QBound A h)
    (hh : 0 < h) (hk : 0 ≤ k) (θ v : ι → ℝ) {l : ℕ} (hp : 1 ≤ l) (hl : l ≤ 3)
    (hz : ∀ m < l, ∀ i, appK (fun i j => A i j * Real.cos (θ i-θ j)^m) v i = 0)
    (hr : ∑ i, v i * appK (remainderK A θ k) v i ≤
      h * b 5 * k^5 / (1-k) * ∑ i, (v i)^2) :
    ∑ i, v i * appK (weightedK A θ k) v i ≤ h * core k l * ∑ i, (v i)^2 := by
  have he (i) : appK (weightedK A θ k) v i =
      appK (taylorK A θ k) v i + appK (remainderK A θ k) v i := by
    simp only [appK, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    unfold weightedK taylorK remainderK
    ring
  simp only [he,mul_add,Finset.sum_add_distrib]
  rw [← fc_core k hp hl]
  exact (add_le_add (taylor_bound hA hh hk θ v hl hz) hr).trans (le_of_eq (by ring))

end
end Sphere4Medium
end

-- Sphere4PhaseKernel
section
open scoped BigOperators
namespace Sphere4Projection
noncomputable section

variable {ι : Type*} [Fintype ι] {d : ℕ}

def phaseBasis : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | 1 => Real.cos
  | 2 => Real.sin
  | 3 => fun t => Real.cos t ^ 2
  | _ => fun t => Real.cos t * Real.sin t

def phaseCoord (X : ι → Fin d → ℝ) (k : ι) : Fin (d+1) → ℝ :=
  Fin.cases 1 (X k)

def phaseTests (X : ι → Fin d → ℝ) (θ : ι → ℝ) (r : ℕ) :
    EuclideanSpace ℝ ι →ₗ[ℝ] ((Fin r × Fin (d+1)) → ℝ) where
  toFun v R := ∑ k : ι, (phaseCoord X k R.2 * phaseBasis R.1.val (θ k)) * v.ofLp k
  map_add' u v := by
    ext R
    simp only [WithLp.ofLp_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    ext R
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring

theorem phaseTests_ker (X : ι → Fin d → ℝ) (θ : ι → ℝ) {r : ℕ}
    {v : EuclideanSpace ℝ ι} (hv : v ∈ LinearMap.ker (phaseTests X θ r))
    (a : ℕ) (ha : a < r) (i : ι) :
    ∑ k, H (d : ℝ) (fun i j => dot (X i) (X j)) i k *
      phaseBasis a (θ k) * v.ofLp k = 0 := by
  have he (f : Fin (d+1)) :
      (∑ k : ι, (phaseCoord X k f * phaseBasis a (θ k)) * v.ofLp k) = 0 :=
    congrFun (LinearMap.mem_ker.mp hv) (⟨a,ha⟩,f)
  have hz : (∑ k : ι, phaseBasis a (θ k) * v.ofLp k) = 0 := by
    simpa [phaseCoord] using he 0
  have hs (j : Fin d) :
      (∑ k : ι, X k j * phaseBasis a (θ k) * v.ofLp k) = 0 := by
    simpa [phaseCoord] using he j.succ
  calc
    _ = (d+2 : ℝ) * ∑ j, X i j * (∑ k, X k j * phaseBasis a (θ k) * v.ofLp k) +
          ∑ k, phaseBasis a (θ k) * v.ofLp k := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      simp only [H,dot,Finset.mul_sum,add_mul,Finset.sum_mul,one_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = 0 := by simp [hs,hz]

theorem phase_kernel (X : ι → Fin d → ℝ) (θ : ι → ℝ) (j : ℕ)
    (hj1 : 1 ≤ j) (hj3 : j ≤ 3) :
    ∃ L : EuclideanSpace ℝ ι →ₗ[ℝ] ((Fin (2*j-1) × Fin (d+1)) → ℝ),
    ∀ (v : EuclideanSpace ℝ ι), v ∈ LinearMap.ker L → ∀ m < j, ∀ i,
      appK (fun i k => H (d : ℝ) (fun i k => dot (X i) (X k)) i k *
        (Real.cos (θ i-θ k))^m) (WithLp.ofLp v) i = 0 := by
  refine ⟨phaseTests X θ (2*j-1), ?_⟩
  intro v hv m hm i
  let A k := H (d : ℝ) (fun i k => dot (X i) (X k)) i k
  let s := Real.sin (θ i)
  let c := Real.cos (θ i)
  have h (r) (hr : r < 2*j-1) :
      ∑ k, A k * phaseBasis r (θ k) * v.ofLp k = 0 :=
    phaseTests_ker X θ hv r hr i
  have h0 := h 0 (by omega)
  change (∑ k, A k * Real.cos (θ i-θ k)^m * v.ofLp k) = 0
  rcases show m = 0 ∨ m = 1 ∨ m = 2 by omega with rfl | rfl | rfl
  · simpa only [phaseBasis,pow_zero] using h0
  · calc
      _ = c * (∑ k, A k * phaseBasis 1 (θ k) * v.ofLp k) +
            s * (∑ k, A k * phaseBasis 2 (θ k) * v.ofLp k) := by
        simp only [Finset.mul_sum,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _
        simp only [pow_one,Real.cos_sub,phaseBasis,c,s]
        ring
      _ = 0 := by rw [h 1 (by omega),h 2 (by omega)]; ring
  · calc
      _ = s^2 * (∑ k, A k * phaseBasis 0 (θ k) * v.ofLp k) +
            (c^2-s^2) * (∑ k, A k * phaseBasis 3 (θ k) * v.ofLp k) +
            (2*c*s) * (∑ k, A k * phaseBasis 4 (θ k) * v.ofLp k) := by
        simp only [Finset.mul_sum,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _
        simp only [Real.cos_sub,phaseBasis,c,s]
        linear_combination
          (A k * v.ofLp k * Real.sin (θ i)^2) * (Real.sin_sq_add_cos_sq (θ k))
      _ = 0 := by rw [h0,h 3 (by omega),h 4 (by omega)]; ring

end
end Sphere4Projection
end

-- Sphere4MediumMatrix
section
open scoped BigOperators RealInnerProductSpace
namespace Sphere4Medium
open Sphere4Projection WithLp
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

def signShift (d : ℕ) (G : ι → ι → ℝ) : Matrix ι ι ℤ := Matrix.of fun i j =>
  if i=j then ((M d+1)/2 : ℕ) else if 0 < H d G i j then 1 else 0

def signMR (d : ℕ) (G : ι → ι → ℝ) : Matrix ι ι ℝ :=
  (signShift d G).map (Int.castRingHom ℝ)

theorem shift_hermitian {G : ι → ι → ℝ} (hI : Identities (N d) d G) :
    (signMR d G).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply,signMR,signShift,Matrix.map_apply,
    Matrix.of_apply,hI.hSymm j i,star_trivial]
  simp only [eq_comm]

theorem Dpos (d : ℕ) : (0:ℝ) < D d := by unfold D; positivity

theorem scalar_sign {s x z : ℝ} (hs : 0 < s) (hz : 0 < z)
    (he : x^2=(s*z)^2) :
    2 * (if 0 < x then 1 else 0 : ℝ) = 1+x*(1/z)/s := by
  have h := mul_pos hs hz
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with rfl|rfl
  · rw [if_pos h]
    field_simp
    ring
  · rw [if_neg (not_lt.mpr (neg_nonpos.mpr h.le))]
    field_simp
    ring

theorem shift_entry {G : ι → ι → ℝ} {θ : ι → ℝ}
    (q : Numeric d) (hI : Identities (N d) d G)
    (hc : ∀ i j, C (N d) d G i j = Real.cos (θ i-θ j)) (i j : ι) :
    2 * signMR d G i j = (if i=j then (M d : ℝ)-a d else 0) + 1 +
      weightedK (H d G) θ (k d) i j / Real.sqrt (D d) := by
  have hp := Dpos d
  have hs := Real.sqrt_pos.2 hp
  by_cases hij : i=j
  · subst j
    have hm : 2 * (↑((M d+1)/2 : ℕ) : ℝ) = ↑(M d) + 1 := by
      have ht := q.m_odd
      exact_mod_cast (show 2*((M d+1)/2)=M d+1 by omega)
    have hd : H d G i i = (D d:ℝ) := by rw [hI.hDiag]; simp [D]
    have hx : (D d : ℝ) * (1 / Real.sqrt (1-k d)) / Real.sqrt (D d) = a d := by
      rw [a_eq]
      have hq := Real.sqrt_pos.2 (sub_pos.mpr q.k_lt)
      field_simp
      nlinarith only [Real.sq_sqrt hp.le]
    simp only [signMR,signShift,Matrix.map_apply,Matrix.of_apply,↓reduceIte,
      Int.coe_castRingHom,Int.cast_natCast,weightedK,sub_self,Real.cos_zero,mul_one,hd,hx]
    linarith only [hm]
  · have hz : 0 < 1-k d*C (N d) d G i j :=
      sub_pos.mpr ((mul_le_of_le_one_right q.k_pos.le (hI.cBound i j).2).trans_lt q.k_lt)
    have he : (H d G i j)^2 = (Real.sqrt (D d) * Real.sqrt (1-k d*C (N d) d G i j))^2 := by
      rw [mul_pow,Real.sq_sqrt hp.le,Real.sq_sqrt hz.le,hI.entrySq i j hij,
        mul_sub,mul_one,← mul_assoc]
      have hd : (D d:ℝ) = d+3 := by simp [D]
      have hk' : (D d : ℝ) * k d = 4*((d:ℝ)+2)/d := by
        rw [k_eq, ← div_div_eq_mul_div]
        field_simp
      rw [hk',hd]
    simp only [signMR,signShift,Matrix.map_apply,Matrix.of_apply,if_neg hij,
      apply_ite (Int.castRingHom ℝ),map_zero,map_one,zero_add,weightedK, ← hc i j]
    exact scalar_sign hs (Real.sqrt_pos.2 hz) he

def qEval (A : ι → ι → ℝ) (v : ι → ℝ) : ℝ :=
  ∑ i, v i * appK A v i

theorem shift_quad {G : ι → ι → ℝ} {θ : ι → ℝ}
    (q : Numeric d) (hI : Identities (N d) d G)
    (hc : ∀ i j, C (N d) d G i j = Real.cos (θ i-θ j)) (v : EuclideanSpace ℝ ι) :
    2 * ⟪v,Matrix.toEuclideanLin (signMR d G) v⟫ =
      ((M d : ℝ)-a d) * ⟪v,v⟫ + (∑ j, v.ofLp j)^2 +
      qEval (weightedK (H d G) θ (k d)) v.ofLp / Real.sqrt (D d) := by
  let F := weightedK (H d G) θ (k d)
  have hh (i : ι) :
      2 * (signMR d G).mulVec v.ofLp i =
      ((M d : ℝ)-a d)*v.ofLp i + (∑ j, v.ofLp j) + appK F v.ofLp i / Real.sqrt (D d) := by
    unfold Matrix.mulVec dotProduct
    rw [Finset.mul_sum]
    simp only [← mul_assoc,shift_entry q hI hc,add_mul,one_mul,ite_mul,zero_mul,
      Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte]
    simp only [F, appK,Finset.sum_div, div_mul_eq_mul_div]
  simp only [PiLp.inner_apply,Real.inner_apply,
    qEval,pow_two,Finset.sum_div,Finset.mul_sum,Finset.sum_mul]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change 2 * (v.ofLp i * ((signMR d G).mulVec v.ofLp i)) = _
  rw [mul_left_comm,hh]
  simp only [F]
  rw [← Finset.sum_mul]
  ring

omit [DecidableEq ι] in
theorem eu_sq (v : EuclideanSpace ℝ ι) : ⟪v,v⟫ = ∑ i, (v.ofLp i)^2 := by
  simp only [PiLp.inner_apply,Real.inner_apply,pow_two]

omit [DecidableEq ι] in
theorem eu_sum_bound (v : EuclideanSpace ℝ ι) :
    (∑ i, v.ofLp i)^2 ≤ (Fintype.card ι : ℝ) * ⟪v,v⟫ := by
  rw [eu_sq]
  simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1 : ℝ)) v.ofLp

theorem all_bounds {G : ι → ι → ℝ} {θ : ι → ℝ}
    (q : Numeric d) (hI : Identities (N d) d G)
    (hc : ∀ i j, C (N d) d G i j = Real.cos (θ i-θ j))
    (hcard : Fintype.card ι = N d)
    (hf : ∀ v, 0 ≤ qEval (weightedK (H d G) θ (k d)) v ∧
      qEval (weightedK (H d G) θ (k d)) v ≤ h d / (1-k d) * ∑ i, (v i)^2)
    (i : Fin (Fintype.card ι)) : lo d ≤ (shift_hermitian hI).eigenvalues₀ i ∧
      (shift_hermitian hI).eigenvalues₀ i ≤ top d := by
  let hs := shift_hermitian hI
  let E : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _)
  let w := hs.eigenvectorBasis (E i)
  have he : Matrix.toEuclideanLin (signMR d G) w = hs.eigenvalues₀ i • w := by
    ext j
    have hj := congrFun (hs.mulVec_eigenvectorBasis (E i)) j
    simpa [w,Matrix.IsHermitian.eigenvalues,E] using hj
  have h1 : ⟪w,w⟫ = 1 := by
    dsimp [w]
    simp
  have hh := shift_quad q hI hc w
  rw [he,real_inner_smul_right,h1,mul_one,mul_one] at hh
  obtain ⟨h0,hB⟩ := hf w.ofLp
  rw [← eu_sq w,h1,mul_one] at hB
  have hcauch := eu_sum_bound w
  rw [h1,mul_one,hcard] at hcauch
  have hp := (Real.sqrt_pos.2 (Dpos d)).le
  have hb' := div_le_div_of_nonneg_right hB hp
  rw [div_right_comm,div_div] at hb'
  change lo d ≤ hs.eigenvalues₀ i ∧ hs.eigenvalues₀ i ≤ top d
  constructor
  · linarith only [hh,q.lo_sound,div_nonneg h0 hp,sq_nonneg (∑ i,w.ofLp i)]
  · linarith only [hh,q.top_strong,hcauch,hb']

theorem feature_mean_zero {G : ι → ι → ℝ} (hI : Identities (N d) d G)
    (v : ι → ℝ) (hz : ∀ i, appK (H d G) v i = 0) : ∑ i, v i = 0 := by
  have hn : (0:ℝ) < N d := by unfold N; positivity
  apply (mul_eq_zero.mp (show (N d:ℝ) * ∑ i, v i = 0 from ?_)).resolve_left hn.ne'
  calc
    _ = ∑ i, appK (H d G) v i := by
      unfold appK
      rw [Finset.sum_comm,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_mul,show (∑ i, H d G i j) = (N d:ℝ) by
        simpa only [hI.hSymm j] using hI.hSum j]
    _ = 0 := by simp only [hz, Finset.sum_const_zero]

theorem feature_bound {G : ι → ι → ℝ} {θ : ι → ℝ} (q : Numeric d)
    (hI : Identities (N d) d G) (hc : ∀ i j, C (N d) d G i j = Real.cos (θ i-θ j))
    (hA : QBound (H d G) (h d)) (hh : 0 < h d)
    (v : EuclideanSpace ℝ ι) {l : ℕ} (hp : 1 ≤ l) (hl : l ≤ 3)
    (hz : ∀ m < l, ∀ i, appK (fun i j => H d G i j * Real.cos (θ i-θ j)^m) v.ofLp i = 0)
    (hr : ∑ i, v.ofLp i * appK (remainderK (H d G) θ (k d)) v.ofLp i ≤
      h d * Sphere4Binom.b 5 * (k d)^5 / (1-k d) * ∑ i, (v.ofLp i)^2) :
    ⟪v,Matrix.toEuclideanLin (signMR d G) v⟫ ≤ up d l * ⟪v,v⟫ := by
  have hu : 0 ≤ ⟪v,v⟫ := by rw [eu_sq]; exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hf := weightedK_bound hA hh q.k_pos.le θ v.ofLp hp hl hz hr
  have hz' := feature_mean_zero hI v.ofLp (by simpa only [pow_zero,mul_one] using hz 0 hp)
  have he := shift_quad q hI hc v
  rw [hz',zero_pow (by decide : 2 ≠ 0),add_zero] at he
  have hb : qEval (weightedK (H d G) θ (k d)) v.ofLp / Real.sqrt (D d) ≤
      tail d l * ⟪v,v⟫ := by
    rw [eu_sq]
    refine (div_le_div_of_nonneg_right hf (Real.sqrt_nonneg _)).trans (le_of_eq ?_)
    unfold tail
    ring
  linarith only [mul_le_mul_of_nonneg_right (q.up_sound l) hu,he,hb]

end
end Sphere4Medium
end

-- Sphere4SpectralTools
section
open scoped BigOperators RealInnerProductSpace

namespace Sphere4Large

set_option maxHeartbeats 2000000 in
open Polynomial in
theorem integral_nonzero_product {n : Type} [Fintype n] [DecidableEq n]
    (T : Matrix n n ℤ) (s : n → ℝ)
    (hs : (T.map (Int.castRingHom ℝ)).charpoly =
      ∏ i, (X - C (s i))) :
    1 ≤ ∏ i ∈ Finset.univ.filter (fun i => s i ≠ 0), |s i| := by
  classical
  let A := Finset.univ.filter (fun i => s i ≠ 0)
  let Z := Finset.univ.filter (fun i => s i = 0)
  let b := Z.card
  have hprod : (∏ i, (X - C (s i))) = X^b * ∏ i ∈ A, (X-C (s i)) := by
    have e : (∏ i ∈ Z, (X-C (s i))) = (X : ℝ[X])^b := by
      rw [← Finset.prod_const]
      apply Finset.prod_congr rfl
      intro i hi
      have hi' : s i = 0 := (Finset.mem_filter.mp hi).2
      simp [hi']
    rw [← e]
    simpa [A, Z] using (Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun i => s i = 0) (fun i => X - C (s i))).symm
  rw [hprod, Matrix.charpoly_map] at hs
  have he : (T.charpoly.coeff b : ℝ) = ∏ i ∈ A, -s i := by
    have he := congrArg (fun p : ℝ[X] => p.coeff b) hs
    change (T.charpoly.map (Int.castRingHom ℝ)).coeff b =
      (X^b * ∏ i ∈ A, (X-C (s i))).coeff b at he
    rw [Polynomial.coeff_map, Polynomial.coeff_X_pow_mul'] at he
    simpa [Polynomial.coeff_zero_prod] using he
  have hnz : (∏ i ∈ A, -s i) ≠ 0 := Finset.prod_ne_zero_iff.mpr <| by
    intro i hi
    exact neg_ne_zero.mpr (Finset.mem_filter.mp hi).2
  have hnzi : T.charpoly.coeff b ≠ 0 := by
    intro h0
    apply hnz
    rw [← he, h0, Int.cast_zero]
  have h1 : (1 : ℤ) ≤ |T.charpoly.coeff b| := by
    have := abs_pos.mpr hnzi
    omega
  have hc : (1 : ℝ) ≤ |(T.charpoly.coeff b : ℝ)| := by exact_mod_cast h1
  rw [he, Finset.abs_prod] at hc
  simpa [A] using hc

section Spectral

variable {ι : Type} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 2000000 in
private theorem quad_eig_sum {M : Matrix ι ι ℝ}
    (hM : M.IsHermitian) {κ : Type} [Fintype κ] (f : κ → ι)
    (hf : Function.Injective f) (r : κ → ℝ) :
    let w : EuclideanSpace ℝ ι := ∑ j, r j • hM.eigenvectorBasis (f j)
    ⟪w, Matrix.toEuclideanLin M w⟫ =
        ∑ j, hM.eigenvalues (f j) * (r j)^2 ∧
    ⟪w, w⟫ = ∑ j, (r j)^2 := by
  classical
  dsimp only
  have hMV (i : ι) : Matrix.toEuclideanLin M (hM.eigenvectorBasis i) =
      hM.eigenvalues i • hM.eigenvectorBasis i := by
    ext j
    exact congrFun (hM.mulVec_eigenvectorBasis i) j
  have ho (i j : κ) :
      ⟪hM.eigenvectorBasis (f i), hM.eigenvectorBasis (f j)⟫ =
        if i = j then 1 else 0 := by
    rw [orthonormal_iff_ite.mp hM.eigenvectorBasis.orthonormal]
    simp [hf.eq_iff]
  constructor
  · simp only [map_sum, map_smul, hMV, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, ho]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_eq_single i]
    · simp
      ring
    · intro j hj hji
      simp [hji]
    · simp
  · simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, ho]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_eq_single i]
    · simp [pow_two]
    · intro j hj hji
      simp [hji]
    · simp

set_option maxHeartbeats 2000000 in
theorem spectral_count_above_features (M : Matrix ι ι ℝ)
    (hM : M.IsHermitian) {κ : Type} [Fintype κ]
    (L : EuclideanSpace ℝ ι →ₗ[ℝ] (κ → ℝ)) (b : ℝ)
    (hbound : ∀ w ∈ LinearMap.ker L,
      ⟪w, Matrix.toEuclideanLin M w⟫ ≤ b * ⟪w, w⟫) :
    Fintype.card {i // b < hM.eigenvalues i} ≤ Fintype.card κ := by
  classical
  let I := {i // b < hM.eigenvalues i}
  have hli : LinearIndependent ℝ (fun i : I => L (hM.eigenvectorBasis i.1)) := by
    rw [Fintype.linearIndependent_iff]
    intro r hr i
    let w : EuclideanSpace ℝ ι := ∑ j : I, r j • hM.eigenvectorBasis j.1
    have hw : w ∈ LinearMap.ker L := by
      change L w = 0
      simpa [w] using hr
    have hq := quad_eig_sum hM (fun j : I => j.1) Subtype.val_injective r
    have hh := hbound w hw
    rw [hq.1,hq.2,Finset.mul_sum] at hh
    by_contra hi
    have habove : (∑ j : I, b * (r j)^2) <
        ∑ j : I, hM.eigenvalues j.1 * (r j)^2 := by
      apply Finset.sum_lt_sum
      · intro j hj
        exact mul_le_mul_of_nonneg_right j.2.le (sq_nonneg _)
      · exact ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_right i.2 (sq_pos_of_ne_zero hi)⟩
    exact (not_lt_of_ge hh) habove
  simpa using hli.fintype_card_le_finrank

set_option maxHeartbeats 2000000 in
theorem spectral_le_of_count (M : Matrix ι ι ℝ) (hM : M.IsHermitian)
    (b : ℝ) (r : ℕ) (hc : Fintype.card {i // b < hM.eigenvalues i} ≤ r)
    (i : Fin (Fintype.card ι)) (hi : r ≤ i.val) :
    hM.eigenvalues₀ i ≤ b := by
  classical
  by_contra! hb
  let E : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _)
  let F (j : Fin (i.val+1)) : {i // b < hM.eigenvalues i} :=
    ⟨E (Fin.castLE (by omega) j), by
      change b < hM.eigenvalues₀ (E.symm (E _))
      rw [E.symm_apply_apply]
      exact hb.trans_le (hM.eigenvalues₀_antitone (show (j : ℕ) ≤ i.val by omega))⟩
  have hi' := Fintype.card_le_of_injective F (fun j l h => by
    have hh := congrArg Subtype.val h
    have hh' := E.injective hh
    have hv := congrArg (fun p : Fin (Fintype.card ι) => p.val) hh'
    exact Fin.ext hv)
  simp only [Fintype.card_fin] at hi'
  omega

end Spectral

set_option maxHeartbeats 2000000 in
open Sphere4Projection in
theorem quad_tail {ι : Type} [Fintype ι] {H C : ι → ι → ℝ}
    {h k : ℝ} (hh : 0 < h) (hk : 0 ≤ k) (hk1 : k < 1)
    (coeff : ℕ → ℝ) (hc : ∀ m, 0 ≤ coeff m) (hc' : Antitone coeff)
    (hC : ∀ i j, |C i j| ≤ 1)
    (hs : ∀ {x : ℝ}, |x| < 1 →
      HasSum (fun m : ℕ => coeff m * x^m) (1 / Real.sqrt (1-x)))
    (hq : ∀ m : ℕ, QBound (fun i j => H i j * (C i j)^m) h)
    (p : ℕ) (v : ι → ℝ) :
    let tail := fun i j => H i j * (1 / Real.sqrt (1-k*C i j) -
      ∑ m ∈ Finset.range p, coeff m * (k*C i j)^m)
    let Q := ∑ i, v i * appK tail v i
    0 ≤ Q ∧ Q ≤ h * coeff p * k^p / (1-k) * ∑ i, (v i)^2 := by
  classical
  dsimp only
  let t (m : ℕ) := coeff (m+p)*k^(m+p) *
    ∑ i, v i * appK (fun i j => H i j * (C i j)^(m+p)) v i
  let tail i j := H i j * (1 / Real.sqrt (1-k*C i j) -
      ∑ m ∈ Finset.range p, coeff m * (k*C i j)^m)
  have ht' (i j : ι) : HasSum (fun m => v i * (H i j *
      (coeff (m+p) * (k*C i j)^(m+p)) * v j)) (v i * (tail i j * v j)) := by
    have habs : |k*C i j| < 1 := by
      rw [abs_mul, abs_of_nonneg hk]
      calc
        _ ≤ k * 1 := mul_le_mul_of_nonneg_left (hC i j) hk
        _ < 1 := by simpa using hk1
    exact ((((hasSum_nat_add_iff' p).mpr (hs habs)).mul_left (H i j)).mul_right
      (v j)).mul_left (v i)
  have ht0 := hasSum_sum (s := Finset.univ) (fun i _ =>
    hasSum_sum (s := Finset.univ) (fun j _ => ht' i j))
  have ht : HasSum t (∑ i, v i * appK tail v i) := by
    unfold appK
    simp only [Finset.mul_sum]
    refine ht0.congr_fun ?_
    intro m
    simp only [t, appK, Finset.mul_sum, mul_pow]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hgeom := (hasSum_geometric_of_lt_one hk hk1).mul_left
    (h * coeff p * k^p * ∑ i, (v i)^2)
  have hupper (m : ℕ) : t m ≤ (h * coeff p * k^p * ∑ i, (v i)^2)*k^m := by
    have hp := (hq (m+p)).upper hh v
    have hc1 : coeff (m+p) ≤ coeff p := hc' (by omega)
    unfold t
    calc
      _ ≤ coeff (m+p)*k^(m+p) * (h * ∑ i, (v i)^2) :=
        mul_le_mul_of_nonneg_left hp (mul_nonneg (hc _) (pow_nonneg hk _))
      _ ≤ coeff p*k^(m+p) * (h * ∑ i, (v i)^2) := by
        gcongr
      _ = _ := by rw [pow_add]; ring
  refine ⟨ht.nonneg (fun m => mul_nonneg
    (mul_nonneg (hc _) (pow_nonneg hk _)) ((hq _).nonneg hh v)), ?_⟩
  have hdiff := (hgeom.sub ht).nonneg (fun m => sub_nonneg.mpr (hupper m))
  have hEq : (h * coeff p * k^p * ∑ i, (v i)^2) * (1-k)⁻¹ =
      h * coeff p * k^p / (1-k) * ∑ i, (v i)^2 := by rw [div_eq_mul_inv]; ring
  exact hEq ▸ sub_nonneg.mp hdiff

end Sphere4Large
end

-- Sphere4MediumProduct
section
namespace Sphere4Medium
open scoped BigOperators

private theorem abs_of_bounds {L U v B : ℝ} (hL : L ≤ v) (hU : v ≤ U)
    (hL' : |L| ≤ B) (hU' : |U| ≤ B) : |v| ≤ B :=
  abs_le.mpr ⟨((abs_le.mp hL').1).trans hL,hU.trans (abs_le.mp hU').2⟩

private theorem factor_le {z b : ℝ} (hb : 1 ≤ b) (hz : |z| ≤ b) :
    (if z=0 then (1:ℝ) else |z|) ≤ b := by
  split_ifs
  · exact hb
  · exact hz

theorem product_lt_one {d r : ℕ} (hl : 15≤d) (hu : d≤62) (hr : r=N d)
    (z : Fin r → ℝ) (h0 : ∀ i, lo d ≤ z i ∧ z i ≤ top d)
    (hUp : ∀ l, 1≤l → l≤3 → ∀ i, R d l ≤ i.val → z i ≤ up d l) :
    (∏ i, if z i=0 then (1:ℝ) else |z i|) < 1 := by
  classical
  subst r
  let q := certificate d hl hu
  have ha0 : R d 1 = d+1 := by simp [R]
  have hb0 : R d 2 = 3*(d+1) := by norm_num [R]
  have hbc : 3*(d+1) ≤ R d (J d) := by
    rcases q.j_ok with j | j <;> simp [j,R]
  have hj1 : 1≤J d := by rcases q.j_ok with h | h <;> omega
  have hj3 : J d≤3 := by rcases q.j_ok with h | h <;> omega
  have hR := q.rank_lt
  let A : Fin (N d) := ⟨d+1,by omega⟩
  let B : Fin (N d) := ⟨3*(d+1),by omega⟩
  let C : Fin (N d) := ⟨R d (J d),hR⟩
  have ma (i : Fin (N d)) : i ∈ Finset.Iio A ↔ i.val < d+1 := by
    rw [Finset.mem_Iio]
    rfl
  have mb (i : Fin (N d)) : i ∈ Finset.Ico A B ↔ d+1 ≤ i.val ∧ i.val < 3*(d+1) := by
    rw [Finset.mem_Ico]
    rfl
  have mc (i : Fin (N d)) : i ∈ Finset.Ici C ↔ R d (J d) ≤ i.val := by
    rw [Finset.mem_Ici]
    rfl

  let w : Fin (N d) → ℝ := fun i =>
    (if i ∈ Finset.Iio A then top d else 1) *
    (if i ∈ Finset.Ico A B then c d else 1) *
    (if i ∈ Finset.Ici C then x d else 1)
  have hw (i : Fin (N d)) : (if z i=0 then (1:ℝ) else |z i|) ≤ w i := by
    by_cases hA : i.val < d+1
    · have hB : ¬ d+1 ≤ i.val := by omega
      have hC : ¬ R d (J d) ≤ i.val := by omega
      have hW : w i = top d := by
        simp only [w,ma,mb,mc,hA,hB,hC,false_and,if_true,if_false,mul_one]
      rw [hW]
      have htopNon : 0 ≤ top d := (by norm_num : (0:ℝ) ≤ 1).trans q.top_ge_one
      have htopAbs : |top d| ≤ top d := (abs_of_nonneg htopNon).le
      exact factor_le q.top_ge_one (abs_of_bounds (h0 i).1 (h0 i).2 q.top_lo htopAbs)
    by_cases hB : i.val < 3*(d+1)
    · have hA' : d+1 ≤ i.val := by omega
      have hC : ¬ R d (J d) ≤ i.val := by omega
      have hW : w i = c d := by
        simp only [w,ma,mb,mc,hA,hA',hB,hC,true_and,if_true,if_false,one_mul,mul_one]
      rw [hW]
      have hp : z i ≤ up d 1 := hUp 1 (by decide) (by decide) i (by omega)
      exact factor_le q.c_ge_one (abs_of_bounds (h0 i).1 hp q.early_lo q.early_up)
    by_cases hC : R d (J d) ≤ i.val
    · have hW : w i = x d := by
        simp only [w,ma,mb,mc,hA,hB,hC,and_false,if_true,if_false,one_mul]
      rw [hW]
      have hp : z i ≤ up d (J d) := hUp _ hj1 hj3 i hC
      have hnz : z i ≠ 0 := by
        rcases q.end_gap with h | h
        · exact ne_of_gt (h.trans_le (h0 i).1)
        · exact ne_of_lt (hp.trans_lt h)
      rw [if_neg hnz]
      exact abs_of_bounds (h0 i).1 hp q.end_lo q.end_up
    · have hW : w i = 1 := by
        simp only [w,ma,mb,mc,hA,hB,hC,and_false,if_false,one_mul]
      rw [hW]
      have hp : z i ≤ up d 2 := hUp 2 (by decide) (by decide) i (by omega)
      exact factor_le le_rfl (abs_of_bounds (h0 i).1 hp q.second_lo q.second_up)
  have hprod : (∏ i, if z i=0 then (1:ℝ) else |z i|) ≤ ∏ i, w i :=
    Finset.prod_le_prod (fun i _ => by split_ifs <;> positivity) (fun i _ => hw i)
  apply lt_of_le_of_lt hprod
  have hdif : 3*(d+1)-(d+1) = 2*(d+1) := by omega
  simpa only [w,Finset.prod_mul_distrib,Finset.prod_ite_mem_eq,Finset.prod_const,
    Fin.card_Iio,Fin.card_Ico,Fin.card_Ici,A,B,C,hdif] using q.product

end Sphere4Medium
end

-- Sphere4MediumFinal
section
open scoped BigOperators RealInnerProductSpace
namespace Sphere4Medium
open Sphere4Projection Sphere4Large WithLp
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

theorem integer_norm (T : Matrix ι ι ℤ)
    (hs : (T.map (Int.castRingHom ℝ)).IsHermitian) :
    1 ≤ ∏ i, if hs.eigenvalues₀ i=0 then (1 : ℝ) else |hs.eigenvalues₀ i| := by
  have he := integral_nonzero_product T hs.eigenvalues (by simpa using hs.charpoly_eq)
  let E : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _)
  rw [Finset.prod_filter] at he
  rw [← E.prod_comp] at he
  simpa [Matrix.IsHermitian.eigenvalues,E] using he

theorem h_pos {d : ℕ} (hd : 0 < d) : 0 < h d := by
  have hn : (0:ℝ) < N d := by unfold N; positivity
  rw [h_eq]; positivity

theorem h_form (d : ℕ) : h d = ((d:ℝ)+2)*((N d : ℝ)/d) := by
  rw [h_eq]; ring

theorem medium_tail {G : ι → ι → ℝ} {θ : ι → ℝ}
    (hd : 0 < d) (q : Numeric d) (hI : Identities (N d) d G)
    (hc : ∀ i j, C (N d) d G i j = Real.cos (θ i-θ j))
    (hcard : Fintype.card ι = N d)
    (p : ℕ) (v : ι → ℝ) :
    let T i j := H d G i j * (1/Real.sqrt (1-k d*Real.cos (θ i-θ j)) -
      ∑ m ∈ Finset.range p, Sphere4Binom.b m * (k d*Real.cos (θ i-θ j))^m)
    0 ≤ qEval T v ∧ qEval T v ≤
      h d * Sphere4Binom.b p * (k d)^p / (1-k d) * ∑ i, (v i)^2 := by
  let B i j := C (N d) d G i j
  have hn : (0:ℝ) < N d := by unfold N; positivity
  have hp (m : ℕ) : QBound (fun i j => H d G i j * (B i j)^m) (h d) := by
    rw [h_form]
    exact qbound_power hI (by exact_mod_cast hcard) hn (by exact_mod_cast hd) m
  have he := quad_tail (h_pos hd) q.k_pos.le q.k_lt
    Sphere4Binom.b Sphere4Binom.b_nonneg Sphere4Binom.b_antitone
    (fun i j => abs_le.mpr (hI.cBound i j)) (fun hx => Sphere4Binom.hasSum_b _ hx) hp p v
  simpa only [hc,qEval] using he

theorem no_phases_medium (hl : 15 ≤ d) (hu : d ≤ 62)
    (hcard : Fintype.card ι = N d)
    (X : ι → Fin d → ℝ) (θ : ι → ℝ)
    (hI : Identities (N d) d (fun i j => dot (X i) (X j)))
    (hθ : PhaseData (N d) d X θ) : False := by
  let G (i j : ι) := dot (X i) (X j)
  let q := certificate d hl hu
  let hs := shift_hermitian hI
  have hd : 0 < d := by omega
  have hb : QBound (H d G) (h d) := by
    rw [h_form]
    exact qbound_H hI (by unfold N; positivity) (by exact_mod_cast hd)
  have h0 : ∀ i, lo d ≤ hs.eigenvalues₀ i ∧ hs.eigenvalues₀ i ≤ top d := by
    refine all_bounds q hI hθ.gram hcard ?_
    intro v
    unfold weightedK
    simpa only [Finset.range_zero,Finset.sum_empty,sub_zero,
      Sphere4Binom.b_zero,pow_zero,mul_one] using medium_tail hd q hI hθ.gram hcard 0 v
  have hup (l : ℕ) (hp : 1 ≤ l) (hm : l ≤ 3) (i : Fin (Fintype.card ι))
      (hi : R d l ≤ i.val) : hs.eigenvalues₀ i ≤ up d l := by
    obtain ⟨L,hL⟩ := phase_kernel X θ l hp hm
    refine spectral_le_of_count (signMR d G) hs _ (R d l) ?_ i hi
    have he := spectral_count_above_features (signMR d G) hs L (up d l) (by
      intro v hv
      exact feature_bound q hI hθ.gram hb (h_pos hd) v hp hm (hL v hv)
        (medium_tail hd q hI hθ.gram hcard 5 v.ofLp).2)
    simpa [R] using he
  exact (not_lt_of_ge (integer_norm (signShift d G) hs))
    (product_lt_one hl hu hcard hs.eigenvalues₀ h0 hup)

theorem no_design_medium {d : ℕ} [DecidableEq (Fin d → ℝ)]
    (s : Finset (Fin d → ℝ)) (hl : 15 ≤ d) (hu : d ≤ 62)
    (hsize : s.card = d*(d+3)/2+2)
    (hNorm : ∀ x ∈ s, ∑ a, (x a)^2 = 1)
    (h1 : ∀ a, ∑ x ∈ s, x a = 0)
    (h2 : ∀ a b, ∑ x ∈ s, x a*x b = (s.card : ℝ)/d * delta a b)
    (h3 : ∀ a b c, ∑ x ∈ s, x a*x b*x c = 0)
    (h4 : ∀ a b c e, ∑ x ∈ s, x a*x b*x c*x e =
      (s.card : ℝ)/((d : ℝ)*(d+2)) * (delta a b*delta c e +
        delta a c*delta b e + delta a e*delta b c)) :
    False := by
  have hI := project_of_finset s (by omega) hsize hNorm h1 h2 h3 h4
  obtain ⟨θ,hθ⟩ := phase_of_finset s (by omega) hsize hNorm h1 h2 h3 h4
  have hc : s.card = N d := hsize
  rw [hc] at hI hθ
  exact no_phases_medium hl hu (ι := ↥s) (by simpa using hc) (fun x => x.val) θ hI hθ

end
end Sphere4Medium
end

-- Sphere4LargeNumerics
section
namespace Sphere4Large

set_option maxHeartbeats 3200000 in
theorem scalar_bounds (d : ℝ) (hd : 63 ≤ d) :
    let D := d+3
    let α := 4*(d+2)/d
    let k := α/D
    let a := Real.sqrt D / Real.sqrt (1-k)
    let h := (d+2)*((d*D/2+2)/d)
    let η := fun j : ℕ => h / Real.sqrt D *
      (if j=1 then 1/2 else if j=2 then 3/8 else 5/16) * k^j / (1-k)
    0 < a ∧
    0 < a^2-(D+4) ∧ a^2-(D+4) ≤ 27/D ∧
    (h / Real.sqrt D / Real.sqrt (1-k))^2 ≤ D^3/3 ∧
    η 1 ≤ 2*a ∧ 2*a*η 2 ≤ 8 ∧ η 2 ≤ 2*a ∧
    2*a*η 3 < a^2-(D+4) ∧ η 3 ≤ 2*a := by
  dsimp only
  let D := d+3
  let α := 4*(d+2)/d
  let k := α/D
  let s := Real.sqrt D
  let q := Real.sqrt (1-k)
  let a := s/q
  let h := (d+2)*((d*D/2+2)/d)
  have dp : 0 < d := by linarith
  have hD : 66 ≤ D := by dsimp [D]; linarith
  have dD : 0 < D := by linarith
  have hα : α = 4 + 8/d := by dsimp [α]; field_simp; ring
  have αp : 0 < α := by rw [hα]; positivity
  have αmax : α ≤ 29/7 := by
    rw [hα]
    have : (8:ℝ)/d ≤ 8/63 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd
    linarith
  have αmin : 4 ≤ α := by rw [hα]; exact le_add_of_nonneg_right (by positivity)
  have kp : 0 < k := div_pos αp dD
  have kmax : k ≤ 1/15 := by
    dsimp [k]
    apply (div_le_iff₀ dD).2
    linarith
  have pq : 0 < 1-k := by linarith
  have hpq := Real.sqrt_pos.2 pq
  have hs : s^2 = D := Real.sq_sqrt dD.le
  have hq : q^2 = 1-k := Real.sq_sqrt pq.le
  have sp : 0 < s := Real.sqrt_pos.2 dD
  have qp : 0 < q := hpq
  have qmin : 24/25 ≤ q := by
    by_contra! hh
    have he := mul_lt_mul_of_pos_right hh qp
    have hf := mul_lt_mul_of_pos_left hh (by norm_num : (0:ℝ) < 24/25)
    linarith only [hq,he,hf,kmax]
  have ap : 0 < a := div_pos sp qp
  have a2 : a^2 = D/(1-k) := by rw [show a=s/q by rfl, div_pow, hs, hq]
  have an : 66 ≤ a^2 := by
    rw [a2, le_div_iff₀ pq]
    linarith
  have hpos : 0 < h := by dsimp [h]; positivity
  have hmax : h ≤ D^2/2 := by
    dsimp [h]
    dsimp [D]
    field_simp
    nlinarith only [hd]
  have scale : k*D=α := div_mul_cancel₀ _ dD.ne'
  have δeq : (a^2-(D+4))*(D*(1-k)) = D*(α-4)+4*α := by
    have e0 : a^2 * (1-k)=D := by rw [a2,div_mul_cancel₀ _ pq.ne']
    linear_combination D * e0 + (D+4) * scale

  have δmin : 24 ≤ (a^2-(D+4))*(D*(1-k)) := by
    rw [δeq,hα]
    have ht : 8 ≤ D*(8/d) := by rw [← mul_div_assoc,le_div_iff₀ dp]; dsimp [D]; linarith only
    have ht' : 0 ≤ (8:ℝ)/d := by positivity
    linarith only [ht,ht']
  have δp : 0 < a^2-(D+4) := by
    by_contra! hh
    have := mul_nonpos_of_nonpos_of_nonneg hh (mul_nonneg dD.le pq.le)
    linarith only [this,δmin]
  have δmax : a^2-(D+4) ≤ 27/D := by
    have hdscale : D*(α-4) ≤ (8*66/63 : ℝ) := by
      rw [hα,show 4 + 8/d - 4 = 8/d by ring, ← mul_div_assoc,div_le_iff₀ dp]
      dsimp [D]; linarith only [hd]
    have hij : (a^2-(D+4))*(D*(1-k)) ≤ 27*(1-k) := by
      rw [δeq]; linarith only [hdscale, αmax, kmax]
    rw [le_div_iff₀ dD]
    exact le_of_mul_le_mul_right (by simpa [mul_assoc] using hij) pq
  have hlead : (h / s / q)^2 ≤ D^3/3 := by
    rw [div_pow, div_pow, hs, hq, div_le_iff₀ pq, div_le_iff₀ dD]
    have hx := pow_le_pow_left₀ hpos.le hmax 2
    have hy := mul_le_mul_of_nonneg_left (show (14:ℝ)/15 ≤ 1-k by linarith)
      (by positivity : 0 ≤ D^4)
    linarith only [hx,hy,pow_nonneg dD.le 4]
  let η₁ := h/s*(1/2)*k/(1-k)
  let η₂ := h/s*(3/8)*k^2/(1-k)
  let η₃ := h/s*(5/16)*k^3/(1-k)
  have e₁ : (2*a*η₁)*(q*(1-k)) = h*k := by dsimp [a,η₁]; field_simp
  have e₂ : (2*a*η₂)*(q*(1-k)) = (3/4)*h*k^2 := by dsimp [a,η₂]; field_simp; ring
  have e₃ : (2*a*η₃)*(D*(q*(1-k))) = (5/8)*h*k^3*D := by
    dsimp [a,η₃]; field_simp; ring

  have hk2 := pow_le_pow_left₀ αp.le αmax 2
  have hk3 := pow_le_pow_left₀ αp.le αmax 3
  have pqq : 0 < q*(1-k) := mul_pos qp pq
  have hqq : (24/25)*(14/15) ≤ q*(1-k) := by
    exact mul_le_mul qmin (by linarith only [kmax]) (by norm_num) qp.le

  have h2max : 2*a*η₂ ≤ 8 := by
    apply le_of_mul_le_mul_right _ pqq
    rw [e₂]
    have hx := mul_le_mul_of_nonneg_right hmax (sq_nonneg k)
    have he : D^2*k^2=α^2 := by rw [← mul_pow, mul_comm,scale]
    linarith only [hx,he,hk2,hqq]
  have h3max : 2*a*η₃ < a^2-(D+4) := by
    apply lt_of_mul_lt_mul_right _ (mul_nonneg dD.le pqq.le)
    rw [e₃]
    have rr : (a^2-(D+4))*(D*(q*(1-k))) ≥ 24*q := by
      calc
        _ = ((a^2-(D+4))*(D*(1-k)))*q := by ring
        _ ≥ _ := mul_le_mul_of_nonneg_right δmin qp.le
    have hx := mul_le_mul_of_nonneg_right hmax (by positivity : 0 ≤ k^3*D)
    have he : D^3*k^3=α^3 := by rw [← mul_pow, mul_comm,scale]
    linarith only [hx,he,hk3,rr,qmin]
  have h1max : η₁ ≤ 2*a := by
    apply le_of_mul_le_mul_right _ (mul_pos (by positivity : 0 < 2*a) pqq)
    have hx := mul_le_mul_of_nonneg_right hmax kp.le
    have he : D^2*k=D*α := by rw [pow_two, mul_assoc,mul_comm D k,scale]
    have rhs : (2*a)*(2*a)*(q*(1-k)) = 4*D*q := by
      calc
        _ = 4*a^2*(q*(1-k)) := by ring
        _ = _ := by rw [a2]; field_simp
    have hp := mul_le_mul_of_nonneg_left αmax dD.le
    have hq' := mul_le_mul_of_nonneg_left qmin dD.le
    linarith only [hx,he,rhs,hp,hq',e₁,dD]
  have h2b : η₂ ≤ 2*a := by
    by_contra! ht; have := mul_lt_mul_of_pos_left ht (show 0 < 2*a by positivity); linarith only [this,h2max,an]
  have h3b : η₃ ≤ 2*a := by
    by_contra! ht; have := mul_lt_mul_of_pos_left ht (show 0 < 2*a by positivity); linarith only [this,h3max,an,hD]
  simp only [↓reduceIte, Nat.reduceEqDiff, pow_one]
  exact ⟨ap,δp,δmax,hlead,h1max,h2max,h2b,h3max,h3b⟩

end Sphere4Large
end

-- Sphere4High
section
open scoped BigOperators RealInnerProductSpace
namespace Sphere4Large

private noncomputable def B (D : ℝ) : ℝ := D^3 / 3 * (D+4)^2 * 64

private theorem B_pos {D : ℝ} (hD : 0 < D) : 0 < B D := by
  unfold B
  positivity

set_option maxHeartbeats 2000000 in
theorem numerical_product (D : ℕ) (hD : 66 ≤ D) :
    (B (D : ℝ))^2 * (27 / (D : ℝ))^(D-11) < 1 := by
  induction D, hD using Nat.le_induction with
  | base => norm_num [B]
  | succ D hD ih =>
    have hd : (66 : ℝ) ≤ D := by exact_mod_cast hD
    have hp : 0 < (D : ℝ) := by linarith
    have hn : D-10 = D-11+1 := by omega
    have hB : B ((D : ℝ)+1) ≤ (67/66 : ℝ)^5 * B D := by
      have h1 : (D : ℝ)+1 ≤ (67/66 : ℝ)*D := by linarith
      have h2 : (D : ℝ)+1+4 ≤ (67/66 : ℝ)*((D : ℝ)+4) := by linarith
      have h3 := pow_le_pow_left₀ (by positivity : 0 ≤ (D : ℝ)+1) h1 3
      have h4 := pow_le_pow_left₀ (by positivity : 0 ≤ (D : ℝ)+1+4) h2 2
      unfold B
      calc
        _ ≤ (((67/66 : ℝ)*D)^3 / 3 * ((67/66 : ℝ)*((D : ℝ)+4))^2 * 64) := by
          gcongr
        _ = _ := by ring
    have hr : 27 / ((D : ℝ)+1) ≤ 27 / (D : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) hp (by linarith)
    have hc : (67/66 : ℝ)^10 * (27 / ((D : ℝ)+1)) ≤ 1 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (D : ℝ)+1)]
      linarith [show (67/66 : ℝ)^10 * 27 ≤ 66 by norm_num]
    have hh := B_pos hp
    push_cast
    rw [hn, pow_succ (27 / ((D : ℝ)+1)) (D-11)]
    calc
      _ ≤ ((67/66 : ℝ)^5 * B D)^2 * (27/(D : ℝ))^(D-11) *
          (27/((D : ℝ)+1)) := by
        rw [← mul_assoc]
        gcongr
        exact (B_pos (by positivity : 0 < (D : ℝ)+1)).le
      _ = ((67/66 : ℝ)^10 * (27/((D : ℝ)+1))) *
          ((B D)^2 * (27/(D : ℝ))^(D-11)) := by ring
      _ ≤ (B D)^2 * (27/(D : ℝ))^(D-11) := by
        have hq : 0 ≤ (B D)^2 * (27/(D : ℝ))^(D-11) :=
          mul_nonneg (sq_nonneg _) (pow_nonneg (div_nonneg (by norm_num) hp.le) _)
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hc hq
      _ < 1 := ih

set_option maxHeartbeats 2000000 in
open Polynomial Matrix Unitary in
theorem square_shift_charpoly {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (hM : M.IsHermitian) (c : ℝ) :
    (M^2 - algebraMap ℝ (Matrix n n ℝ) c).charpoly =
      ∏ i, (X - C ((hM.eigenvalues i)^2-c)) := by
  let U := hM.eigenvectorUnitary
  let φ := Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) U
  have hdiag : M = φ (diagonal hM.eigenvalues) := by
    simpa [φ,U,Function.comp_def] using hM.spectral_theorem
  have hfun : M^2 - algebraMap ℝ (Matrix n n ℝ) c =
      φ (diagonal fun i => (hM.eigenvalues i)^2-c) := by
    conv_lhs => rw [hdiag, ← map_pow]
    rw [← φ.toAlgEquiv.commutes c]
    change φ.toAlgEquiv _ - φ.toAlgEquiv _ = φ.toAlgEquiv _
    rw [← map_sub]
    congr 1
    ext i j
    by_cases hij : i=j
    · subst j
      simp [pow_two,diagonal_mul_diagonal,algebraMap_matrix_apply]
    · simp [pow_two,diagonal_mul_diagonal,hij,algebraMap_matrix_apply]
  rw [hfun]
  change (conjStarAlgAut ℝ _ U _).charpoly = _
  rw [conjStarAlgAut_apply, charpoly_mul_comm, ← mul_assoc]
  simp [charpoly_diagonal]

private noncomputable def factor (s : ℝ) := if s = 0 then 1 else |s|

private theorem factor_nonneg (s : ℝ) : 0 ≤ factor s := by
  unfold factor
  split <;> positivity

private theorem factor_le {s C : ℝ} (hC : 1 ≤ C) (h : |s| ≤ C) : factor s ≤ C := by
  unfold factor
  split <;> assumption

set_option maxHeartbeats 2000000 in
private theorem prod_four {r t : ℕ} {C₀ C₁ C₂ C₃ : ℝ} (f : Fin (r+(2*r+(2*r+t))) → ℝ)
    (h0 : ∀ i, 0 ≤ f i)
    (h1 : ∀ i, i.val < r → f i ≤ C₀)
    (h2 : ∀ i, r ≤ i.val → i.val < r+2*r → f i ≤ C₁)
    (h3 : ∀ i, r+2*r ≤ i.val → i.val < r+2*r+2*r → f i ≤ C₂)
    (h4 : ∀ i, r+2*r+2*r ≤ i.val → f i ≤ C₃)
    (hC0 : 0 ≤ C₀) (hC1 : 0 ≤ C₁) (hC2 : 0 ≤ C₂) (_hC3 : 0 ≤ C₃) :
    (∏ i, f i) ≤ C₀^r * (C₁^(2*r) * (C₂^(2*r) * C₃^t)) := by
  rw [Fin.prod_univ_add, Fin.prod_univ_add, Fin.prod_univ_add]
  simp only [← Fin.prod_const]
  have hx (n : ℕ) (g : Fin n → Fin (r+(2*r+(2*r+t)))) :
      0 ≤ ∏ i, f (g i) := Finset.prod_nonneg (fun _ _ => h0 _)
  have hy (n : ℕ) (g : Fin n → Fin (r+(2*r+(2*r+t)))) (C : ℝ)
      (hg : ∀ i, f (g i) ≤ C) : (∏ i, f (g i)) ≤ ∏ _i : Fin n, C :=
    Finset.prod_le_prod (fun _ _ => h0 _) (fun i _ => hg i)
  refine mul_le_mul (hy _ _ _ (fun i => h1 _ i.isLt)) ?_ ?_ ?_
  · refine mul_le_mul (hy _ _ _ (fun i => h2 _ (by simp) (by
      simp only [Fin.val_natAdd,Fin.val_castAdd]; omega))) ?_ ?_ ?_
    · refine mul_le_mul (hy _ _ _ (fun i => h3 _ (by
        simp only [Fin.val_natAdd,Fin.val_castAdd]; omega) (by
        simp only [Fin.val_natAdd,Fin.val_castAdd]; omega))) (hy _ _ _ (fun i => h4 _ (by
        simp only [Fin.val_natAdd]; omega))) (hx _ _) (Finset.prod_nonneg (fun _ _ => hC2))
    · exact mul_nonneg (hx _ _) (hx _ _)
    · exact Finset.prod_nonneg (fun _ _ => hC1)
  · exact mul_nonneg (hx _ _) (mul_nonneg (hx _ _) (hx _ _))
  · exact Finset.prod_nonneg (fun _ _ => hC0)

set_option maxHeartbeats 2000000 in
private theorem arithmetic_contradiction {D r t : ℕ} (hD : 66 ≤ D)
    (hr : 0 < r) (ht : r*(D-11) ≤ 2*t)
    (h : 1 ≤ ((D : ℝ)^3/3)^r * (((D : ℝ)+4)^(2*r) * ((8 : ℝ)^(2*r) * (27/(D : ℝ))^t))) :
    False := by
  have hp : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have h1 : 27/(D : ℝ) ≤ 1 := by
    rw [div_le_one hp]
    exact_mod_cast (show 27 ≤ D by omega)
  have h0 : 0 ≤ 27/(D : ℝ) := by positivity
  have hA : 1 ≤ (B D)^r * (27/(D : ℝ))^t := by
    convert h using 1
    have h64 : (64 : ℝ) = 8^2 := by norm_num
    simp only [B, h64, ← pow_mul, mul_comm 2 r, mul_pow]
    ring
  have hsq : 1 ≤ ((B D)^r * (27/(D : ℝ))^t)^2 := by
    simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hA 2
  have hb := numerical_product D hD
  have hsmall : ((B D)^2 * (27/(D : ℝ))^(D-11))^r < 1 := by
    have hn : 0 ≤ (B D)^2 * (27/(D : ℝ))^(D-11) :=
      mul_nonneg (sq_nonneg _) (pow_nonneg h0 _)
    simpa using pow_lt_pow_left₀ hb hn (Nat.ne_of_gt hr)
  apply (not_lt_of_ge hsq)
  calc
    _ = (B D)^(r*2) * (27/(D : ℝ))^(t*2) := by rw [mul_pow, pow_mul, pow_mul]
    _ ≤ (B D)^(r*2) * (27/(D : ℝ))^(r*(D-11)) := by
      refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h0 h1 (by omega)) ?_
      exact pow_nonneg (B_pos hp).le _
    _ = ((B D)^2 * (27/(D : ℝ))^(D-11))^r := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 r, mul_comm (D-11) r]
    _ < 1 := hsmall

set_option maxHeartbeats 2000000 in
private theorem spectral_product_contradiction {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℤ) (hs : (S.map (Int.castRingHom ℝ)).IsHermitian)
    (D r t : ℕ) (hD : 66 ≤ D) (hr : 0 < r)
    (hN : Fintype.card ι = r+(2*r+(2*r+t))) (ht : r*(D-11) ≤ 2*t)
    (bounds : ∀ i : Fin (Fintype.card ι),
      let z := (hs.eigenvalues₀ i)^2-((D : ℝ)+4)
      (i.val < r → |z| ≤ (D : ℝ)^3/3) ∧
      (r ≤ i.val → i.val < 3*r → |z| ≤ (D : ℝ)+4) ∧
      (3*r ≤ i.val → i.val < 5*r → |z| ≤ 8) ∧
      (5*r ≤ i.val → 0 < z ∧ z ≤ 27/(D : ℝ))) :
    False := by
  classical
  let T := S^2 - algebraMap ℤ (Matrix ι ι ℤ) ((D : ℤ)+4)
  let z i := (hs.eigenvalues i)^2-((D : ℝ)+4)
  have hp : (T.map (Int.castRingHom ℝ)).charpoly =
      ∏ i, (Polynomial.X - Polynomial.C (z i)) := by
    have hMap : T.map (Int.castRingHom ℝ) = (S.map (Int.castRingHom ℝ))^2 -
        algebraMap ℝ (Matrix ι ι ℝ) ((D : ℝ)+4) := by
      change (Int.castRingHom ℝ).mapMatrix T = _
      simp only [T, map_sub, map_pow]
      congr 1
      ext i j
      change ((algebraMap ℤ (Matrix ι ι ℤ) ((D : ℤ)+4) i j : ℤ) : ℝ) = _
      by_cases hij : i=j <;> simp only [Matrix.algebraMap_matrix_apply, hij, if_true, if_false,
        Algebra.algebraMap_self, RingHom.id_apply, Int.cast_add, Int.cast_natCast, Int.cast_ofNat, Int.cast_zero]
    rw [hMap]
    exact square_shift_charpoly _ hs _
  have hl := integral_nonzero_product T z hp
  have hf : (∏ i, factor (z i)) = ∏ i ∈ Finset.univ.filter (fun i => z i ≠ 0), |z i| := by
    unfold factor
    simpa [factor] using
      (Finset.prod_ite (s := (Finset.univ : Finset ι)) (p := fun i => z i = 0)
        (fun _ => (1:ℝ)) (fun i => |z i|))
  have hD' : (66 : ℝ) ≤ D := by exact_mod_cast hD
  let e : Fin (r+(2*r+(2*r+t))) ≃ ι :=
    (Fin.castOrderIso hN.symm).toEquiv.trans (Fintype.equivOfCardEq (Fintype.card_fin _))
  let zs (i : Fin (r+(2*r+(2*r+t)))) := (hs.eigenvalues₀ (Fin.cast hN.symm i))^2 - ((D : ℝ)+4)
  have he (i : Fin (r+(2*r+(2*r+t)))) : z (e i) = zs i := by
    simp [z, zs, e, Matrix.IsHermitian.eigenvalues]
  have hh : 1 ≤ ∏ i, factor (zs i) := by
    simpa only [← he, e.prod_comp (fun i => factor (z i)), hf] using hl
  refine arithmetic_contradiction hD hr ht (hh.trans ?_)
  apply prod_four (fun i => factor (zs i)) (fun _ => factor_nonneg _)
  · intro i hi
    apply factor_le
    · have hD3 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 66) hD' 3
      linarith
    · exact (bounds (Fin.cast hN.symm i)).1 hi
  · intro i hi hj
    apply factor_le (by linarith)
    exact (bounds (Fin.cast hN.symm i)).2.1 hi (by simpa [Fin.val_cast] using (show i.val < 3*r by omega))
  · intro i hi hj
    apply factor_le (by norm_num)
    exact (bounds (Fin.cast hN.symm i)).2.2.1 (by simpa [Fin.val_cast] using (show 3*r ≤ i.val by omega))
      (by simpa [Fin.val_cast] using (show i.val < 5*r by omega))
  · intro i hi
    have h := (bounds (Fin.cast hN.symm i)).2.2.2 (by simpa [Fin.val_cast] using (show 5*r ≤ i.val by omega))
    have hs : 0 < zs i := h.1
    have hu : zs i ≤ _ := h.2
    simpa only [factor, if_neg hs.ne', abs_of_pos hs] using hu
  · have hp : 0 ≤ (D : ℝ) := by positivity
    positivity
  · linarith
  · norm_num
  · positivity

set_option maxHeartbeats 2000000 in
open Sphere4Projection WithLp in
theorem spectral_form {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ} {n : ℝ}
    {G : ι → ι → ℝ} (hI : Identities n (d:ℝ) G) (hcard : (Fintype.card ι : ℝ) = n)
    (hn : 0 < n) (hd : 0 < d)
    (hk : 4*((d:ℝ)+2)/(d:ℝ)/((d:ℝ)+3) < 1)
    (hfeat : ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
      ∃ L : EuclideanSpace ℝ ι →ₗ[ℝ] ((Fin (2*j-1) × Fin (d+1)) → ℝ),
      ∀ v ∈ LinearMap.ker L, ∀ m < j, ∀ i,
        appK (fun i l => H (d:ℝ) G i l * (C n (d:ℝ) G i l)^m) (ofLp v) i = 0) :
    let D := (d:ℝ)+3
    let k := 4*((d:ℝ)+2)/(d:ℝ)/D
    let a := Real.sqrt D / Real.sqrt (1-k)
    let h := ((d:ℝ)+2)*(n/(d:ℝ))
    ∃ (S : Matrix ι ι ℤ) (hs : (S.map (Int.castRingHom ℝ)).IsHermitian),
      (∀ i, -a ≤ hs.eigenvalues₀ i ∧
          hs.eigenvalues₀ i ≤ -a + h/Real.sqrt D/Real.sqrt (1-k)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ i : Fin (Fintype.card ι),
        (2*j-1)*(d+1) ≤ i.val →
        hs.eigenvalues₀ i ≤ -a + h/Real.sqrt D*Sphere4Binom.b j*k^j/(1-k)) := by
  classical
  dsimp only
  let D := (d:ℝ)+3
  let k := 4*((d:ℝ)+2)/(d:ℝ)/D
  let a := Real.sqrt D / Real.sqrt (1-k)
  let h := ((d:ℝ)+2)*(n/(d:ℝ))
  have dp : 0 < (d:ℝ) := by exact_mod_cast hd
  have sD : 0 < Real.sqrt D := Real.sqrt_pos.2 (by dsimp [D]; positivity)
  have kp : 0 ≤ k := by dsimp [k,D]; positivity
  have qh : 0 < h := by dsimp [h]; positivity
  let S : Matrix ι ι ℤ := Matrix.of fun i j =>
    if i=j then 0 else if 0 < H (d:ℝ) G i j then 1 else -1
  let M := S.map (Int.castRingHom ℝ)
  have hs : M.IsHermitian := by
    ext i j
    simp [Matrix.conjTranspose_apply,M,S,hI.hSymm j i,eq_comm]
  let F (i j : ι) := H (d:ℝ) G i j / Real.sqrt (1-k*C n (d:ℝ) G i j)
  have hEntry (i j : ι) : M i j = F i j / Real.sqrt D - (if i=j then a else 0) := by
    by_cases hij : i=j
    · subst j
      simp only [M,S,Matrix.map_apply,Matrix.of_apply,↓reduceIte, map_zero, F,a,hI.hDiag,hI.cDiag,
        mul_one]
      change 0 = D / Real.sqrt (1-k) / Real.sqrt D - Real.sqrt D / Real.sqrt (1-k)
      have sq := Real.sq_sqrt (show 0 ≤ D by dsimp [D]; positivity)
      have hkq := Real.sqrt_pos.mpr (show 0 < 1-k from sub_pos.mpr hk)
      field_simp
      nlinarith only [sq]
    · have hp : 0 < 1-k*C n (d:ℝ) G i j := by
        have hj := mul_le_mul_of_nonneg_left (hI.cBound i j).2 kp
        rw [mul_one] at hj
        change k < 1 at hk
        linarith
      have e : (H (d:ℝ) G i j)^2 = (Real.sqrt D * Real.sqrt (1-k*C n (d:ℝ) G i j))^2 := by
        rw [mul_pow,Real.sq_sqrt (show 0 ≤ D by dsimp [D]; positivity),Real.sq_sqrt hp.le,
          hI.entrySq i j hij]
        dsimp [k,D]
        field_simp
      have sp : 0 < Real.sqrt D * Real.sqrt (1-k*C n (d:ℝ) G i j) :=
        mul_pos sD (Real.sqrt_pos.2 hp)
      have he := sq_eq_sq_iff_eq_or_eq_neg.mp e
      rcases he with he | he
      · have hh : 0 < H (d:ℝ) G i j := he ▸ sp
        simp only [M, S, Matrix.map_apply,Matrix.of_apply,if_neg hij,if_pos hh,map_one,F,sub_zero]
        rw [he]
        field_simp
      · have hh : ¬0 < H (d:ℝ) G i j := by linarith
        simp only [M,S,Matrix.map_apply,Matrix.of_apply,if_neg hij,if_neg hh,map_neg,map_one,F,sub_zero]
        rw [he]
        field_simp
  have hQ (w : EuclideanSpace ℝ ι) :
      ⟪w, Matrix.toEuclideanLin M w⟫ =
        (∑ i, w i * appK F (ofLp w) i) / Real.sqrt D - a * ⟪w,w⟫ := by
    have hh (i : ι) :
        M.mulVec w.ofLp i = appK F w.ofLp i / Real.sqrt D - a*w.ofLp i := by
      unfold Matrix.mulVec dotProduct
      simp only [hEntry,sub_mul,ite_mul,zero_mul,
        Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte]
      simp only [appK,Finset.sum_div, div_mul_eq_mul_div]
    simp only [PiLp.inner_apply,Real.inner_apply,Finset.sum_div,Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change w.ofLp i * (M.mulVec w.ofLp i) = _
    rw [hh]
    ring
  have hnorm (w : EuclideanSpace ℝ ι) : ⟪w,w⟫ = ∑ i, (w i)^2 := by
    exact Sphere4Medium.eu_sq w
  let Rj (p : ℕ) (i j : ι) := H (d:ℝ) G i j *
    (1/Real.sqrt (1-k*C n (d:ℝ) G i j) -
      ∑ m ∈ Finset.range p, Sphere4Binom.b m * (k*C n (d:ℝ) G i j)^m)
  have hTail (p : ℕ) (v : ι → ℝ) :
      0 ≤ ∑ i, v i*appK (Rj p) v i ∧
      (∑ i, v i*appK (Rj p) v i) ≤ h*Sphere4Binom.b p*k^p/(1-k) * ∑ i, (v i)^2 := by
    exact quad_tail qh kp hk Sphere4Binom.b Sphere4Binom.b_nonneg Sphere4Binom.b_antitone
      (fun i j => abs_le.mpr (hI.cBound i j)) (fun {x} hx => Sphere4Binom.hasSum_b x hx)
      (qbound_power hI hcard hn dp) p v
  have hZero : Rj 0 = F := by ext i j; simp [Rj,F,div_eq_mul_inv]
  have hFin (w : EuclideanSpace ℝ ι) :
      0 ≤ ∑ i, w i * appK F (ofLp w) i ∧
      (∑ i, w i * appK F (ofLp w) i) ≤ h / Real.sqrt (1-k) * ⟪w,w⟫ := by
    have hs₀ := hTail 0 (ofLp w)
    rw [hZero,Sphere4Binom.b_zero,pow_zero,mul_one,mul_one] at hs₀
    have hp : 0 < 1-k := by linarith
    have hfull := (Sphere4Binom.hasSum_b k (by rwa [abs_of_nonneg kp])).nonneg
      (fun m => mul_nonneg (Sphere4Binom.b_nonneg m) (pow_nonneg kp _))
    have hsum := Sphere4Binom.hasSum_b k (by rwa [abs_of_nonneg kp])
    have hterm (i j : ι) : |k*C n (d:ℝ) G i j| < 1 := by
      rw [abs_mul,abs_of_nonneg kp]
      exact (mul_le_mul_of_nonneg_left (abs_le.mpr (hI.cBound i j)) kp).trans_lt (by simpa using hk)
    have hfull' : HasSum (fun m : ℕ => Sphere4Binom.b m*k^m*
        ∑ i, w i*appK (fun i j => H (d:ℝ) G i j*(C n (d:ℝ) G i j)^m) (ofLp w) i)
        (∑ i, w i*appK F (ofLp w) i) := by
      have he (i j : ι) : HasSum (fun m => w i * (H (d:ℝ) G i j *
          (Sphere4Binom.b m * (k*C n (d:ℝ) G i j)^m) * w j)) (w i*(F i j*w j)) := by
        simpa only [F,div_eq_mul_inv,one_mul] using
          (((Sphere4Binom.hasSum_b _ (hterm i j)).mul_left (H (d:ℝ) G i j)).mul_right (w j)).mul_left (w i)
      have hs := hasSum_sum (s := Finset.univ) (fun i _ =>
        hasSum_sum (s := Finset.univ) (fun j _ => he i j))
      unfold appK
      simp only [Finset.mul_sum]
      refine hs.congr_fun ?_
      intro m
      simp only [mul_pow]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hCmp := ((hsum.mul_left (h * ⟪w,w⟫)).sub hfull').nonneg (fun m => by
      apply sub_nonneg.mpr
      have he := (qbound_power hI hcard hn dp m).upper qh (ofLp w)
      rw [hnorm] at *
      calc
        _ ≤ Sphere4Binom.b m*k^m*(h*∑ i, (w i)^2) :=
          mul_le_mul_of_nonneg_left he (mul_nonneg (Sphere4Binom.b_nonneg m) (pow_nonneg kp _))
        _ = _ := by ring)
    refine ⟨hs₀.1, ?_⟩
    calc
      _ ≤ (h * ⟪w,w⟫) * (1 / Real.sqrt (1-k)) := sub_nonneg.mp hCmp
      _ = _ := by ring
  refine ⟨S,hs,?_,?_⟩
  · intro i
    let E : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _)
    let w := hs.eigenvectorBasis (E i)
    have he : Matrix.toEuclideanLin M w = hs.eigenvalues₀ i • w := by
      ext j
      have hj := congrFun (hs.mulVec_eigenvectorBasis (E i)) j
      simpa [w,Matrix.IsHermitian.eigenvalues,E] using hj
    have h1 : ⟪w,w⟫ = 1 := by
      dsimp [w]
      simp
    have hh := hQ w
    rw [he,real_inner_smul_right,h1,mul_one] at hh
    have hff := hFin w
    rw [h1,mul_one] at hff
    have hp := div_nonneg hff.1 sD.le
    have hu := div_le_div_of_nonneg_right hff.2 sD.le
    constructor
    · linarith
    · rw [div_right_comm] at hu
      linarith
  · intro j hj1 hj3 i hi
    obtain ⟨L,hL⟩ := hfeat j hj1 hj3
    apply spectral_le_of_count M hs _ ((2*j-1)*(d+1)) _ i hi
    have hh := spectral_count_above_features M hs L (-a+h/Real.sqrt D*Sphere4Binom.b j*k^j/(1-k)) (by
      intro w hw
      have hEq : ∀ i, appK F (ofLp w) i = appK (Rj j) (ofLp w) i := by
        intro i
        have hf (l : ι) : F i l = Rj j i l +
            ∑ m ∈ Finset.range j, (Sphere4Binom.b m*k^m) *
            (H (d:ℝ) G i l*(C n (d:ℝ) G i l)^m) := by
          simp only [F,Rj,mul_pow,mul_sub,Finset.mul_sum]
          rw [show H (d:ℝ) G i l / Real.sqrt (1-k*C n (d:ℝ) G i l) =
            H (d:ℝ) G i l * (1/Real.sqrt (1-k*C n (d:ℝ) G i l)) by ring]
          symm
          rw [sub_add_eq_add_sub,sub_eq_iff_eq_add]
          congr 1
          apply Finset.sum_congr rfl
          intro m _
          ring
        simp only [appK,hf,add_mul,Finset.sum_add_distrib,Finset.sum_mul]
        rw [Finset.sum_comm]
        apply add_eq_left.mpr
        apply Finset.sum_eq_zero
        intro m hm
        rw [show (∑ l, Sphere4Binom.b m*k^m *
                (H (d:ℝ) G i l*(C n (d:ℝ) G i l)^m)*w l) =
             (Sphere4Binom.b m*k^m)*(∑ l, H (d:ℝ) G i l*(C n (d:ℝ) G i l)^m*w l) by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro l _
              ring]
        rw [show (∑ l, H (d:ℝ) G i l*(C n (d:ℝ) G i l)^m*w l) = 0 from
          hL w hw m (Finset.mem_range.mp hm) i, mul_zero]
      rw [hQ,hnorm]
      simp only [hEq]
      have hv := div_le_div_of_nonneg_right (hTail j (ofLp w)).2 sD.le
      calc
        _ ≤ (h*Sphere4Binom.b j*k^j/(1-k)*∑ i, (w i)^2)/Real.sqrt D - a*(∑ i, (w i)^2) :=
          sub_le_sub hv (le_refl _)
        _ = _ := by ring)
    simpa using hh

set_option maxHeartbeats 2000000 in
private theorem four_slots {D a e x : ℝ} {η : ℕ → ℝ} {r i : ℕ}
    (hD : 66 ≤ D)
    (ha : 0 < a)
    (hpos : 0 < a^2-(D+4)) (hgap : a^2-(D+4) ≤ 27/D)
    (hbig : e^2 ≤ D^3/3)
    (hs₁ : η 1 ≤ 2*a)
    (hs₂ : 2*a*η 2 ≤ 8)
    (hs₂' : η 2 ≤ 2*a)
    (hs₃ : 2*a*η 3 < a^2-(D+4))
    (hs₃' : η 3 ≤ 2*a)
    (hx : -a ≤ x ∧ x ≤ -a+e)
    (hm : ∀ j : ℕ, 1 ≤ j → j ≤ 3 → (2*j-1)*r ≤ i → x ≤ -a+η j) :
    let z := x^2-(D+4)
    (i < r → |z| ≤ D^3/3) ∧
    (r ≤ i → i < 3*r → |z| ≤ D+4) ∧
    (3*r ≤ i → i < 5*r → |z| ≤ 8) ∧
    (5*r ≤ i → 0 < z ∧ z ≤ 27/D) := by
  have hb : 27/D ≤ 1 := by rw [div_le_iff₀ (by linarith : 0 < D)]; linarith
  have mx (h : x ≤ a) : x^2 ≤ a^2 := by
    have l := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ a+x by linarith only [hx.1])
    linarith only [l]
  have mn (t : ℝ) (h : x ≤ -a+t) : a^2-2*a*t ≤ x^2 := by
    have l := mul_le_mul_of_nonneg_left h ha.le
    linarith only [l,sq_nonneg (a+x)]
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · intro _
    have hD3 : D+4 ≤ D^3/3 := by
      have hd' : 0 < D := by linarith
      have h₂ : D^2 ≥ 66*D := by nlinarith only [mul_le_mul_of_nonneg_right hD hd'.le]
      have h₃ := mul_le_mul_of_nonneg_left h₂ hd'.le
      linarith only [hD,h₂,h₃]
    rw [abs_le]
    refine ⟨by linarith only [sq_nonneg x,hD3],?_⟩
    by_cases hc : x ≤ a
    · linarith only [mx hc,hgap,hb,hD,hD3]
    · have hp : 0 ≤ x := by linarith
      have hf := pow_le_pow_left₀ hp (show x ≤ e by linarith only [hx.2,ha]) 2
      linarith only [hbig,hD,hf]
  · intro h _
    have h1 := hm 1 (by decide) (by decide) (by simpa using h)
    have h' := mx (by linarith only [h1,hs₁])
    rw [abs_le]
    constructor <;> linarith only [sq_nonneg x,hD,hgap,h',hb]
  · intro h _
    have h2 := hm 2 (by decide) (by decide) h
    have h' := mx (by linarith only [h2,hs₂'])
    rw [abs_le]
    constructor <;> linarith only [mn _ h2,hD,hgap,h',hb,hs₂,hpos]
  · intro h
    have h3 := hm 3 (by decide) (by decide) h
    have h' := mx (by linarith only [h3,hs₃'])
    constructor <;> linarith only [mn _ h3,hgap,h',hs₃]

set_option maxHeartbeats 2000000 in
open Sphere4Projection WithLp in
theorem no_design_high {d : ℕ} [DecidableEq (Fin d → ℝ)]
    (s : Finset (Fin d → ℝ)) (hl : 63 ≤ d)
    (hsize : s.card = d*(d+3)/2+2)
    (hNorm : ∀ x ∈ s, ∑ a, (x a)^2 = 1)
    (h1 : ∀ a, ∑ x ∈ s, x a = 0)
    (h2 : ∀ a b, ∑ x ∈ s, x a*x b = (s.card : ℝ)/d * delta a b)
    (h3 : ∀ a b c, ∑ x ∈ s, x a*x b*x c = 0)
    (h4 : ∀ a b c e, ∑ x ∈ s, x a*x b*x c*x e =
      (s.card : ℝ)/((d : ℝ)*(d+2)) * (delta a b*delta c e +
        delta a c*delta b e + delta a e*delta b c)) :
    False := by
  have hI := project_of_finset s (by omega) hsize hNorm h1 h2 h3 h4
  obtain ⟨θ,hθ⟩ := phase_of_finset s (by omega) hsize hNorm h1 h2 h3 h4
  have ev : d*(d+3)%2 = 0 := by
    rw [Nat.mul_mod, Nat.add_mod]
    rcases (show d%2 = 0 ∨ d%2 = 1 by omega) with h|h <;> simp [h]
  have hs2 : 2*s.card = d*(d+3)+4 := by omega
  have hn : (s.card : ℝ) = (d:ℝ)*(d+3)/2+2 := by
    have h' : 2*(s.card:ℝ)=(d:ℝ)*(d+3)+4 := by exact_mod_cast hs2
    linarith only [h']
  have dp : (63:ℝ) ≤ d := by exact_mod_cast hl
  have hy : (0:ℝ) < d := by linarith
  have hk : 4*((d:ℝ)+2)/(d:ℝ)/((d:ℝ)+3) < 1 := by
    rw [div_lt_iff₀ (by positivity : (0:ℝ)<d+3),div_lt_iff₀ hy]
    nlinarith only [dp]
  obtain ⟨S,hs,hbig,hrest⟩ := spectral_form hI (by simp) (by rw [hn]; positivity)
    (show 0<d by omega) hk (by
      intro j hj1 hj3
      obtain ⟨L,hL⟩ := phase_kernel (fun x : ↥s => x.val) θ j hj1 hj3
      refine ⟨L,?_⟩
      intro v hv m hm i
      simpa only [hθ.gram] using hL v hv m hm i)
  have hi : (d+1)*(d+3-11)+(d+1)*11 = (d+1)*(d+3) := by
    rw [← Nat.mul_add,Nat.sub_add_cancel (by omega)]
  rw [Nat.add_mul d 1 (d+3), Nat.one_mul] at hi
  let T := s.card - 5*(d+1)
  apply spectral_product_contradiction S hs (d+3) (d+1) T (by omega) (by omega)
  · simp only [Fintype.card_coe,T]
    omega
  · unfold T
    omega
  · intro i
    have hh := hbig i
    rw [hn] at hh
    obtain ⟨ha,hp,hg,hu,h1',h2',h2'',h3',h3''⟩ := scalar_bounds d dp
    have hD : (((d+3:ℕ):ℝ)) = (d:ℝ)+3 := by norm_num
    rw [hD]
    let k := 4*((d:ℝ)+2)/d/(d+3)
    let D := (d:ℝ)+3
    let h := ((d:ℝ)+2)*(((d:ℝ)*D/2+2)/d)
    let η := fun j : ℕ => h / Real.sqrt D *
      (if j=1 then 1/2 else if j=2 then 3/8 else 5/16) * k^j / (1-k)
    refine four_slots (η:=η) (i:=i.val) (r:=d+1) (by linarith) ha hp hg hu h1' h2'
      h2'' h3' h3'' hh ?_
    intro j hj1 hj3 ht
    have ht' := hrest j hj1 hj3 i ht
    rw [hn] at ht'
    interval_cases j <;> simpa only [η,k,D,h,Sphere4Binom.b_one,Sphere4Binom.b_two,
      Sphere4Binom.b_three,↓reduceIte,show ¬(2:ℕ)=1 by decide, show ¬(3:ℕ)=1 by decide,
      show ¬(3:ℕ)=2 by decide] using ht'

end Sphere4Large
end

-- Sphere4Low
section
open scoped BigOperators

namespace Sphere4Low

theorem impossible_regular_29_11 (A : Fin 29 → Fin 29 → ℕ)
    (symm : ∀ i j, A i j = A j i) (diag : ∀ i, A i i = 0)
    (h : ∀ i, ∑ j, A i j = 11) : False := by
  classical
  let B (i j : Fin 29) := if i < j then A i j else 0
  have split (i j : Fin 29) : A i j = B i j + B j i := by
    rcases lt_trichotomy i j with hij | hEq | hji
    · simp [B, hij, not_lt_of_ge hij.le]
    · subst j
      simp [B, diag]
    · simp [B, hji, not_lt_of_ge hji.le, symm i j]
  have hs : (∑ i, ∑ j, A i j) = 2 * (∑ i, ∑ j, B i j) := by
    calc
      _ = ∑ i, ∑ j, (B i j + B j i) := by simp only [split]
      _ = _ := by
        simp only [Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun i j => B j i), two_mul]
  have ht : (∑ i, ∑ j, A i j) = 319 := by simp [h]
  rw [ht] at hs
  omega

set_option maxHeartbeats 2000000 in
private theorem pow6_0_0 (t : ℝ) (hl : -1 ≤ t) (hr : t ≤ 1) :
    0 ≤ ((38187 / 100000 : ℝ) + (11773 / 100000 : ℝ) * t)^2 * (9 - (16 / 3 : ℝ) * t) - (1 + (-59 / 400 : ℝ) + (-2167 / 100000 : ℝ) * t + (12453 / 100000 : ℝ) * t^2)^2 := by
  have h₁ : 0 ≤ t - (-1 : ℝ) := by linarith only [hl]
  have h₂ : 0 ≤ (1 : ℝ) - t := by linarith only [hr]
  calc
    0 ≤ (2469479/15000000000 : ℝ)*(t-(-1 : ℝ))^0*((1 : ℝ)-t)^4 + (3995141659/30000000000 : ℝ)*(t-(-1 : ℝ))^1*((1 : ℝ)-t)^3 + (711897569/2500000000 : ℝ)*(t-(-1 : ℝ))^2*((1 : ℝ)-t)^2 + (2511232243/15000000000 : ℝ)*(t-(-1 : ℝ))^3*((1 : ℝ)-t)^1 + (1166183/7500000000 : ℝ)*(t-(-1 : ℝ))^4*((1 : ℝ)-t)^0 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 2000000 in
private theorem pow6_0_1 (t : ℝ) (hl : -1 ≤ t) (hr : t ≤ 1) :
    0 ≤ (1 - (-59 / 400 : ℝ) - (-2167 / 100000 : ℝ) * t - (12453 / 100000 : ℝ) * t^2)^2 - ((38187 / 100000 : ℝ) + (11773 / 100000 : ℝ) * t)^2 * (9 - (16 / 3 : ℝ) * t) := by
  by_cases hup : t ≤ (-1/4 : ℝ)
  · have h₁ : 0 ≤ t - (-1 : ℝ) := by linarith only [hl]
    have h₂ : 0 ≤ (-1/4 : ℝ) - t := by linarith only [hup]
    calc
      0 ≤ (19244168/2373046875 : ℝ)*(t-(-1 : ℝ))^0*((-1/4 : ℝ)-t)^4 + (410645863/4746093750 : ℝ)*(t-(-1 : ℝ))^1*((-1/4 : ℝ)-t)^3 + (1700714731/12656250000 : ℝ)*(t-(-1 : ℝ))^2*((-1/4 : ℝ)-t)^2 + (15273332083/303750000000 : ℝ)*(t-(-1 : ℝ))^3*((-1/4 : ℝ)-t)^1 + (23877843923/2430000000000 : ℝ)*(t-(-1 : ℝ))^4*((-1/4 : ℝ)-t)^0 := by positivity
      _ = _ := by ring
  · have hleft : (-1/4 : ℝ) < t := lt_of_not_ge hup
    have h₁ : 0 ≤ t - (-1/4 : ℝ) := by linarith only [hleft]
    have h₂ : 0 ≤ (1 : ℝ) - t := by linarith only [hr]
    calc
      0 ≤ (23877843923/18750000000000 : ℝ)*(t-(-1/4 : ℝ))^0*((1 : ℝ)-t)^4 + (6381571759/2343750000000 : ℝ)*(t-(-1/4 : ℝ))^1*((1 : ℝ)-t)^3 + (772605317/48828125000 : ℝ)*(t-(-1/4 : ℝ))^2*((1 : ℝ)-t)^2 + (1299775393/18310546875 : ℝ)*(t-(-1/4 : ℝ))^3*((1 : ℝ)-t)^1 + (1320541072/18310546875 : ℝ)*(t-(-1/4 : ℝ))^4*((1 : ℝ)-t)^0 := by positivity
      _ = _ := by ring

set_option maxHeartbeats 2000000 in
private theorem pow6_0_2 (t : ℝ) (hl : -1 ≤ t) (hr : t ≤ 1) :
    0 ≤ -(-59 / 400 : ℝ) - (-2167 / 100000 : ℝ) * t - (12453 / 100000 : ℝ) * t^2 := by
  have h₁ : 0 ≤ t - (-1 : ℝ) := by linarith only [hl]
  have h₂ : 0 ≤ (1 : ℝ) - t := by linarith only [hr]
  calc
    0 ≤ (13/40000 : ℝ)*(t-(-1 : ℝ))^0*((1 : ℝ)-t)^2 + (27203/200000 : ℝ)*(t-(-1 : ℝ))^1*((1 : ℝ)-t)^1 + (279/25000 : ℝ)*(t-(-1 : ℝ))^2*((1 : ℝ)-t)^0 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 2000000 in
private theorem pow6_0_3 (t : ℝ) (hl : -1 ≤ t) (hr : t ≤ 1) :
    0 ≤ (1 + (-59 / 400 : ℝ) + (-2167 / 100000 : ℝ) * t + (12453 / 100000 : ℝ) * t^2) := by
  have h₁ : 0 ≤ t - (-1 : ℝ) := by linarith only [hl]
  have h₂ : 0 ≤ (1 : ℝ) - t := by linarith only [hr]
  calc
    0 ≤ (9987/40000 : ℝ)*(t-(-1 : ℝ))^0*((1 : ℝ)-t)^2 + (72797/200000 : ℝ)*(t-(-1 : ℝ))^1*((1 : ℝ)-t)^1 + (5971/25000 : ℝ)*(t-(-1 : ℝ))^2*((1 : ℝ)-t)^0 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 2000000 in
private theorem pow6_0_4 (t : ℝ) (hl : -1 ≤ t) (hr : t ≤ 1) :
    0 ≤ ((38187 / 100000 : ℝ) + (11773 / 100000 : ℝ) * t) := by
  have h₁ : 0 ≤ t - (-1 : ℝ) := by linarith only [hl]
  have h₂ : 0 ≤ (1 : ℝ) - t := by linarith only [hr]
  calc
    0 ≤ (13207/100000 : ℝ)*(t-(-1 : ℝ))^0*((1 : ℝ)-t)^1 + (1249/5000 : ℝ)*(t-(-1 : ℝ))^1*((1 : ℝ)-t)^0 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 2000000 in
private theorem pow6_1_0 (t : ℝ) (hl : -1 ≤ t) (hr : t ≤ 1) :
    0 ≤ ((-8379 / 25000 : ℝ) + (-4733 / 50000 : ℝ) * t)^2 * (9 - (16 / 3 : ℝ) * t) - (1 + (-1 / 100 : ℝ) + (-4253 / 100000 : ℝ) * t + (-393 / 3125 : ℝ) * t^2)^2 := by
  by_cases hup : t ≤ (-3/4 : ℝ)
  · have h₁ : 0 ≤ t - (-1 : ℝ) := by linarith only [hl]
    have h₂ : 0 ≤ (-3/4 : ℝ) - t := by linarith only [hup]
    calc
      0 ≤ (204352513/117187500 : ℝ)*(t-(-1 : ℝ))^0*((-3/4 : ℝ)-t)^4 + (222337627/46875000 : ℝ)*(t-(-1 : ℝ))^1*((-3/4 : ℝ)-t)^3 + (3054160403/625000000 : ℝ)*(t-(-1 : ℝ))^2*((-3/4 : ℝ)-t)^2 + (793137687/312500000 : ℝ)*(t-(-1 : ℝ))^3*((-3/4 : ℝ)-t)^1 + (396851859/625000000 : ℝ)*(t-(-1 : ℝ))^4*((-3/4 : ℝ)-t)^0 := by positivity
      _ = _ := by ring
  · have hleft : (-3/4 : ℝ) < t := lt_of_not_ge hup
    have h₁ : 0 ≤ t - (-3/4 : ℝ) := by linarith only [hleft]
    have h₂ : 0 ≤ (1 : ℝ) - t := by linarith only [hr]
    calc
      0 ≤ (396851859/1500625000000 : ℝ)*(t-(-3/4 : ℝ))^0*((1 : ℝ)-t)^4 + (159533187/150062500000 : ℝ)*(t-(-3/4 : ℝ))^1*((1 : ℝ)-t)^3 + (35550710771/1500625000000 : ℝ)*(t-(-3/4 : ℝ))^2*((1 : ℝ)-t)^2 + (21913567393/562734375000 : ℝ)*(t-(-3/4 : ℝ))^3*((1 : ℝ)-t)^1 + (65755841/281367187500 : ℝ)*(t-(-3/4 : ℝ))^4*((1 : ℝ)-t)^0 := by positivity
      _ = _ := by ring

set_option maxHeartbeats 2000000 in
private theorem pow6_1_1 (t : ℝ) (hl : -1 ≤ t) (hr : t ≤ 1) :
    0 ≤ (1 - (-1 / 100 : ℝ) - (-4253 / 100000 : ℝ) * t - (-393 / 3125 : ℝ) * t^2)^2 - ((-8379 / 25000 : ℝ) + (-4733 / 50000 : ℝ) * t)^2 * (9 - (16 / 3 : ℝ) * t) := by
  by_cases hup : t ≤ (-1/4 : ℝ)
  · have h₁ : 0 ≤ t - (-1 : ℝ) := by linarith only [hl]
    have h₂ : 0 ≤ (-1/4 : ℝ) - t := by linarith only [hup]
    calc
      0 ≤ (10983247487/9492187500 : ℝ)*(t-(-1 : ℝ))^0*((-1/4 : ℝ)-t)^4 + (51817175803/18984375000 : ℝ)*(t-(-1 : ℝ))^1*((-1/4 : ℝ)-t)^3 + (102047665189/50625000000 : ℝ)*(t-(-1 : ℝ))^2*((-1/4 : ℝ)-t)^2 + (35317261003/75937500000 : ℝ)*(t-(-1 : ℝ))^3*((-1/4 : ℝ)-t)^1 + (5698963919/151875000000 : ℝ)*(t-(-1 : ℝ))^4*((-1/4 : ℝ)-t)^0 := by positivity
      _ = _ := by ring
  · have hleft : (-1/4 : ℝ) < t := lt_of_not_ge hup
    by_cases hup : t ≤ (0 : ℝ)
    · have h₁ : 0 ≤ t - (-1/4 : ℝ) := by linarith only [hleft]
      have h₂ : 0 ≤ (0 : ℝ) - t := by linarith only [hup]
      calc
        0 ≤ (5698963919/1875000000 : ℝ)*(t-(-1/4 : ℝ))^0*((0 : ℝ)-t)^4 + (3424816783/937500000 : ℝ)*(t-(-1/4 : ℝ))^1*((0 : ℝ)-t)^3 + (208491397/625000000 : ℝ)*(t-(-1/4 : ℝ))^2*((0 : ℝ)-t)^2 + (19885082/9765625 : ℝ)*(t-(-1/4 : ℝ))^3*((0 : ℝ)-t)^1 + (22774924/9765625 : ℝ)*(t-(-1/4 : ℝ))^4*((0 : ℝ)-t)^0 := by positivity
        _ = _ := by ring
    · have hleft : (0 : ℝ) < t := lt_of_not_ge hup
      have h₁ : 0 ≤ t - (0 : ℝ) := by linarith only [hleft]
      have h₂ : 0 ≤ (1 : ℝ) - t := by linarith only [hr]
      calc
        0 ≤ (5693731/625000000 : ℝ)*(t-(0 : ℝ))^0*((1 : ℝ)-t)^4 + (46994769/312500000 : ℝ)*(t-(0 : ℝ))^1*((1 : ℝ)-t)^3 + (9101026117/10000000000 : ℝ)*(t-(0 : ℝ))^2*((1 : ℝ)-t)^2 + (21959728223/15000000000 : ℝ)*(t-(0 : ℝ))^3*((1 : ℝ)-t)^1 + (21329044159/30000000000 : ℝ)*(t-(0 : ℝ))^4*((1 : ℝ)-t)^0 := by positivity
        _ = _ := by ring

set_option maxHeartbeats 2000000 in
private theorem pow6_1_2 (t : ℝ) (hl : -1 ≤ t) (hr : t ≤ 1) :
    0 ≤ -(-1 / 100 : ℝ) - (-4253 / 100000 : ℝ) * t - (-393 / 3125 : ℝ) * t^2 := by
  by_cases hup : t ≤ (-1/4 : ℝ)
  · have h₁ : 0 ≤ t - (-1 : ℝ) := by linarith only [hl]
    have h₂ : 0 ≤ (-1/4 : ℝ) - t := by linarith only [hup]
    calc
      0 ≤ (9323/56250 : ℝ)*(t-(-1 : ℝ))^0*((-1/4 : ℝ)-t)^2 + (11887/225000 : ℝ)*(t-(-1 : ℝ))^1*((-1/4 : ℝ)-t)^1 + (2891/225000 : ℝ)*(t-(-1 : ℝ))^2*((-1/4 : ℝ)-t)^0 := by positivity
      _ = _ := by ring
  · have hleft : (-1/4 : ℝ) < t := lt_of_not_ge hup
    by_cases hup : t ≤ (0 : ℝ)
    · have h₁ : 0 ≤ t - (-1/4 : ℝ) := by linarith only [hleft]
      have h₂ : 0 ≤ (0 : ℝ) - t := by linarith only [hup]
      calc
        0 ≤ (2891/25000 : ℝ)*(t-(-1/4 : ℝ))^0*((0 : ℝ)-t)^2 + (3747/25000 : ℝ)*(t-(-1/4 : ℝ))^1*((0 : ℝ)-t)^1 + (4/25 : ℝ)*(t-(-1/4 : ℝ))^2*((0 : ℝ)-t)^0 := by positivity
        _ = _ := by ring
    · have hleft : (0 : ℝ) < t := lt_of_not_ge hup
      have h₁ : 0 ≤ t - (0 : ℝ) := by linarith only [hleft]
      have h₂ : 0 ≤ (1 : ℝ) - t := by linarith only [hr]
      calc
        0 ≤ (1/100 : ℝ)*(t-(0 : ℝ))^0*((1 : ℝ)-t)^2 + (6253/100000 : ℝ)*(t-(0 : ℝ))^1*((1 : ℝ)-t)^1 + (17829/100000 : ℝ)*(t-(0 : ℝ))^2*((1 : ℝ)-t)^0 := by positivity
        _ = _ := by ring

set_option maxHeartbeats 2000000 in
private theorem pow6_1_3 (t : ℝ) (hl : -1 ≤ t) (hr : t ≤ 1) :
    0 ≤ (1 + (-1 / 100 : ℝ) + (-4253 / 100000 : ℝ) * t + (-393 / 3125 : ℝ) * t^2) := by
  have h₁ : 0 ≤ t - (-1 : ℝ) := by linarith only [hl]
  have h₂ : 0 ≤ (1 : ℝ) - t := by linarith only [hr]
  calc
    0 ≤ (90677/400000 : ℝ)*(t-(-1 : ℝ))^0*((1 : ℝ)-t)^2 + (13947/25000 : ℝ)*(t-(-1 : ℝ))^1*((1 : ℝ)-t)^1 + (82171/400000 : ℝ)*(t-(-1 : ℝ))^2*((1 : ℝ)-t)^0 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 2000000 in
private theorem pow6_1_4 (t : ℝ) (hl : -1 ≤ t) (hr : t ≤ 1) :
    0 ≤ -((-8379 / 25000 : ℝ) + (-4733 / 50000 : ℝ) * t) := by
  have h₁ : 0 ≤ t - (-1 : ℝ) := by linarith only [hl]
  have h₂ : 0 ≤ (1 : ℝ) - t := by linarith only [hr]
  calc
    0 ≤ (481/4000 : ℝ)*(t-(-1 : ℝ))^0*((1 : ℝ)-t)^1 + (21491/100000 : ℝ)*(t-(-1 : ℝ))^1*((1 : ℝ)-t)^0 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 2000000 in
private theorem abs_row_sandwich {P Z : ℝ} (hP : 0 ≤ P) (h1 : 0 ≤ 1 - P)
    (hlo : (1 - P)^2 ≤ Z^2) (hhi : Z^2 ≤ (1 + P)^2) :
    1 - P ≤ |Z| ∧ |Z| ≤ 1 + P := by
  constructor
  · have h := sq_le_sq.mp hlo
    simpa [abs_of_nonneg h1] using h
  · have hn : 0 ≤ 1 + P := by linarith
    have h := sq_le_sq.mp hhi
    simpa [abs_of_nonneg hn] using h

set_option maxHeartbeats 2000000 in
theorem d6_row_point_positive (t y : ℝ) (hl : -1 ≤ t) (hr : t ≤ 1)
    (hy : y^2 = 9 - (16/3 : ℝ)*t) :
    (-14750 : ℝ)/100000 - (2167 : ℝ)/100000*t + (12453 : ℝ)/100000*t^2 +
      ((38187 : ℝ)/100000 + (11773 : ℝ)/100000*t)*y ≤
      (if y < 0 then -1 else 1) := by
  let P : ℝ := -( (-14750 : ℝ)/100000 - (2167 : ℝ)/100000*t + (12453 : ℝ)/100000*t^2)
  let w : ℝ := (38187 : ℝ)/100000 + (11773 : ℝ)/100000*t
  have hp : 0 ≤ P := by dsimp [P]; linarith only [pow6_0_2 t hl hr]
  have h1 : 0 ≤ 1-P := by dsimp [P]; linarith only [pow6_0_3 t hl hr]
  have hw : 0 ≤ w := pow6_0_4 t hl hr
  have hsq : (w*y)^2 = w^2 * (9 - (16/3 : ℝ)*t) := by rw [mul_pow, hy]
  have hh₀ := pow6_0_0 t hl hr
  have hh₁ := pow6_0_1 t hl hr
  have hlo : (1-P)^2 ≤ (w*y)^2 := by rw [hsq]; dsimp [P,w]; linarith only [hh₀]
  have hhi : (w*y)^2 ≤ (1+P)^2 := by rw [hsq]; dsimp [P,w]; linarith only [hh₁]
  have hh := abs_row_sandwich hp h1 hlo hhi
  by_cases hn : y < 0
  · rw [if_pos hn]
    have hi := hh.1
    rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hw hn.le)] at hi
    dsimp [P,w] at hi
    linarith only [hi]
  · rw [if_neg hn]
    have hi := hh.2
    rw [abs_of_nonneg (mul_nonneg hw (le_of_not_gt hn))] at hi
    dsimp [P,w] at hi
    linarith only [hi]

set_option maxHeartbeats 2000000 in
theorem d6_row_point_negative (t y : ℝ) (hl : -1 ≤ t) (hr : t ≤ 1)
    (hy : y^2 = 9 - (16/3 : ℝ)*t) :
    (-1000 : ℝ)/100000 - (4253 : ℝ)/100000*t - (12576 : ℝ)/100000*t^2 +
      ((-33516 : ℝ)/100000 - (9466 : ℝ)/100000*t)*y ≤
      -(if y < 0 then -1 else (1 : ℝ)) := by
  let P : ℝ := -((-1000 : ℝ)/100000 - (4253 : ℝ)/100000*t - (12576 : ℝ)/100000*t^2)
  let w : ℝ := (-33516 : ℝ)/100000 - (9466 : ℝ)/100000*t
  have hp : 0 ≤ P := by dsimp [P]; linarith only [pow6_1_2 t hl hr]
  have h1 : 0 ≤ 1-P := by dsimp [P]; linarith only [pow6_1_3 t hl hr]
  have hw : 0 ≤ -w := by dsimp [w]; linarith only [pow6_1_4 t hl hr]
  have hsq : (w*y)^2 = w^2 * (9 - (16/3 : ℝ)*t) := by rw [mul_pow, hy]
  have hh₀ := pow6_1_0 t hl hr
  have hh₁ := pow6_1_1 t hl hr
  have hlo : (1-P)^2 ≤ (w*y)^2 := by rw [hsq]; dsimp [P,w]; linarith only [hh₀]
  have hhi : (w*y)^2 ≤ (1+P)^2 := by rw [hsq]; dsimp [P,w]; linarith only [hh₁]
  have hh := abs_row_sandwich hp h1 hlo hhi
  by_cases hn : y < 0
  · rw [if_pos hn]
    have hi := hh.2
    rw [abs_of_nonneg (mul_nonneg_of_nonpos_of_nonpos (neg_nonneg.mp hw) hn.le)] at hi
    dsimp [P,w] at hi
    linarith only [hi]
  · rw [if_neg hn]
    have hi := hh.1
    rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (neg_nonneg.mp hw) (le_of_not_gt hn))] at hi
    dsimp [P,w] at hi
    linarith only [hi]

set_option maxHeartbeats 2000000 in
theorem d6_row_forces_eleven (s : Finset (Fin 29)) (t y : Fin 29 → ℝ)
    (hs : s.card = 28)
    (ht : ∀ j ∈ s, -1 ≤ t j ∧ t j ≤ 1)
    (hy : ∀ j ∈ s, (y j)^2 = 9 - (16/3 : ℝ)*t j)
    (h1 : ∑ j ∈ s, t j = -1)
    (h2 : ∑ j ∈ s, (t j)^2 = 27/2)
    (h3 : ∑ j ∈ s, y j = 20)
    (h4 : ∑ j ∈ s, t j * y j = -9) :
    (s.filter fun j => y j < 0).card = 11 := by
  classical
  let e (j : Fin 29) : ℝ := if y j < 0 then -1 else 1
  let n := (s.filter fun j => y j < 0).card
  have nsum : (∑ j ∈ s, (if y j < 0 then (1 : ℝ) else 0)) = (n : ℝ) := by
    rw [← Finset.sum_filter]
    simp [n]
  have esum : (∑ j ∈ s, e j) = 28 - 2*(n : ℝ) := by
    have he j : e j = 1 - 2*(if y j < 0 then (1 : ℝ) else 0) := by
      dsimp [e]
      split <;> norm_num
    simp only [he, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
      Nat.cast_ofNat, mul_one, hs, nsum]
  have pp := Finset.sum_le_sum (s := s) fun j hj =>
    d6_row_point_positive (t j) (y j) (ht j hj).1 (ht j hj).2 (hy j hj)
  have pn := Finset.sum_le_sum (s := s) fun j hj =>
    d6_row_point_negative (t j) (y j) (ht j hj).1 (ht j hj).2 (hy j hj)
  change _ ≤ ∑ j ∈ s, e j at pp
  change _ ≤ ∑ j ∈ s, -e j at pn
  rw [Finset.sum_neg_distrib, esum] at pn
  rw [esum] at pp
  simp only [add_mul, sub_mul, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, h1, h2, h3, h4, hs, Nat.cast_ofNat] at pp pn
  have hlo : (10 : ℝ) < n := by linarith only [pn]
  have hhi : (n : ℝ) < 12 := by linarith only [pp]
  have hloN : 10 < n := by exact_mod_cast hlo
  have hhiN : n < 12 := by exact_mod_cast hhi
  change n = 11
  omega

set_option maxHeartbeats 2000000 in
theorem d6_no_row_matrices (C H : Fin 29 → Fin 29 → ℝ)
    (hCdiag : ∀ i, C i i = 1) (hHdiag : ∀ i, H i i = 9)
    (hHsymm : ∀ i j, H i j = H j i)
    (hCbound : ∀ i j, -1 ≤ C i j ∧ C i j ≤ 1)
    (hHsquare : ∀ i j, i ≠ j → (H i j)^2 = 9 - (16/3 : ℝ)*C i j)
    (hCsum : ∀ i, ∑ j, C i j = 0)
    (hCsquare : ∀ i, ∑ j, (C i j)^2 = 29/2)
    (hHsum : ∀ i, ∑ j, H i j = 29)
    (hHC : ∀ i, ∑ j, C i j * H i j = 0) : False := by
  classical
  let N (i j : Fin 29) : ℕ := if H i j < 0 then 1 else 0
  apply impossible_regular_29_11 N
  · intro i j
    simp only [N, hHsymm i j]
  · intro i
    simp [N, hHdiag]
  · intro i
    let s := Finset.univ.erase i
    have hi : i ∈ (Finset.univ : Finset (Fin 29)) := Finset.mem_univ i
    have hs : s.card = 28 := by
      simp [s, Finset.card_erase_of_mem hi]
    have h1 : ∑ j ∈ s, C i j = -1 := by
      have h := Finset.sum_erase_add _ (C i) hi
      change (∑ j ∈ s, C i j) + C i i = _ at h
      rw [hCdiag, hCsum] at h
      linarith
    have h2 : ∑ j ∈ s, (C i j)^2 = 27/2 := by
      have h := Finset.sum_erase_add _ (fun j => (C i j)^2) hi
      change (∑ j ∈ s, (C i j)^2) + (C i i)^2 = _ at h
      rw [hCdiag, hCsquare] at h
      linarith
    have h3 : ∑ j ∈ s, H i j = 20 := by
      have h := Finset.sum_erase_add _ (H i) hi
      change (∑ j ∈ s, H i j) + H i i = _ at h
      rw [hHdiag, hHsum] at h
      linarith
    have h4 : ∑ j ∈ s, C i j * H i j = -9 := by
      have h := Finset.sum_erase_add _ (fun j => C i j * H i j) hi
      change (∑ j ∈ s, C i j * H i j) + C i i * H i i = _ at h
      rw [hCdiag, hHdiag, hHC] at h
      linarith
    have hn := d6_row_forces_eleven s (C i) (H i) hs (fun j _ => hCbound i j)
      (fun j hj => hHsquare i j (Finset.ne_of_mem_erase hj).symm) h1 h2 h3 h4
    have he : ∑ j ∈ s, N i j = (s.filter fun j => H i j < 0).card := by
      dsimp [N]
      rw [← Finset.sum_filter]
      simp
    have hz := Finset.sum_erase_add _ (N i) hi
    change (∑ j ∈ s, N i j) + N i i = _ at hz
    have hd : N i i = 0 := by simp [N, hHdiag]
    rw [he, hn, hd] at hz
    exact hz.symm.trans (Nat.add_zero 11)

set_option maxHeartbeats 2000000 in
theorem d6_corank2_projection_contradiction
    (G : Fin 29 → Fin 29 → ℝ)
    (hGsymm : ∀ i j, G i j = G j i) (hGdiag : ∀ i, G i i = 1)
    (hGsum : ∀ i, ∑ j, G i j = 0)
    (hRsq : let R (i j : Fin 29) := 3*(8*(G i j)^2 + 2*G i j - 1)
      ∀ i k, ∑ j, R i j * R k j = 29 * R i k)
    (hRsum : let R (i j : Fin 29) := 3*(8*(G i j)^2 + 2*G i j - 1)
      ∀ i, ∑ j, R i j = 29)
    (hRH : let R (i j : Fin 29) := 3*(8*(G i j)^2 + 2*G i j - 1)
      let H (i j : Fin 29) := 8*G i j + 1
      ∀ i k, ∑ j, R i j * H k j = 29 * H k i) : False := by
  classical
  let R (i j : Fin 29) := 3*(8*(G i j)^2 + 2*G i j - 1)
  let H (i j : Fin 29) := 8*G i j + 1
  let I (i j : Fin 29) : ℝ := if i = j then 29 else 0
  let C (i j : Fin 29) := (I i j - R i j)/2
  change ∀ i k, ∑ j, R i j * R k j = 29 * R i k at hRsq
  change ∀ i, ∑ j, R i j = 29 at hRsum
  change ∀ i k, ∑ j, R i j * H k j = 29 * H k i at hRH
  have hRs i j : R i j = R j i := by simp only [R, hGsymm i j]
  have hIx (i : Fin 29) (f : Fin 29 → ℝ) : ∑ j, I i j * f j = 29 * f i := by
    simp [I, ite_mul, eq_comm (a := i)]
  have hdiag i : C i i = 1 := by norm_num [C,I,R,hGdiag]
  have hmul i k : ∑ j, C i j * C k j = (29/2 : ℝ)*C i k := by
    have hE (j : Fin 29) : C i j * C k j =
        (I i j * I k j - I i j * R k j - I k j * R i j + R i j * R k j) / 4 := by
      dsimp [C]
      ring
    simp only [hE, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hIx, hIx, hIx, hRsq, hRs k i]
    dsimp [C,I]
    by_cases hh : i = k <;> simp [hh, eq_comm (a := k)] <;> ring
  have hsum i : ∑ j, C i j = 0 := by
    have hI : ∑ j, I i j = 29 := by simpa using hIx i (fun _ => 1)
    simp only [C, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, hI, hRsum]
    ring
  have hcross i : ∑ j, C i j * H i j = 0 := by
    have he (j : Fin 29) : C i j * H i j = (I i j * H i j - R i j * H i j)/2 := by
      dsimp [C]
      ring
    simp only [he, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, hIx, hRH]
    ring
  have hunit i : ∑ j, (C i j)^2 = 29/2 := by simpa [pow_two, hdiag] using hmul i i
  have hc i k : -1 ≤ C i k ∧ C i k ≤ 1 := by
    have hp : 0 ≤ ∑ j, (C i j + C k j)^2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    have hn : 0 ≤ ∑ j, (C i j - C k j)^2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    have ep (j : Fin 29) : (C i j + C k j)^2 =
        (C i j)^2 + (C k j)^2 + 2*(C i j * C k j) := by ring
    have en (j : Fin 29) : (C i j - C k j)^2 =
        (C i j)^2 + (C k j)^2 - 2*(C i j * C k j) := by ring
    simp only [ep, Finset.sum_add_distrib, ← Finset.mul_sum, hunit, hmul] at hp
    simp only [en, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hunit, hmul] at hn
    exact ⟨by linarith only [hp], by linarith only [hn]⟩
  apply d6_no_row_matrices C H hdiag
  · intro i
    norm_num [H,hGdiag]
  · intro i j
    simp only [H,hGsymm i j]
  · exact hc
  · intro i j hij
    simp only [H,C,I,R,if_neg hij]
    ring
  · exact hsum
  · exact hunit
  · intro i
    norm_num [H, Finset.sum_add_distrib, ← Finset.mul_sum, hGsum]
  · exact hcross

set_option maxHeartbeats 2000000 in
theorem d6_paired_moments_impossible (G : Fin 29 → Fin 29 → ℝ)
    (hGs : ∀ i j, G i j = G j i) (hGd : ∀ i, G i i = 1)
    (h1 : ∀ i, ∑ j, G i j = 0)
    (h2 : ∀ i k, ∑ j, G i j * G k j = (29/6 : ℝ)*G i k)
    (h3 : ∀ i k, ∑ j, (G i j)^2 * G k j = 0)
    (h4 : ∀ i k, ∑ j, (G i j)^2 * (G k j)^2 = (29/48 : ℝ)*(1+2*(G i k)^2)) :
    False := by
  let R (i j : Fin 29) := 3*(8*(G i j)^2 + 2*G i j - 1)
  let H (i j : Fin 29) := 8*G i j + 1
  have h22 i : ∑ j, (G i j)^2 = 29/6 := by
    simpa [pow_two, hGd] using h2 i i
  have h3' i k : ∑ j, G i j * (G k j)^2 = 0 := by
    simpa only [mul_comm (G i _)] using h3 k i
  apply d6_corank2_projection_contradiction G hGs hGd h1
  · change ∀ i k, ∑ j, R i j * R k j = 29 * R i k
    intro i k
    have he (j : Fin 29) : R i j * R k j =
        576 * ((G i j)^2 * (G k j)^2) +
        144 * ((G i j)^2 * G k j) + 144 * (G i j * (G k j)^2) +
        36 * (G i j * G k j) - 72 * (G i j)^2 - 72*(G k j)^2 -
        18 * G i j - 18 * G k j + 9 := by
      dsimp [R]; ring
    simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      h1, h2, h3, h3', h4, h22, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [R]; ring
  · change ∀ i, ∑ j, R i j = 29
    intro i
    have he (j : Fin 29) : R i j = 24*(G i j)^2+6*G i j-3 := by dsimp [R]; ring
    norm_num [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h22, h1]
  · change ∀ i k, ∑ j, R i j * H k j = 29 * H k i
    intro i k
    have he (j : Fin 29) : R i j * H k j =
        192 * ((G i j)^2 * G k j) + 48 * (G i j * G k j) -
        24 * G k j + 24 * (G i j)^2 + 6 * G i j - 3 := by
      dsimp [R,H]; ring
    simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      h1, h2, h3, h22, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [H,hGs k i]
    ring

set_option maxHeartbeats 2000000 in
private abbrev dot6 (a b : Fin 6 → ℝ) : ℝ := ∑ u, a u * b u
set_option maxHeartbeats 2000000 in
private abbrev delta6 (u v : Fin 6) : ℝ := if u = v then 1 else 0

set_option maxHeartbeats 2000000 in
private theorem exchange1 (X : Fin 29 → Fin 6 → ℝ)
    (f : Fin 29 → ℝ) (a : Fin 6 → ℝ) :
    (∑ j, dot6 a (X j) * f j) = ∑ u, a u * (∑ j, X j u * f j) := by
  unfold dot6
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]

set_option maxHeartbeats 2000000 in
private theorem exchange_tail (X : Fin 29 → Fin 6 → ℝ)
    (f : Fin 29 → ℝ) (a : Fin 6 → ℝ) :
    (∑ j, f j * dot6 a (X j)) = ∑ u, a u * (∑ j, f j * X j u) := by
  unfold dot6
  simp_rw [Finset.mul_sum, ← mul_assoc]
  have hh (j : Fin 29) (u : Fin 6) : f j * a u * X j u = a u * (f j * X j u) := by ring
  simp only [hh]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

set_option maxHeartbeats 2000000 in
private theorem exchange_middle (X : Fin 29 → Fin 6 → ℝ)
    (f g : Fin 29 → ℝ) (a : Fin 6 → ℝ) :
    (∑ j, (f j * dot6 a (X j)) * g j) = ∑ u, a u * (∑ j, (f j * X j u) * g j) := by
  unfold dot6
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  have hh (j : Fin 29) (u : Fin 6) :
      f j * (a u * X j u) * g j = a u * (f j * X j u * g j) := by ring
  simp only [hh]
  rw [Finset.sum_comm]
  try simp_rw [Finset.mul_sum]

set_option maxHeartbeats 2000000 in
theorem d6_coordinate_moments_impossible (X : Fin 29 → Fin 6 → ℝ)
    (hn : ∀ j, ∑ a, (X j a)^2 = 1)
    (h1 : ∀ a, ∑ j, X j a = 0)
    (h2 : ∀ a b, ∑ j, X j a * X j b = (29/6 : ℝ)*delta6 a b)
    (h3 : ∀ a b c, ∑ j, X j a * X j b * X j c = 0)
    (h4 : ∀ a b c d, ∑ j, X j a * X j b * X j c * X j d =
      (29/48 : ℝ)*(delta6 a b * delta6 c d + delta6 a c * delta6 b d +
        delta6 a d * delta6 b c)) : False := by
  let G i j := dot6 (X i) (X j)
  apply d6_paired_moments_impossible G
  · intro i k
    simp only [G,dot6]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  · intro i
    simpa only [G,dot6,pow_two] using hn i
  · intro i
    have h := exchange1 X (fun _ => 1) (X i)
    simpa only [mul_one,h1,mul_zero,Finset.sum_const_zero] using h
  · intro i k
    change (∑ j, dot6 (X i) (X j) * dot6 (X k) (X j)) = _
    rw [exchange1 X (fun j => dot6 (X k) (X j)) (X i)]
    simp_rw [exchange_tail X (fun j => X j _) (X k), h2]
    simp [delta6, mul_ite, eq_comm]
    simp only [G,dot6,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · intro i k
    change (∑ j, (dot6 (X i) (X j))^2 * dot6 (X k) (X j)) = _
    simp only [pow_two,mul_assoc]
    rw [exchange1 X (fun j => dot6 (X i) (X j) * dot6 (X k) (X j)) (X i)]
    simp_rw [← mul_assoc (X _ _) (dot6 (X i) _) _, exchange_middle]
    simp_rw [exchange_tail]
    simp only [h3,mul_zero,Finset.sum_const_zero]
  · intro i k
    change (∑ j, (dot6 (X i) (X j))^2 * (dot6 (X k) (X j))^2) = _
    calc
      _ = ∑ a, X i a * ∑ b, X i b * ∑ c, X k c * ∑ d, X k d *
          (∑ j, X j a * X j b * X j c * X j d) := by
        simp only [pow_two,mul_assoc]
        rw [exchange1 X (fun j => dot6 (X i) (X j) * (dot6 (X k) (X j) * dot6 (X k) (X j))) (X i)]
        simp_rw [← mul_assoc (X _ _) (dot6 (X i) _) _, exchange_middle]
        simp_rw [← mul_assoc (X _ _ * X _ _) (dot6 (X k) _) _, exchange_middle]
        simp_rw [exchange_tail]
        simp only [← mul_assoc]
      _ = _ := by
        simp_rw [h4, mul_add, Finset.sum_add_distrib]
        simp only [delta6, mul_ite, mul_one, mul_zero]

        simp [eq_comm, Finset.sum_add_distrib, mul_add, mul_ite]
        let l : ℝ := 29/48
        have ha : (∑ a, X i a * (X i a * ∑ b, X k b * (X k b * (29/48)))) = l := by
          have he (a : Fin 6) : X k a * (X k a * (29/48)) = (X k a)^2*l := by dsimp [l]; ring
          simp only [he, ← Finset.sum_mul, hn, one_mul]
          have hi (a : Fin 6) : X i a * (X i a*l) = (X i a)^2*l := by ring
          simp only [hi, ← Finset.sum_mul, hn, one_mul]
        have hb : (∑ a, X i a * ∑ b, X i b * (X k a * (X k b * (29/48)))) = l*(G i k)^2 := by
          simp only [G,dot6,pow_two, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          dsimp [l]; ring
        have hc : (∑ a, X i a * ∑ b, X i b * (X k b * (X k a * (29/48)))) = l*(G i k)^2 := by
          simp only [G,dot6,pow_two, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          dsimp [l]; ring
        rw [ha,hb,hc]
        dsimp [l]
        ring

set_option maxHeartbeats 2000000 in
theorem d6_finset_coordinate_moments_impossible (X : Finset (Fin 6 → ℝ))
    (hX : X.card = 29)
    (hn : ∀ x ∈ X, ∑ a, (x a)^2 = 1)
    (h1 : ∀ a, ∑ x ∈ X, x a = 0)
    (h2 : ∀ a b, ∑ x ∈ X, x a * x b = (X.card : ℝ)/6*delta6 a b)
    (h3 : ∀ a b c, ∑ x ∈ X, x a * x b * x c = 0)
    (h4 : ∀ a b c d, ∑ x ∈ X, x a * x b * x c * x d =
      ((X.card : ℝ)/(6*(6+2)))*(delta6 a b * delta6 c d + delta6 a c * delta6 b d +
        delta6 a d * delta6 b c)) : False := by
  classical
  let e := X.equivFinOfCardEq hX
  let x (j : Fin 29) : Fin 6 → ℝ := (e.symm j).val
  have hs (f : (Fin 6 → ℝ) → ℝ) : (∑ j, f (x j)) = ∑ y ∈ X, f y := by
    rw [← Finset.sum_coe_sort X f]
    exact e.symm.sum_comp (fun t : X => f t.val)
  apply d6_coordinate_moments_impossible x
  · exact fun j => hn _ (e.symm j).property
  · intro a; rw [hs (fun y => y a), h1]
  · intro a b; rw [hs (fun y => y a * y b), h2, hX]; norm_num
  · intro a b c; rw [hs (fun y => y a * y b * y c), h3]
  · intro a b c d; rw [hs (fun y => y a * y b * y c * y d), h4, hX]; norm_num

end Sphere4Low
end

-- Sphere4Bridge
section
namespace Sphere4Conclusion
open OMA.S_arxiv_2609_31689
def Possible (d : ℕ) := ∃ X : Finset (Fin d → ℝ),
  X.card = d * (d + 3) / 2 + 2 ∧ IsSphericalFourDesign X

theorem restriction (d : ℕ) (hd : 4 ≤ d) (h : Possible d) :
    d = 4 ∨ d = 5 ∨ d = 7 := by
  classical
  obtain ⟨s,hsize,_,hn,h1,h2,h3,h4⟩ := h
  by_contra hnot
  rcases show d = 6 ∨ (8 ≤ d ∧ d ≤ 14) ∨ (15 ≤ d ∧ d ≤ 62) ∨ (63 ≤ d) by omega with rfl | h | h | h
  · apply Sphere4Low.d6_finset_coordinate_moments_impossible s (by omega) hn h1 _ h3 _
    · simpa only [Nat.cast_ofNat,kronecker] using h2
    · simpa only [Nat.cast_ofNat,kronecker] using h4
  · exact Sphere4Projection.no_design_eight_through_fourteen s h.1 h.2 hsize hn h1 h2 h3 h4
  · exact Sphere4Medium.no_design_medium s h.1 h.2 hsize hn h1 h2 h3 h4
  · exact Sphere4Large.no_design_high s h hsize hn h1 h2 h3 h4

theorem full_problem_iff :
    (∀ d : ℕ, 4 ≤ d → ¬ ∃ X : Finset (Fin d → ℝ),
      X.card = d * (d + 3) / 2 + 2 ∧ IsSphericalFourDesign X) ↔
      (¬ Possible 4) ∧ (¬ Possible 5) ∧ (¬ Possible 7) := by
  constructor
  · intro h
    exact ⟨h 4 (by decide),h 5 (by decide),h 7 (by decide)⟩
  · rintro ⟨h4,h5,h7⟩ d hd hm
    rcases restriction d hd hm with rfl|rfl|rfl
    · exact h4 hm
    · exact h5 hm
    · exact h7 hm

end Sphere4Conclusion
end

theorem OMA.solution : OMA.R_arxiv_2609_31689_R2.H4 := by
  intro d hd h4 h5 h7 X hsize hn hm1 hm2 hm3 hm4
  have hp : Sphere4Conclusion.Possible d :=
    ⟨X,hsize,Finset.card_pos.mp (by omega),
       hn,hm1,hm2,hm3,hm4⟩
  rcases Sphere4Conclusion.restriction d hd hp with h|h|h
  · exact h4 h
  · exact h5 h
  · exact h7 h
